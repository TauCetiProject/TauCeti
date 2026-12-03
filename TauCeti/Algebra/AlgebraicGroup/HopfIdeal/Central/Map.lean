/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic

/-!
# Central subgroups meet closed subgroups centrally

If `N` is a central closed subgroup scheme of an affine group `G` and `S` is a closed subgroup
scheme of `G`, then `N ∩ S` is central in `S`. In coordinates, a closed immersion `S → G` is a
surjective morphism of coordinate Hopf algebras `g : H → K`, the intersection `N ∩ S` is cut out
in `K` by the image Hopf ideal `I.map g` of the ideal `I` of `N`, and the statement is that
`I.map g` is central whenever `I` is.

The proof transports the defining congruence of centrality along `g ⊗ g`, using the naturality
of the coordinate morphism of conjugation.
-/

public section

open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u v w

variable {R : Type u} [CommRing R] {H : Type v} {K : Type w}
  [CommRing H] [CommRing K] [_root_.HopfAlgebra R H] [_root_.HopfAlgebra R K]

/-- The intersection of a central closed subgroup with a closed subgroup `S` is central in `S`.
In coordinates, the image of a central Hopf ideal along a surjective morphism of commutative
Hopf algebras is central. -/
theorem IsCentral.map_of_surjective {I : HopfIdeal R H} (hI : I.IsCentral)
    (g : H →ₐc[R] K) (hg : Function.Surjective g) : (I.map g).IsCentral := by
  rw [isCentral_iff_conjugation_sub_mem] at hI ⊢
  intro y
  obtain ⟨x, rfl⟩ := hg y
  let φ := Algebra.TensorProduct.map g.toAlgHom g.toAlgHom
  have hφ : φ (HopfAlgebra.conjugationAlgHom (R := R) (H := H) x -
        Algebra.TensorProduct.includeRight x) =
      HopfAlgebra.conjugationAlgHom (R := R) (H := K) (g x) -
        Algebra.TensorProduct.includeRight (g x) := by
    rw [map_sub, ← AlgHom.comp_apply, HopfAlgebra.tensorProduct_map_comp_conjugationAlgHom]
    simp [φ]
  have hle : Ideal.map (φ : H ⊗[R] H →+* K ⊗[R] K)
        (Ideal.leftTensorIdeal (R := R) (B := H) I.toIdeal) ≤
      Ideal.leftTensorIdeal (R := R) (B := K) (I.map g).toIdeal := by
    rw [Ideal.leftTensorIdeal_def, Ideal.leftTensorIdeal_def, Ideal.map_map, map_toIdeal,
      Ideal.map_map]
    refine le_of_eq (congrArg (Ideal.map · I.toIdeal) ?_)
    ext a
    simp [φ]
  have hmem := hle (Ideal.mem_map_of_mem (φ : H ⊗[R] H →+* K ⊗[R] K) (hI x))
  rwa [RingHom.coe_coe, hφ] at hmem

end TauCeti.HopfIdeal
