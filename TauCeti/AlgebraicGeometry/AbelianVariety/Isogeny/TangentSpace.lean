/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.TangentSpace
public import TauCeti.AlgebraicGeometry.AbelianVariety.Image
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Dimension

/-!
# Isogenies detected by the differential at the identity

A homomorphism `f : A ⟶ B` of abelian varieties over a field `K` whose differential
`T₀A → T₀B` at the identity is injective is a finite morphism. Indeed `f` factors through its
image `C` as a faithfully flat homomorphism `A ⟶ C` followed by a closed immersion. The
differential of `A ⟶ C` is still injective, so `dim A = dim T₀A ≤ dim T₀C = dim C`; a proper,
flat morphism whose source has dimension at most that of its integral target has finite fibres,
hence is finite. If moreover `dim B ≤ dim A`, then `f` is an isogeny.

The converse of the finiteness criterion fails in characteristic `p`: the differential of `[p]`
vanishes, and so does that of the relative Frobenius of an elliptic curve, both of which are
nevertheless isogenies. That `[n]` is an isogeny for every `n ≠ 0`, in every characteristic, rests
instead on an ample line bundle and the theorem of the cube (`AbelianVariety.isIsogeny_mulBy`).

## Main results

* `AbelianVariety.isFinite_of_injective_tangentSpaceMap`: a homomorphism with injective
  differential at the identity is finite.
* `AbelianVariety.isIsogeny_of_injective_tangentSpaceMap`: such a homomorphism is an isogeny if
  the target has dimension at most that of the source.

## References

* J. S. Milne, *Abelian Varieties* (2008), I §7, Theorem 7.2, which proves that `[n]` is an
  isogeny for every `n ≠ 0` with an ample symmetric line bundle instead.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-- A homomorphism of abelian varieties whose differential at the identity is injective is a
finite morphism. -/
theorem isFinite_of_injective_tangentSpaceMap (f : A ⟶ B)
    (hf : Function.Injective (tangentSpaceMap f)) : IsFinite (Hom.toSchemeHom f) := by
  have hq : Function.Injective (tangentSpaceMap (toImage f)) := by
    rw [← toImage_imageι f, tangentSpaceMap_comp, LinearMap.coe_comp] at hf
    exact hf.of_comp
  have hdim : A.dim ≤ (image f).dim := by
    rw [← finrank_tangentSpace_eq_dim, ← finrank_tangentSpace_eq_dim]
    exact_mod_cast LinearMap.finrank_le_finrank_of_injective hq
  let C := image f
  let : C.toScheme.Over (Spec (.of K)) := OverClass.fromOver C.toOver
  have : LocallyOfFiniteType (C.toScheme ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType C.toOver.hom)
  have : IsFinite (Hom.toSchemeHom (toImage f)) :=
    (Hom.toSchemeHom (toImage f)).isFinite_of_generalizingMap_of_topologicalKrullDim_le K
      (Flat.generalizingMap _) hdim
  rw [← toImage_imageι f, Hom.toSchemeHom_comp]
  infer_instance

/-- A homomorphism of abelian varieties with injective differential at the identity is an
isogeny as soon as the target has dimension at most that of the source. -/
theorem isIsogeny_of_injective_tangentSpaceMap (f : A ⟶ B)
    (hf : Function.Injective (tangentSpaceMap f)) (hdim : B.dim ≤ A.dim) : IsIsogeny f := by
  have := isFinite_of_injective_tangentSpaceMap f hf
  exact isIsogeny_of_isFinite f hdim

end TauCeti.AlgebraicGeometry.AbelianVariety
