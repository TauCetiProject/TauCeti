/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.WeylPoint
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Basic

/-!
# The Weyl point of an `sl₂` triple

Let `G = Spec H` be an affine group of finite type over a field `k` of characteristic zero. An `sl₂`
triple in `Lie(G)` gives a homomorphism `SL₂ → G` (`IsSl2Triple.sl2GroupSchemeHom`). This file
defines the Weyl point of the triple, the rational point of `G` that is the image of the matrix
`[[0, -1], [1, 0]]`. Its action on a torus is computed in
`TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Torus.Basic`.

## Main declarations

* `IsSl2Triple.weylPoint`: the Weyl point of a triple.
* `IsSl2Triple.weylPoint_map`: it is natural in `G`.
* `TauCeti.SpecialLinear.weylPoint_isSl2Triple_tangentLieEquivSl_symm_single`: for the standard
  triple of `SL₂` it is `TauCeti.SpecialLinear.weylPoint`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 21.11.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §8.1.
-/

public section

open CategoryTheory TauCeti WithConv

attribute [local instance 100] LieRing.ofAssociativeRing

namespace IsSl2Triple

universe u

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {h e f : Derivation k H (Bialgebra.CounitAlgebra k H k)}

/-- **The Weyl point of an `sl₂` triple**: the rational point of `G` that is the image of the Weyl
point `[[0, -1], [1, 0]]` of `SL₂` under the homomorphism `SL₂ → G` of the triple. -/
noncomputable def weylPoint (t : IsSl2Triple h e f) : WithConv (H →ₐ[k] k) :=
  t.sl2CoordinateMap.hom.mapDomain (SpecialLinear.weylPoint k)

/-- The Weyl point of a triple is the image of the Weyl point of `SL₂`. The corresponding morphism
of group schemes is described by `groupSchemePointMulEquiv_comp_sl2GroupSchemeHom`. -/
theorem weylPoint_def (t : IsSl2Triple h e f) :
    t.weylPoint = t.sl2CoordinateMap.hom.mapDomain (SpecialLinear.weylPoint k) := (rfl)

/-- **Naturality of the Weyl point** along a morphism of finite-type affine groups. -/
theorem weylPoint_map {H' : Type u} [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
    (t : IsSl2Triple h e f) (φ : CommHopfAlgCat.of k H' ⟶ CommHopfAlgCat.of k H)
    (hφ : derivationCompLieHom (B := k) φ.hom h ≠ 0) :
    (t.map (derivationCompLieHom (B := k) φ.hom) hφ).weylPoint = φ.hom.mapDomain t.weylPoint := by
  rw [weylPoint_def, t.sl2CoordinateMap_map φ hφ, CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply, ← weylPoint_def]

/-- The Weyl point of the standard triple of `SL₂` is the Weyl point `[[0, -1], [1, 0]]`. -/
@[simp]
theorem _root_.TauCeti.SpecialLinear.weylPoint_isSl2Triple_tangentLieEquivSl_symm_single
    (k : Type u) [Field k] [CharZero k] :
    (SpecialLinear.isSl2Triple_tangentLieEquivSl_symm_single k).weylPoint =
      SpecialLinear.weylPoint k := by
  rw [weylPoint_def, sl2CoordinateMap_tangentLieEquivSl_symm_single,
    TauCeti.CommHopfAlgCat.hom_id_eq_bialgHom_id, BialgHom.mapDomain_id, MonoidHom.id_apply]

end IsSl2Triple
