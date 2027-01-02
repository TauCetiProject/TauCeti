/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Levi.Reductive
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Levi.Kernel
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Unipotent.Geometry
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Unipotent.Pointwise
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Map
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.LeviQuotient
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Quotient

/-!
# Unipotent radicals of weight parabolics

For any weight `w : Fin N → ℤ`, the dynamic parabolic `P(w)` has block-diagonal
Levi quotient and weight-unipotent kernel `U(w)`. This file identifies that kernel with the
unipotent radical of `P(w)`, including repeated weights, rank zero, and every characteristic.

The identification describes unipotent radicals for block parabolics with arbitrary weight
multiplicities. Specializing to the standard upper-triangular group identifies its unipotent
radical with the upper-unitriangular subgroup.

## Main declarations

* `TauCeti.GeneralLinear.
    unipotentRadicalDefiningIdeal_weightParabolicFiniteTypeCoordinateHopfAlgebra`:
  the unipotent radical of the weight parabolic is its weight-unipotent kernel.
* `TauCeti.GeneralLinear.isLeviQuotient_weightParabolicLimitCoordinateMap`: the projection onto the
  block-diagonal subgroup is a Levi quotient.
* `TauCeti.GeneralLinear.quotientPointsMap_weightParabolicDefiningHopfIdeal_surjective`: every
  Levi quotient of a weight parabolic is surjective on points.
* `TauCeti.GeneralLinear.unipotentRadical_weightParabolicDefiningHopfIdeal`: the same statement
  for closed subgroups of `GL_N`.
* `TauCeti.GeneralLinear.map_unipotentRadicalPoints_weightParabolicDefiningHopfIdeal`: its rational
  points are the block upper unitriangular matrices.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 13 and 17.
* T. A. Springer, *Linear Algebraic Groups*, Sections 6.2--6.3.
-/

public section

open CategoryTheory TauCeti.GeneralLinear.Dynamic TauCeti.FiniteTypeCommHopfAlgCat

namespace TauCeti.GeneralLinear

universe u

noncomputable section

variable {N : ℕ}

/-- **The unipotent radical of any weight parabolic is its weight-unipotent subgroup.**
The finite-type package's object is the weight-parabolic coordinate algebra, where the canonical
weight-unipotent ideal is defined. -/
@[simp] theorem unipotentRadicalDefiningIdeal_weightParabolicFiniteTypeCoordinateHopfAlgebra
    (k : Type u) [Field k] (w : Fin N → ℤ) :
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (weightParabolicFiniteTypeCoordinateHopfAlgebra k w) =
      weightUnipotentInParabolicHopfIdeal k w := by
  let H := weightParabolicFiniteTypeCoordinateHopfAlgebra k w
  let I := weightUnipotentInParabolicHopfIdeal k w
  let hUfinite : Algebra.FiniteType k (weightUnipotentCoordinateHopfAlgebra k w) := by
    let _ : Algebra.Smooth k (weightUnipotentCoordinateHopfAlgebra k w) := inferInstance
    infer_instance
  let U : FiniteTypeCommHopfAlgCat.{u, u} k :=
    ⟨weightUnipotentCoordinateHopfAlgebra k w, hUfinite⟩
  let eU : U ≅ FiniteTypeCommHopfAlgCat.quotient H I :=
    ObjectProperty.isoMk _ (weightUnipotentInParabolicCoordinateIso k w)
  have hUconnected : geometricallyConnectedCommHopfAlgProperty k U.obj :=
    geometricallyConnectedCommHopfAlgProperty_weightUnipotentCoordinateHopfAlgebra k w
  have hUsmoothUnipotent : smoothUnipotentCommHopfAlgProperty k U := by
    rw [smoothUnipotentCommHopfAlgProperty_iff]
    refine ⟨inferInstance, ?_⟩
    exact (geometricallyUnipotentPointsCommHopfAlgProperty_iff k U.obj).mp
      (geometricallyUnipotentPointsCommHopfAlgProperty_weightUnipotentCoordinateHopfAlgebra w)
  have hI : HopfIdeal.IsUnipotentRadicalCandidate H I :=
    HopfIdeal.IsUnipotentRadicalCandidate.mk
      (isNormal_weightUnipotentInParabolicHopfIdeal k w)
      ((geometricallyConnectedCommHopfAlgProperty k).prop_of_iso
        ((forget₂ (FiniteTypeCommHopfAlgCat.{u, u} k)
          (_root_.CommHopfAlgCat.{u} k)).mapIso eU) hUconnected)
      ((smoothUnipotentCommHopfAlgProperty k).prop_of_iso eU hUsmoothUnipotent)
  let D := weightLeviFiniteTypeCoordinateHopfAlgebra k w
  have hD : reductiveCommHopfAlgProperty k D :=
    reductiveCommHopfAlgProperty_weightLeviFiniteTypeCoordinateHopfAlgebra k w
  let f : D.obj ⟶ H.obj := weightParabolicLimitCoordinateMap k w
  have hleft : Function.LeftInverse (weightLeviToParabolicCoordinateMap k w).hom f.hom := by
    intro x
    simpa only [f, ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using
      congrArg (fun g ↦ g x)
        (weightParabolicLimitCoordinateMap_comp_weightLeviToParabolicCoordinateMap k w)
  have hker : CommHopfAlgCat.kernelHopfIdeal f = I :=
    kernelHopfIdeal_weightParabolicLimitCoordinateMap k w
  -- The central formal inputs are
  -- `unipotentRadicalDefiningIdeal_eq_kernelHopfIdeal_of_reductive` and
  -- `reductiveCommHopfAlgProperty_weightLeviFiniteTypeCoordinateHopfAlgebra`.
  exact (unipotentRadicalDefiningIdeal_eq_kernelHopfIdeal_of_reductive
    H D hD f hleft.injective (hker ▸ hI)).trans hker

/-- **The projection of a weight parabolic onto its block-diagonal subgroup is a Levi quotient.** -/
theorem isLeviQuotient_weightParabolicLimitCoordinateMap (k : Type u) [Field k] (w : Fin N → ℤ) :
    IsLeviQuotient (P := weightParabolicFiniteTypeCoordinateHopfAlgebra k w)
      (M := weightLeviFiniteTypeCoordinateHopfAlgebra k w)
      (weightParabolicLimitCoordinateMap k w) :=
  isLeviQuotient_of_comp_eq_id
    (weightParabolicLimitCoordinateMap_comp_weightLeviToParabolicCoordinateMap k w)
    ((kernelHopfIdeal_weightParabolicLimitCoordinateMap k w).trans
      (unipotentRadicalDefiningIdeal_weightParabolicFiniteTypeCoordinateHopfAlgebra k w).symm)

/-- **Levi quotients of weight parabolics are surjective on points** with values in any algebra,
in every characteristic, because the block-diagonal subgroup is a section. -/
theorem quotientPointsMap_weightParabolicDefiningHopfIdeal_surjective (k : Type u) [Field k]
    (w : Fin N → ℤ)
    {M : FiniteTypeCommHopfAlgCat.{u, u} k}
    {p : M.obj ⟶ CommHopfAlgCat.quotient (coordinateHopfAlgebra k N)
      (weightParabolicDefiningHopfIdeal k w)}
    (hp : IsLeviQuotient (P := FiniteTypeCommHopfAlgCat.quotient
      (.of k (coordinateHopfAlgebra k N)) (weightParabolicDefiningHopfIdeal k w)) p)
    (A : Type*) [CommRing A] [Algebra k A] :
    Function.Surjective (CommHopfAlgCat.quotientPointsMap A p) := by
  obtain ⟨q, hq⟩ := hp.exists_comp_eq_id (isLeviQuotient_weightParabolicLimitCoordinateMap k w)
    (weightParabolicLimitCoordinateMap_comp_weightLeviToParabolicCoordinateMap k w)
  exact CommHopfAlgCat.quotientPointsMap_surjective_of_comp_eq_id p hq

/-- **The unipotent radical of a weight parabolic, as a closed subgroup of `GL_N`**, is the
weight-unipotent subgroup. -/
@[simp] theorem unipotentRadical_weightParabolicDefiningHopfIdeal
    (k : Type u) [Field k] (w : Fin N → ℤ) :
    HopfIdeal.unipotentRadical (G := FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k N))
        (weightParabolicDefiningHopfIdeal k w) =
      weightUnipotentDefiningHopfIdeal k w := by
  rw [← weightUnipotentInParabolicHopfIdeal_comapOfSurjective,
    ← unipotentRadicalDefiningIdeal_weightParabolicFiniteTypeCoordinateHopfAlgebra]
  ext x
  rw [HopfIdeal.mem_unipotentRadical, HopfIdeal.mem_comapOfSurjective,
    weightParabolicCoordinateMap_def]

/-- **The rational points of the unipotent radical of a weight parabolic** are, as matrices, the
block upper unitriangular matrices for the ranking of the coordinates by decreasing weight. -/
theorem map_unipotentRadicalPoints_weightParabolicDefiningHopfIdeal
    (k : Type u) [Field k] (w : Fin N → ℤ) :
    (HopfIdeal.unipotentRadicalPoints (G := FiniteTypeCommHopfAlgCat.of k
        (coordinateHopfAlgebra k N)) (weightParabolicDefiningHopfIdeal k w)).map
          (pointsMulEquiv (R := k) (A := k) N).toMonoidHom =
      unitriangularSubgroup (OrderDual.toDual ∘ w) k := by
  ext g
  rw [Subgroup.mem_map_equiv, HopfIdeal.unipotentRadicalPoints,
    unipotentRadical_weightParabolicDefiningHopfIdeal, mem_unitriangularSubgroup,
    Matrix.blockUnitriangular_iff_forall_le]
  refine (mem_weightUnipotentDefiningPointsSubgroup_iff k w _).trans ?_
  simp only [MulEquiv.apply_symm_apply, Function.comp_apply, OrderDual.toDual_le_toDual]

end

end TauCeti.GeneralLinear
