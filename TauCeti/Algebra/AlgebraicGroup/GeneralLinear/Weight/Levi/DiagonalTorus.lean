/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.ClosedImmersion
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Levi.Points
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Maximal

/-!
# The diagonal torus in a weight Levi

For a weight `w : Fin N → ℤ`, the weight Levi consists of the invertible matrices whose
`(i,j)` entry vanishes when `w i ≠ w j`, so it contains the diagonal matrices. This file constructs
the restriction of functions from a weight Levi to the diagonal torus, and computes it on the
generic matrix and on points. If `w` is injective, the weight Levi is the diagonal torus: the
restriction is then an isomorphism of coordinate Hopf algebras.

## Main declarations

* `TauCeti.GeneralLinear.weightLeviDiagonalCoordinateMap`: restriction of functions from a weight
  Levi to the diagonal torus. By
  `TauCeti.GeneralLinear.mkQuotient_comp_weightLeviDiagonalCoordinateMap` it is
  compatible with restriction from `GL_N`.
* `TauCeti.GeneralLinear.weightLeviDiagonalCoordinateMap_surjective`: the diagonal torus is a closed
  subgroup of every weight Levi.
* `TauCeti.GeneralLinear.map_weightLeviGenericMatrix_weightLeviDiagonalCoordinateMap`: the generic
  matrix of the Levi restricts to the diagonal matrix of the coordinate characters, and
  `TauCeti.GeneralLinear.weightLeviDiagonalCoordinateMap_hom_weightLeviGenericMatrix_apply` is the
  statement for a single entry.
* `TauCeti.GeneralLinear.weightLeviDiagonalCoordinateIso`: the coordinate Hopf algebra of an
  injective-weight Levi is that of the diagonal split torus.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 12--13.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R] {N : ℕ}

private theorem weightLeviDefiningHopfIdeal_le_ker_diagonalTorusCoordinateMap
    (w : Fin N → ℤ) :
    (weightLeviDefiningHopfIdeal R w).toIdeal ≤
      RingHom.ker
        (diagonalTorusCoordinateMap (R := R) (N := N)).hom.toAlgHom.toRingHom := by
  apply weightLeviDefiningHopfIdeal_toIdeal_le_ker R w
  intro i j hij
  have hne : i ≠ j := fun h ↦ hij (congrArg w h)
  simpa only [hne, ↓reduceIte, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    BialgHom.coe_toAlgHom] using
    diagonalTorusCoordinateMap_X (R := R) (N := N) i j

/-- Restriction from a weight Levi to the diagonal torus. The construction exists for every
weight because diagonal matrices preserve every weight space. -/
noncomputable def weightLeviDiagonalCoordinateMap (w : Fin N → ℤ) :
    weightLeviCoordinateHopfAlgebra R w ⟶
      CommHopfAlgCat.of R
        (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))) :=
  CommHopfAlgCat.liftQuotient (weightLeviDefiningHopfIdeal R w)
    (diagonalTorusCoordinateMap (R := R) (N := N))
    (weightLeviDefiningHopfIdeal_le_ker_diagonalTorusCoordinateMap R w)

/-- Restricting functions from `GL_N` to the weight Levi of `w` and then to the diagonal torus is
restricting them from `GL_N` to the diagonal torus. -/
@[simp]
theorem mkQuotient_comp_weightLeviDiagonalCoordinateMap
    (w : Fin N → ℤ) :
    CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R N)
        (weightLeviDefiningHopfIdeal R w) ≫
      weightLeviDiagonalCoordinateMap R w =
        diagonalTorusCoordinateMap (R := R) (N := N) := by
  exact CommHopfAlgCat.mkQuotient_comp_liftQuotient _ _ _

section Restriction

variable {R} (w : Fin N → ℤ)

/-- Restriction from `GL_N` to the diagonal torus factors through the weight Levi. -/
theorem weightLeviDiagonalCoordinateMap_hom_comp_mkQuotient :
    (weightLeviDiagonalCoordinateMap R w).hom.comp
        (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R N)
          (weightLeviDefiningHopfIdeal R w)).hom =
      (diagonalTorusCoordinateMap (R := R) (N := N)).hom := by
  rw [← CommHopfAlgCat.hom_comp, mkQuotient_comp_weightLeviDiagonalCoordinateMap]

/-- Restricting a function from `GL_N` to the weight Levi and then to the diagonal torus is
restricting it to the diagonal torus. -/
@[simp↓]
theorem weightLeviDiagonalCoordinateMap_hom_quotientMk (x : coordinateHopfAlgebra R N) :
    (weightLeviDiagonalCoordinateMap R w).hom
        (Ideal.Quotient.mk (weightLeviDefiningHopfIdeal R w).toIdeal x) =
      (diagonalTorusCoordinateMap (R := R) (N := N)).hom x := by
  rw [← weightLeviDiagonalCoordinateMap_hom_comp_mkQuotient w, BialgHom.comp_apply,
    CommHopfAlgCat.mkQuotient_apply, Ideal.Quotient.mkₐ_eq_mk]

/-- Restriction to the diagonal torus sends a diagonal entry of the generic matrix of the weight
Levi to the corresponding coordinate character, and an entry off the diagonal to zero. -/
@[simp↓]
theorem weightLeviDiagonalCoordinateMap_hom_weightLeviGenericMatrix_apply (i j : Fin N) :
    (weightLeviDiagonalCoordinateMap R w).hom (weightLeviGenericMatrix R w i j) =
      if i = j then
        MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1)) 1
      else 0 := by
  rw [weightLeviGenericMatrix_apply, weightLeviDiagonalCoordinateMap_hom_quotientMk,
    genericMatrix_apply, diagonalTorusCoordinateMap_X]

/-- **The diagonal torus is a closed subgroup of every weight Levi.** -/
theorem weightLeviDiagonalCoordinateMap_surjective :
    Function.Surjective (weightLeviDiagonalCoordinateMap R w).hom :=
  CommHopfAlgCat.liftQuotient_surjective_of_surjective _ _ _
    (diagonalTorusCoordinateMap_surjective R N)

/-- The generic matrix of the weight Levi restricts to the diagonal matrix of the coordinate
characters of the torus. -/
@[simp↓]
theorem map_weightLeviGenericMatrix_weightLeviDiagonalCoordinateMap :
    (weightLeviGenericMatrix R w).map (weightLeviDiagonalCoordinateMap R w).hom =
      Matrix.diagonal fun i ↦ MonoidAlgebra.single
        (Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1)) 1 := by
  rw [← map_genericMatrix_diagonalTorusCoordinateMap,
    ← weightLeviDiagonalCoordinateMap_hom_comp_mkQuotient w, weightLeviGenericMatrix_def,
    Matrix.map_map, BialgHom.coe_comp]

/-- A point of the diagonal torus, viewed in the weight Levi and then in `GL_N`, is that point
viewed in `GL_N`. -/
private theorem mapDomain_mkQuotient_mapDomain_weightLeviDiagonalCoordinateMap
    {A : Type*} [CommRing A] [Algebra R A]
    (s : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ)) →ₐ[R] A)) :
    (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R N)
        (weightLeviDefiningHopfIdeal R w)).hom.mapDomain
          ((weightLeviDiagonalCoordinateMap R w).hom.mapDomain s) = diagonalTorusPoints s := by
  have h := mapPointsFunctor_diagonalTorusCoordinateMap_app (R := R) (N := N) (CommAlgCat.of R A) s
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, ← BialgHom.mapDomain_apply] at h
  rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
    weightLeviDiagonalCoordinateMap_hom_comp_mkQuotient, h]

/-- The matrix of a point of the diagonal torus, viewed in the weight Levi, is the diagonal matrix
of its coordinates. -/
@[simp↓]
theorem coe_weightLeviPointsMulEquiv_mapDomain_weightLeviDiagonalCoordinateMap
    {A : Type*} [CommRing A] [Algebra R A]
    (s : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ)) →ₐ[R] A)) :
    ((weightLeviPointsMulEquiv w ((weightLeviDiagonalCoordinateMap R w).hom.mapDomain s) :
        GL (Fin N) A) : Matrix (Fin N) (Fin N) A) =
      Matrix.diagonal fun i ↦ (SplitTorus.pointsMulEquiv s (ULift.up i) : A) := by
  rw [coe_weightLeviPointsMulEquiv,
    mapDomain_mkQuotient_mapDomain_weightLeviDiagonalCoordinateMap,
    pointsMulEquiv_diagonalTorusPoints, Matrix.GeneralLinearGroup.coe_diagonal_apply]
  simp only [diagonalTorusCoordinates_apply]

end Restriction

/-! ### Injective weights -/

private theorem bijective_mapPointsFunctor_weightLeviDiagonalCoordinateMap_app
    (w : Fin N → ℤ) (hw : Function.Injective w) (A : CommAlgCat.{u} R) :
    Function.Bijective
      ((CommHopfAlgCat.Hom.mapPointsFunctor
        (weightLeviDiagonalCoordinateMap R w)).app A) := by
  refine ⟨CommHopfAlgCat.Hom.mapPointsFunctor_app_injective_of_surjective _
    (weightLeviDiagonalCoordinateMap_surjective w) A, fun g ↦ ?_⟩
  -- The matrix of a point of the Levi is diagonal, so the point comes from the diagonal torus.
  have hg : CommHopfAlgCat.quotientPointsHom (coordinateHopfAlgebra R N)
      (weightLeviDefiningHopfIdeal R w) A g ∈ CommHopfAlgCat.quotientPointsSubgroup
        (coordinateHopfAlgebra R N) (diagonalTorusDefiningIdeal R N) A :=
    (mem_quotientPointsSubgroup_diagonalTorusDefiningIdeal_iff R N A _).mpr fun i j hij ↦
      (mem_weightLeviDefiningPointsSubgroup_iff_apply_eq_zero R w _).mp
        (CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup _ _ A g) i j (hw.ne hij)
  rw [quotientPointsSubgroup_diagonalTorusDefiningIdeal] at hg
  obtain ⟨f, hf⟩ := hg
  exact ⟨f, CommHopfAlgCat.quotientPointsHom_injective _ _ A <|
    (CommHopfAlgCat.mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp _ _ _
      (mkQuotient_comp_weightLeviDiagonalCoordinateMap R w) A f).symm.trans hf⟩

/-- The coordinate Hopf algebra of an injective-weight Levi is the coordinate ring of the
diagonal split torus. -/
noncomputable def weightLeviDiagonalCoordinateIso
    (w : Fin N → ℤ) (hw : Function.Injective w) :
    weightLeviCoordinateHopfAlgebra R w ≅
      CommHopfAlgCat.of R
        (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))) := by
  have : IsIso (weightLeviDiagonalCoordinateMap R w) :=
    CommHopfAlgCat.isIso_of_bijective_points _ fun A _ _ ↦
      (funext (CommHopfAlgCat.Hom.mapPointsFunctor_app_apply
        (weightLeviDiagonalCoordinateMap R w) (CommAlgCat.of R A))) ▸
        bijective_mapPointsFunctor_weightLeviDiagonalCoordinateMap_app R w hw (CommAlgCat.of R A)
  exact asIso (weightLeviDiagonalCoordinateMap R w)

/-- The coordinate isomorphism of an injective-weight Levi is the restriction of functions to the
diagonal torus. -/
@[simp]
theorem weightLeviDiagonalCoordinateIso_hom (w : Fin N → ℤ) (hw : Function.Injective w) :
    (weightLeviDiagonalCoordinateIso R w hw).hom = weightLeviDiagonalCoordinateMap R w :=
  (rfl)

/-- For an injective weight, restriction of functions to the diagonal torus followed by the inverse
coordinate isomorphism is the identity. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem weightLeviDiagonalCoordinateMap_comp_weightLeviDiagonalCoordinateIso_inv
    (w : Fin N → ℤ) (hw : Function.Injective w) :
    weightLeviDiagonalCoordinateMap R w ≫ (weightLeviDiagonalCoordinateIso R w hw).inv = 𝟙 _ := by
  rw [← weightLeviDiagonalCoordinateIso_hom R w hw, Iso.hom_inv_id]

/-- For an injective weight, the inverse coordinate isomorphism followed by restriction of functions
to the diagonal torus is the identity. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem weightLeviDiagonalCoordinateIso_inv_comp_weightLeviDiagonalCoordinateMap
    (w : Fin N → ℤ) (hw : Function.Injective w) :
    (weightLeviDiagonalCoordinateIso R w hw).inv ≫ weightLeviDiagonalCoordinateMap R w = 𝟙 _ := by
  rw [← weightLeviDiagonalCoordinateIso_hom R w hw, Iso.inv_hom_id]

end TauCeti.GeneralLinear
