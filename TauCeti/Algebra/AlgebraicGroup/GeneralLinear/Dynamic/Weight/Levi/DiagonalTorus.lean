/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.ClosedImmersion
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Levi.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Levi.Points
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive

/-!
# Injective-weight Levis and the diagonal torus

For a weight `w : Fin N → ℤ`, the weight Levi consists of the invertible matrices whose
`(i,j)` entry vanishes when `w i ≠ w j`. If `w` is injective, these are precisely the diagonal
matrices. This file constructs the restriction of functions from a weight Levi to the diagonal
torus, for every weight, and identifies the coordinate Hopf algebra of an injective-weight Levi with
that of the diagonal split torus.

## Main declarations

* `TauCeti.GeneralLinear.weightLeviDiagonalCoordinateMap`: restriction of functions from a weight
  Levi, for an arbitrary weight, to the diagonal torus. By
  `TauCeti.GeneralLinear.weightLeviCoordinateMap_comp_weightLeviDiagonalCoordinateMap` it is
  compatible with restriction from `GL_N`.
* `TauCeti.GeneralLinear.weightLeviDiagonalCoordinateMap_surjective`: the diagonal torus is a closed
  subgroup of every weight Levi.
* `TauCeti.GeneralLinear.weightLeviDiagonalCoordinateIso`: the coordinate Hopf algebra of an
  injective-weight Levi is that of the diagonal split torus.
* `TauCeti.GeneralLinear.isLinearlyReductive_leviDefiningHopfIdeal_weightCocharacter`: over a
  field, this Levi is linearly reductive in every characteristic.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 12--13.
* T. A. Springer, *Linear Algebraic Groups*, Sections 6.2--6.3.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.GeneralLinear

universe u

noncomputable section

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
theorem weightLeviCoordinateMap_comp_weightLeviDiagonalCoordinateMap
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
  rw [← CommHopfAlgCat.hom_comp, weightLeviCoordinateMap_comp_weightLeviDiagonalCoordinateMap]

/-- Restricting a function from `GL_N` to the weight Levi and then to the diagonal torus is
restricting it to the diagonal torus. -/
@[simp]
theorem weightLeviDiagonalCoordinateMap_hom_quotientMk (x : coordinateHopfAlgebra R N) :
    (weightLeviDiagonalCoordinateMap R w).hom
        (Ideal.Quotient.mk (weightLeviDefiningHopfIdeal R w).toIdeal x) =
      (diagonalTorusCoordinateMap (R := R) (N := N)).hom x := by
  rw [← weightLeviDiagonalCoordinateMap_hom_comp_mkQuotient w, BialgHom.comp_apply,
    CommHopfAlgCat.mkQuotient_apply, Ideal.Quotient.mkₐ_eq_mk]

/-- **The diagonal torus is a closed subgroup of every weight Levi.** -/
theorem weightLeviDiagonalCoordinateMap_surjective :
    Function.Surjective (weightLeviDiagonalCoordinateMap R w).hom := by
  refine Function.Surjective.of_comp (g := (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R N)
    (weightLeviDefiningHopfIdeal R w)).hom) ?_
  rw [← BialgHom.coe_comp, weightLeviDiagonalCoordinateMap_hom_comp_mkQuotient]
  exact diagonalTorusCoordinateMap_surjective R N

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

/-- The matrix of a point of the diagonal torus, viewed in the weight Levi, is the diagonal matrix
of its coordinates. -/
theorem coe_weightLeviPointsMulEquiv_mapDomain_weightLeviDiagonalCoordinateMap
    {A : Type*} [CommRing A] [Algebra R A]
    (s : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ)) →ₐ[R] A)) :
    ((weightLeviPointsMulEquiv w ((weightLeviDiagonalCoordinateMap R w).hom.mapDomain s) :
        GL (Fin N) A) : Matrix (Fin N) (Fin N) A) =
      Matrix.diagonal fun i ↦ (SplitTorus.pointsMulEquiv s (ULift.up i) : A) := by
  rw [← map_weightLeviGenericMatrix, BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.coe_comp,
    ← Matrix.map_map, BialgHom.coe_toAlgHom,
    map_weightLeviGenericMatrix_weightLeviDiagonalCoordinateMap, Matrix.diagonal_map (map_zero _)]
  simp only [SplitTorus.pointsMulEquiv_apply_coe]

end Restriction

private theorem mapPointsFunctor_weightLeviDiagonalCoordinateMap_app
    (w : Fin N → ℤ) (A : CommAlgCat.{u} R)
    (f : HopfAlgebra.points
      (R := R)
      (H := CommHopfAlgCat.of R
        (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ)))) A) :
    CommHopfAlgCat.quotientPointsHom (coordinateHopfAlgebra R N)
        (weightLeviDefiningHopfIdeal R w) A
        ((CommHopfAlgCat.Hom.mapPointsFunctor
          (weightLeviDiagonalCoordinateMap R w)).app A f) =
      diagonalTorusPoints f := by
  -- `quotientPointsHom` and `CommHopfAlgCat.Hom.mapPointsFunctor` use definitionally equal
  -- presentations of the
  -- quotient point type, but no theorem rewrites across the residual `GrpCat` wrapper.
  change (CommHopfAlgCat.Hom.mapPointsFunctor
      (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R N)
        (weightLeviDefiningHopfIdeal R w))).app A
      ((CommHopfAlgCat.Hom.mapPointsFunctor
        (weightLeviDiagonalCoordinateMap R w)).app A f) = _
  rw [← CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply,
    weightLeviCoordinateMap_comp_weightLeviDiagonalCoordinateMap]
  exact mapPointsFunctor_diagonalTorusCoordinateMap_app A f

private theorem bijective_mapPointsFunctor_weightLeviDiagonalCoordinateMap_app
    (w : Fin N → ℤ) (hw : Function.Injective w) (A : CommAlgCat.{u} R) :
    Function.Bijective
      ((CommHopfAlgCat.Hom.mapPointsFunctor
        (weightLeviDiagonalCoordinateMap R w)).app A) := by
  constructor
  · intro f g hfg
    apply diagonalTorusPoints_injective
    rw [← mapPointsFunctor_weightLeviDiagonalCoordinateMap_app R w A f,
      ← mapPointsFunctor_weightLeviDiagonalCoordinateMap_app R w A g, hfg]
  · intro g
    let gGL := CommHopfAlgCat.quotientPointsHom (coordinateHopfAlgebra R N)
      (weightLeviDefiningHopfIdeal R w) A g
    have hgGL : gGL ∈ CommHopfAlgCat.quotientPointsSubgroup
        (coordinateHopfAlgebra R N) (weightLeviDefiningHopfIdeal R w) A :=
      CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup
        (coordinateHopfAlgebra R N) (weightLeviDefiningHopfIdeal R w) A g
    have hdiag : (pointsMulEquiv N gGL : Matrix (Fin N) (Fin N) A).IsDiag := by
      intro i j hij
      exact (mem_weightLeviDefiningPointsSubgroup_iff_apply_eq_zero R w gGL).mp hgGL
        i j (hw.ne hij)
    obtain ⟨d, hd⟩ := mem_diagonalTorus_iff_exists_diagGL.mp
      (mem_diagonalTorus_iff.mpr hdiag)
    let f : HopfAlgebra.points
        (R := R)
        (H := CommHopfAlgCat.of R
          (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ)))) A :=
      (SplitTorus.pointsMulEquiv (R := R) (A := A)).symm (fun i ↦ d i.down)
    have hfGL : diagonalTorusPoints f = gGL := by
      apply (pointsMulEquiv (R := R) (A := A) N).injective
      rw [pointsMulEquiv_diagonalTorusPoints]
      calc
        Matrix.GeneralLinearGroup.diagonal (diagonalTorusCoordinates
            (SplitTorus.pointsMulEquiv f)) =
            Matrix.GeneralLinearGroup.diagonal d := by
          congr 1
          funext i
          simpa only [diagonalTorusCoordinates_apply, ULift.up_down] using
            congrFun ((SplitTorus.pointsMulEquiv (R := R) (A := A)).apply_symm_apply
              (fun i : ULift.{u} (Fin N) ↦ d i.down)) (ULift.up i)
        _ = pointsMulEquiv N gGL := hd
    refine ⟨f, ?_⟩
    apply CommHopfAlgCat.quotientPointsHom_injective
      (coordinateHopfAlgebra R N) (weightLeviDefiningHopfIdeal R w) A
    rw [mapPointsFunctor_weightLeviDiagonalCoordinateMap_app R w, hfGL]

private theorem isIso_mapPointsFunctor_weightLeviDiagonalCoordinateMap
    (w : Fin N → ℤ) (hw : Function.Injective w) :
    IsIso (CommHopfAlgCat.Hom.mapPointsFunctor.{u, u, u}
      (weightLeviDiagonalCoordinateMap R w)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro A
  apply (ConcreteCategory.isIso_iff_bijective _).2
  exact bijective_mapPointsFunctor_weightLeviDiagonalCoordinateMap_app R w hw A

/-- The coordinate Hopf algebra of an injective-weight Levi is the coordinate ring of the
diagonal split torus. -/
noncomputable def weightLeviDiagonalCoordinateIso
    (w : Fin N → ℤ) (hw : Function.Injective w) :
    weightLeviCoordinateHopfAlgebra R w ≅
      CommHopfAlgCat.of R
        (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))) := by
  let f := weightLeviDiagonalCoordinateMap R w
  let _ : IsIso (CommHopfAlgCat.Hom.mapPointsFunctor.{u, u, u} f) := by
    dsimp only [f]
    exact isIso_mapPointsFunctor_weightLeviDiagonalCoordinateMap R w hw
  let _ : IsIso f := CommHopfAlgCat.isIso_of_isIso_mapPointsFunctor f
  exact asIso f

/-- The injective-weight Levi coordinate isomorphism restricts the ambient general-linear
coordinate map to the diagonal-torus coordinate map. -/
@[simp]
theorem weightLeviCoordinateMap_comp_weightLeviDiagonalCoordinateIso_hom
    (w : Fin N → ℤ) (hw : Function.Injective w) :
    CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R N)
        (weightLeviDefiningHopfIdeal R w) ≫
      (weightLeviDiagonalCoordinateIso R w hw).hom =
        diagonalTorusCoordinateMap (R := R) (N := N) := by
  -- Expose the isomorphism's defining morphism inside its characteristic API theorem.
  change CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R N)
      (weightLeviDefiningHopfIdeal R w) ≫
    weightLeviDiagonalCoordinateMap R w = _
  exact weightLeviCoordinateMap_comp_weightLeviDiagonalCoordinateMap R w

end

variable (k : Type u) [Field k]

/-- The dynamic Levi subgroup of `GLₙ` defined by an injective weight vector is the diagonal torus,
so it is linearly reductive in every characteristic. -/
theorem isLinearlyReductive_leviDefiningHopfIdeal_weightCocharacter {n : ℕ}
    {w : Fin n → ℤ} (hw : Function.Injective w) :
    Coalgebra.IsLinearlyReductive.{u, u, u} k
      (coordinateHopfAlgebra k n ⧸
        (Cocharacter.leviDefiningHopfIdeal (weightCocharacter (R := k) w)).toIdeal) := by
  rw [Dynamic.leviDefiningHopfIdeal_weightCocharacter]
  exact (linearlyReductiveCommHopfAlgProperty_iff k (weightLeviCoordinateHopfAlgebra k w)).mp
    ((linearlyReductiveCommHopfAlgProperty.{u, u} k).prop_of_iso
      (weightLeviDiagonalCoordinateIso k w hw).symm
      (linearlyReductiveCommHopfAlgProperty_monoidAlgebra k _))

end TauCeti.GeneralLinear
