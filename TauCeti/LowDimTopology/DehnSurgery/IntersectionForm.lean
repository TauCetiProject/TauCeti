/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Orientation
public import TauCeti.Algebra.Category.ModuleCat.End
public import TauCeti.AlgebraicTopology.Singular.Torus.TopExterior
public import TauCeti.LowDimTopology.DehnSurgery.Distance
public import TauCeti.LowDimTopology.DehnSurgery.Homology
import TauCeti.Data.Fin.VecNotation
import TauCeti.LinearAlgebra.ExteriorPower.Orientation

/-!
# The intersection form of a boundary torus

An orientation of a torus gives a generator of its integral second homology. We specify that
generator by the linear equivalence taking it to one. The intersection number of two classes in
first homology is the coefficient of their exterior product with respect to that generator.

Transport through the top exterior power identification gives an orientation of the first
homology lattice, so the existing lattice intersection form and slope distance apply. Under a
map of tori the pairing scales by the coefficient of the image of the fundamental class.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Module

namespace TauCeti.BoundaryTorus

variable (T : BoundaryTorus)

/-- The orientation of the first homology lattice induced by the generator sent to one by
the top homology coordinate equivalence. -/
def firstHomologyOrientation (o : T.secondHomology ≃ₗ[ℤ] ℤ) :
    Orientation ℤ T.firstHomology (Fin 2) :=
  exteriorPower.volOrientation ((torusTopExteriorEquiv T.parametrization).trans o)

/-- The induced orientation is the volume orientation given by the top homology coordinate. -/
theorem firstHomologyOrientation_def (o : T.secondHomology ≃ₗ[ℤ] ℤ) :
    T.firstHomologyOrientation o =
      exteriorPower.volOrientation ((torusTopExteriorEquiv T.parametrization).trans o) := (rfl)

/-- Negating the top homology coordinate reverses the induced orientation. -/
@[simp]
theorem firstHomologyOrientation_trans_neg (o : T.secondHomology ≃ₗ[ℤ] ℤ) :
    T.firstHomologyOrientation (o.trans (.neg ℤ)) = -T.firstHomologyOrientation o := by
  simp only [firstHomologyOrientation_def]
  exact exteriorPower.volOrientation_trans_neg ((torusTopExteriorEquiv T.parametrization).trans o)

/-- The intersection form on first homology for the orientation with fundamental class
given by the inverse image of one. -/
def intersectionForm (o : T.secondHomology ≃ₗ[ℤ] ℤ) :
    LinearMap.BilinForm ℤ T.firstHomology :=
  (T.firstHomologyOrientation o).intersectionForm

/-- The form is the rank-two lattice intersection form in the induced orientation. -/
theorem intersectionForm_def (o : T.secondHomology ≃ₗ[ℤ] ℤ) :
    T.intersectionForm o = (T.firstHomologyOrientation o).intersectionForm := (rfl)

/-- The intersection number is the coordinate of the wedge of the two classes in second
homology, measured against the chosen fundamental class. -/
theorem intersectionForm_apply (o : T.secondHomology ≃ₗ[ℤ] ℤ) (a b : T.firstHomology) :
    T.intersectionForm o a b =
      o (torusTopExteriorEquiv T.parametrization (exteriorPower.ιMulti ℤ 2 ![a, b])) := by
  let vol := (torusTopExteriorEquiv T.parametrization).trans o
  obtain ⟨e, he⟩ := (T.firstHomologyOrientation o).exists_basis_orientation_eq
    T.nonempty_firstHomology_basis
  rw [intersectionForm_def, (T.firstHomologyOrientation o).intersectionForm_apply_eq_det he]
  rw [firstHomologyOrientation_def] at he
  exact (exteriorPower.apply_ιMulti_eq_det_of_orientation_eq vol he ![a, b]).symm

/-- Reversing the orientation negates the intersection form. -/
@[simp]
theorem intersectionForm_trans_neg (o : T.secondHomology ≃ₗ[ℤ] ℤ) :
    T.intersectionForm (o.trans (.neg ℤ)) = -T.intersectionForm o := by
  simp only [intersectionForm_def, firstHomologyOrientation_trans_neg,
    Orientation.intersectionForm_neg_orientation]

/-- The intersection form is alternating. -/
theorem isAlt_intersectionForm (o : T.secondHomology ≃ₗ[ℤ] ℤ) :
    (T.intersectionForm o).IsAlt := by
  rw [intersectionForm_def]
  exact (T.firstHomologyOrientation o).isAlt_intersectionForm

/-- Every first homology class has intersection number zero with itself. -/
@[simp]
theorem intersectionForm_self (o : T.secondHomology ≃ₗ[ℤ] ℤ) (a : T.firstHomology) :
    T.intersectionForm o a a = 0 :=
  T.isAlt_intersectionForm o a

/-- The intersection form gives a perfect pairing on first homology. -/
theorem bijective_intersectionForm (o : T.secondHomology ≃ₗ[ℤ] ℤ) :
    Function.Bijective (T.intersectionForm o) := by
  obtain ⟨b⟩ := T.nonempty_firstHomology_basis
  let : Module.Free ℤ T.firstHomology := .of_basis b
  rw [intersectionForm_def]
  exact (T.firstHomologyOrientation o).bijective_intersectionForm (by
    simp [Module.finrank_eq_card_basis b])

/-- In a basis with positive orientation, the intersection form is the determinant in
the coordinates of that basis. -/
theorem intersectionForm_apply_of_orientation_eq (o : T.secondHomology ≃ₗ[ℤ] ℤ)
    {e : Basis (Fin 2) ℤ T.firstHomology}
    (he : e.orientation = T.firstHomologyOrientation o)
    (a b : T.firstHomology) :
    T.intersectionForm o a b = e.repr a 0 * e.repr b 1 - e.repr a 1 * e.repr b 0 := by
  rw [intersectionForm_def, Orientation.intersectionForm_apply_of_orientation_eq _ he]

/-- A basis of first homology is positive exactly when its ordered vectors have intersection
number one. -/
theorem orientation_eq_iff_intersectionForm_basis_eq_one (o : T.secondHomology ≃ₗ[ℤ] ℤ)
    (e : Basis (Fin 2) ℤ T.firstHomology) :
    e.orientation = T.firstHomologyOrientation o ↔ T.intersectionForm o (e 0) (e 1) = 1 := by
  rw [intersectionForm_def, Orientation.orientation_eq_iff_intersectionForm_basis_eq_one]

/-- The distance between slopes is the absolute intersection number of their representatives. -/
theorem distance_mk_mk (o : T.secondHomology ≃ₗ[ℤ] ℤ) {a b : T.firstHomology}
    (ha : IsPrimitive a) (hb : IsPrimitive b) :
    (Slope.mk a ha).distance (Slope.mk b hb) = (T.intersectionForm o a b).natAbs := by
  rw [intersectionForm_def, (T.firstHomologyOrientation o).slope_distance_mk_mk]

variable {U : BoundaryTorus}

open ContinuousMap (singularHomologyMap singularHomologyMap_eq_singularHomologyFunctor_map)

/-- A continuous map multiplies the intersection form by its degree, the signed coefficient
of the image of the fundamental class in the target orientation. -/
theorem intersectionForm_singularHomologyMap (o : T.secondHomology ≃ₗ[ℤ] ℤ)
    (o' : U.secondHomology ≃ₗ[ℤ] ℤ) (f : C(T.carrier, U.carrier)) (a b : T.firstHomology) :
    U.intersectionForm o' (singularHomologyMap ℤ 1 f a) (singularHomologyMap ℤ 1 f b) =
      o' (singularHomologyMap ℤ 2 f (o.symm 1)) * T.intersectionForm o a b := by
  simp only [singularHomologyMap_eq_singularHomologyFunctor_map]
  let w := torusTopExteriorEquiv T.parametrization (exteriorPower.ιMulti ℤ 2 ![a, b])
  have h := torusTopExteriorEquiv_natural T.parametrization U.parametrization
    (TopCat.ofHom f) (exteriorPower.ιMulti ℤ 2 ![a, b])
  let f₁ := (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
    (TopCat.ofHom f)).hom
  rw [exteriorPower.map_apply_ιMulti, Matrix.comp_vec2] at h
  let f₂ := (((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
    (TopCat.ofHom f)).hom
  calc
    _ = o' (torusTopExteriorEquiv U.parametrization (exteriorPower.ιMulti ℤ 2 ![f₁ a, f₁ b])) :=
      U.intersectionForm_apply o' _ _
    _ = o' (f₂ w) := congrArg o' h
    _ = _ := by
      let g := o'.toLinearMap.comp f₂
      rw [T.intersectionForm_apply]
      have hscale := (Dual.apply_one_mul_eq (g.comp o.symm.toLinearMap) (o w)).symm
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply] at hscale
      exact hscale

/-- The determinant of the map on first homology in positive bases is the degree, even
when the source and target are different tori. -/
theorem det_toMatrix_singularHomologyMap (o : T.secondHomology ≃ₗ[ℤ] ℤ)
    (o' : U.secondHomology ≃ₗ[ℤ] ℤ) (f : C(T.carrier, U.carrier))
    {e : Basis (Fin 2) ℤ T.firstHomology} {e' : Basis (Fin 2) ℤ U.firstHomology}
    (he : e.orientation = T.firstHomologyOrientation o)
    (he' : e'.orientation = U.firstHomologyOrientation o') :
    (LinearMap.toMatrix e e' (singularHomologyMap ℤ 1 f)).det =
      o' (singularHomologyMap ℤ 2 f (o.symm 1)) := by
  let g : T.firstHomology →ₗ[ℤ] U.firstHomology := singularHomologyMap ℤ 1 f
  have hm : LinearMap.toMatrix e e' g = e'.toMatrix ![g (e 0), g (e 1)] := by
    rw [LinearMap.toMatrix_eq_basisToMatrix]
    exact congrArg e'.toMatrix (FinVec.map_eq g e).symm
  have h := T.intersectionForm_singularHomologyMap o o' f (e 0) (e 1)
  rw [T.intersectionForm_def, (T.firstHomologyOrientation o).intersectionForm_basis he,
    mul_one] at h
  calc
    _ = e'.det ![g (e 0), g (e 1)] :=
      (congrArg Matrix.det hm).trans (e'.det_apply _).symm
    _ = U.intersectionForm o' (g (e 0)) (g (e 1)) := by
      rw [U.intersectionForm_def, (U.firstHomologyOrientation o').intersectionForm_apply_eq_det he']
    _ = _ := h

/-- A homeomorphism of boundary tori has degree a unit of the integers, hence either one or
minus one in any chosen orientations. -/
theorem isUnit_singularHomologyMap_fundamentalClass (o : T.secondHomology ≃ₗ[ℤ] ℤ)
    (o' : U.secondHomology ≃ₗ[ℤ] ℤ) (f : T.carrier ≃ₜ U.carrier) :
    IsUnit (o' (singularHomologyMap ℤ 2 f.toContinuousMap (o.symm 1))) := by
  rw [singularHomologyMap_eq_singularHomologyFunctor_map]
  let F := (singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)
  let e : ℤ ≃ₗ[ℤ] ℤ :=
    (o.symm.trans (F.mapIso (TopCat.isoOfHomeo f)).toLinearEquiv).trans o'
  exact ModuleCat.isUnit_apply_one_of_isIso e.toModuleIso.hom

end TauCeti.BoundaryTorus
