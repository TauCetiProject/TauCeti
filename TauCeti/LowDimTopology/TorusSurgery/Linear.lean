/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Topology.Algebra.Module.Matrix
import Mathlib.Tactic.FinCases

/-!
# Linear gluings of the boundary three-torus

The boundary of a tubular neighbourhood of a framed torus is a product of the
meridian circle with the core torus. We use this splitting for gluing, and
`torus3EquivPi` to compute in integral coordinates with `Matrix.smulVecHom`.
The first column thus describes the image of the meridian.

Every integral matrix gives an analytic additive map `torus3Map`. For a unimodular
matrix the corresponding gluing is `torus3Diffeomorph`.
-/

public section

namespace TauCeti

open Matrix
open scoped Manifold ContDiff

noncomputable section

/-- The boundary three-torus, with the meridian factor first. -/
abbrev Torus3 := UnitAddCircle × UnitAddCircle × UnitAddCircle

/-- The product model for the boundary three-torus. -/
abbrev torus3Model := 𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))

/-- The additive coordinate identification, in meridian, then core order. -/
def torus3EquivPi : Torus3 ≃ₜ+ (Fin 3 → UnitAddCircle) where
  toFun x := ![x.1, x.2.1, x.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv x := by simp
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  continuous_toFun := continuous_pi fun i ↦ by
    fin_cases i <;> simp only [Fin.reduceFinMk, cons_val] <;> fun_prop
  continuous_invFun := by fun_prop

theorem torus3EquivPi_apply (x : Torus3) :
    torus3EquivPi x = ![x.1, x.2.1, x.2.2] := (rfl)

@[simp]
theorem torus3EquivPi_apply_apply (x : Torus3) (i : Fin 3) :
    torus3EquivPi x i = ![x.1, x.2.1, x.2.2] i := by
  rw [torus3EquivPi_apply]

theorem torus3EquivPi_symm_apply (v : Fin 3 → UnitAddCircle) :
    torus3EquivPi.symm v = (v 0, v 1, v 2) := (rfl)

/-- The continuous additive map of the boundary torus induced by an integral matrix. -/
def torus3Map (A : Matrix (Fin 3) (Fin 3) ℤ) : Torus3 →ₜ+ Torus3 :=
  (ContinuousAddMonoidHom.ofClass torus3EquivPi.symm).comp
    ((A.smulVecHom UnitAddCircle).comp (.ofClass torus3EquivPi))

theorem torus3Map_apply (A : Matrix (Fin 3) (Fin 3) ℤ) (x : Torus3) :
    torus3Map A x = torus3EquivPi.symm (A.smulVecHom UnitAddCircle (torus3EquivPi x)) := (rfl)

@[simp]
theorem torus3EquivPi_torus3Map (A : Matrix (Fin 3) (Fin 3) ℤ) (x : Torus3) :
    torus3EquivPi (torus3Map A x) = A.smulVecHom UnitAddCircle (torus3EquivPi x) := by
  rw [torus3Map_apply, ContinuousAddEquiv.apply_symm_apply]

@[simp]
theorem torus3Map_zero : torus3Map 0 = 0 := by
  ext x : 1
  simp [torus3Map_apply, smulVecHom_apply, funext_iff]

@[simp]
theorem torus3Map_one : torus3Map 1 = ContinuousAddMonoidHom.id _ := by
  ext x : 1
  simp [torus3Map_apply]

/-- Matrix multiplication acts by composition, with the right factor acting first. -/
theorem torus3Map_mul (A B : Matrix (Fin 3) (Fin 3) ℤ) :
    torus3Map (A * B) = (torus3Map A).comp (torus3Map B) := by
  ext x : 1
  simp [torus3Map_apply, smulVecHom_mul]

/-- A meridian parametrized by `t` goes to the circle given by the first column. -/
@[simp]
theorem torus3Map_meridian (A : Matrix (Fin 3) (Fin 3) ℤ) (t : UnitAddCircle) :
    torus3Map A (t, 0) = (A 0 0 • t, A 1 0 • t, A 2 0 • t) := by
  simp [torus3Map_apply, torus3EquivPi_symm_apply, smulVecHom_apply, Fin.sum_univ_succ,
    torus3EquivPi_apply]

/-- Integral linear maps are real analytic, including for singular matrices. -/
theorem contMDiff_torus3Map (A : Matrix (Fin 3) (Fin 3) ℤ) :
    ContMDiff torus3Model torus3Model ω (torus3Map A) := by
  have hc (j : Fin 3) : ContMDiff torus3Model 𝓘(ℝ) ω (fun x ↦ torus3EquivPi x j) := by
    fin_cases j <;> simp only [torus3EquivPi_apply, Fin.reduceFinMk, cons_val]
    · exact contMDiff_fst
    · exact contMDiff_snd.fst
    · exact contMDiff_snd.snd
  have hr (i : Fin 3) : ContMDiff torus3Model 𝓘(ℝ) ω
      (fun x ↦ A.smulVecHom UnitAddCircle (torus3EquivPi x) i) := by
    simp only [smulVecHom_apply]
    exact ContMDiff.sum fun j _ ↦ (contMDiff_zsmul (I := 𝓘(ℝ)) _).comp (hc j)
  rw [funext (torus3Map_apply A)]
  simp only [torus3EquivPi_symm_apply]
  exact (hr 0).prodMk ((hr 1).prodMk (hr 2))

/-- The boundary homeomorphism associated to a unimodular gluing matrix. -/
def torus3Homeomorph (A : GL (Fin 3) ℤ) : Torus3 ≃ₜ Torus3 where
  toFun := torus3Map A
  invFun := torus3Map (A⁻¹ : GL (Fin 3) ℤ)
  left_inv x := by
    simpa using congrArg (fun f : Torus3 →ₜ+ Torus3 ↦ f x) (torus3Map_mul ↑A⁻¹ ↑A).symm
  right_inv x := by
    simpa using congrArg (fun f : Torus3 →ₜ+ Torus3 ↦ f x) (torus3Map_mul ↑A ↑A⁻¹).symm
  continuous_toFun := (torus3Map _).continuous
  continuous_invFun := (torus3Map _).continuous

-- Keep the application and inverse equations for both bundles as explicit rewrites.
-- Simplifying them inside a composite would prevent generic inverse cancellation.
theorem torus3Homeomorph_apply (A : GL (Fin 3) ℤ) (x : Torus3) :
    torus3Homeomorph A x = torus3Map A x := (rfl)

theorem torus3Homeomorph_symm (A : GL (Fin 3) ℤ) :
    (torus3Homeomorph A).symm = torus3Homeomorph A⁻¹ := by
  ext x : 1
  rfl

/-- The analytic diffeomorphism used to glue a new cap to the exterior. -/
def torus3Diffeomorph (A : GL (Fin 3) ℤ) : Diffeomorph torus3Model torus3Model Torus3 Torus3 ω where
  toEquiv := (torus3Homeomorph A).toEquiv
  contMDiff_toFun := contMDiff_torus3Map _
  contMDiff_invFun := contMDiff_torus3Map _

theorem torus3Diffeomorph_apply (A : GL (Fin 3) ℤ) (x : Torus3) :
    torus3Diffeomorph A x = torus3Map A x := (rfl)

theorem torus3Diffeomorph_symm (A : GL (Fin 3) ℤ) :
    (torus3Diffeomorph A).symm = torus3Diffeomorph A⁻¹ := by
  ext x : 1
  rfl

@[simp]
theorem torus3Diffeomorph_toHomeomorph (A : GL (Fin 3) ℤ) :
    (torus3Diffeomorph A).toHomeomorph = torus3Homeomorph A := (rfl)

end

end TauCeti
