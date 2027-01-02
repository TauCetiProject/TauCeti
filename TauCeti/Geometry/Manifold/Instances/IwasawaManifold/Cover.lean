/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.IwasawaManifold
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Left-invariant one-forms on the Iwasawa cover

In Heisenberg coordinates the left-invariant coframe is `dx, dy, dz - x dy`. The shear in
the differential of left multiplication cancels the translation of the coefficient `x`.
The sign in the structure equation follows from the group law `z + z' + x y'`.

## References

* I. Nakamura, *Complex parallelisable manifolds and their small deformations*,
  J. Differential Geom. 10 (1975), 85–112.
* D. Angella, *The cohomologies of the Iwasawa manifold and of its small deformations*,
  J. Geom. Anal. 23 (2013), §4.2.
-/

public noncomputable section

open scoped Manifold ContDiff

namespace TauCeti.IwasawaManifold.Cover

local notation "Iᵣ" => 𝓘(ℝ, Cover)
local notation "W" => SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)

private def coord (L : Cover →L[ℂ] ℂ) : SmoothForm Iᵣ Cover ℂ 0 :=
  SmoothForm.ofFunction ⟨L.restrictScalars ℝ, (L.restrictScalars ℝ).contMDiff⟩

private theorem coord_apply (L : Cover →L[ℂ] ℂ) :
    (fun p ↦ (coord L).val p 0) = L := by
  rw [coord]
  exact SmoothForm.ofFunction_apply_zero ⟨L.restrictScalars ℝ, (L.restrictScalars ℝ).contMDiff⟩

private theorem dcoord_apply (L : Cover →L[ℂ] ℂ) (p v : Cover) :
    (mextDerivₗ Iᵣ 0 (coord L)).val p ![v] = L v := by
  refine (mextDerivₗ_zero_apply (coord L) p v).trans ?_
  rw [coord_apply, mvfderiv_eq_fderiv]
  exact congrArg (fun T : Cover →L[ℝ] ℂ ↦ T v) (L.restrictScalars ℝ).fderiv

/-- The first left-invariant form `dx`. -/
def alpha : SmoothForm Iᵣ Cover ℂ 1 := mextDerivₗ Iᵣ 0 (coord xCLM)

/-- The second left-invariant form `dy`. -/
def beta : SmoothForm Iᵣ Cover ℂ 1 := mextDerivₗ Iᵣ 0 (coord yCLM)

/-- The left-invariant form `dz - x dy` dual to the central direction. -/
def gamma : SmoothForm Iᵣ Cover ℂ 1 :=
  mextDerivₗ Iᵣ 0 (coord zCLM) - W beta (coord xCLM)

@[simp] theorem alpha_apply (p v : Cover) : alpha.val p ![v] = v.x := by
  rw [alpha, dcoord_apply, xCLM_apply]

@[simp] theorem beta_apply (p v : Cover) : beta.val p ![v] = v.y := by
  rw [beta, dcoord_apply, yCLM_apply]

@[simp] theorem gamma_apply (p v : Cover) : gamma.val p ![v] = v.z - p.x * v.y := by
  rw [gamma, Submodule.coe_sub, Pi.sub_apply, sub_apply,
    dcoord_apply, zCLM_apply, SmoothForm.wedgeWith_apply_zero_right, beta_apply,
    congrFun (coord_apply xCLM) p, xCLM_apply]
  exact congrArg (v.z - ·) (mul_comm v.y p.x)

private theorem ddcoord (L : Cover →L[ℂ] ℂ) :
    mextDerivₗ Iᵣ 1 (mextDerivₗ Iᵣ 0 (coord L)) = 0 := by
  rw [← LinearMap.comp_apply, mextDerivₗ_comp_mextDerivₗ, LinearMap.zero_apply]

/-- The form `dx` is closed. -/
@[simp] theorem mextDerivₗ_alpha : mextDerivₗ Iᵣ 1 alpha = 0 := by
  rw [alpha, ddcoord]

/-- The form `dy` is closed. -/
@[simp] theorem mextDerivₗ_beta : mextDerivₗ Iᵣ 1 beta = 0 := by
  rw [beta, ddcoord]

/-- The central form satisfies the Heisenberg structure equation. -/
@[simp] theorem mextDerivₗ_gamma : mextDerivₗ Iᵣ 1 gamma = -W alpha beta := by
  have h : mextDerivₗ Iᵣ 1 (W beta (coord xCLM)) =
      W (mextDerivₗ Iᵣ 1 beta) (coord xCLM) + (-1 : ℝ) ^ 1 • W beta alpha := by
    rw [alpha]
    exact SmoothForm.mextDerivₗ_wedgeWith _ beta (coord xCLM)
  rw [gamma, map_sub, ddcoord, h, mextDerivₗ_beta, map_zero, LinearMap.zero_apply, zero_add,
    pow_one, neg_one_smul, zero_sub, neg_neg]
  exact SmoothForm.wedgeWith_comm_one_one _ (fun a b ↦ mul_comm a b) _ _

/-- The left-invariant coordinate map on tangent vectors is a complex-linear isomorphism. -/
def coframe (p : Cover) : Cover ≃L[ℂ] ℂ × ℂ × ℂ :=
  let e := ContinuousLinearEquiv.refl ℂ ℂ
  toProd.trans (e.prodCongr (e.skewProd e (p.x • ContinuousLinearMap.id ℂ ℂ)).symm)

/-- The three components of the coframe are the evaluations of `alpha`, `beta` and `gamma`. -/
@[simp] theorem coframe_apply (p v : Cover) :
    coframe p v = (alpha.val p ![v], beta.val p ![v], gamma.val p ![v]) := by
  simp [coframe]

/-- The frame dual to the invariant forms is the differential of left translation. -/
@[simp] theorem coframe_symm_apply (p : Cover) (v : ℂ × ℂ × ℂ) :
    (coframe p).symm v = shear p.x (toProd.symm v) := by
  obtain ⟨x, y, z⟩ := v
  simp [coframe, shear_apply]

private theorem mfderiv_smul_real (g : HeisenbergGroup ℂ) (p : Cover) :
    mfderiv Iᵣ Iᵣ (g • · : Cover → Cover) p = (shear g.x).restrictScalars ℝ := by
  have hd : MDifferentiableAt 𝓘(ℂ, Cover) 𝓘(ℂ, Cover) (g • · : Cover → Cover) p :=
    (contMDiff_const_smul (n := 1) g).mdifferentiableAt one_ne_zero
  exact ContinuousLinearMap.ext fun v ↦
    (hd.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v).trans
      (DFunLike.congr_fun (mfderiv_smul g p) v)

private theorem invariant (g : HeisenbergGroup ℂ) (η : SmoothForm Iᵣ Cover ℂ 1)
    (hη : ∀ p v : Cover, η.val (g • p) ![shear g.x v] = η.val p ![v]) :
    SmoothForm.mpullback (g • ·) (contMDiff_smul_real g) η = η := by
  refine SmoothBundleForm.ext_eval₁ fun p u ↦ ?_
  rw [SmoothForm.mpullback_apply_one, mfderiv_smul_real]
  exact hη p u

/-- Left translations by the entire complex Heisenberg group preserve `dx`. -/
@[simp] theorem mpullback_alpha (g : HeisenbergGroup ℂ) :
    SmoothForm.mpullback (g • ·) (contMDiff_smul_real g) alpha = alpha := by
  apply invariant
  simp [shear_apply]

/-- Left translations by the entire complex Heisenberg group preserve `dy`. -/
@[simp] theorem mpullback_beta (g : HeisenbergGroup ℂ) :
    SmoothForm.mpullback (g • ·) (contMDiff_smul_real g) beta = beta := by
  apply invariant
  simp [shear_apply]

/-- Left translations by the entire complex Heisenberg group preserve `dz - x dy`. -/
@[simp] theorem mpullback_gamma (g : HeisenbergGroup ℂ) :
    SmoothForm.mpullback (g • ·) (contMDiff_smul_real g) gamma = gamma := by
  apply invariant
  intro p v
  simp only [gamma_apply, shear_apply, z_mk, y_mk, x_smul_heisenberg]
  ring

end TauCeti.IwasawaManifold.Cover
