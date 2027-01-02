/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.InnerProductSpace.Covector
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.WedgeNorm

/-!
# Pointwise pullback of covector fields

`TauCeti.pullbackForm` precomposes each alternating slot with the Fréchet derivative.
Under the musical isometries `TauCeti.Covector.toExteriorPower`, pullback acts by
the adjoint exterior power. Thus the volume growth `ContinuousLinearMap.wedgeNorm`
controls the Gram norm without a dimension factor.
-/

public section

noncomputable section

namespace TauCeti

section Algebra

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- Pointwise pullback of a covector field by the Fréchet derivative. For Lipschitz maps,
only the almost-everywhere values of this formula will matter. -/
def pullbackForm (f : E → F) (u : F → Covector F k) (x : E) : Covector E k :=
  Covector.toCovector ((u (f x)).ofCovector.compContinuousLinearMap (fderiv ℝ f x))

theorem pullbackForm_apply (f : E → F) (u : F → Covector F k) (x : E) :
    pullbackForm f u x =
      Covector.toCovector ((u (f x)).ofCovector.compContinuousLinearMap (fderiv ℝ f x)) :=
  (rfl)

@[simp]
theorem ofCovector_pullbackForm (f : E → F) (u : F → Covector F k) (x : E) :
    (pullbackForm f u x).ofCovector =
      (u (f x)).ofCovector.compContinuousLinearMap (fderiv ℝ f x) :=
  Covector.ofCovector_toCovector _

@[simp]
theorem pullbackForm_id (u : E → Covector E k) : pullbackForm id u = u := by
  ext x v
  simp

@[simp]
theorem pullbackForm_zero (f : E → F) : pullbackForm f (0 : F → Covector F k) = 0 := by
  ext x
  simp [← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]

@[simp]
theorem pullbackForm_add (f : E → F) (u v : F → Covector F k) :
    pullbackForm f (u + v) = pullbackForm f u + pullbackForm f v := by
  ext x
  simp [← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]

@[simp]
theorem pullbackForm_sub (f : E → F) (u v : F → Covector F k) :
    pullbackForm f (u - v) = pullbackForm f u - pullbackForm f v := by
  ext x
  simp [← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]

@[simp]
theorem pullbackForm_smul (f : E → F) (c : ℝ) (u : F → Covector F k) :
    pullbackForm f (c • u) = c • pullbackForm f u := by
  ext x
  simp [← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]

/-- A dilation followed by translation multiplies every coefficient of the composed
field by the signed `k`th power of the dilation factor. -/
@[simp]
theorem pullbackForm_smul_add (c : ℝ) (b : E) (u : E → Covector E k) :
    pullbackForm (fun x ↦ c • x + b) u = c ^ k • fun x ↦ u (c • x + b) := by
  ext x v
  have hd : fderiv ℝ (fun x ↦ c • x + b) x = c • ContinuousLinearMap.id ℝ E :=
    (((hasFDerivAt_id x).const_smul c).add_const b).fderiv
  simpa [hd, Function.comp_def] using
    (u (c • x + b)).ofCovector.map_smul_univ (fun _ ↦ c) v

end Algebra

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {f : E → F} {k : ℕ}

/-- In exterior power coordinates, pullback is the adjoint of the induced map on wedges. -/
theorem toExteriorPower_pullbackForm (f : E → F) (u : F → Covector F k) (x : E) :
    Covector.toExteriorPower E k (pullbackForm f u x) =
      ContinuousLinearMap.adjoint
        (exteriorPower.map k (fderiv ℝ f x).toLinearMap).toContinuousLinearMap
        (Covector.toExteriorPower F k (u (f x))) := by
  refine exteriorPower.ext_inner_ιMulti fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp [exteriorPower.map_apply_ιMulti, inner_alternatingFormEquiv_symm_ιMulti]

/-- The local growth of the Gram norm is bounded by the product of the first `k`
singular values of the derivative. -/
theorem norm_pullbackForm_le_wedgeNorm (f : E → F) (u : F → Covector F k) (x : E) :
    ‖pullbackForm f u x‖ ≤
      ContinuousLinearMap.wedgeNorm k (fderiv ℝ f x) * ‖u (f x)‖ := by
  rw [← (Covector.toExteriorPower E k).norm_map, toExteriorPower_pullbackForm]
  refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    ContinuousLinearMap.wedgeNorm_def]

/-- A derivative bound `L` gives a factor `L ^ k` for the Gram norm of a pullback. -/
theorem norm_pullbackForm_le {x : E} {L : ℝ} (h : ‖fderiv ℝ f x‖ ≤ L) (u : F → Covector F k) :
    ‖pullbackForm f u x‖ ≤ L ^ k * ‖u (f x)‖ := by
  refine (norm_pullbackForm_le_wedgeNorm f u x).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (ContinuousLinearMap.wedgeNorm_le_norm_pow k _).trans (pow_le_pow_left₀ (norm_nonneg _) h _)

end TauCeti
