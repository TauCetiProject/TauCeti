/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Constructions

/-!
# Right derivatives on a normed algebra

For `F : A → E` on a normed algebra `A` over a nontrivially normed field `𝕜` and `X : A`,
`TauCeti.rightFDeriv 𝕜 X F h` is the derivative of `F` at `h` in the direction `h X`. On a matrix
group these are the left-invariant vector fields (derivatives along right multiplication), here
extended to the whole algebra.

* `TauCeti.rightFDeriv_rightFDeriv`: `T_X T_Y F p = D²F(p)(p X, p Y) + DF(p)(p X Y)` for `F`
  analytic at `p`, hence the commutator relation `T_X T_Y - T_Y T_X = T_{XY - YX}`
  (`TauCeti.rightFDeriv_rightFDeriv_sub`).
* `TauCeti.rightFDeriv_comp_mul_left`, `TauCeti.rightFDeriv_comp_mul_right`: right derivatives
  commute with left translations, and a right translation by `k` turns `T_X` into `T_{k⁻¹ X k}`;
  the same for second right derivatives of analytic functions.

## References

New; used for the Casimir eigenvalue of Flensted-Jensen's function `c_λ`, which
`casimir_dsCoeffSmooth` in `src/Lib/DiscreteSeries/FlenstedJensen/CasimirEigenfunction.lean` of
[leanprover-community/riemann-hypothesis][rh] at `bc0e48a9c6` (Apache 2.0, Copyright 2026
Anthropic, PBC) computes directly on `U(p, q)`. Here the right derivatives and the Casimir
operator act on functions on the whole algebra, where translations and integrals are easier to
handle.

[rh]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c6
-/

public section

open Filter Topology

namespace TauCeti

variable (𝕜 : Type*) {A E : Type*} [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The derivative of `F` at `h` in the direction `h X`. -/
noncomputable def rightFDeriv (X : A) (F : A → E) (h : A) : E :=
  fderiv 𝕜 F h (h * X)

theorem rightFDeriv_def (X : A) (F : A → E) (h : A) :
    rightFDeriv 𝕜 X F h = fderiv 𝕜 F h (h * X) :=
  (rfl)

theorem rightFDeriv_eq (X : A) (F : A → E) :
    rightFDeriv 𝕜 X F = fun h ↦ fderiv 𝕜 F h (h * X) :=
  (rfl)

variable {𝕜}

/-- `T_X F` is analytic wherever `F` is. -/
theorem analyticAt_rightFDeriv [CompleteSpace E] (X : A) {F : A → E} {p : A}
    (hF : AnalyticAt 𝕜 F p) : AnalyticAt 𝕜 (rightFDeriv 𝕜 X F) p :=
  ((ContinuousLinearMap.apply 𝕜 E : A →L[𝕜] (A →L[𝕜] E) →L[𝕜] E).analyticAt_bilinear
    (p * X, fderiv 𝕜 F p)).comp₂ (analyticAt_id.mul analyticAt_const) hF.fderiv

/-- `T_X F` near `p` depends only on `F` near `p`. -/
theorem rightFDeriv_eventuallyEq (X : A) {F G : A → E} {p : A} (h : F =ᶠ[𝓝 p] G) :
    rightFDeriv 𝕜 X F =ᶠ[𝓝 p] rightFDeriv 𝕜 X G := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  rw [rightFDeriv_def, rightFDeriv_def, hy.fderiv_eq]

/-- `T_X (T_Y F) p = D²F(p)(p X, p Y) + DF(p)(p X Y)` for `F` analytic at `p`. -/
theorem rightFDeriv_rightFDeriv [CompleteSpace E] {X Y : A} {F : A → E} {p : A}
    (hF : AnalyticAt 𝕜 F p) :
    rightFDeriv 𝕜 X (rightFDeriv 𝕜 Y F) p =
      fderiv 𝕜 (fderiv 𝕜 F) p (p * X) (p * Y) + fderiv 𝕜 F p (p * X * Y) := by
  have hu : HasFDerivAt (fun h : A ↦ h * Y) ((ContinuousLinearMap.mul 𝕜 A).flip Y) p :=
    ((ContinuousLinearMap.mul 𝕜 A).flip Y).hasFDerivAt
  have h := hF.fderiv.differentiableAt.hasFDerivAt.clm_apply hu
  rw [rightFDeriv_def, rightFDeriv_eq 𝕜 Y F, h.fderiv]
  simp [add_comm]

/-- `T_X T_Y - T_Y T_X = T_{XY - YX}` on functions analytic at `p`. -/
theorem rightFDeriv_rightFDeriv_sub [CompleteSpace E] {X Y : A} {F : A → E} {p : A}
    (hF : AnalyticAt 𝕜 F p) :
    rightFDeriv 𝕜 X (rightFDeriv 𝕜 Y F) p - rightFDeriv 𝕜 Y (rightFDeriv 𝕜 X F) p =
      rightFDeriv 𝕜 (X * Y - Y * X) F p := by
  have hs := hF.contDiffAt.isSymmSndFDerivAt_of_omega
  rw [rightFDeriv_rightFDeriv hF, rightFDeriv_rightFDeriv hF, hs (p * X) (p * Y), rightFDeriv_def,
    mul_sub, map_sub, mul_assoc, mul_assoc]
  abel

/-- If `T_X F = c F` near `p`, then `T_Z (T_X F) p = c T_Z F p`. -/
theorem rightFDeriv_rightFDeriv_of_eventuallyEq_smul {X Z : A} {F : A → E} {p : A} {c : 𝕜}
    (hF : DifferentiableAt 𝕜 F p) (h : ∀ᶠ y in 𝓝 p, rightFDeriv 𝕜 X F y = c • F y) :
    rightFDeriv 𝕜 Z (rightFDeriv 𝕜 X F) p = c • rightFDeriv 𝕜 Z F p := by
  have h' : rightFDeriv 𝕜 X F =ᶠ[𝓝 p] c • F := h
  rw [rightFDeriv_def, h'.fderiv_eq, fderiv_const_smul hF, rightFDeriv_def]
  simp

/-- `T_X F p` is additive in `X`. -/
theorem rightFDeriv_add_left (X Y : A) (F : A → E) (p : A) :
    rightFDeriv 𝕜 (X + Y) F p = rightFDeriv 𝕜 X F p + rightFDeriv 𝕜 Y F p := by
  simp [rightFDeriv_def, mul_add]

/-- `T_X F p` is subtractive in `X`. -/
theorem rightFDeriv_sub_left (X Y : A) (F : A → E) (p : A) :
    rightFDeriv 𝕜 (X - Y) F p = rightFDeriv 𝕜 X F p - rightFDeriv 𝕜 Y F p := by
  simp [rightFDeriv_def, mul_sub]

/-- `T_X F p` is homogeneous in `X`. -/
theorem rightFDeriv_smul_left (c : 𝕜) (X : A) (F : A → E) (p : A) :
    rightFDeriv 𝕜 (c • X) F p = c • rightFDeriv 𝕜 X F p := by
  simp [rightFDeriv_def]

/-- `T_X` is homogeneous in the function. -/
theorem rightFDeriv_const_smul (X : A) (c : 𝕜) (F : A → E) :
    rightFDeriv 𝕜 X (fun q ↦ c • F q) = fun q ↦ c • rightFDeriv 𝕜 X F q := by
  funext q
  rw [rightFDeriv_def, rightFDeriv_def, show (fun q ↦ c • F q) = c • F from rfl,
    fderiv_const_smul_field]
  rfl

/-- Right derivatives commute with left translations. -/
theorem rightFDeriv_comp_mul_left (X c : A) {F : A → E} {p : A}
    (hF : DifferentiableAt 𝕜 F (c * p)) :
    rightFDeriv 𝕜 X (fun q ↦ F (c * q)) p = rightFDeriv 𝕜 X F (c * p) := by
  have h := hF.hasFDerivAt.comp p (ContinuousLinearMap.mul 𝕜 A c).hasFDerivAt
  rw [rightFDeriv_def, rightFDeriv_def, show (fun q ↦ F (c * q)) = F ∘ fun q ↦ c * q from rfl,
    h.fderiv]
  simp [mul_assoc]

/-- A right translation by `k` turns `T_X` into `T_{k' X k}`, for `k k' = 1`. -/
theorem rightFDeriv_comp_mul_right (X : A) {k k' : A} (hk : k * k' = 1) {F : A → E} {p : A}
    (hF : DifferentiableAt 𝕜 F (p * k)) :
    rightFDeriv 𝕜 X (fun q ↦ F (q * k)) p = rightFDeriv 𝕜 (k' * X * k) F (p * k) := by
  have h := hF.hasFDerivAt.comp p ((ContinuousLinearMap.mul 𝕜 A).flip k).hasFDerivAt
  rw [rightFDeriv_def, rightFDeriv_def,
    show (fun q ↦ F (q * k)) = F ∘ ⇑((ContinuousLinearMap.mul 𝕜 A).flip k) from
      funext fun q ↦ by simp, h.fderiv]
  simp [← mul_assoc, mul_assoc p k k', hk]

/-- Second right derivatives commute with left translations. -/
theorem rightFDeriv_rightFDeriv_comp_mul_left [CompleteSpace E] (X Y c : A) {F : A → E} {p : A}
    (hF : AnalyticAt 𝕜 F (c * p)) :
    rightFDeriv 𝕜 X (rightFDeriv 𝕜 Y fun q ↦ F (c * q)) p =
      rightFDeriv 𝕜 X (rightFDeriv 𝕜 Y F) (c * p) := by
  have hev : ∀ᶠ q in 𝓝 p, AnalyticAt 𝕜 F (c * q) :=
    ((ContinuousLinearMap.mul 𝕜 A c).continuous.tendsto p).eventually hF.eventually_analyticAt
  have h : rightFDeriv 𝕜 Y (fun q ↦ F (c * q)) =ᶠ[𝓝 p] fun q ↦ rightFDeriv 𝕜 Y F (c * q) := by
    filter_upwards [hev] with q hq
    exact rightFDeriv_comp_mul_left Y c hq.differentiableAt
  rw [rightFDeriv_def, h.fderiv_eq, ← rightFDeriv_def,
    rightFDeriv_comp_mul_left X c (analyticAt_rightFDeriv Y hF).differentiableAt]

/-- Second right derivatives under a right translation by `k`, for `k k' = 1`. -/
theorem rightFDeriv_rightFDeriv_comp_mul_right [CompleteSpace E] (X Y : A) {k k' : A}
    (hk : k * k' = 1) {F : A → E} {p : A} (hF : AnalyticAt 𝕜 F (p * k)) :
    rightFDeriv 𝕜 X (rightFDeriv 𝕜 Y fun q ↦ F (q * k)) p =
      rightFDeriv 𝕜 (k' * X * k) (rightFDeriv 𝕜 (k' * Y * k) F) (p * k) := by
  have hev : ∀ᶠ q in 𝓝 p, AnalyticAt 𝕜 F (q * k) :=
    (((ContinuousLinearMap.mul 𝕜 A).flip k).continuous.tendsto p).eventually
      hF.eventually_analyticAt
  have h : rightFDeriv 𝕜 Y (fun q ↦ F (q * k)) =ᶠ[𝓝 p]
      fun q ↦ rightFDeriv 𝕜 (k' * Y * k) F (q * k) := by
    filter_upwards [hev] with q hq
    exact rightFDeriv_comp_mul_right Y hk hq.differentiableAt
  rw [rightFDeriv_def, h.fderiv_eq, ← rightFDeriv_def,
    rightFDeriv_comp_mul_right X hk (analyticAt_rightFDeriv _ hF).differentiableAt]

end TauCeti
