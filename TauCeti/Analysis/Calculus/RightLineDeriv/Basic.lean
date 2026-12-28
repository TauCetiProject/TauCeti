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
import TauCeti.Analysis.Analytic.Constructions
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Right derivatives on a normed algebra

For `F : A → E` on a normed algebra `A` over a nontrivially normed field `𝕜` and `X : A`,
`TauCeti.rightLineDeriv 𝕜 X F h` is the derivative of `F` at `h` in the direction `h X`, a value
in `E` like Mathlib's `lineDeriv`. On a matrix group these are the left-invariant vector fields
(derivatives along right multiplication), here extended to the whole algebra.

* `TauCeti.rightLineDeriv_add_left` and its siblings: `T_X F p` is linear in `X`;
  `TauCeti.rightLineDeriv_add`, `TauCeti.rightLineDeriv_sub`, `TauCeti.rightLineDeriv_const_smul`
  and `TauCeti.rightLineDeriv_const`: `T_X` is linear in the function and kills constants.
* `TauCeti.analyticAt_rightLineDeriv`, `TauCeti.analyticAt_rightLineDeriv_fst`: `T_X F` is analytic
  wherever `F` is, also for the right derivative in the first variable of `f : A × Y → E`.
* `TauCeti.rightLineDeriv_rightLineDeriv`: `T_X T_Y F p = D²F(p)(p X, p Y) + DF(p)(p X Y)` when
  `DF` is differentiable at `p`, hence the commutator relation `T_X T_Y - T_Y T_X = T_{XY - YX}`
  for `F` of class `C²` at `p` (`TauCeti.rightLineDeriv_rightLineDeriv_sub`).
* `TauCeti.rightLineDeriv_comp_mul_left`, `TauCeti.rightLineDeriv_comp_mul_right`: right derivatives
  commute with left translations, and a right translation by `k` turns `T_X` into `T_{k⁻¹ X k}`;
  the same for second right derivatives of `C²` functions.

## References

New; used for the Casimir eigenvalue of Flensted-Jensen's function `c_λ`, which
`casimir_dsCoeffSmooth` in `src/Lib/DiscreteSeries/FlenstedJensen/CasimirEigenfunction.lean` of
[leanprover-community/riemann-hypothesis][rh] at `bc0e48a9c6` (Apache 2.0, Copyright 2026
Anthropic, PBC) computes directly on `U(p, q)`. This file provides the right derivatives on
functions on the whole algebra, where translations are easier to handle than on `U(p, q)`.

[rh]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c6
-/

public section

open Filter Topology

namespace TauCeti

variable (𝕜 : Type*) {A E : Type*} [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The derivative of `F` at `h` in the direction `h X`. -/
noncomputable def rightLineDeriv (X : A) (F : A → E) (h : A) : E :=
  fderiv 𝕜 F h (h * X)

theorem rightLineDeriv_def (X : A) (F : A → E) (h : A) :
    rightLineDeriv 𝕜 X F h = fderiv 𝕜 F h (h * X) :=
  (rfl)

theorem rightLineDeriv_eq (X : A) (F : A → E) :
    rightLineDeriv 𝕜 X F = fun h ↦ fderiv 𝕜 F h (h * X) :=
  (rfl)

variable {𝕜}

/-- `T_X F` is analytic wherever `F` is. -/
theorem analyticAt_rightLineDeriv [CompleteSpace E] (X : A) {F : A → E} {p : A}
    (hF : AnalyticAt 𝕜 F p) : AnalyticAt 𝕜 (rightLineDeriv 𝕜 X F) p := by
  rw [rightLineDeriv_eq]
  exact hF.fderiv.clm_apply (analyticAt_id.mul analyticAt_const)

/-- The right derivative in the first variable of `f : A × Y → E` is jointly analytic wherever `f`
is. -/
theorem analyticAt_rightLineDeriv_fst [CompleteSpace E] {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] (X : A) {f : A × Y → E} {p : A} {y : Y} (hf : AnalyticAt 𝕜 f (p, y)) :
    AnalyticAt 𝕜 (fun x : A × Y ↦ rightLineDeriv 𝕜 X (fun q ↦ f (q, x.2)) x.1) (p, y) := by
  have h : (fun x : A × Y ↦ fderiv 𝕜 f x (x.1 * X, 0)) =ᶠ[𝓝 (p, y)]
      fun x : A × Y ↦ rightLineDeriv 𝕜 X (fun q ↦ f (q, x.2)) x.1 := by
    filter_upwards [hf.eventually_analyticAt] with x hx
    exact (hx.differentiableAt.fderiv_apply_mk_zero _).trans (rightLineDeriv_def 𝕜 X _ _).symm
  exact (hf.fderiv.clm_apply ((analyticAt_fst.mul analyticAt_const).prod analyticAt_const)).congr h

/-- `T_X F` is differentiable wherever `F` is `C²`. -/
theorem differentiableAt_rightLineDeriv (X : A) {F : A → E} {p : A} (hF : ContDiffAt 𝕜 2 F p) :
    DifferentiableAt 𝕜 (rightLineDeriv 𝕜 X F) p :=
  ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_id.mul_const X)

/-- `T_X F` near `p` depends only on `F` near `p`. -/
theorem rightLineDeriv_eventuallyEq (X : A) {F G : A → E} {p : A} (h : F =ᶠ[𝓝 p] G) :
    rightLineDeriv 𝕜 X F =ᶠ[𝓝 p] rightLineDeriv 𝕜 X G := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  rw [rightLineDeriv_def, rightLineDeriv_def, hy.fderiv_eq]

/-- `T_X (T_Y F) p = D²F(p)(p X, p Y) + DF(p)(p X Y)` when `DF` is differentiable at `p`. -/
theorem rightLineDeriv_rightLineDeriv {X Y : A} {F : A → E} {p : A}
    (hF : DifferentiableAt 𝕜 (fderiv 𝕜 F) p) :
    rightLineDeriv 𝕜 X (rightLineDeriv 𝕜 Y F) p =
      fderiv 𝕜 (fderiv 𝕜 F) p (p * X) (p * Y) + fderiv 𝕜 F p (p * X * Y) := by
  have hu : HasFDerivAt (fun h : A ↦ h * Y) ((ContinuousLinearMap.mul 𝕜 A).flip Y) p :=
    ((ContinuousLinearMap.mul 𝕜 A).flip Y).hasFDerivAt
  have h := hF.hasFDerivAt.clm_apply hu
  rw [rightLineDeriv_def, rightLineDeriv_eq 𝕜 Y F, h.fderiv]
  simp [add_comm]

/-- `T_X T_Y - T_Y T_X = T_{XY - YX}` on functions of class `C²` at `p` (over `ℝ` or `ℂ`; in
general of the class `minSmoothness 𝕜 2` that makes second derivatives symmetric). -/
theorem rightLineDeriv_rightLineDeriv_sub {X Y : A} {F : A → E} {p : A}
    (hF : ContDiffAt 𝕜 (minSmoothness 𝕜 2) F p) :
    rightLineDeriv 𝕜 X (rightLineDeriv 𝕜 Y F) p - rightLineDeriv 𝕜 Y (rightLineDeriv 𝕜 X F) p =
      rightLineDeriv 𝕜 (X * Y - Y * X) F p := by
  have hs := hF.isSymmSndFDerivAt le_rfl
  have hd : DifferentiableAt 𝕜 (fderiv 𝕜 F) p :=
    (hF.fderiv_right (m := 1) (le_minSmoothness.trans' (by norm_num))).differentiableAt
      (by norm_num)
  rw [rightLineDeriv_rightLineDeriv hd, rightLineDeriv_rightLineDeriv hd, hs (p * X) (p * Y),
    rightLineDeriv_def, mul_sub, map_sub, mul_assoc, mul_assoc]
  abel

/-- `T_0 F = 0`. -/
@[simp]
theorem rightLineDeriv_zero_left (F : A → E) (p : A) : rightLineDeriv 𝕜 0 F p = 0 := by
  simp [rightLineDeriv_def]

/-- `T_X F p` is additive in `X`. -/
@[simp]
theorem rightLineDeriv_add_left (X Y : A) (F : A → E) (p : A) :
    rightLineDeriv 𝕜 (X + Y) F p = rightLineDeriv 𝕜 X F p + rightLineDeriv 𝕜 Y F p := by
  simp [rightLineDeriv_def, mul_add]

/-- `T_{-X} F p = -T_X F p`. -/
@[simp]
theorem rightLineDeriv_neg_left (X : A) (F : A → E) (p : A) :
    rightLineDeriv 𝕜 (-X) F p = -rightLineDeriv 𝕜 X F p := by
  simp [rightLineDeriv_def]

/-- `T_X F p` is subtractive in `X`. -/
@[simp]
theorem rightLineDeriv_sub_left (X Y : A) (F : A → E) (p : A) :
    rightLineDeriv 𝕜 (X - Y) F p = rightLineDeriv 𝕜 X F p - rightLineDeriv 𝕜 Y F p := by
  simp [rightLineDeriv_def, mul_sub]

/-- `T_X F p` is homogeneous in `X`. -/
@[simp]
theorem rightLineDeriv_smul_left (c : 𝕜) (X : A) (F : A → E) (p : A) :
    rightLineDeriv 𝕜 (c • X) F p = c • rightLineDeriv 𝕜 X F p := by
  simp [rightLineDeriv_def]

/-- `T_X` is homogeneous in the function, for scalars in any division semiring acting on `E`. -/
theorem rightLineDeriv_const_smul {R : Type*} [DivisionSemiring R] [Module R E]
    [SMulCommClass 𝕜 R E] [ContinuousConstSMul R E] (X : A) (c : R) (F : A → E) :
    rightLineDeriv 𝕜 X (fun q ↦ c • F q) = fun q ↦ c • rightLineDeriv 𝕜 X F q := by
  funext q
  rw [rightLineDeriv_def, rightLineDeriv_def, ← Pi.smul_def, fderiv_const_smul_field]
  simp

/-- If `T_X F = c F` near `p`, then `T_Z (T_X F) p = c T_Z F p`. -/
theorem rightLineDeriv_rightLineDeriv_of_eventuallyEq_smul {R : Type*} [DivisionSemiring R]
    [Module R E] [SMulCommClass 𝕜 R E] [ContinuousConstSMul R E] {X Z : A} {F : A → E} {p : A}
    {c : R} (h : ∀ᶠ y in 𝓝 p, rightLineDeriv 𝕜 X F y = c • F y) :
    rightLineDeriv 𝕜 Z (rightLineDeriv 𝕜 X F) p = c • rightLineDeriv 𝕜 Z F p := by
  have h' : rightLineDeriv 𝕜 X F =ᶠ[𝓝 p] fun y ↦ c • F y := h
  rw [(rightLineDeriv_eventuallyEq Z h').self_of_nhds]
  exact congrFun (rightLineDeriv_const_smul Z c F) p

/-- `T_X` is additive on functions differentiable at the point. -/
theorem rightLineDeriv_add (X : A) {F G : A → E} {p : A} (hF : DifferentiableAt 𝕜 F p)
    (hG : DifferentiableAt 𝕜 G p) :
    rightLineDeriv 𝕜 X (fun q ↦ F q + G q) p = rightLineDeriv 𝕜 X F p + rightLineDeriv 𝕜 X G p := by
  rw [rightLineDeriv_def, ← Pi.add_def, fderiv_add hF hG]
  simp [rightLineDeriv_def]

/-- `T_X` is subtractive on functions differentiable at the point. -/
theorem rightLineDeriv_sub (X : A) {F G : A → E} {p : A} (hF : DifferentiableAt 𝕜 F p)
    (hG : DifferentiableAt 𝕜 G p) :
    rightLineDeriv 𝕜 X (fun q ↦ F q - G q) p = rightLineDeriv 𝕜 X F p - rightLineDeriv 𝕜 X G p := by
  rw [rightLineDeriv_def, ← Pi.sub_def, fderiv_sub hF hG]
  simp [rightLineDeriv_def]

/-- `T_X` kills constant functions. -/
@[simp]
theorem rightLineDeriv_const (X : A) (e : E) (p : A) :
    rightLineDeriv 𝕜 X (fun _ ↦ e) p = 0 := by
  simp [rightLineDeriv_def]

/-- Right derivatives commute with left translations. -/
theorem rightLineDeriv_comp_mul_left (X c : A) {F : A → E} {p : A}
    (hF : DifferentiableAt 𝕜 F (c * p)) :
    rightLineDeriv 𝕜 X (fun q ↦ F (c * q)) p = rightLineDeriv 𝕜 X F (c * p) := by
  have h := hF.hasFDerivAt.comp p (ContinuousLinearMap.mul 𝕜 A c).hasFDerivAt
  rw [rightLineDeriv_def, rightLineDeriv_def,
    show (fun q ↦ F (c * q)) = F ∘ (c * ·) from (Function.comp_def _ _).symm, h.fderiv]
  simp [mul_assoc]

/-- A right translation by `k` turns `T_X` into `T_{k' X k}`, for `k k' = 1`. -/
theorem rightLineDeriv_comp_mul_right (X : A) {k k' : A} (hk : k * k' = 1) {F : A → E} {p : A}
    (hF : DifferentiableAt 𝕜 F (p * k)) :
    rightLineDeriv 𝕜 X (fun q ↦ F (q * k)) p = rightLineDeriv 𝕜 (k' * X * k) F (p * k) := by
  have h := hF.hasFDerivAt.comp p ((ContinuousLinearMap.mul 𝕜 A).flip k).hasFDerivAt
  rw [rightLineDeriv_def, rightLineDeriv_def,
    show (fun q ↦ F (q * k)) = F ∘ ⇑((ContinuousLinearMap.mul 𝕜 A).flip k) from
      funext fun q ↦ by simp, h.fderiv]
  simp [← mul_assoc, mul_assoc p k k', hk]

/-- Second right derivatives commute with left translations. -/
theorem rightLineDeriv_rightLineDeriv_comp_mul_left (X Y c : A) {F : A → E} {p : A}
    (hF : ContDiffAt 𝕜 2 F (c * p)) :
    rightLineDeriv 𝕜 X (rightLineDeriv 𝕜 Y fun q ↦ F (c * q)) p =
      rightLineDeriv 𝕜 X (rightLineDeriv 𝕜 Y F) (c * p) := by
  have hev : ∀ᶠ q in 𝓝 p, ContDiffAt 𝕜 2 F (c * q) :=
    ((ContinuousLinearMap.mul 𝕜 A c).continuous.tendsto p).eventually (hF.eventually (by simp))
  have h : rightLineDeriv 𝕜 Y (fun q ↦ F (c * q)) =ᶠ[𝓝 p] fun q ↦ rightLineDeriv 𝕜 Y F (c * q) := by
    filter_upwards [hev] with q hq
    exact rightLineDeriv_comp_mul_left Y c (hq.differentiableAt two_ne_zero)
  rw [rightLineDeriv_def, h.fderiv_eq, ← rightLineDeriv_def,
    rightLineDeriv_comp_mul_left X c (differentiableAt_rightLineDeriv Y hF)]

/-- Second right derivatives under a right translation by `k`, for `k k' = 1`. -/
theorem rightLineDeriv_rightLineDeriv_comp_mul_right (X Y : A) {k k' : A} (hk : k * k' = 1)
    {F : A → E} {p : A} (hF : ContDiffAt 𝕜 2 F (p * k)) :
    rightLineDeriv 𝕜 X (rightLineDeriv 𝕜 Y fun q ↦ F (q * k)) p =
      rightLineDeriv 𝕜 (k' * X * k) (rightLineDeriv 𝕜 (k' * Y * k) F) (p * k) := by
  have hev : ∀ᶠ q in 𝓝 p, ContDiffAt 𝕜 2 F (q * k) :=
    (((ContinuousLinearMap.mul 𝕜 A).flip k).continuous.tendsto p).eventually
      (hF.eventually (by simp))
  have h : rightLineDeriv 𝕜 Y (fun q ↦ F (q * k)) =ᶠ[𝓝 p]
      fun q ↦ rightLineDeriv 𝕜 (k' * Y * k) F (q * k) := by
    filter_upwards [hev] with q hq
    exact rightLineDeriv_comp_mul_right Y hk (hq.differentiableAt two_ne_zero)
  rw [rightLineDeriv_def, h.fderiv_eq, ← rightLineDeriv_def,
    rightLineDeriv_comp_mul_right X hk (differentiableAt_rightLineDeriv _ hF)]

end TauCeti
