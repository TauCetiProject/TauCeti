/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MeanInequalitiesPow
public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Linear operations and bounded multipliers on Hardy spaces of the upper half-plane

`H^p(ℂ₊)` (`TauCeti.MemUpperHalfPlaneHardy`) is stable under scalar multiplication, negation,
addition and subtraction (for every `p`, by the quasi-triangle inequality with Mathlib's constant
`ENNReal.LpAddConst p`), and under multiplication by bounded holomorphic functions.

## Main results

* `TauCeti.upperHalfPlaneHardyNorm_const_smul`: `‖c F‖_p = |c| ‖F‖_p`.
* `TauCeti.upperHalfPlaneHardyNorm_neg`: `‖-F‖_p = ‖F‖_p`.
* `TauCeti.upperHalfPlaneHardyNorm_add_le`, `TauCeti.upperHalfPlaneHardyNorm_sub_le`: the triangle
  inequality `‖F ± G‖_p ≤ ‖F‖_p + ‖G‖_p` for `1 ≤ p`.
* `TauCeti.upperHalfPlaneHardyNorm_add_le'`, `TauCeti.upperHalfPlaneHardyNorm_sub_le'`: the
  quasi-triangle inequality `‖F ± G‖_p ≤ ENNReal.LpAddConst p * (‖F‖_p + ‖G‖_p)` for every `p`.
* `TauCeti.upperHalfPlaneHardyNorm_mul_le`: **bounded multipliers**, `‖G F‖_p ≤ C ‖F‖_p` when
  `G` and `F` are continuous on `ℂ₊` and `|G| ≤ C` there.
* `TauCeti.MemUpperHalfPlaneHardy.bdd_mul`: `G F ∈ H^p(ℂ₊)` for `F ∈ H^p(ℂ₊)` and `G`
  holomorphic and bounded on `ℂ₊`.
* `TauCeti.MemUpperHalfPlaneHardy.of_norm_mul_sub_le`: a holomorphic function on `ℂ₊` that is
  `O(1 / |z - a|)`, for some `a` in the lower half-plane, is in `H²(ℂ₊)`.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Set
open scoped ENNReal NNReal Real
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

variable {p : ℝ≥0∞} {F G : ℂ → ℂ}

/-- The Hardy norm is homogeneous: `‖c F‖_p = |c| ‖F‖_p`. -/
theorem upperHalfPlaneHardyNorm_const_smul (c : ℂ) (F : ℂ → ℂ) :
    upperHalfPlaneHardyNorm p (c • F) = ‖c‖ₑ * upperHalfPlaneHardyNorm p F := by
  simp_rw [upperHalfPlaneHardyNorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun y ↦ iSup_congr fun _ ↦ ?_
  exact eLpNorm_const_smul c (fun x : ℝ ↦ F (x + y * I)) p volume

/-- The Hardy norm is invariant under negation: `‖-F‖_p = ‖F‖_p`. -/
@[simp]
theorem upperHalfPlaneHardyNorm_neg (F : ℂ → ℂ) :
    upperHalfPlaneHardyNorm p (-F) = upperHalfPlaneHardyNorm p F := by
  simp_rw [upperHalfPlaneHardyNorm_def]
  exact iSup_congr fun y ↦ iSup_congr fun _ ↦ eLpNorm_neg (fun x : ℝ ↦ F (x + y * I)) p volume

/-- **The triangle inequality for the Hardy norm**: `‖F + G‖_p ≤ ‖F‖_p + ‖G‖_p` for `1 ≤ p`. -/
theorem upperHalfPlaneHardyNorm_add_le (hp : 1 ≤ p) (F G : ℂ → ℂ) :
    upperHalfPlaneHardyNorm p (F + G) ≤ upperHalfPlaneHardyNorm p F + upperHalfPlaneHardyNorm p G :=
  upperHalfPlaneHardyNorm_le_iff.2 fun _ hy ↦ (eLpNorm_add_le hp).trans
    (add_le_add (eLpNorm_le_upperHalfPlaneHardyNorm p hy) (eLpNorm_le_upperHalfPlaneHardyNorm p hy))

/-- **The quasi-triangle inequality for the Hardy norm**: for every `p`,
`‖F + G‖_p ≤ ENNReal.LpAddConst p * (‖F‖_p + ‖G‖_p)`, where the constant is `1` for `1 ≤ p`. -/
theorem upperHalfPlaneHardyNorm_add_le' (p : ℝ≥0∞) (F G : ℂ → ℂ) :
    upperHalfPlaneHardyNorm p (F + G) ≤
      ENNReal.LpAddConst p * (upperHalfPlaneHardyNorm p F + upperHalfPlaneHardyNorm p G) :=
  upperHalfPlaneHardyNorm_le_iff.2 fun _ hy ↦ (eLpNorm_add_le' p).trans <| mul_le_mul_right
    (add_le_add (eLpNorm_le_upperHalfPlaneHardyNorm p hy) (eLpNorm_le_upperHalfPlaneHardyNorm p hy))
    _

/-- The triangle inequality for the Hardy norm of a difference: `‖F - G‖_p ≤ ‖F‖_p + ‖G‖_p` for
`1 ≤ p`. -/
theorem upperHalfPlaneHardyNorm_sub_le (hp : 1 ≤ p) (F G : ℂ → ℂ) :
    upperHalfPlaneHardyNorm p (F - G) ≤
      upperHalfPlaneHardyNorm p F + upperHalfPlaneHardyNorm p G := by
  simpa only [sub_eq_add_neg, upperHalfPlaneHardyNorm_neg] using
    upperHalfPlaneHardyNorm_add_le hp F (-G)

/-- The quasi-triangle inequality for the Hardy norm of a difference: for every `p`,
`‖F - G‖_p ≤ ENNReal.LpAddConst p * (‖F‖_p + ‖G‖_p)`. -/
theorem upperHalfPlaneHardyNorm_sub_le' (p : ℝ≥0∞) (F G : ℂ → ℂ) :
    upperHalfPlaneHardyNorm p (F - G) ≤
      ENNReal.LpAddConst p * (upperHalfPlaneHardyNorm p F + upperHalfPlaneHardyNorm p G) := by
  simpa only [sub_eq_add_neg, upperHalfPlaneHardyNorm_neg] using
    upperHalfPlaneHardyNorm_add_le' p F (-G)

/-- **Bounded multipliers**: if `G` and `F` are continuous on the upper half-plane and `|G| ≤ C`
there, then `‖G F‖_p ≤ C ‖F‖_p`. -/
theorem upperHalfPlaneHardyNorm_mul_le (hG : ContinuousOn G upperHalfPlaneSet)
    (hF : ContinuousOn F upperHalfPlaneSet) {C : ℝ≥0}
    (hGC : ∀ z ∈ upperHalfPlaneSet, ‖G z‖ ≤ C) :
    upperHalfPlaneHardyNorm p (G * F) ≤ C * upperHalfPlaneHardyNorm p F := by
  refine upperHalfPlaneHardyNorm_le_iff.2 fun y hy ↦ ?_
  have hmem : ∀ x : ℝ, (x : ℂ) + y * I ∈ upperHalfPlaneSet := fun x ↦ by simpa using hy
  have hle : ∀ x : ℝ, ‖(G * F) (x + y * I)‖ₑ ≤ C * ‖F (x + y * I)‖ₑ := fun x ↦ by
    have h : ‖G (x + y * I)‖₊ ≤ C := by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact hGC _ (hmem x)
    rw [Pi.mul_apply, eNorm_mul, eNorm_eq_nnNorm (G _)]
    exact mul_le_mul_left (ENNReal.coe_le_coe.2 h) _
  exact (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul'
    ((hG.mul hF).comp_continuous (by fun_prop) hmem).aestronglyMeasurable
    (Eventually.of_forall hle) p).trans
    (mul_le_mul_right (eLpNorm_le_upperHalfPlaneHardyNorm p hy) _)

/-- A constant multiple of a function in `H^p(ℂ₊)` is in `H^p(ℂ₊)`. -/
theorem MemUpperHalfPlaneHardy.const_smul (hF : MemUpperHalfPlaneHardy p F) (c : ℂ) :
    MemUpperHalfPlaneHardy p (c • F) :=
  (memUpperHalfPlaneHardy_iff _ _).2 ⟨hF.differentiableOn.const_smul c, by
    rw [upperHalfPlaneHardyNorm_const_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top hF.upperHalfPlaneHardyNorm_lt_top⟩

/-- `H^p(ℂ₊)` is closed under addition. -/
theorem MemUpperHalfPlaneHardy.add (hF : MemUpperHalfPlaneHardy p F)
    (hG : MemUpperHalfPlaneHardy p G) : MemUpperHalfPlaneHardy p (F + G) :=
  (memUpperHalfPlaneHardy_iff _ _).2 ⟨hF.differentiableOn.add hG.differentiableOn,
    (upperHalfPlaneHardyNorm_add_le' p F G).trans_lt <| ENNReal.mul_lt_top
      (ENNReal.LpAddConst_lt_top p)
      (ENNReal.add_lt_top.2 ⟨hF.upperHalfPlaneHardyNorm_lt_top, hG.upperHalfPlaneHardyNorm_lt_top⟩)⟩

/-- The negative of a function in `H^p(ℂ₊)` is in `H^p(ℂ₊)`. -/
theorem MemUpperHalfPlaneHardy.neg (hF : MemUpperHalfPlaneHardy p F) :
    MemUpperHalfPlaneHardy p (-F) :=
  (memUpperHalfPlaneHardy_iff _ _).2 ⟨hF.differentiableOn.neg, by
    rw [upperHalfPlaneHardyNorm_neg]
    exact hF.upperHalfPlaneHardyNorm_lt_top⟩

/-- `H^p(ℂ₊)` is closed under subtraction. -/
theorem MemUpperHalfPlaneHardy.sub (hF : MemUpperHalfPlaneHardy p F)
    (hG : MemUpperHalfPlaneHardy p G) : MemUpperHalfPlaneHardy p (F - G) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

/-- `H^p(ℂ₊)` is invariant under real translations. -/
theorem MemUpperHalfPlaneHardy.comp_add_ofReal (hF : MemUpperHalfPlaneHardy p F) (a : ℝ) :
    MemUpperHalfPlaneHardy p fun z ↦ F (z + a) := by
  refine .of_eLpNorm_le (hF.differentiableOn.comp (differentiable_id.add_const _).differentiableOn
    fun z hz ↦ by simpa [upperHalfPlaneSet] using hz) hF.upperHalfPlaneHardyNorm_lt_top
    fun y hy ↦ ?_
  have h := eLpNorm_comp_add_right (mu := volume) (p := p) (fun x : ℝ ↦ F (x + y * I)) a
  simp only [ofReal_add] at h
  simp_rw [add_right_comm _ (y * I : ℂ) (a : ℂ), h]
  exact eLpNorm_le_upperHalfPlaneHardyNorm p hy

/-- **Bounded multipliers**: the product of a function in `H^p(ℂ₊)` with a function holomorphic
and bounded on the upper half-plane is in `H^p(ℂ₊)`. -/
theorem MemUpperHalfPlaneHardy.bdd_mul (hF : MemUpperHalfPlaneHardy p F)
    (hG : DifferentiableOn ℂ G upperHalfPlaneSet) {C : ℝ≥0}
    (hGC : ∀ z ∈ upperHalfPlaneSet, ‖G z‖ ≤ C) : MemUpperHalfPlaneHardy p (G * F) :=
  (memUpperHalfPlaneHardy_iff _ _).2 ⟨hG.mul hF.differentiableOn,
    (upperHalfPlaneHardyNorm_mul_le hG.continuousOn hF.differentiableOn.continuousOn hGC).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hF.upperHalfPlaneHardyNorm_lt_top)⟩

/-- For `a` in the lower half-plane, the Cauchy kernel `z ↦ 1 / (z - a)` is in `H²(ℂ₊)`. -/
theorem memUpperHalfPlaneHardy_two_inv_sub {a : ℂ} (ha : a.im < 0) :
    MemUpperHalfPlaneHardy 2 fun z ↦ (z - a)⁻¹ := by
  refine .of_eLpNorm_le (C := ENNReal.ofReal √(π / |a.im|)) (fun z hz ↦ ?_)
    ENNReal.ofReal_lt_top fun y hy ↦ ?_
  · have : z - a ≠ 0 := fun h ↦ by
      have h1 := congrArg im h
      have h2 : 0 < z.im := hz
      simp only [sub_im, zero_im] at h1
      linarith
    exact ((differentiableAt_id.sub_const a).inv this).differentiableWithinAt
  · have him : (a - y * I).im = a.im - y := by simp
    have h := eLpNorm_inv_ofReal_sub (w := a - y * I) (by rw [him]; linarith)
    simp_rw [sub_sub_eq_add_sub] at h
    rw [h, him, abs_of_neg ha, abs_of_neg (by linarith)]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) (by linarith)

/-- **A decay criterion for `H²(ℂ₊)`**: a function `F` holomorphic on `ℂ₊` with `|F(z) (z - a)| ≤ C`
there, for some `a` in the lower half-plane, is in `H²(ℂ₊)`. -/
theorem MemUpperHalfPlaneHardy.of_norm_mul_sub_le {a : ℂ} (ha : a.im < 0) {C : ℝ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hC : ∀ z ∈ upperHalfPlaneSet, ‖F z * (z - a)‖ ≤ C) : MemUpperHalfPlaneHardy 2 F := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC I (by simp [upperHalfPlaneSet]))
  refine ((memUpperHalfPlaneHardy_two_inv_sub ha).bdd_mul (G := fun z ↦ F z * (z - a))
    (C := C.toNNReal) (hF.mul (differentiableOn_id.sub_const a)) fun z hz ↦ ?_).congr
      fun z hz ↦ ?_
  · rw [Real.coe_toNNReal _ hC0]
    exact hC z hz
  · have : z - a ≠ 0 := fun h ↦ by
      have h1 := congrArg im h
      have h2 : 0 < z.im := hz
      simp only [sub_im, zero_im] at h1
      linarith
    simp [mul_assoc, mul_inv_cancel₀ this]

end TauCeti
