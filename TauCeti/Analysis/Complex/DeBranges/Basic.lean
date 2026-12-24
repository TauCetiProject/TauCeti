/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Basic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Cauchy
import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Multiplier

/-!
# The de Branges submodule and its Hardy norm

The de Branges condition requires both quotients of an entire function and of its Schwarz
reflection by the same denominator to belong to the upper half-plane Hardy space. The entire
functions satisfying this condition form a complex submodule stable under Schwarz reflection.
The Hardy norm of the first quotient controls evaluation where the denominator is nonzero in
the upper half-plane. Hermite–Biehler denominators have this nonvanishing property.

If `E` has no zeros in the upper half-plane and `E / E'` is bounded there by `C`, then the de
Branges functions for `E` have de Branges norm for `E'` at most `C` times their norm for `E`
(`TauCeti.MemDeBranges.deBrangesNorm_le_of_norm_div_le`); if `E / E'` is moreover holomorphic
there, they are de Branges functions for `E'` (`TauCeti.MemDeBranges.of_norm_div_le`).

## References

* L. de Branges, *Hilbert spaces of entire functions*, Prentice–Hall, 1968, §19.
* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §2.
-/

public section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace TauCeti

variable {E F G : ℂ → ℂ}

/-- The de Branges space consists of entire functions for which both normalized Hardy
quotients belong to `H²` of the upper half-plane. -/
def MemDeBranges (E F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧
    MemUpperHalfPlaneHardy 2 (fun z ↦ F z / E z) ∧
    MemUpperHalfPlaneHardy 2 (fun z ↦ conj (F (conj z)) / E z)

/-- The defining membership test for the de Branges space. -/
theorem memDeBranges_iff : MemDeBranges E F ↔
    Differentiable ℂ F ∧
      MemUpperHalfPlaneHardy 2 (fun z ↦ F z / E z) ∧
      MemUpperHalfPlaneHardy 2 (fun z ↦ conj (F (conj z)) / E z) := Iff.rfl

/-- A de Branges function is entire. -/
theorem MemDeBranges.differentiable (hF : MemDeBranges E F) : Differentiable ℂ F := hF.1

/-- The quotient of a de Branges function by the denominator `E` is in `H²`. -/
theorem MemDeBranges.memUpperHalfPlaneHardy_div (hF : MemDeBranges E F) :
    MemUpperHalfPlaneHardy 2 (fun z ↦ F z / E z) := hF.2.1

/-- The reflected quotient of a de Branges function is in `H²`. -/
theorem MemDeBranges.memUpperHalfPlaneHardy_conj_div (hF : MemDeBranges E F) :
    MemUpperHalfPlaneHardy 2 (fun z ↦ conj (F (conj z)) / E z) := hF.2.2

/-- Schwarz reflection preserves de Branges membership. -/
theorem MemDeBranges.conj (hF : MemDeBranges E F) :
    MemDeBranges E (fun z ↦ conj (F (conj z))) := by
  refine ⟨fun z ↦ (differentiableAt_conj_conj_iff.mpr (hF.differentiable (conj z))), hF.2.2, ?_⟩
  simpa only [conj_conj] using hF.2.1

/-- Schwarz reflection is an involution on de Branges functions. -/
@[simp]
theorem memDeBranges_conj_iff :
    MemDeBranges E (fun z ↦ conj (F (conj z))) ↔ MemDeBranges E F :=
  ⟨fun h ↦ by simpa only [conj_conj] using h.conj, MemDeBranges.conj⟩

/-- The de Branges submodule of all functions `ℂ → ℂ`. Its members are entire
and both normalized Hardy quotients lie in `H²` of the upper half-plane. -/
def deBrangesSubmodule (E : ℂ → ℂ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {F | MemDeBranges E F}
  zero_mem' := by
    refine ⟨differentiable_const 0, ?_, ?_⟩
    · have h : (fun z ↦ (0 : ℂ → ℂ) z / E z) = 0 := by ext z; simp
      rw [h]
      exact memUpperHalfPlaneHardy_zero 2
    · have h : (fun z ↦ conj ((0 : ℂ → ℂ) (conj z)) / E z) = 0 := by ext z; simp
      rw [h]
      exact memUpperHalfPlaneHardy_zero 2
  add_mem' := by
    intro F G hF hG
    refine ⟨hF.1.add hG.1, ?_, ?_⟩
    · simpa only [Pi.add_def, add_div] using hF.2.1.add hG.2.1
    · simpa only [Pi.add_def, map_add, add_div] using hF.2.2.add hG.2.2
  smul_mem' := by
    intro c F hF
    refine ⟨hF.1.const_mul c, ?_, ?_⟩
    · simpa only [Pi.smul_def, smul_eq_mul, mul_div_assoc] using hF.2.1.const_smul c
    · simpa only [Pi.smul_def, smul_eq_mul, map_mul, mul_div_assoc] using
        hF.2.2.const_smul (conj c)

/-- Submodule membership is exactly the entire-function and two Hardy-quotient condition. -/
@[simp]
theorem mem_deBrangesSubmodule : F ∈ deBrangesSubmodule E ↔ MemDeBranges E F := Iff.rfl

/-- The de Branges norm is the real (H²) norm of the first quotient. -/
noncomputable def deBrangesNorm (E F : ℂ → ℂ) : ℝ :=
  (upperHalfPlaneHardyNorm 2 (fun z ↦ F z / E z)).toReal

/-- The real de Branges norm is computed from the first quotient. -/
theorem deBrangesNorm_def :
    deBrangesNorm E F = (upperHalfPlaneHardyNorm 2 (fun z ↦ F z / E z)).toReal := by
  rw [deBrangesNorm]

/-- The real de Branges norm is nonnegative. -/
@[simp]
theorem deBrangesNorm_nonneg (E F : ℂ → ℂ) : 0 ≤ deBrangesNorm E F := by
  rw [deBrangesNorm_def]
  exact ENNReal.toReal_nonneg

/-- Evaluation at an upper-half-plane point has a bound in terms of the de Branges norm: the
Cauchy point bound of `H²`, rescaled by the value of the denominator. -/
theorem MemDeBranges.norm_apply_sq_le (hF : MemDeBranges E F)
    {z : ℂ} (hE : E z ≠ 0) (hz : 0 < z.im) :
    ‖F z‖ ^ 2 ≤ ‖E z‖ ^ 2 * (deBrangesNorm E F ^ 2 / (4 * Real.pi * z.im)) := by
  have h := hF.memUpperHalfPlaneHardy_div.norm_sq_le hz
  rwa [norm_div, div_pow, div_le_iff₀' (pow_pos (norm_pos_iff.2 hE) 2), ← deBrangesNorm_def] at h

/-- If the denominator has no zeros in the upper half-plane, a de Branges function
with zero de Branges norm is zero. -/
theorem MemDeBranges.eq_zero_of_deBrangesNorm_eq_zero (hF : MemDeBranges E F)
    (hE : ∀ z : ℂ, 0 < z.im → E z ≠ 0) (hn : deBrangesNorm E F = 0) : F = 0 := by
  have hvanish : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, F z = 0 := by
    intro z hz
    have hpos : 0 < z.im := by simpa only [UpperHalfPlane.upperHalfPlaneSet, mem_ofPred_eq] using hz
    have hh := hF.norm_apply_sq_le (hE z hpos) hpos
    rw [hn] at hh
    simpa using hh
  have han : AnalyticOnNhd ℂ F univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr
    hF.differentiable
  have hzero : AnalyticOnNhd ℂ (0 : ℂ → ℂ) univ := analyticOnNhd_const
  have hI : I ∈ UpperHalfPlane.upperHalfPlaneSet := by simp
  exact han.eq_of_eventuallyEq hzero
    (Filter.eventuallyEq_of_mem (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hI)
      (fun z hz ↦ hvanish z hz))


/-- The zero function has de Branges norm zero. -/
@[simp]
theorem deBrangesNorm_zero (E : ℂ → ℂ) : deBrangesNorm E 0 = 0 := by
  have he : (fun z ↦ (0 : ℂ → ℂ) z / E z) = 0 := by ext z; simp
  rw [deBrangesNorm_def, he, upperHalfPlaneHardyNorm_zero, ENNReal.toReal_zero]

/-- The de Branges norm is definite when the denominator has no zero in the upper half-plane. -/
@[simp]
theorem MemDeBranges.deBrangesNorm_eq_zero_iff (hF : MemDeBranges E F)
    (hE : ∀ z : ℂ, 0 < z.im → E z ≠ 0) : deBrangesNorm E F = 0 ↔ F = 0 :=
  ⟨hF.eq_zero_of_deBrangesNorm_eq_zero hE, fun h ↦ h.symm ▸ deBrangesNorm_zero E⟩

/-- The de Branges norm scales by the modulus of a complex scalar. -/
@[simp]
theorem deBrangesNorm_smul (c : ℂ) :
    deBrangesNorm E (c • F) = ‖c‖ * deBrangesNorm E F := by
  have h : (fun z ↦ (c • F) z / E z) = c • fun z ↦ F z / E z := by
    ext z
    simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  rw [deBrangesNorm_def, deBrangesNorm_def, h, upperHalfPlaneHardyNorm_const_smul,
    ENNReal.toReal_mul, toReal_eNorm]

/-- The de Branges norm satisfies the triangle inequality on its space. -/
theorem MemDeBranges.deBrangesNorm_add_le (hF : MemDeBranges E F) (hG : MemDeBranges E G) :
    deBrangesNorm E (F + G) ≤ deBrangesNorm E F + deBrangesNorm E G := by
  have hnF := hF.memUpperHalfPlaneHardy_div.upperHalfPlaneHardyNorm_lt_top.ne
  have hnG := hG.memUpperHalfPlaneHardy_div.upperHalfPlaneHardyNorm_lt_top.ne
  have h := upperHalfPlaneHardyNorm_add_le one_le_two (fun z ↦ F z / E z) fun z ↦ G z / E z
  simp only [Pi.add_def, ← add_div] at h
  simp only [deBrangesNorm_def, Pi.add_apply, ← ENNReal.toReal_add hnF hnG]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hnF, hnG⟩) h

section ChangeOfDenominator

open UpperHalfPlane (upperHalfPlaneSet)

variable {E' : ℂ → ℂ}

/-- Where `E` does not vanish, `(E / E') (G / E) = G / E'`. -/
private theorem eqOn_div_mul_div (hE : ∀ z : ℂ, 0 < z.im → E z ≠ 0) (G : ℂ → ℂ) :
    EqOn ((fun z ↦ E z / E' z) * fun z ↦ G z / E z) (fun z ↦ G z / E' z) upperHalfPlaneSet :=
  fun z hz ↦ by
    have h := hE z hz
    simp only [Pi.mul_apply]
    field_simp

/-- **Changing the denominator.** If `E` has no zeros in the upper half-plane and `E / E'` is
holomorphic and bounded there, then every de Branges function for `E` is a de Branges function
for `E'`. -/
theorem MemDeBranges.of_norm_div_le (hF : MemDeBranges E F)
    (hE : ∀ z : ℂ, 0 < z.im → E z ≠ 0)
    (hd : DifferentiableOn ℂ (fun z ↦ E z / E' z) upperHalfPlaneSet) {C : ℝ}
    (hC : ∀ z ∈ upperHalfPlaneSet, ‖E z / E' z‖ ≤ C) : MemDeBranges E' F := by
  have key {G : ℂ → ℂ} (hG : MemUpperHalfPlaneHardy 2 fun z ↦ G z / E z) :
      MemUpperHalfPlaneHardy 2 fun z ↦ G z / E' z :=
    (hG.bdd_mul hd (C := C.toNNReal) fun z hz ↦ (hC z hz).trans (Real.le_coe_toNNReal C)).congr
      (eqOn_div_mul_div hE G)
  exact ⟨hF.differentiable, key hF.memUpperHalfPlaneHardy_div,
    key hF.memUpperHalfPlaneHardy_conj_div⟩

/-- **Comparison of de Branges norms.** If `E` has no zeros in the upper half-plane and `E / E'` is
bounded by `C` there, then `‖F‖_{E'} ≤ C ‖F‖_E` for every de Branges function `F` for `E`. -/
theorem MemDeBranges.deBrangesNorm_le_of_norm_div_le (hF : MemDeBranges E F)
    (hE : ∀ z : ℂ, 0 < z.im → E z ≠ 0) {C : ℝ}
    (hC : ∀ z ∈ upperHalfPlaneSet, ‖E z / E' z‖ ≤ C) :
    deBrangesNorm E' F ≤ C * deBrangesNorm E F := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC I (by simp))
  -- If `F / E'` has infinite Hardy norm, its de Branges norm is `0`.
  by_cases hfin : upperHalfPlaneHardyNorm 2 (fun z ↦ F z / E' z) = ⊤
  · rw [deBrangesNorm_def, hfin, ENNReal.toReal_top]
    exact mul_nonneg hC0 (deBrangesNorm_nonneg E F)
  have h : upperHalfPlaneHardyNorm 2 (fun z ↦ F z / E' z) ≤
      C.toNNReal * upperHalfPlaneHardyNorm 2 (fun z ↦ F z / E z) := by
    refine upperHalfPlaneHardyNorm_le_iff.2 fun y hy ↦ ?_
    -- Otherwise every slice of `F / E'` has finite `L²` norm, so it is measurable.
    have hm : AEStronglyMeasurable (fun x : ℝ ↦ F (x + y * I) / E' (x + y * I)) volume := by
      by_contra hm
      have h1 := eLpNorm_le_upperHalfPlaneHardyNorm (F := fun z ↦ F z / E' z) 2 hy
      rw [eLpNorm_of_not_aestronglyMeasurable hm, top_le_iff] at h1
      exact hfin h1
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hm (.of_forall fun x ↦ ?_) 2).trans
      (mul_le_mul_right (eLpNorm_le_upperHalfPlaneHardyNorm 2 hy) _)
    have hz : (x : ℂ) + y * I ∈ upperHalfPlaneSet := by simpa using hy
    have hb : ‖E (x + y * I) / E' (x + y * I)‖₊ ≤ C.toNNReal := by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact (hC _ hz).trans (Real.le_coe_toNNReal C)
    have he := eqOn_div_mul_div (E' := E') hE F hz
    simp only [Pi.mul_apply] at he
    rw [← he, nnNorm_mul]
    exact mul_le_mul_left hb _
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    hF.memUpperHalfPlaneHardy_div.upperHalfPlaneHardyNorm_lt_top.ne) h
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal C hC0, ← deBrangesNorm_def,
    ← deBrangesNorm_def] at h'

end ChangeOfDenominator

end TauCeti
