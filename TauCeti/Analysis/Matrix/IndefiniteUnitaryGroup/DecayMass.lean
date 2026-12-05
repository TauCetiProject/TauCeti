/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NormBall
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Group.Units

/-!
# Weighted decay mass on unitary matrix groups

A power-decaying kernel can absorb a polynomial weight as long as its remaining decay
exponent beats the growth of operator-norm balls. The resulting Bochner mass is bounded
by the volume of the unit ball about the identity times an explicit constant. This is
useful when the weight bounds the error of a translated test against a decaying kernel.

The one-place estimate is used in the decay majorant of
`New.Exchange.integral_typeKernelMajorant_le` in
[grh-lean, `New/Determinant/AuxiliaryForms/DeepLevelVanishing.lean` at `72fead1`][reference].
Here the Haar normalization is left explicit, using the norm-ball covering bound.

[reference]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/DeepLevelVanishing.lean
-/

public section

open MeasureTheory Module
open scoped Matrix.Norms.L2Operator NNReal

namespace Matrix.unitaryGroupOf

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n 𝕜}
variable {S : Type*} [Group S] [MeasurableSpace S] [MeasurableMul S]

/-- The integral of an inverse power of the translated operator norm, for a left-invariant
measure and a homomorphism to a unitary matrix group. The constant depends only
on the real dimension of the matrices and the decay exponent. -/
theorem integral_norm_mul_rpow_neg_le (μ : Measure S) [μ.IsMulLeftInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (j : S →* unitaryGroupOf J)
    (hμ : μ {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} ≠ ⊤)
    (y : unitaryGroupOf J) {A : ℝ} (hA : 2 * finrank ℝ (Matrix n n 𝕜) < A) :
    ∫ s, ‖(((y * j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ^ (-A) ∂μ ≤
      (3 ^ finrank ℝ (Matrix n n 𝕜) * A / (A - 2 * finrank ℝ (Matrix n n 𝕜))) *
        μ.real {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} := by
  have hA₀ : 0 ≤ A := le_trans (by positivity) hA.le
  have hC : 0 ≤ (3 : ℝ) ^ finrank ℝ (Matrix n n 𝕜) * A /
      (A - 2 * finrank ℝ (Matrix n n 𝕜)) :=
    div_nonneg (by positivity) (sub_nonneg.mpr hA.le)
  by_cases hi : Integrable
      (fun s ↦ ‖(((y * j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ^ (-A)) μ
  · have h := lintegral_norm_mul_rpow_neg_le μ hJ j y hA
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_toReal hμ, ← ENNReal.ofReal_mul hC] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC ENNReal.toReal_nonneg)).mp h
  · rw [integral_undef hi]
    exact mul_nonneg hC ENNReal.toReal_nonneg

/-- A kernel bounded by `C * ‖y * j s‖ ^ (-a)` has an integrable absolute moment with weight
`‖y * j s‖ ^ k` provided `a - k` exceeds twice the real dimension of the matrices. The moment
bound is uniform in the translating matrix `y`. -/
theorem integrable_and_integral_rpow_mul_norm_le_of_decay {E : Type*} [SeminormedAddCommGroup E]
    [TopologicalSpace S] [OpensMeasurableSpace S] (μ : Measure S) [μ.IsMulLeftInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) {j : S →* unitaryGroupOf J} (hj : Continuous j)
    (hμ : μ {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} ≠ ⊤)
    (y : unitaryGroupOf J) {f : S → E} (hf : AEStronglyMeasurable f μ) (C : ℝ≥0) {a k : ℝ}
    (hak : 2 * finrank ℝ (Matrix n n 𝕜) < a - k)
    (hdecay : ∀ᵐ s ∂μ, ‖f s‖ ≤ (C : ℝ) *
      ‖(((y * j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ^ (-a)) :
    Integrable (fun s ↦ ‖(((y * j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ^ k * ‖f s‖) μ ∧
      ∫ s, ‖(((y * j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ^ k * ‖f s‖ ∂μ ≤
        (C : ℝ) * (3 ^ finrank ℝ (Matrix n n 𝕜) * (a - k) /
          (a - k - 2 * finrank ℝ (Matrix n n 𝕜))) *
          μ.real {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} := by
  let r (s : S) := ‖(((y * j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖
  have hbound : (fun s ↦ r s ^ k * ‖f s‖) ≤ᵐ[μ] fun s ↦ (C : ℝ) * r s ^ (-(a - k)) := by
    filter_upwards [hdecay] with s hs
    calc
      _ ≤ r s ^ k * ((C : ℝ) * r s ^ (-a)) :=
        mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (norm_nonneg _) _)
      _ = _ := by
        rw [mul_left_comm, ← Real.rpow_add' (norm_nonneg _) (by linarith : k + -a ≠ 0)]
        congr 2
        ring
  have hr : Continuous r := continuous_norm_val_mul hj y
  have hmajor := (integrable_norm_mul_rpow_neg μ hJ hj hμ y hak).const_mul (C : ℝ)
  have hint : Integrable (fun s ↦ r s ^ k * ‖f s‖) μ := by
    refine hmajor.mono' ((hr.aemeasurable.pow_const k).aestronglyMeasurable.mul hf.norm) ?_
    filter_upwards [hbound] with s hs
    rwa [Real.norm_of_nonneg (by positivity)]
  refine ⟨hint, (integral_mono_ae hint hmajor hbound).trans ?_⟩
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (integral_norm_mul_rpow_neg_le μ hJ j hμ y hak) C.coe_nonneg

/-- The one-place mass of the majorant `D * (2 / ‖g‖) ^ A` on a complex unitary matrix group.
The measure normalization enters only through the mass of the operator-norm ball about `1`.
The exponent is measured against `4 * (card n)^2`, twice the real matrix dimension. -/
theorem integrable_and_integral_div_norm_pow_le {J : Matrix n n ℂ}
    [MeasurableSpace (unitaryGroupOf J)] [BorelSpace (unitaryGroupOf J)]
    (μ : Measure (unitaryGroupOf J)) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (hJ : J ∈ unitary (Matrix n n ℂ)) (D : ℝ≥0) {A : ℕ} (hA : 4 * (Fintype.card n) ^ 2 < A) :
    Integrable (fun g : unitaryGroupOf J ↦ (D : ℝ) * (2 / ‖((g : GL n ℂ) : Matrix n n ℂ)‖) ^ A) μ ∧
      ∫ g, (D : ℝ) * (2 / ‖((g : GL n ℂ) : Matrix n n ℂ)‖) ^ A ∂μ ≤
        (D : ℝ) * 2 ^ A * (3 ^ (2 * (Fintype.card n) ^ 2) * A /
          (A - 4 * (Fintype.card n : ℝ) ^ 2)) *
          μ.real {g | ‖((g : GL n ℂ) : Matrix n n ℂ) - 1‖ ≤ 1} := by
  have hd : finrank ℝ (Matrix n n ℂ) = 2 * (Fintype.card n) ^ 2 := by
    rw [Module.finrank_matrix, Complex.finrank_real_complex]
    ring
  have hA' : 2 * finrank ℝ (Matrix n n ℂ) < (A : ℝ) := by
    rw [hd]
    exact_mod_cast (show 2 * (2 * (Fintype.card n) ^ 2) < A by simpa [← mul_assoc] using hA)
  have he (r : ℝ) (hr : 0 ≤ r) : (D : ℝ) * (2 / r) ^ A = (D : ℝ) * 2 ^ A * r ^ (-(A : ℝ)) := by
    rw [div_pow, Real.rpow_neg hr, Real.rpow_natCast, div_eq_mul_inv, ← mul_assoc]
  simp_rw [he _ (norm_nonneg _)]
  refine ⟨(integrable_norm_rpow_neg μ hJ hA').const_mul _, ?_⟩
  have hball := (isCompact_setOf_norm_sub_le (Unitary.isUnit_coe (U := ⟨J, hJ⟩)) 1 1).measure_ne_top
    (μ := μ)
  have hdim : 2 * (finrank ℝ (Matrix n n ℂ) : ℝ) = 4 * (Fintype.card n : ℝ) ^ 2 := by
    rw [hd]
    push_cast
    ring
  have hmass := integral_norm_mul_rpow_neg_le μ hJ (.id _) hball 1 hA'
  rw [hdim, hd] at hmass
  rw [integral_const_mul, mul_assoc ((D : ℝ) * 2 ^ A)]
  exact mul_le_mul_of_nonneg_left (by simpa only [MonoidHom.id_apply, one_mul] using hmass)
    (by positivity)

end Matrix.unitaryGroupOf
