/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.WedgeNorm
public import TauCeti.Dynamics.Cocycle.Measure
public import TauCeti.Probability.Ergodic.SubadditiveProcess
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Dynamics.BirkhoffSum.Integrable
import TauCeti.Dynamics.Cocycle.NormedRing

/-!
# Logarithmic volume growth along a linear cocycle

Over a nonsingular transformation, an almost everywhere strongly measurable generator gives
almost everywhere strongly measurable logarithmic exterior-power norms at every time. If the
generator is also almost everywhere invertible, these observables satisfy the subadditive
inequality used in Kingman's theorem for volume growth. They are bounded in absolute value by the
Birkhoff sums of `k (log⁺ ‖A‖ + log⁺ ‖A⁻¹‖)`. If moreover the transformation preserves the measure,
they are integrable when `log⁺ ‖A‖` and `log⁺ ‖A⁻¹‖` are.

## Main results

* `MeasureTheory.AEStronglyMeasurable.log_wedgeNorm_cocycle`: `log ‖⋀ᵏ A_n‖` is a.e. strongly
  measurable.
* `MeasureTheory.QuasiMeasurePreserving.ae_log_wedgeNorm_cocycle_add_le`: the subadditive
  inequality.
* `TauCeti.abs_log_wedgeNorm_cocycle_le_birkhoffSum`,
  `MeasureTheory.QuasiMeasurePreserving.ae_abs_log_wedgeNorm_cocycle_le`: the bound for
  `|log ‖⋀ᵏ A_n‖|`, along an orbit of units and almost everywhere.
* `MeasureTheory.QuasiMeasurePreserving.isSubadditiveProcess_log_wedgeNorm`: `log ‖⋀ᵏ A_n‖` is a
  subadditive process.
* `MeasureTheory.MeasurePreserving.integrable_log_wedgeNorm_cocycle`: its terms are integrable if
  `T` preserves the measure and `log⁺ ‖A‖` and `log⁺ ‖A⁻¹‖` are integrable.

## References

* L. Barreira, *Lyapunov Exponents*, (10.6), p. 207.
-/

public section

open MeasureTheory ContinuousLinearMap TauCeti
open scoped Ring

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : Ω → E →L[ℝ] E}

/-- Over a nonsingular transformation, the logarithm of the volume growth in each exterior degree is
almost everywhere strongly measurable if the generator is, even for generators that can drop
rank. -/
theorem MeasureTheory.AEStronglyMeasurable.log_wedgeNorm_cocycle (hA : AEStronglyMeasurable A μ)
    (hT : QuasiMeasurePreserving T μ μ) (k n : ℕ) :
    AEStronglyMeasurable (fun x ↦ Real.log (wedgeNorm k (TauCeti.cocycle A T n x))) μ := by
  have hw := (continuous_wedgeNorm k).comp_aestronglyMeasurable (hA.cocycle hT n)
  exact (Real.measurable_log.comp_aemeasurable hw.aemeasurable).aestronglyMeasurable

/-- For a nonsingular transformation and an almost everywhere invertible generator, logarithmic
volume growth over two consecutive orbit segments is, almost everywhere, at most the sum of their
logarithmic volume growths. -/
theorem MeasureTheory.QuasiMeasurePreserving.ae_log_wedgeNorm_cocycle_add_le
    (hT : QuasiMeasurePreserving T μ μ)
    (hA : ∀ᵐ x ∂μ, IsUnit (A x)) (k m n : ℕ) :
    ∀ᵐ x ∂μ, Real.log (wedgeNorm k (cocycle A T (m + n) x)) ≤
      Real.log (wedgeNorm k (cocycle A T m x)) +
        Real.log (wedgeNorm k (cocycle A T n (T^[m] x))) := by
  by_cases hk : k ≤ Module.finrank ℝ E
  · filter_upwards [hT.ae_isUnit_cocycle hA (m + n)] with x hx
    have hpos := wedgeNorm_pos (isHomeomorph_of_isUnit hx).injective hk
    rw [cocycle_add, mul_def] at hpos ⊢
    rw [add_comm]
    exact log_wedgeNorm_comp_le hpos
  · simp [wedgeNorm_eq_zero_of_finrank_lt _ (lt_of_not_ge hk)]

omit [MeasurableSpace Ω] in
/-- If the factors along the orbit of `x` are invertible, then `|log ‖⋀ᵏ A_n(x)‖|` is at most the
`n`-th Birkhoff sum of `k (log⁺ ‖A‖ + log⁺ ‖A⁻¹‖)`. -/
theorem TauCeti.abs_log_wedgeNorm_cocycle_le_birkhoffSum (k : ℕ) {n : ℕ} {x : Ω}
    (hx : ∀ j < n, IsUnit (A (T^[j] x))) :
    |Real.log (wedgeNorm k (cocycle A T n x))| ≤
      birkhoffSum T (fun y ↦ k * (Real.posLog ‖A y‖ + Real.posLog ‖(A y)⁻¹ʳ‖)) n x := by
  refine (abs_log_wedgeNorm_le k (Ring.inverse_mul_cancel _ (isUnit_cocycle hx))).trans ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · have h1 : Real.posLog ‖(1 : E →L[ℝ] E)‖ = 0 :=
      (Real.posLog_eq_zero_iff _).2 (by rw [abs_norm, one_def]; exact norm_id_le)
    simp [h1]
  · simp only [birkhoffSum, ← Finset.mul_sum, Finset.sum_add_distrib]
    gcongr
    · exact posLog_norm_cocycle_le_birkhoffSum A T hn x
    · exact posLog_norm_inverse_cocycle_le_birkhoffSum hn hx

/-! ### The subadditive process of volume growths -/

/-- Over a nonsingular transformation, the logarithmic `k`-volume growths `log ‖⋀ᵏ A_n‖` of a
generator that is almost everywhere strongly measurable and almost everywhere invertible form a
subadditive process. -/
theorem MeasureTheory.QuasiMeasurePreserving.isSubadditiveProcess_log_wedgeNorm
    (hT : QuasiMeasurePreserving T μ μ) (hA : AEStronglyMeasurable A μ)
    (hinv : ∀ᵐ x ∂μ, IsUnit (A x)) (k : ℕ) :
    IsSubadditiveProcess μ T fun n x ↦ Real.log (wedgeNorm k (cocycle A T n x)) where
  aestronglyMeasurable n _ := hA.log_wedgeNorm_cocycle hT k n
  ae_le m n _ _ := hT.ae_log_wedgeNorm_cocycle_add_le hinv k m n

/-- For a nonsingular `T` and an almost everywhere invertible generator, almost every `x` satisfies
`|log ‖⋀ᵏ A_n(x)‖| ≤ ∑_{j < n} k (log⁺ ‖A(T^j x)‖ + log⁺ ‖A(T^j x)⁻¹‖)`. -/
theorem MeasureTheory.QuasiMeasurePreserving.ae_abs_log_wedgeNorm_cocycle_le
    (hT : QuasiMeasurePreserving T μ μ) (hinv : ∀ᵐ x ∂μ, IsUnit (A x)) (k n : ℕ) :
    ∀ᵐ x ∂μ, |Real.log (wedgeNorm k (cocycle A T n x))| ≤
      birkhoffSum T (fun y ↦ k * (Real.posLog ‖A y‖ + Real.posLog ‖(A y)⁻¹ʳ‖)) n x := by
  filter_upwards [ae_all_iff.2 fun j ↦ (hT.iterate j).ae hinv] with x hx
  exact abs_log_wedgeNorm_cocycle_le_birkhoffSum k fun j _ ↦ hx j

/-- Let `T` preserve the measure, and let the generator `A` be almost everywhere strongly measurable
and almost everywhere invertible. If `log⁺ ‖A‖` and `log⁺ ‖A⁻¹‖` are integrable, so is
`log ‖⋀ᵏ A_n‖` for all `k` and `n`. For a transformation that is only nonsingular this can fail. -/
theorem MeasureTheory.MeasurePreserving.integrable_log_wedgeNorm_cocycle
    (hT : MeasurePreserving T μ μ) (hA : AEStronglyMeasurable A μ) (hinv : ∀ᵐ x ∂μ, IsUnit (A x))
    (hA₁ : Integrable (fun x ↦ Real.posLog ‖A x‖) μ)
    (hA₂ : Integrable (fun x ↦ Real.posLog ‖(A x)⁻¹ʳ‖) μ) (k n : ℕ) :
    Integrable (fun x ↦ Real.log (wedgeNorm k (cocycle A T n x))) μ :=
  (integrable_birkhoffSum hT ((hA₁.add hA₂).const_mul (k : ℝ))).mono'
    (hA.log_wedgeNorm_cocycle hT.quasiMeasurePreserving k n)
    (hT.quasiMeasurePreserving.ae_abs_log_wedgeNorm_cocycle_le hinv k n)
