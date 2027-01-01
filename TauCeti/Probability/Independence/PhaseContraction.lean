/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistribIndep
import TauCeti.MeasureTheory.Function.LpSeminorm.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.PhaseContraction
import TauCeti.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.Probability.IdentDistrib.Basic
import TauCeti.Probability.Independence.Integration

/-!
# Contraction of independent field-symmetric summands

For independent random vectors in a real or complex normed space, invariance of all but one
marginal law under scalar phases gives the contraction principle in `Lᵖ` with constant one for
`1 ≤ p ≤ ∞`. The remaining vector can have any law, and no moment assumption is required. The
result includes deletion of any selection of summands by taking coefficients zero or one. Over the
real numbers, constant one fails for `0 < p < 1`.

The first step is an equality that holds at every exponent, including those below one: the norm of
the sum depends only on the moduli of the coefficients. To prove it, multiply all coefficients by a
phase that removes the change at the exceptional coordinate, and use independence. The equality
holds in seminormed spaces. For the contraction principle, let `1 ≤ p ≤ ∞`. If the total norm is
finite, independence recovers the integrability of every coordinate. This permits applying the
deterministic phase contraction estimate in `Lᵖ`, including the essential supremum endpoint.
Throughout, the σ-algebra of the target only has to contain the open sets.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II:
  Probabilistic Methods and Operator Theory*, §6.1, pp. 5–10.
* The joint-law measurability argument follows the real-sign analogue in
  [Tau Ceti PR #61136](https://github.com/TauCetiProject/TauCeti/pull/61136).
* The passage to the Borel σ-algebra follows
  `ProbabilityTheory.iIndepFun.measure_lt_norm_sum_smul_le_of_aestronglyMeasurable` in
  `TauCeti.Probability.RandomSums.TailContraction`.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace E]
  {μ : Measure Ω} {Z : ι → Ω → E}

/-- Two scalars of equal norm differ by a factor of norm one. -/
private theorem exists_norm_eq_one_mul_eq {𝕜 : Type*} [NormedField 𝕜] {x y : 𝕜}
    (h : ‖x‖ = ‖y‖) : ∃ u : 𝕜, ‖u‖ = 1 ∧ u * x = y := by
  rcases eq_or_ne x 0 with rfl | hx
  · obtain rfl : y = 0 := by simpa using h.symm
    exact ⟨1, norm_one, mul_zero 1⟩
  · exact ⟨y / x, by rw [norm_div, ← h, div_self (norm_ne_zero_iff.2 hx)], div_mul_cancel₀ _ hx⟩

section Seminormed

variable [SeminormedAddCommGroup E] [OpensMeasurableSpace E]

/-- The extended norm of an independent sum depends only on the moduli of the coefficients, if
every summand whose coefficient changes has a phase-invariant law. Every exponent, including
infinity and those below one, is allowed. No moment or completeness assumption is needed. -/
theorem iIndepFun.eLpNorm_sum_smul_eq_of_forall_norm_eq
    {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (hind : iIndepFun Z μ) (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) {a b : ι → 𝕜}
    (hs : ∀ i, a i ≠ b i → ∀ c : 𝕜, ‖c‖ = 1 → IdentDistrib (fun ω ↦ c • Z i ω) (Z i) μ μ)
    (hab : ∀ i, ‖a i‖ = ‖b i‖) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ ∑ i, a i • Z i ω) p μ = eLpNorm (fun ω ↦ ∑ i, b i • Z i ω) p μ := by
  have hsum (d : ι → 𝕜) : AEStronglyMeasurable (fun ω ↦ ∑ i, d i • Z i ω) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hZ i).const_smul (d i)
  -- Independence and equality in law pass to the coarser Borel σ-algebra, which then replaces
  -- the given one on `E`.
  have hborel : @Measurable E E _ (borel E) id := measurable_id'' OpensMeasurableSpace.borel_le
  have hs' (i : ι) (h : a i ≠ b i) (c : 𝕜) (hc : ‖c‖ = 1) := @IdentDistrib.comp _ _ _ _ _ _ _
    (borel E) _ _ _ _ _ (hs i h c hc) hborel
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  replace hind : iIndepFun Z μ := hind.comp (fun _ ↦ id) fun _ ↦ hborel
  have hsmul (c : 𝕜) : Measurable fun x : E ↦ c • x := (continuous_const_smul c).measurable
  have hid (i : ι) : IdentDistrib (fun ω ↦ a i • Z i ω) (fun ω ↦ b i • Z i ω) μ μ := by
    by_cases h : a i = b i
    · rw [h]
      exact .refl ((hZ i).const_smul (b i)).aemeasurable
    obtain ⟨u, hu, hui⟩ := exists_norm_eq_one_mul_eq (hab i).symm
    simpa only [Function.comp_def, id_eq, smul_smul, (mul_comm (b i) u).trans hui] using
      (hs' i h u hu).comp (hsmul (b i))
  have hjoint := IdentDistrib.pi hid (hind.comp _ fun i ↦ hsmul (a i))
    (hind.comp _ fun i ↦ hsmul (b i))
  have hnorm := ((hjoint.finsetSum Finset.univ fun i _ ↦ (hZ i).const_smul (a i)).comp
    continuous_norm.measurable).eLpNorm_eq p
  simpa only [Function.comp_def, eLpNorm_norm_of_seminormedAddGroup _ (hsum _)] using hnorm

/-- The extended norm of an independent sum depends only on the moduli of the coefficients, if all
but one summand have phase-invariant laws. The coefficient of the remaining summand may change as
well. Every exponent, including infinity and those below one, is allowed. No moment or completeness
assumption is needed. -/
theorem iIndepFun.eLpNorm_sum_smul_eq_of_phase_invariant_except_one
    {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (hind : iIndepFun Z μ) (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) (j : ι)
    (hs : ∀ i, i ≠ j → ∀ c : 𝕜, ‖c‖ = 1 → IdentDistrib (fun ω ↦ c • Z i ω) (Z i) μ μ)
    {a b : ι → 𝕜} (hab : ∀ i, ‖a i‖ = ‖b i‖) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ ∑ i, a i • Z i ω) p μ = eLpNorm (fun ω ↦ ∑ i, b i • Z i ω) p μ := by
  -- Multiplying all coefficients by a common phase gives them the same value at `j`.
  obtain ⟨u, hu, huj⟩ := exists_norm_eq_one_mul_eq (hab j)
  calc eLpNorm (fun ω ↦ ∑ i, a i • Z i ω) p μ
      = eLpNorm (u • fun ω ↦ ∑ i, a i • Z i ω) p μ := by
        rw [eLpNorm_const_smul', ← ofReal_norm, hu, ENNReal.ofReal_one, one_mul]
    _ = eLpNorm (fun ω ↦ ∑ i, (u * a i) • Z i ω) p μ := by
        simp only [Pi.smul_def, Finset.smul_sum, smul_smul]
    _ = eLpNorm (fun ω ↦ ∑ i, b i • Z i ω) p μ :=
        hind.eLpNorm_sum_smul_eq_of_forall_norm_eq hZ
          (fun i hi ↦ hs i fun hij ↦ hi (by rw [hij, huj]))
          (fun i ↦ by rw [norm_mul, hu, one_mul, hab i]) p

end Seminormed

variable [NormedAddCommGroup E] [OpensMeasurableSpace E]

/-- **Contraction with one arbitrary summand.** Independent field-symmetric random vectors,
except possibly at `j`, satisfy the `Lᵖ` contraction principle with constant one for
`1 ≤ p ≤ ∞`. Every coefficient, including that at `j`, may have modulus at most `M`.
No integrability of the summands or their sum is assumed. -/
theorem iIndepFun.eLpNorm_sum_smul_le_of_phase_invariant_except_one
    {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    (hind : iIndepFun Z μ) (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) (j : ι)
    (hs : ∀ i, i ≠ j → ∀ a : 𝕜, ‖a‖ = 1 → IdentDistrib (fun ω ↦ a • Z i ω) (Z i) μ μ)
    {a : ι → 𝕜} {M : ℝ≥0} (ha : ∀ i, ‖a i‖ ≤ M) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i, a i • Z i ω) p μ ≤
      M * eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ := by
  classical
  by_cases hM : M = 0
  · subst M
    have hz : ∀ i, a i = 0 := fun i ↦ norm_le_zero_iff.mp (ha i)
    simp [hz]
  by_cases htop : eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ = ∞
  · simp [htop, hM]
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hsum : MemLp (fun ω ↦ ∑ i, Z i ω) p μ :=
    (memLp_iff_eLpNorm_of_pos hp0).2 (lt_top_iff_ne_top.mpr htop)
  have hmem := (hind.memLp_sum_iff Finset.univ fun i _ ↦ hZ i).1 hsum
  have hbound := eLpNorm_sum_const_smul_le_of_forall_norm_eq_one hp
    (s := Finset.univ) hmem
    (fun u hu ↦ by simpa only [Finset.sum_fn, Pi.smul_apply, Pi.one_apply, one_smul] using
      (hind.eLpNorm_sum_smul_eq_of_phase_invariant_except_one hZ j hs (b := 1)
        (by simpa using hu) p).le)
    (fun i _ ↦ ha i)
  simpa only [Finset.sum_fn, Pi.smul_apply] using hbound

end ProbabilityTheory
