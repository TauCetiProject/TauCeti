/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.LpSeminorm.Variation
import TauCeti.Probability.Martingale.Convergence.Tail
import TauCeti.Probability.Martingale.Convergence.Variation
import TauCeti.Probability.Martingale.Davis.TwoSided
import TauCeti.Probability.Martingale.MaximalInequality.Weighted
import TauCeti.Probability.Process.Adapted

/-!
# Total variation in the two-sided Davis decomposition

Let `f` be a martingale on a cover (`TauCeti.MartingaleOnCover`) indexed by `ℤ`, with values in a
real Banach space, on a filtration whose levels are σ-finite. The two-sided Davis decomposition
`f = g + h` (`TauCeti.MartingaleOnCover.exists_davis_decomposition`) controls the variation of `h`
up to each time `n` by the running maximum `Mₙ = sup_{j ≤ n} ‖f j‖`. This file treats all times at
once, with the maximal function `f★ = sup_j ‖f j‖` in place of `Mₙ`.

If `f★ ∈ Lᵖ⁰` for one finite exponent `p₀ ≥ 1`, then for every `1 ≤ p`

`‖ ‖u‖ + ∑_{j ∈ ℤ} ‖h j - h (j - 1)‖ ‖ₚ ≤ (p + 1) ‖f★‖ₚ` and
`‖ max (sup_j ‖g j‖) (2 f★) ‖ₚ ≤ (p + 2) ‖f★‖ₚ`,

where `u` is the limit of `f` at `-∞`. At `p = p₀` the first bound is finite, so almost every path
of `h` has finite variation over all of `ℤ`. In particular `h n` converges as `n → +∞`, almost
everywhere and in `Lᵖ⁰`, to a function `w ∈ Lᵖ⁰`, and `h n` is a relative conditional expectation
of `w` for every `n`. No geometric assumption on the Banach space is needed. A martingale `f` as
above need not converge at `+∞` when the space lacks the Radon–Nikodým property; since `h` always
converges, `f` and the part `g` with predictably bounded jumps converge at `+∞` along the same
paths, up to a null set.

The convergence of `h` is a general fact about martingales on a cover whose variation after some
time lies in `Lᵖ`, `1 ≤ p < ∞`
(`TauCeti.MartingaleOnCover.exists_tendsto_atTop_of_eLpNorm_tsum_ne_top`).

For `1 < p₀ < ∞` no maximal function is needed in the hypotheses. If every level of `f` lies in
`Lᵖ⁰`, then `f` has a backward limit in `Lᵖ⁰`, and Doob's inequality turns the bounds up to time
`n` into multiples `(p + 1) p / (p - 1)` and `(p + 2) p / (p - 1)` of `‖f n‖ₚ`, for `1 < p < ∞`.

## Main results

* `TauCeti.MartingaleOnCover.exists_davis_decomposition_of_eLpNorm_iSup_ne_top`: the Davis
  decomposition of a martingale with maximal function in `Lᵖ⁰`, with the total variation of `h`.
* `TauCeti.MartingaleOnCover.exists_davis_decomposition_of_memLp`: the Davis decomposition of a
  martingale in `Lᵖ⁰`, `1 < p₀ < ∞`, bounded by the `Lᵖ` norms of its levels.

## References

* B. Davis, *On the integrability of the martingale square function*, Israel J. Math. 8 (1970),
  187–190.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I:
  Martingales and Littlewood–Paley Theory*, Springer, 2016, Theorem 3.4.3, pp. 218–220.
* P. Friz and P. Zorin-Kranich, *Rough semimartingales and p-variation estimates for martingale
  transforms*, Ann. Probab. 51 (2023), 397–441, Theorem 2.1.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TauCeti

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℤ m₀} [SigmaFiniteFiltration μ ℱ]
  {f : ℤ → Ω → E}

namespace MartingaleOnCover

/-- **The two-sided Davis decomposition with finite total variation.** Let `f` be a martingale on
a cover indexed by `ℤ`, with values in a Banach space, on a filtration whose levels are σ-finite.
Suppose that the maximal function `f★ = sup_j ‖f j‖` has finite `Lᵖ⁰` seminorm for one finite
exponent `p₀ ≥ 1`. Then `f = g + h` for two martingales on a cover `g`, `h` such that

* if `f (n + 1) = f n` almost everywhere, then `g (n + 1) = g n` and `h (n + 1) = h n` almost
  everywhere;
* almost everywhere `g n → 0` and `h n → u` as `n → -∞`, for a function `u ∈ Lᵖ⁰`;
* `h n → w` as `n → +∞`, almost everywhere and in `Lᵖ⁰`, for a function `w ∈ Lᵖ⁰`, and every `h n`
  is a relative conditional expectation of `w`;
* `‖g (n + 1) - g n‖ ≤ 2 sup_{j ≤ n} ‖f j‖` almost everywhere;
* for every `1 ≤ p`, the total variation of `h` with its backward value satisfies
  `‖ ‖u‖ + ∑_{j ∈ ℤ} ‖h j - h (j - 1)‖ ‖ₚ ≤ (p + 1) ‖f★‖ₚ`, and
  `‖ max (sup_j ‖g j‖) (2 f★) ‖ₚ ≤ (p + 2) ‖f★‖ₚ`.

For `1 < p₀` the hypothesis holds as soon as the levels of `f` are bounded in `Lᵖ⁰`, by Doob's
inequality `TauCeti.MartingaleOnCover.eLpNorm_iSup_eNorm_le`. -/
theorem exists_davis_decomposition_of_eLpNorm_iSup_ne_top (hf : MartingaleOnCover f ℱ μ)
    {p₀ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₀_top : p₀ ≠ ∞)
    (hM : eLpNorm (fun ω ↦ ⨆ j, ‖f j ω‖ₑ) p₀ μ ≠ ∞) :
    ∃ (g h : ℤ → Ω → E) (u w : Ω → E), MartingaleOnCover g ℱ μ ∧ MartingaleOnCover h ℱ μ ∧
      g + h = f ∧ MemLp u p₀ μ ∧ MemLp w p₀ μ ∧
      (∀ n, f (n + 1) =ᵐ[μ] f n → g (n + 1) =ᵐ[μ] g n ∧ h (n + 1) =ᵐ[μ] h n) ∧
      (∀ᵐ ω ∂μ, Tendsto (g · ω) atBot (𝓝 0) ∧ Tendsto (h · ω) atBot (𝓝 (u ω)) ∧
        Tendsto (h · ω) atTop (𝓝 (w ω))) ∧
      Tendsto (fun n ↦ eLpNorm (h n - w) p₀ μ) atTop (𝓝 0) ∧
      (∀ n, IsRelativeCondExp (ℱ.le n) μ w (h n)) ∧
      (∀ n, ∀ᵐ ω ∂μ, ‖g (n + 1) ω - g n ω‖ₑ ≤ 2 * ⨆ j ≤ n, ‖f j ω‖ₑ) ∧
      ∀ {p : ℝ≥0∞}, 1 ≤ p →
        eLpNorm (fun ω ↦ ‖u ω‖ₑ + ∑' j, ‖h j ω - h (j - 1) ω‖ₑ) p μ ≤
            (p + 1) * eLpNorm (fun ω ↦ ⨆ j, ‖f j ω‖ₑ) p μ ∧
          eLpNorm (fun ω ↦ max (⨆ j, ‖g j ω‖ₑ) (2 * ⨆ j, ‖f j ω‖ₑ)) p μ ≤
            (p + 2) * eLpNorm (fun ω ↦ ⨆ j, ‖f j ω‖ₑ) p μ := by
  have hp0 : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀).ne'
  have hfm (n : ℤ) : StronglyMeasurable (f n) := hf.stronglyAdapted.stronglyMeasurable
  -- Every running maximum is dominated by the maximal function.
  have hMn (n : ℤ) (p : ℝ≥0∞) : eLpNorm (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) p μ ≤
      eLpNorm (fun ω ↦ ⨆ j, ‖f j ω‖ₑ) p μ :=
    eLpNorm_mono_eNorm ((hf.stronglyAdapted.measurable_biSup_eNorm n).mono (ℱ.le n)
      le_rfl).aestronglyMeasurable fun ω ↦ by
        simpa only [eNorm_eq_self] using iSup₂_le_iSup (fun j ↦ j ≤ n) (fun j ↦ ‖f j ω‖ₑ)
  have hfL : MemLp (f 0) p₀ μ := ((memLp_iff_eLpNorm_of_ne_zero hp0).2 hM.lt_top).mono'_eNorm
    (hfm 0).aestronglyMeasurable (ae_of_all _ fun ω ↦ le_iSup (fun j ↦ ‖f j ω‖ₑ) 0)
  obtain ⟨-, u, -, -, -, huL, -, -, hu, -⟩ := hf.exists_tendsto_atBot hp₀ hp₀_top hfL
  obtain ⟨g, h, hg, hh, hgh, hstep, hlim, hjump, hbd⟩ := hf.exists_davis_decomposition hu hp₀
    hp₀_top fun n ↦ ne_top_of_le_ne_top hM (hMn n p₀)
  have hgm (n : ℤ) : StronglyMeasurable (g n) := hg.stronglyAdapted.stronglyMeasurable
  have hhm (n : ℤ) : StronglyMeasurable (h n) := hh.stronglyAdapted.stronglyMeasurable
  -- The bounds up to time `n` pass to the supremum over `n` by monotone convergence.
  have hvar {p : ℝ≥0∞} (hp : 1 ≤ p) :
      eLpNorm (fun ω ↦ ‖u ω‖ₑ + ∑' j, ‖h j ω - h (j - 1) ω‖ₑ) p μ ≤
        (p + 1) * eLpNorm (fun ω ↦ ⨆ j, ‖f j ω‖ₑ) p μ := by
    rw [eLpNorm_add_tsum_int_eq_iSup (d := fun j ω ↦ ‖h j ω - h (j - 1) ω‖ₑ)
      huL.aestronglyMeasurable.eNorm fun j ↦ ((hhm j).sub (hhm (j - 1))).eNorm.aemeasurable]
    exact iSup_le fun n ↦ (hbd n hp).1.trans (by gcongr; exact hMn n p)
  have hmax {p : ℝ≥0∞} (hp : 1 ≤ p) :
      eLpNorm (fun ω ↦ max (⨆ j, ‖g j ω‖ₑ) (2 * ⨆ j, ‖f j ω‖ₑ)) p μ ≤
        (p + 2) * eLpNorm (fun ω ↦ ⨆ j, ‖f j ω‖ₑ) p μ := by
    rw [eLpNorm_max_iSup_eq_iSup_eLpNorm (f := fun j ω ↦ ‖g j ω‖ₑ) (g := fun j ω ↦ ‖f j ω‖ₑ)
      (fun n ↦ .iSup fun j ↦ .iSup fun _ ↦ (hgm j).eNorm.aemeasurable)
      fun n ↦ .iSup fun j ↦ .iSup fun _ ↦ (hfm j).eNorm.aemeasurable]
    exact iSup_le fun n ↦ (hbd n hp).2.trans (by gcongr; exact hMn n p)
  -- The variation part has finite variation after time `0`, so it converges at `+∞`.
  have hV : eLpNorm (fun ω ↦ ∑' k : ℕ, ‖h (k + 0 + 1) ω - h (k + 0) ω‖ₑ) p₀ μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hM) (le_trans
      (eLpNorm_mono_eNorm (Measurable.tsum fun k ↦ ((hhm _).sub (hhm _)).eNorm).aestronglyMeasurable
        fun ω ↦ ?_) (hvar hp₀))
    simpa using le_add_of_nonneg_of_le zero_le (tsum_comp_le_tsum_of_injective
      (f := fun k : ℕ ↦ (k : ℤ) + 1) (fun i j hij ↦ by simpa using hij)
      fun j ↦ ‖h j ω - h (j - 1) ω‖ₑ)
  obtain ⟨w, hw, hwL, hwlim, hwrel⟩ :=
    hh.exists_tendsto_atTop_of_eLpNorm_tsum_ne_top hp₀ hp₀_top hV
  have hgL : MemLp (g 0) p₀ μ := ((memLp_iff_eLpNorm_of_ne_zero hp0).2
    ((hmax hp₀).trans_lt (ENNReal.mul_lt_top (by finiteness) hM.lt_top))).mono'_eNorm
    (hgm 0).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ le_max_of_le_left (le_iSup (fun j ↦ ‖g j ω‖ₑ) 0))
  have hwp : w = f 0 - g 0 - (h 0 - w) := by simp [← hgh]
  exact ⟨g, h, u, w, hg, hh, hgh, huL, hwp ▸ (hfL.sub hgL).sub (hwL 0 le_rfl), hstep,
    by filter_upwards [hlim, hw] with ω h₁ h₂ using ⟨h₁.1, h₁.2, h₂⟩,
    hwlim, hwrel, hjump, fun hp ↦ ⟨hvar hp, hmax hp⟩⟩

/-- **The two-sided Davis decomposition of a martingale in `Lᵖ`, `1 < p < ∞`.** Let `f` be a
martingale on a cover indexed by `ℤ`, with values in a Banach space, on a filtration whose levels
are σ-finite, and let every level of `f` lie in `Lᵖ⁰` for one exponent `1 < p₀ < ∞`. Then `f` tends
almost everywhere at `-∞` to a function `u ∈ Lᵖ⁰`, and the Davis decomposition `f = g + h` exists.
By Doob's inequality its bounds up to time `n` are multiples of the norm of `f n`: for every
`1 < p < ∞`,

* `‖ ‖u‖ + ∑_{j ≤ n} ‖h j - h (j - 1)‖ ‖ₚ ≤ (p + 1) p / (p - 1) ‖f n‖ₚ`;
* `‖ max (sup_{j ≤ n} ‖g j‖) (2 sup_{j < n} ‖f j‖) ‖ₚ ≤ (p + 2) p / (p - 1) ‖f n‖ₚ`.

The levels need not be bounded in `Lᵖ⁰` as `n → +∞`. -/
theorem exists_davis_decomposition_of_memLp (hf : MartingaleOnCover f ℱ μ) {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hL : ∀ n, MemLp (f n) (ENNReal.ofReal p₀) μ) :
    ∃ (g h : ℤ → Ω → E) (u : Ω → E), MartingaleOnCover g ℱ μ ∧ MartingaleOnCover h ℱ μ ∧
      g + h = f ∧ MemLp u (ENNReal.ofReal p₀) μ ∧
      (∀ n, f (n + 1) =ᵐ[μ] f n → g (n + 1) =ᵐ[μ] g n ∧ h (n + 1) =ᵐ[μ] h n) ∧
      (∀ᵐ ω ∂μ, Tendsto (g · ω) atBot (𝓝 0) ∧ Tendsto (h · ω) atBot (𝓝 (u ω))) ∧
      (∀ n, ∀ᵐ ω ∂μ, ‖g (n + 1) ω - g n ω‖ₑ ≤ 2 * ⨆ j ≤ n, ‖f j ω‖ₑ) ∧
      ∀ n {p : ℝ}, 1 < p →
        eLpNorm (fun ω ↦ ‖u ω‖ₑ + ∑' k : ℕ, ‖h (n - k) ω - h (n - k - 1) ω‖ₑ)
              (ENNReal.ofReal p) μ ≤
            ENNReal.ofReal ((p + 1) * (p / (p - 1))) * eLpNorm (f n) (ENNReal.ofReal p) μ ∧
          eLpNorm (fun ω ↦ max (⨆ j ≤ n, ‖g j ω‖ₑ) (2 * ⨆ j < n, ‖f j ω‖ₑ))
              (ENNReal.ofReal p) μ ≤
            ENNReal.ofReal ((p + 2) * (p / (p - 1))) * eLpNorm (f n) (ENNReal.ofReal p) μ := by
  have h1 {p : ℝ} (hp : 1 < p) : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp.le
  obtain ⟨-, u, -, -, -, huL, -, -, hu, -⟩ :=
    hf.exists_tendsto_atBot (h1 hp₀) ENNReal.ofReal_ne_top (hL 0)
  obtain ⟨g, h, hg, hh, hgh, hstep, hlim, hjump, hbd⟩ :=
    hf.exists_davis_decomposition hu (h1 hp₀) ENNReal.ofReal_ne_top fun n ↦
      ((hf.eLpNorm_biSup_eNorm_le hp₀).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hL n).eLpNorm_lt_top)).ne
  -- Doob's inequality bounds the running maximum up to time `n` by the level `f n`.
  have hDoob (n : ℤ) {p : ℝ} (hp : 1 < p) {c : ℝ} (hc : 0 ≤ c) :
      (ENNReal.ofReal p + ENNReal.ofReal c) *
          eLpNorm (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal ((p + c) * (p / (p - 1))) * eLpNorm (f n) (ENNReal.ofReal p) μ := by
    rw [← ENNReal.ofReal_add (by positivity) hc, ENNReal.ofReal_mul (by positivity), mul_assoc]
    gcongr
    exact hf.eLpNorm_biSup_eNorm_le hp
  refine ⟨g, h, u, hg, hh, hgh, huL, hstep, hlim, hjump, fun n p hp ↦ ⟨?_, ?_⟩⟩
  · exact (hbd n (h1 hp)).1.trans (by simpa using hDoob n hp zero_le_one)
  · exact (hbd n (h1 hp)).2.trans (by simpa using hDoob n hp zero_le_two)

end MartingaleOnCover

end TauCeti
