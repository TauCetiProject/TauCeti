/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.Probability.Martingale.MaximalInequality.DualDoob
import TauCeti.Probability.Process.Adapted

/-!
# The two-sided Davis decomposition

Let `f` be a martingale on a cover (`TauCeti.MartingaleOnCover`) indexed by `ℤ`, with values in a
real Banach space, on a filtration whose levels are σ-finite. Suppose that `f n → u` almost
everywhere as `n → -∞` and that for one finite exponent `p₀ ≥ 1` every running maximum
`Mₙ = sup_{j ≤ n} ‖f j‖` lies in `Lᵖ⁰`. The **Davis decomposition** splits `f = g + h` into two
martingales on a cover for the same filtration such that, for every `n`,

* `g` has predictably bounded jumps: `‖g (n + 1) - g n‖ ≤ 2 Mₙ` almost everywhere;
* `h` has controlled variation including its backward value: for every `1 ≤ p`,
  `‖ ‖u‖ + ∑_{j ≤ n} ‖h j - h (j - 1)‖ ‖ₚ ≤ (p + 1) ‖Mₙ‖ₚ`;
* `‖ max (sup_{j ≤ n} ‖g j‖) (2 sup_{j < n} ‖f j‖) ‖ₚ ≤ (p + 2) ‖Mₙ‖ₚ`;
* almost everywhere `g n → 0` and `h n → u` as `n → -∞`;
* a step at which `f` does not move is a step at which neither `g` nor `h` moves.

The majorant `Mₙ` is `ℱ n`-measurable by `MeasureTheory.StronglyAdapted.measurable_biSup_eNorm`.
This is the two-sided form of the decomposition in
`TauCeti.Probability.Martingale.Davis.Decomposition`, which treats Mathlib martingales indexed
by `ℕ`. Here the levels need not be integrable, and `h` starts from the backward value `u`.

## Construction

Let `yₙ` be the radial retraction of `f n` onto the closed ball of radius `sup_{j < n} ‖f j‖`, and
let `zₙ = f n - yₙ` be the Davis jump. Its norm is the increase of the running maximum at time `n`,
so `‖u‖ + ∑_{j ≤ n} ‖zⱼ‖ ≤ Mₙ` along every path on which `f j → u`. Let `wₙ` be a relative
conditional expectation of `z (n + 1)` given `ℱ n`. The increments of `h` are
`h (n + 1) - h n = z (n + 1) - wₙ`, and `h` starts from the backward value `u`, so
`h n = u + ∑_{j < n} (z (j + 1) - wⱼ)`. We define `h n` as the pointwise limit of
`f (n - N) + ∑_{k < N} (z (n - k) - w (n - k - 1))` as `N → ∞`, which is `ℱ n`-strongly measurable
by `MeasureTheory.StronglyMeasurable.limUnder`.

The series converges absolutely almost everywhere. Indeed `‖wⱼ‖ ≤ E[‖z (j + 1)‖ | ℱ j]`, and the
dual Doob inequality `TauCeti.eLpNorm_tsum_condLExp_le` bounds the compensator
`Aₙ = ∑_{j < n} E[‖z (j + 1)‖ | ℱ j]` by `‖Aₙ‖ₚ ≤ p ‖Mₙ‖ₚ`; at `p = p₀` this is finite. Almost
everywhere the variation of `h` up to time `n`, including `‖u‖`, is at most `Mₙ + Aₙ`, and
`sup_{j ≤ n} ‖g j‖` is at most `2 Mₙ + Aₙ`. Finally `f n - wₙ` is a relative conditional expectation
of `y (n + 1)`, whose norm is at most `Mₙ`, which gives the jump bound for `g`.

## Main results

* `TauCeti.MartingaleOnCover.exists_davis_decomposition`: the two-sided Davis decomposition.
* `TauCeti.MartingaleOnCover.exists_davis_decomposition_Icc`: the decomposition of a martingale
  that moves only in a finite window `[a, b]`. There `g` vanishes up to time `a`, its jumps have
  the real-valued `ℱ (j - 1)`-measurable majorant `2 max_{a ≤ i < j} ‖f i‖`, and all estimates are
  stated with the maximum of `‖f‖` over the window.

## References

* B. Davis, *On the integrability of the martingale square function*, Israel J. Math. 8 (1970),
  187–190.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I:
  Martingales and Littlewood–Paley Theory*, Springer, 2016, Theorem 3.4.3, pp. 218–220.
* P. Friz and P. Zorin-Kranich, *Rough semimartingales and p-variation estimates for martingale
  transforms*, Ann. Probab. 51 (2023), 397–441, Theorem 2.1.
-/

public section

noncomputable section

open MeasureTheory Filter Finset Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m₀ : MeasurableSpace Ω}
  {μ : Measure Ω} {ℱ : Filtration ℤ m₀} {f : ℤ → Ω → E}

/-! ### The two-sided Davis jumps -/

/-- The two-sided Davis jump of `f` at time `n`: `f n ω` minus its radial retraction onto the
closed ball of radius `sup_{j < n} ‖f j ω‖` (radius zero if that supremum is infinite). -/
private def jump (f : ℤ → Ω → E) (n : ℤ) (ω : Ω) : E :=
  f n ω - radialRetraction (⨆ j < n, ‖f j ω‖ₑ).toReal (f n ω)

private theorem norm_jump_le (f : ℤ → Ω → E) (n : ℤ) (ω : Ω) : ‖jump f n ω‖ ≤ ‖f n ω‖ := by
  rw [jump, norm_sub_radialRetraction ENNReal.toReal_nonneg]
  exact max_le (sub_le_self _ ENNReal.toReal_nonneg) (norm_nonneg _)

/-- The previous running maximum plus the jump is at most the running maximum. -/
private theorem iSup_lt_add_eNorm_jump_le (f : ℤ → Ω → E) (n : ℤ) (ω : Ω) :
    (⨆ j < n, ‖f j ω‖ₑ) + ‖jump f n ω‖ₑ ≤ ⨆ j ≤ n, ‖f j ω‖ₑ := by
  rw [biSup_le_eq_sup]
  rcases eq_top_or_lt_top (⨆ j < n, ‖f j ω‖ₑ) with h | h
  · simp [h]
  rw [jump, enorm_sub_radialRetraction ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h.ne,
    add_tsub_eq_max]

/-- Telescoping the jumps over a finite window of the past. -/
private theorem iSup_le_sub_add_sum_eNorm_jump_le (f : ℤ → Ω → E) (n : ℤ) (N : ℕ) (ω : Ω) :
    (⨆ j ≤ n - N, ‖f j ω‖ₑ) + ∑ k ∈ range N, ‖jump f (n - k) ω‖ₑ ≤ ⨆ j ≤ n, ‖f j ω‖ₑ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hlt : (⨆ j ≤ n - ↑(N + 1), ‖f j ω‖ₑ) = ⨆ j < n - N, ‖f j ω‖ₑ :=
      iSup_congr fun j ↦ iSup_congr_Prop (by push_cast; omega) fun _ ↦ rfl
    rw [sum_range_succ, ← add_assoc, hlt, add_right_comm]
    exact le_trans (by gcongr; exact iSup_lt_add_eNorm_jump_le f _ ω) ih

private theorem tsum_eNorm_jump_le (f : ℤ → Ω → E) (n : ℤ) (ω : Ω) :
    ∑' k : ℕ, ‖jump f (n - k) ω‖ₑ ≤ ⨆ j ≤ n, ‖f j ω‖ₑ := by
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun N ↦ le_add_self.trans (iSup_le_sub_add_sum_eNorm_jump_le f n N ω)

/-- Along a path converging backward to `u ω`, the backward value and the jumps up to time `n`
together are at most the running maximum. -/
private theorem eNorm_add_tsum_eNorm_jump_le {u : Ω → E} {ω : Ω}
    (hu : Tendsto (fun j ↦ f j ω) atBot (𝓝 (u ω))) (n : ℤ) :
    ‖u ω‖ₑ + ∑' k : ℕ, ‖jump f (n - k) ω‖ₑ ≤ ⨆ j ≤ n, ‖f j ω‖ₑ := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  refine iSup_le fun N ↦ le_trans ?_ (iSup_le_sub_add_sum_eNorm_jump_le f n N ω)
  gcongr
  exact le_of_tendsto hu.eNorm ((eventually_le_atBot _).mono fun j hj ↦
    le_iSup₂ (f := fun j _ ↦ ‖f j ω‖ₑ) j hj)

private theorem stronglyMeasurable_jump (hf : StronglyAdapted ℱ f) (n : ℤ) :
    StronglyMeasurable[ℱ n] (jump f n) := by
  have hR : Measurable[ℱ n] fun ω ↦ (⨆ j < n, ‖f j ω‖ₑ).toReal :=
    (Measurable.iSup fun j ↦ Measurable.iSup fun hj ↦
      ((hf j).mono (ℱ.mono hj.le)).eNorm).ennreal_toReal
  have hjump : jump f n = fun ω ↦
      f n ω - min 1 ((⨆ j < n, ‖f j ω‖ₑ).toReal / ‖f n ω‖) • f n ω := by
    funext ω
    rw [jump, radialRetraction_def]
  rw [hjump]
  exact (hf n).sub (Measurable.stronglyMeasurable
    (measurable_const.min (hR.div (hf n).norm.measurable)) |>.smul (hf n))

private theorem sigmaIntegrable_jump (hf : MartingaleOnCover f ℱ μ) {i j : ℤ} (hij : i ≤ j) :
    SigmaIntegrable (ℱ i) (jump f j) μ :=
  (hf.sigmaIntegrable hij).norm.mono'
    ((stronglyMeasurable_jump hf.stronglyAdapted j).mono (ℱ.le j)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ norm_jump_le f j ω)

/-! ### The compensator -/

/-- The compensator `Aₙ = ∑_{j < n} E[‖z (j + 1)‖ | ℱ j]` of the jump norms, indexed backward
from time `n`. -/
private def compensator (f : ℤ → Ω → E) (ℱ : Filtration ℤ m₀) (μ : Measure Ω) (n : ℤ)
    (ω : Ω) : ℝ≥0∞ :=
  ∑' k : ℕ, μ⁻[fun ω ↦ ‖jump f (n - k) ω‖ₑ | ℱ (n - k - 1)] ω

private theorem compensator_mono (f : ℤ → Ω → E) {i n : ℤ} (hin : i ≤ n) (ω : Ω) :
    compensator f ℱ μ i ω ≤ compensator f ℱ μ n ω := by
  set c : ℤ → ℝ≥0∞ := fun j ↦ μ⁻[fun ω ↦ ‖jump f j ω‖ₑ | ℱ (j - 1)] ω
  have hc : compensator f ℱ μ i ω = ∑' k : ℕ, c (n - ↑(k + (n - i).toNat)) :=
    tsum_congr fun k ↦ by
      -- Reindex: the `k`-th term from time `i` is the `(k + (n - i))`-th term from time `n`.
      have hk : n - ((k + (n - i).toNat : ℕ) : ℤ) = i - k := by push_cast; omega
      rw [hk]
  rw [hc]
  exact tsum_comp_le_tsum_of_injective (add_left_injective (n - i).toNat) fun k : ℕ ↦ c (n - k)

/-- **The dual Doob inequality for the compensator**: `‖Aₙ‖ₚ ≤ p ‖Mₙ‖ₚ`. -/
private theorem eLpNorm_compensator_le [SigmaFiniteFiltration μ ℱ] (hf : StronglyAdapted ℱ f)
    (n : ℤ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (compensator f ℱ μ n) p μ ≤ p * eLpNorm (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) p μ := by
  -- Index the past of `n` by `j : ℤ`, the jump at time `j + 1` being conditioned on `ℱ j`.
  have hre (F : ℤ → ℝ≥0∞) : ∑' j, (if j < n then F j else 0) = ∑' k : ℕ, F (n - k - 1) := by
    have hinj : Function.Injective fun k : ℕ ↦ n - k - 1 := fun a b h ↦ by simpa using h
    refine (hinj.tsum_eq fun j hj ↦ ?_).symm.trans
      (tsum_congr fun k ↦ by
        have hk : n - (k : ℤ) - 1 < n := by omega
        simp [hk])
    have hjn : j < n := by
      by_contra h
      exact hj (by simp [h])
    exact ⟨(n - j - 1).toNat, by simp only; omega⟩
  set g : ℤ → Ω → ℝ≥0∞ := fun j ↦ if j < n then fun ω ↦ ‖jump f (j + 1) ω‖ₑ else 0
  have hgm (j : ℤ) : Measurable (g j) := by
    by_cases hj : j < n
    · simpa [g, hj] using ((stronglyMeasurable_jump hf (j + 1)).mono (ℱ.le _)).eNorm
    · have hg0 : g j = 0 := by simp [g, hj]
      exact hg0 ▸ measurable_zero
  have hcomp : compensator f ℱ μ n = fun ω ↦ ∑' j, μ⁻[g j | ℱ j] ω := by
    funext ω
    calc compensator f ℱ μ n ω
        = ∑' k : ℕ, (fun j ↦ μ⁻[fun ω ↦ ‖jump f (j + 1) ω‖ₑ | ℱ j] ω) (n - k - 1) :=
          tsum_congr fun k ↦ by simp only [sub_add_cancel]
      _ = _ := (hre fun j ↦ μ⁻[fun ω ↦ ‖jump f (j + 1) ω‖ₑ | ℱ j] ω).symm
      _ = _ := tsum_congr fun j ↦ by by_cases hj : j < n <;> simp [g, hj, condLExp_zero]
  rw [hcomp]
  refine (eLpNorm_tsum_condLExp_le (fun j ↦ (hgm j).aemeasurable) hp).trans ?_
  gcongr
  refine eLpNorm_mono_eNorm (Measurable.tsum hgm).aestronglyMeasurable fun ω ↦ ?_
  rw [eNorm_eq_self, eNorm_eq_self]
  calc ∑' j, g j ω = ∑' j, (if j < n then ‖jump f (j + 1) ω‖ₑ else 0) :=
        tsum_congr fun j ↦ by by_cases hj : j < n <;> simp [g, hj]
    _ = ∑' k : ℕ, ‖jump f (n - k) ω‖ₑ := by simp only [hre, sub_add_cancel]
    _ ≤ _ := tsum_eNorm_jump_le f n ω

/-! ### The variation part -/

section Construction

variable {w : ℤ → Ω → E} {u : Ω → E} {ω : Ω}

/-- The increment `z (n + 1) - wₙ` of the variation part from time `n` to time `n + 1`. -/
private def increment (f w : ℤ → Ω → E) (n : ℤ) (ω : Ω) : E :=
  jump f (n + 1) ω - w n ω

/-- The variation part at time `n`, started from the level `f (n - N)` and summed over the last `N`
increments. -/
private def approx (f w : ℤ → Ω → E) (n : ℤ) (N : ℕ) (ω : Ω) : E :=
  f (n - N) ω + ∑ k ∈ range N, increment f w (n - k - 1) ω

/-- The variation part of the two-sided Davis decomposition: the limit of `approx f w n N` as
`N → ∞`. -/
private def varPart (f w : ℤ → Ω → E) (n : ℤ) (ω : Ω) : E :=
  limUnder atTop fun N : ℕ ↦ approx f w n N ω

private theorem stronglyMeasurable_varPart [CompleteSpace E] (hf : StronglyAdapted ℱ f)
    (hw : ∀ n, StronglyMeasurable[ℱ n] (w n)) (n : ℤ) :
    StronglyMeasurable[ℱ n] (varPart f w n) := by
  refine @StronglyMeasurable.limUnder ℕ Ω E (ℱ n) _ _ atTop _ _ _ _ fun N ↦ ?_
  refine ((hf _).mono (ℱ.mono (by omega))).add (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ ?_)
  exact ((stronglyMeasurable_jump hf _).mono (ℱ.mono (by omega))).sub
    ((hw _).mono (ℱ.mono (by omega)))

/-- Along a path, the backward value and the variation series are dominated by the running
maximum and the compensator. -/
private theorem eNorm_add_tsum_eNorm_increment_le
    (hu : Tendsto (fun j ↦ f j ω) atBot (𝓝 (u ω)))
    (hw : ∀ j, ‖w j ω‖ₑ ≤ μ⁻[fun ω ↦ ‖jump f (j + 1) ω‖ₑ | ℱ j] ω) (n : ℤ) :
    ‖u ω‖ₑ + ∑' k : ℕ, ‖increment f w (n - k - 1) ω‖ₑ ≤
      (⨆ j ≤ n, ‖f j ω‖ₑ) + compensator f ℱ μ n ω := by
  calc _ ≤ ‖u ω‖ₑ + ∑' k : ℕ, (‖jump f (n - k) ω‖ₑ +
          μ⁻[fun ω ↦ ‖jump f (n - k) ω‖ₑ | ℱ (n - k - 1)] ω) := by
        gcongr with k
        refine eNorm_sub_le.trans ?_
        rw [sub_add_cancel]
        gcongr
        simpa only [sub_add_cancel] using hw (n - k - 1)
    _ = (‖u ω‖ₑ + ∑' k : ℕ, ‖jump f (n - k) ω‖ₑ) + compensator f ℱ μ n ω := by
        rw [tsum_add, add_assoc, compensator]
    _ ≤ _ := by
        gcongr
        exact eNorm_add_tsum_eNorm_jump_le hu n

/-- The paths on which the construction behaves: `f` converges backward to `u`, the running
maxima are finite, the conditional expectations of the jump norms bound `w`, and the increments
are summable. -/
private structure IsGoodPath (f w : ℤ → Ω → E) (u : Ω → E) (ℱ : Filtration ℤ m₀)
    (μ : Measure Ω) (ω : Ω) : Prop where
  tendsto : Tendsto (fun j ↦ f j ω) atBot (𝓝 (u ω))
  iSup_lt_top (n : ℤ) : (⨆ j ≤ n, ‖f j ω‖ₑ) < ∞
  eNorm_le (j : ℤ) : ‖w j ω‖ₑ ≤ μ⁻[fun ω ↦ ‖jump f (j + 1) ω‖ₑ | ℱ j] ω
  summable (n : ℤ) : Summable fun k : ℕ ↦ increment f w (n - k - 1) ω

private theorem varPart_eq (hω : IsGoodPath f w u ℱ μ ω) (n : ℤ) :
    varPart f w n ω = u ω + ∑' k : ℕ, increment f w (n - k - 1) ω := by
  rw [varPart]
  refine Tendsto.limUnder_eq ((hω.tendsto.comp ?_).add (hω.summable n).hasSum.tendsto_sum_nat)
  exact tendsto_atBot.2 fun b ↦ eventually_atTop.2 ⟨(n - b).toNat, fun N hN ↦ by omega⟩

private theorem varPart_succ_sub (hω : IsGoodPath f w u ℱ μ ω) (n : ℤ) :
    varPart f w (n + 1) ω - varPart f w n ω = increment f w n ω := by
  rw [varPart_eq hω, varPart_eq hω, (hω.summable (n + 1)).tsum_eq_zero_add]
  have hk (k : ℕ) : n + 1 - ((k + 1 : ℕ) : ℤ) - 1 = n - k - 1 := by push_cast; ring
  simp only [hk, Nat.cast_zero, sub_zero, add_sub_cancel_right]
  abel

private theorem eNorm_add_tsum_eNorm_varPart_sub_le
    (hω : IsGoodPath f w u ℱ μ ω) (n : ℤ) :
    ‖u ω‖ₑ + ∑' k : ℕ, ‖varPart f w (n - k) ω - varPart f w (n - k - 1) ω‖ₑ ≤
      (⨆ j ≤ n, ‖f j ω‖ₑ) + compensator f ℱ μ n ω := by
  refine le_trans (le_of_eq ?_) (eNorm_add_tsum_eNorm_increment_le hω.tendsto hω.eNorm_le n)
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [← varPart_succ_sub hω, sub_add_cancel]

private theorem eNorm_varPart_le (hω : IsGoodPath f w u ℱ μ ω) (n : ℤ) :
    ‖varPart f w n ω‖ₑ ≤ (⨆ j ≤ n, ‖f j ω‖ₑ) + compensator f ℱ μ n ω := by
  rw [varPart_eq hω]
  refine (eNorm_add_le _ _).trans
    (le_trans ?_ (eNorm_add_tsum_eNorm_increment_le hω.tendsto hω.eNorm_le n))
  gcongr
  exact eNorm_tsum_le_tsum_eNorm

/-- Along a good path, the running maximum of `f - h` up to time `n` and the jump majorant are at
most `2 Mₙ + Aₙ`. -/
private theorem max_iSup_eNorm_sub_varPart_le (hω : IsGoodPath f w u ℱ μ ω)
    (n : ℤ) :
    max (⨆ j ≤ n, ‖f j ω - varPart f w j ω‖ₑ) (2 * ⨆ j < n, ‖f j ω‖ₑ) ≤
      2 * (⨆ j ≤ n, ‖f j ω‖ₑ) + compensator f ℱ μ n ω := by
  refine max_le (iSup₂_le fun j hj ↦ ?_) (le_add_right ?_)
  · calc ‖f j ω - varPart f w j ω‖ₑ ≤ ‖f j ω‖ₑ + ‖varPart f w j ω‖ₑ := eNorm_sub_le
      _ ≤ (⨆ i ≤ n, ‖f i ω‖ₑ) + ((⨆ i ≤ n, ‖f i ω‖ₑ) + compensator f ℱ μ n ω) := by
          gcongr
          · exact le_iSup₂ (f := fun i _ ↦ ‖f i ω‖ₑ) j hj
          · exact (eNorm_varPart_le hω j).trans (add_le_add
              (biSup_mono fun i (hi : i ≤ j) ↦ hi.trans hj) (compensator_mono f hj ω))
      _ = _ := by rw [← add_assoc, two_mul]
  · exact mul_le_mul_right (biSup_mono fun i (hi : i < n) ↦ hi.le) 2

private theorem tendsto_varPart (hω : IsGoodPath f w u ℱ μ ω) :
    Tendsto (fun n ↦ varPart f w n ω) atBot (𝓝 (u ω)) := by
  have hN : Tendsto (fun n : ℤ ↦ (-n).toNat) atBot atTop :=
    tendsto_atTop.2 fun b ↦ eventually_atBot.2 ⟨-b, fun n hn ↦ by omega⟩
  have hT : Tendsto (fun n : ℤ ↦ ∑' k : ℕ, increment f w (n - k - 1) ω) atBot (𝓝 0) := by
    refine ((tendsto_sum_nat_add fun k ↦ increment f w (-k - 1) ω).comp hN).congr' ?_
    filter_upwards [eventually_le_atBot 0] with n hn
    refine tsum_congr fun k ↦ congrArg (increment f w · ω) ?_
    dsimp only
    push_cast
    omega
  have hlim := (tendsto_const_nhds (x := u ω)).add hT
  rw [add_zero] at hlim
  exact hlim.congr fun n ↦ (varPart_eq hω n).symm


/-! ### Almost everywhere properties -/

variable [CompleteSpace E] [SigmaFiniteFiltration μ ℱ]

private theorem ae_isGoodPath (hf : StronglyAdapted ℱ f)
    (hu : ∀ᵐ ω ∂μ, Tendsto (fun j ↦ f j ω) atBot (𝓝 (u ω))) {p₀ : ℝ≥0∞} (hp₀ : 1 ≤ p₀)
    (hp₀_top : p₀ ≠ ∞) (hM : ∀ n, eLpNorm (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) p₀ μ ≠ ∞)
    (hw : ∀ n, IsRelativeCondExp (ℱ.le n) μ (jump f (n + 1)) (w n)) :
    ∀ᵐ ω ∂μ, IsGoodPath f w u ℱ μ ω := by
  have hp0 : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀).ne'
  have hMfin : ∀ᵐ ω ∂μ, ∀ n, (⨆ j ≤ n, ‖f j ω‖ₑ) < ∞ :=
    ae_all_iff.2 fun n ↦ ae_lt_top_of_eLpNorm_ne_top hp0 (hM n)
  have hAfin : ∀ᵐ ω ∂μ, ∀ n, compensator f ℱ μ n ω < ∞ := ae_all_iff.2 fun n ↦
    ae_lt_top_of_eLpNorm_ne_top hp0 (ne_top_of_le_ne_top (ENNReal.mul_ne_top hp₀_top (hM n))
      (eLpNorm_compensator_le hf n hp₀))
  have hwle : ∀ᵐ ω ∂μ, ∀ j, ‖w j ω‖ₑ ≤ μ⁻[fun ω ↦ ‖jump f (j + 1) ω‖ₑ | ℱ j] ω :=
    ae_all_iff.2 fun j ↦ by
      simpa only [ENNReal.rpow_one] using (hw j).ae_eNorm_rpow_le_condLExp
        ((stronglyMeasurable_jump hf (j + 1)).mono (ℱ.le _)).aestronglyMeasurable le_rfl
  filter_upwards [hu, hMfin, hAfin, hwle] with ω hu hM hA hw
  refine ⟨hu, hM, hw, fun n ↦ Summable.of_nnNorm (tsum_eNorm_ne_top_iff_summable_nnNorm.1 ?_)⟩
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(hM n).ne, (hA n).ne⟩)
    (le_add_self.trans (eNorm_add_tsum_eNorm_increment_le hu hw n))

omit [CompleteSpace E] in
/-- An `Lᵖ` bound for functions dominated by `c Mₙ + Aₙ`, by the dual Doob inequality for the
compensator. -/
private theorem eLpNorm_le_of_ae_le_mul_add (hf : StronglyAdapted ℱ f) {F : Ω → ℝ≥0∞}
    (hF : AEMeasurable F μ) (c : ℝ≥0∞) (n : ℤ)
    (hle : ∀ᵐ ω ∂μ, F ω ≤ c * (⨆ j ≤ n, ‖f j ω‖ₑ) + compensator f ℱ μ n ω) {p : ℝ≥0∞}
    (hp : 1 ≤ p) : eLpNorm F p μ ≤ (c + p) * eLpNorm (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) p μ := by
  have hMm : AEMeasurable (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) μ :=
    ((StronglyAdapted.measurable_biSup_eNorm hf n).mono (ℱ.le n) le_rfl).aemeasurable
  calc eLpNorm F p μ
      ≤ eLpNorm (fun ω ↦ c * (⨆ j ≤ n, ‖f j ω‖ₑ) + compensator f ℱ μ n ω) p μ :=
        eLpNorm_mono_eNorm_ae hF.aestronglyMeasurable (by simpa only [eNorm_eq_self] using hle)
    _ ≤ eLpNorm (fun ω ↦ c * (⨆ j ≤ n, ‖f j ω‖ₑ)) p μ + eLpNorm (compensator f ℱ μ n) p μ :=
        eLpNorm_add_le hp
    _ ≤ c * eLpNorm (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) p μ +
        p * eLpNorm (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) p μ := by
        rw [eLpNorm_const_mul_ennreal hMm.aestronglyMeasurable]
        gcongr
        exact eLpNorm_compensator_le hf n hp
    _ = _ := (add_mul _ _ _).symm

private theorem martingaleOnCover_varPart (hf : MartingaleOnCover f ℱ μ)
    (hwm : ∀ n, StronglyMeasurable[ℱ n] (w n))
    (hw : ∀ n, IsRelativeCondExp (ℱ.le n) μ (jump f (n + 1)) (w n))
    (hgood : ∀ᵐ ω ∂μ, IsGoodPath f w u ℱ μ ω) {p₀ : ℝ≥0∞} (hp₀ : 1 ≤ p₀)
    (hmem : ∀ n, MemLp (varPart f w n) p₀ μ) : MartingaleOnCover (varPart f w) ℱ μ := by
  refine MartingaleOnCover.of_succ_sub (stronglyMeasurable_varPart hf.stronglyAdapted hwm)
    (fun i j _ ↦ (hmem j).sigmaIntegrable (ℱ.le i) hp₀) fun i ↦ ?_
  rw [Order.succ_eq_add_one]
  have h0 := (hw i).sub ((hw i).sigmaIntegrable.isRelativeCondExp_self (hw i).aestronglyMeasurable)
    (sigmaIntegrable_jump hf (by omega : i ≤ i + 1)) (hw i).sigmaIntegrable
  rw [sub_self] at h0
  refine h0.congr_left (hgood.mono fun ω hω ↦ ?_)
  rw [Pi.sub_apply, Pi.sub_apply, varPart_succ_sub hω i, increment]

/-- The jumps of `f - h` are bounded by twice the running maximum of `f`. -/
private theorem ae_eNorm_sub_varPart_succ_sub_le (hf : MartingaleOnCover f ℱ μ)
    (hw : ∀ n, IsRelativeCondExp (ℱ.le n) μ (jump f (n + 1)) (w n))
    (hgood : ∀ᵐ ω ∂μ, IsGoodPath f w u ℱ μ ω) (n : ℤ) :
    ∀ᵐ ω ∂μ, ‖(f (n + 1) ω - varPart f w (n + 1) ω) - (f n ω - varPart f w n ω)‖ₑ ≤
      2 * ⨆ j ≤ n, ‖f j ω‖ₑ := by
  set M : Ω → ℝ≥0∞ := fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ
  -- `y` is the level `f (n + 1)` truncated to the ball of radius `M`.
  set y : Ω → E := fun ω ↦ f (n + 1) ω - jump f (n + 1) ω
  have hle : n ≤ n + 1 := by omega
  have hy (ω : Ω) : ‖y ω‖ₑ ≤ M ω := by
    simp only [y, jump, sub_sub_cancel]
    rw [enorm_radialRetraction ENNReal.toReal_nonneg]
    exact (min_le_right _ _).trans (ENNReal.ofReal_toReal_le.trans_eq
      (iSup_congr fun j ↦ iSup_congr_Prop Int.lt_add_one_iff fun _ ↦ rfl))
  have hy_meas : AEStronglyMeasurable y μ := (((hf.stronglyAdapted (n + 1)).sub
    (stronglyMeasurable_jump hf.stronglyAdapted (n + 1))).mono (ℱ.le _)).aestronglyMeasurable
  -- `f n - w n` is a relative conditional expectation of `y`, hence bounded by `M`.
  have hcond : IsRelativeCondExp (ℱ.le n) μ y (f n - w n) :=
    (hf.isRelativeCondExp hle).sub (hw n) (hf.sigmaIntegrable hle) (sigmaIntegrable_jump hf hle)
  have hE : ∀ᵐ ω ∂μ, ‖f n ω - w n ω‖ₑ ≤ M ω := by
    filter_upwards [hcond.ae_eNorm_rpow_le_condLExp hy_meas le_rfl,
      condLExp_mono (mΩ := ℱ n) (P := μ) (ae_of_all μ hy)] with ω h1 h2
    rw [condLExp_eq_self (ℱ.le n) μ
      (StronglyAdapted.measurable_biSup_eNorm hf.stronglyAdapted n)] at h2
    simp only [ENNReal.rpow_one, Pi.sub_apply] at h1
    exact h1.trans h2
  filter_upwards [hE, hgood] with ω hEω hω
  have hd : (f (n + 1) ω - varPart f w (n + 1) ω) - (f n ω - varPart f w n ω) =
      y ω - (f n ω - w n ω) := by
    rw [sub_sub_sub_comm, varPart_succ_sub hω, increment]
    simp only [y]
    abel
  rw [hd, two_mul]
  exact eNorm_sub_le.trans (add_le_add (hy ω) hEω)

omit [SigmaFiniteFiltration μ ℱ] in
/-- A step at which `f` does not move is a step at which the variation part does not move. -/
private theorem varPart_succ_ae_eq (hw : ∀ n, IsRelativeCondExp (ℱ.le n) μ (jump f (n + 1)) (w n))
    (hgood : ∀ᵐ ω ∂μ, IsGoodPath f w u ℱ μ ω) {n : ℤ} (h : f (n + 1) =ᵐ[μ] f n) :
    varPart f w (n + 1) =ᵐ[μ] varPart f w n := by
  have hz : jump f (n + 1) =ᵐ[μ] 0 := by
    filter_upwards [h, hgood] with ω hω hgω
    rw [Pi.zero_apply, jump, sub_eq_zero, radialRetraction_of_norm_le]
    have hlt : (⨆ j < n + 1, ‖f j ω‖ₑ) = ⨆ j ≤ n, ‖f j ω‖ₑ :=
      iSup_congr fun j ↦ iSup_congr_Prop Int.lt_add_one_iff fun _ ↦ rfl
    rw [hω, hlt, ← toReal_eNorm]
    exact ENNReal.toReal_mono (hgω.iSup_lt_top n).ne (le_iSup₂ (f := fun j _ ↦ ‖f j ω‖ₑ) n le_rfl)
  have hw0 : w n =ᵐ[μ] 0 :=
    ((hw n).congr_left hz).ae_eq isRelativeCondExp_zero (integrable_zero Ω E μ).sigmaIntegrable
  filter_upwards [hgood, hz, hw0] with ω hω h1 h2
  have hinc := varPart_succ_sub hω n
  rw [increment, h1, h2, Pi.zero_apply, sub_zero] at hinc
  exact sub_eq_zero.1 hinc

end Construction

/-! ### The decomposition -/

/-- **The two-sided Davis decomposition.** Let `f` be a martingale on a cover indexed by `ℤ` on a
filtration with σ-finite levels, converging almost everywhere to `u` as `n → -∞`, and suppose
that for one exponent `1 ≤ p₀ < ∞` every running maximum `Mₙ = ⨆ j ≤ n, ‖f j‖ₑ` has finite
`Lᵖ⁰` seminorm. Then `f = g + h` for two martingales on a cover `g` and `h` for the same
filtration such that:

* a step at which `f` does not move almost everywhere is a step at which `g` and `h` do not move;
* almost everywhere `g n → 0` and `h n → u` as `n → -∞`;
* the jumps of `g` are predictably bounded: `‖g (n + 1) - g n‖ₑ ≤ 2 Mₙ` almost everywhere, where
  `Mₙ` is `ℱ n`-measurable by `MeasureTheory.StronglyAdapted.measurable_biSup_eNorm`;
* for every `1 ≤ p`, the variation of `h` up to time `n`, including its backward value `u`, has
  `Lᵖ` seminorm at most `(p + 1) ‖Mₙ‖ₚ`;
* for every `1 ≤ p`, the larger of the running maximum of `g` up to time `n` and of the jump
  majorant `2 ⨆ j < n, ‖f j‖ₑ` has `Lᵖ` seminorm at most `(p + 2) ‖Mₙ‖ₚ`.

The past of time `n` is indexed by `k : ℕ` through `j = n - k`. -/
theorem MartingaleOnCover.exists_davis_decomposition [CompleteSpace E] [SigmaFiniteFiltration μ ℱ]
    (hf : MartingaleOnCover f ℱ μ) {u : Ω → E}
    (hu : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atBot (𝓝 (u ω))) {p₀ : ℝ≥0∞} (hp₀ : 1 ≤ p₀)
    (hp₀_top : p₀ ≠ ∞) (hM : ∀ n, eLpNorm (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) p₀ μ ≠ ∞) :
    ∃ g h : ℤ → Ω → E, MartingaleOnCover g ℱ μ ∧ MartingaleOnCover h ℱ μ ∧ g + h = f ∧
      (∀ n, f (n + 1) =ᵐ[μ] f n → g (n + 1) =ᵐ[μ] g n ∧ h (n + 1) =ᵐ[μ] h n) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ g n ω) atBot (𝓝 0) ∧ Tendsto (fun n ↦ h n ω) atBot (𝓝 (u ω))) ∧
      (∀ n, ∀ᵐ ω ∂μ, ‖g (n + 1) ω - g n ω‖ₑ ≤ 2 * ⨆ j ≤ n, ‖f j ω‖ₑ) ∧
      ∀ n {p : ℝ≥0∞}, 1 ≤ p →
        eLpNorm (fun ω ↦ ‖u ω‖ₑ + ∑' k : ℕ, ‖h (n - k) ω - h (n - k - 1) ω‖ₑ) p μ ≤
            (p + 1) * eLpNorm (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) p μ ∧
          eLpNorm (fun ω ↦ max (⨆ j ≤ n, ‖g j ω‖ₑ) (2 * ⨆ j < n, ‖f j ω‖ₑ)) p μ ≤
            (p + 2) * eLpNorm (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) p μ := by
  -- Choose strongly measurable relative conditional expectations of the jumps.
  have hex (n : ℤ) : ∃ w : Ω → E, StronglyMeasurable[ℱ n] w ∧
      IsRelativeCondExp (ℱ.le n) μ (jump f (n + 1)) w := by
    obtain ⟨w, hw⟩ :=
      (sigmaIntegrable_jump hf (by omega : n ≤ n + 1)).exists_isRelativeCondExp (ℱ.le n)
    exact ⟨_, hw.aestronglyMeasurable.stronglyMeasurable_mk,
      hw.congr_right hw.aestronglyMeasurable.ae_eq_mk⟩
  choose w hwm hw using hex
  have hfa := hf.stronglyAdapted
  have hgood := ae_isGoodPath hfa hu hp₀ hp₀_top hM hw
  have hV (n : ℤ) : StronglyMeasurable (varPart f w n) :=
    (stronglyMeasurable_varPart hfa hwm n).mono (ℱ.le n)
  have hu_meas : AEStronglyMeasurable u μ := aestronglyMeasurable_of_tendsto_ae atBot
    (fun j ↦ ((hfa j).mono (ℱ.le j)).aestronglyMeasurable) hu
  have hmem (n : ℤ) : MemLp (varPart f w n) p₀ μ := by
    rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp₀).ne',
      ← eLpNorm_eNorm _ (hV n).aestronglyMeasurable]
    refine (eLpNorm_le_of_ae_le_mul_add hfa (hV n).eNorm.aemeasurable 1 n
      (hgood.mono fun ω hω ↦ ?_) hp₀).trans_lt ?_
    · simpa only [one_mul] using eNorm_varPart_le hω n
    · exact ENNReal.mul_lt_top (by finiteness) (hM n).lt_top
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (f - varPart f w) n ω) atBot (𝓝 0) ∧
      Tendsto (fun n ↦ varPart f w n ω) atBot (𝓝 (u ω)) := hgood.mono fun ω hω ↦ by
    refine ⟨?_, tendsto_varPart hω⟩
    simpa only [Pi.sub_apply, sub_self] using hω.tendsto.sub (tendsto_varPart hω)
  have hfV (j : ℤ) : StronglyMeasurable (f j) := (hfa j).mono (ℱ.le j)
  refine ⟨f - varPart f w, varPart f w,
    hf.sub (martingaleOnCover_varPart hf hwm hw hgood hp₀ hmem),
    martingaleOnCover_varPart hf hwm hw hgood hp₀ hmem, sub_add_cancel _ _,
    fun n hn ↦ ⟨hn.sub (varPart_succ_ae_eq hw hgood hn), varPart_succ_ae_eq hw hgood hn⟩,
    hlim, ae_eNorm_sub_varPart_succ_sub_le hf hw hgood, fun n p hp ↦ ⟨?_, ?_⟩⟩
  · rw [add_comm p]
    refine eLpNorm_le_of_ae_le_mul_add hfa ?_ 1 n
      (hgood.mono fun ω hω ↦ by
        simpa only [one_mul] using eNorm_add_tsum_eNorm_varPart_sub_le hω n) hp
    exact hu_meas.eNorm.add (Measurable.tsum fun k ↦ ((hV _).sub (hV _)).eNorm).aemeasurable
  · rw [add_comm p]
    refine eLpNorm_le_of_ae_le_mul_add hfa ?_ 2 n
      (hgood.mono fun ω hω ↦ max_iSup_eNorm_sub_varPart_le hω n) hp
    exact (Measurable.max (Measurable.iSup fun j ↦ Measurable.iSup fun _ ↦
      ((hfV j).sub (hV j)).eNorm) (measurable_const.mul
      (Measurable.iSup fun j ↦ Measurable.iSup fun _ ↦ (hfV j).eNorm))).aemeasurable

/-! ### Finite windows -/

section Window

variable {a b : ℤ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A process that is almost everywhere constant up to time `a` and from time `b` on agrees, on
a common set of full measure, with its values at the times clamped to `[a, b]`. -/
private theorem ae_eq_clamp (hab : a ≤ b) (ha : ∀ j ≤ a, f j =ᵐ[μ] f a)
    (hb : ∀ j, b ≤ j → f j =ᵐ[μ] f b) : ∀ᵐ ω ∂μ, ∀ j, f j ω = f (max a (min j b)) ω := by
  rw [ae_all_iff]
  intro j
  rcases le_or_gt j a with hja | haj
  · rw [max_eq_left (min_le_of_left_le hja)]
    exact ha j hja
  rcases le_or_gt b j with hbj | hjb
  · rw [min_eq_right hbj, max_eq_right hab]
    exact hb j hbj
  · rw [min_eq_left hjb.le, max_eq_right haj.le]
    exact Eventually.of_forall fun _ ↦ rfl

omit [NormedSpace ℝ E] in
/-- Along a path that agrees with its values at the times clamped to `[a, b]`, the running
maximum up to a time `n ≥ a` is the maximum over `[a, min n b]`, and so at most the maximum over
`[a, n]` and at most the maximum over `[a, b]`. -/
private theorem iSup_le_eNorm_le_of_clamp {ω : Ω}
    (hω : ∀ j, f j ω = f (max a (min j b)) ω) {n c : ℤ} (hac : a ≤ c) (hc : min n b ≤ c) :
    ⨆ j ≤ n, ‖f j ω‖ₑ ≤ ⨆ j ∈ Icc a c, ‖f j ω‖ₑ :=
  iSup₂_le fun j hj ↦ (hω j).symm ▸ le_iSup₂ (f := fun j (_ : j ∈ Icc a c) ↦ ‖f j ω‖ₑ)
    (max a (min j b)) (mem_Icc.2 ⟨le_max_left _ _, by omega⟩)

omit [NormedSpace ℝ E] in
/-- Along a path that agrees with its values at the times clamped to `[a, b]`, the running maximum
up to time `b` is the maximum over `[a, b]`. -/
private theorem iSup_le_eNorm_eq_of_clamp (hab : a ≤ b) {ω : Ω}
    (hω : ∀ j, f j ω = f (max a (min j b)) ω) :
    ⨆ j ≤ b, ‖f j ω‖ₑ = ⨆ j ∈ Icc a b, ‖f j ω‖ₑ :=
  le_antisymm (iSup_le_eNorm_le_of_clamp hω hab (min_le_right _ _))
    (biSup_mono fun _ hj ↦ (mem_Icc.1 hj).2)

omit [NormedSpace ℝ E] in
/-- A path that agrees with its values at the times clamped to `[a, b]` tends to `f a` backward. -/
private theorem tendsto_atBot_of_clamp {ω : Ω} (hω : ∀ j, f j ω = f (max a (min j b)) ω) :
    Tendsto (fun n ↦ f n ω) atBot (𝓝 (f a ω)) :=
  tendsto_const_nhds.congr' (eventually_atBot.2 ⟨a, fun n hn ↦ by
    simp only [hω n, max_eq_left (min_le_of_left_le hn)]⟩)

omit [NormedSpace ℝ E] in
/-- A process that does not move before time `a` and tends to `0` backward vanishes up to time
`a`. -/
private theorem ae_forall_le_eq_zero {g : ℤ → Ω → E}
    (hmove : ∀ n < a, g (n + 1) =ᵐ[μ] g n)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ g n ω) atBot (𝓝 0)) :
    ∀ᵐ ω ∂μ, ∀ j ≤ a, g j ω = 0 := by
  have hmove' (n : ℤ) : ∀ᵐ ω ∂μ, n < a → g (n + 1) ω = g n ω := by
    by_cases hn : n < a
    · exact (hmove n hn).mono fun ω hω _ ↦ hω
    · exact Eventually.of_forall fun ω h ↦ absurd h hn
  filter_upwards [ae_all_iff.2 hmove', hlim] with ω hω hlimω
  have hconst (j : ℤ) (hj : j ≤ a) : g j ω = g a ω :=
    Pred.rec (P := fun n _ ↦ g n ω = g a ω) rfl (fun n hn ih ↦ by
      rw [Order.pred_eq_sub_one, ← ih, ← hω (n - 1) (by omega), sub_add_cancel]) hj
  have h0 : g a ω = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr'
    (eventually_atBot.2 ⟨a, fun n hn ↦ (hconst n hn).symm⟩)) hlimω
  exact fun j hj ↦ (hconst j hj).trans h0

/-- A martingale on a cover that vanishes almost everywhere up to time `a` has a version, again a
martingale on a cover, that vanishes identically up to time `a`. -/
private theorem MartingaleOnCover.exists_eq_zero_of_le {g₀ : ℤ → Ω → E}
    (hg₀ : MartingaleOnCover g₀ ℱ μ) (h : ∀ᵐ ω ∂μ, ∀ j ≤ a, g₀ j ω = 0) :
    ∃ g : ℤ → Ω → E, MartingaleOnCover g ℱ μ ∧ (∀ j ≤ a, g j = 0) ∧
      ∀ᵐ ω ∂μ, ∀ j, g j ω = g₀ j ω := by
  set g : ℤ → Ω → E := fun j ↦ if j ≤ a then 0 else g₀ j
  have hgg₀ : ∀ᵐ ω ∂μ, ∀ j, g j ω = g₀ j ω := h.mono fun ω hω j ↦ by
    by_cases hj : j ≤ a <;> simp [g, hj, hω j]
  refine ⟨g, hg₀.congr (fun j ↦ ?_) fun j ↦ hgg₀.mono fun ω hω ↦ (hω j).symm,
    fun j hj ↦ by simp [g, hj], hgg₀⟩
  by_cases hj : j ≤ a
  · simpa only [g, hj, ite_true] using stronglyMeasurable_zero
  · simpa only [g, hj, ite_false] using hg₀.stronglyAdapted j

/-- A finite sum over the window `(a, b]` is part of the sum over all times `b - k`, `k : ℕ`. -/
private theorem sum_Ioc_le_tsum_sub (hab : a ≤ b) (F : ℤ → ℝ≥0∞) :
    ∑ j ∈ Ioc a b, F j ≤ ∑' k : ℕ, F (b - k) := by
  rw [show Ioc a b = Ioc (b - ((b - a).toNat : ℕ)) b by rw [Int.toNat_of_nonneg (by omega),
    sub_sub_cancel], sum_Ioc_sub_eq_sum_range]
  exact sum_le_tsum _

omit [NormedSpace ℝ E] in
/-- Twice the maximum of `‖f i‖` over `a ≤ i < j`: the predictable majorant of the jumps of the
good part of the Davis decomposition of a window starting at `a`. -/
private def windowMajorant (f : ℤ → Ω → E) (a j : ℤ) (ω : Ω) : ℝ≥0 :=
  2 * (Icc a (j - 1)).sup fun i ↦ ‖f i ω‖₊

omit [NormedSpace ℝ E] in
private theorem coe_windowMajorant (j : ℤ) (ω : Ω) :
    (windowMajorant f a j ω : ℝ≥0∞) = 2 * ⨆ i ∈ Icc a (j - 1), ‖f i ω‖ₑ := by
  simp [windowMajorant, ENNReal.coe_finset_sup, Finset.sup_eq_iSup, eNorm_eq_nnNorm]

omit [NormedSpace ℝ E] in
private theorem stronglyMeasurable_windowMajorant (hf : StronglyAdapted ℱ f) (j : ℤ) :
    StronglyMeasurable[ℱ (j - 1)] (windowMajorant f a j) := by
  refine Measurable.stronglyMeasurable (Measurable.const_mul ?_ 2)
  have hsup : (fun ω ↦ (Icc a (j - 1)).sup fun i ↦ ‖f i ω‖₊) =
      (Icc a (j - 1)).sup fun i ω ↦ ‖f i ω‖₊ := by
    ext ω
    rw [Finset.sup_apply]
  rw [hsup]
  exact Finset.sup_induction (p := fun F : Ω → ℝ≥0 ↦ Measurable[ℱ (j - 1)] F) measurable_const
    (fun _ h₁ _ h₂ ↦ h₁.sup h₂) fun i hi ↦ ((hf i).mono (ℱ.mono (mem_Icc.1 hi).2)).nnNorm.measurable

/-- **The Davis decomposition of a finite window.** Let `f` be a martingale on a cover indexed by
`ℤ` on a filtration with σ-finite levels, which is almost everywhere constant up to time `a` and
from time `b ≥ a` on, and suppose that for one exponent `1 ≤ p₀ < ∞` the maximum
`M = max_{a ≤ j ≤ b} ‖f j‖` has finite `Lᵖ⁰` seminorm. Then `f = g + h` for two martingales on a
cover `g` and `h` for the same filtration such that:

* `g j = 0` for `j ≤ a`, so that `h j = f j` for `j ≤ a`;
* the jumps of `g` in the window have a predictable majorant: for `a < j ≤ b`,
  `‖g j - g (j - 1)‖ₑ ≤ w j` almost everywhere, where `w j = 2 max_{a ≤ i < j} ‖f i‖` is
  `ℱ (j - 1)`-measurable;
* for every `1 ≤ p`, the variation of `h` in the window, including the starting value `f a`, has
  `Lᵖ` seminorm at most `(p + 1) ‖M‖ₚ`;
* for every `1 ≤ p`, the larger of the maximum of `‖g‖` over the window and the maximum of the
  majorants `w j`, `a < j ≤ b`, has `Lᵖ` seminorm at most `(p + 2) ‖M‖ₚ`.

This is `TauCeti.MartingaleOnCover.exists_davis_decomposition` restricted to the window `[a, b]`,
with the majorant of the jumps of `g` real-valued. -/
theorem MartingaleOnCover.exists_davis_decomposition_Icc [CompleteSpace E]
    [SigmaFiniteFiltration μ ℱ] (hf : MartingaleOnCover f ℱ μ) (hab : a ≤ b)
    (ha : ∀ j ≤ a, f j =ᵐ[μ] f a) (hb : ∀ j, b ≤ j → f j =ᵐ[μ] f b) {p₀ : ℝ≥0∞} (hp₀ : 1 ≤ p₀)
    (hp₀_top : p₀ ≠ ∞) (hM : eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖f j ω‖ₑ) p₀ μ ≠ ∞) :
    ∃ (g h : ℤ → Ω → E) (w : ℤ → Ω → ℝ≥0), MartingaleOnCover g ℱ μ ∧
      MartingaleOnCover h ℱ μ ∧ g + h = f ∧ (∀ j ≤ a, g j = 0) ∧
      (∀ j, StronglyMeasurable[ℱ (j - 1)] (w j)) ∧
      (∀ j ∈ Ioc a b, ∀ᵐ ω ∂μ, ‖g j ω - g (j - 1) ω‖ₑ ≤ w j ω) ∧
      ∀ {p : ℝ≥0∞}, 1 ≤ p →
        eLpNorm (fun ω ↦ ‖f a ω‖ₑ + ∑ j ∈ Ioc a b, ‖h j ω - h (j - 1) ω‖ₑ) p μ ≤
            (p + 1) * eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖f j ω‖ₑ) p μ ∧
          eLpNorm (fun ω ↦ max (⨆ j ∈ Icc a b, ‖g j ω‖ₑ) (⨆ j ∈ Ioc a b, (w j ω : ℝ≥0∞))) p μ ≤
            (p + 2) * eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖f j ω‖ₑ) p μ := by
  have hfa := hf.stronglyAdapted
  have hclamp := ae_eq_clamp hab ha hb
  -- The backward limit is `f a`, and every running maximum is dominated by `M`.
  have hu := hclamp.mono fun ω hω ↦ tendsto_atBot_of_clamp hω
  have hMn (n : ℤ) : eLpNorm (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) p₀ μ ≠ ∞ :=
    ((eLpNorm_mono_eNorm_ae ((hfa.measurable_biSup_eNorm n).mono (ℱ.le n)
      le_rfl).aestronglyMeasurable (hclamp.mono fun ω hω ↦ by
        simpa only [eNorm_eq_self] using iSup_le_eNorm_le_of_clamp hω hab
          (min_le_right n b))).trans_lt hM.lt_top).ne
  have hMeq (p : ℝ≥0∞) : eLpNorm (fun ω ↦ ⨆ j ≤ b, ‖f j ω‖ₑ) p μ =
      eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖f j ω‖ₑ) p μ :=
    eLpNorm_congr_ae (hclamp.mono fun ω hω ↦ iSup_le_eNorm_eq_of_clamp hab hω)
  obtain ⟨g₀, h₀, hg₀, -, hgh₀, hstep, hlim, hjump, hbd⟩ :=
    hf.exists_davis_decomposition hu hp₀ hp₀_top hMn
  -- `g` is `g₀`, which vanishes almost everywhere up to time `a`, set to zero there.
  obtain ⟨g, hg, hga, hgg₀⟩ := hg₀.exists_eq_zero_of_le (ae_forall_le_eq_zero
    (fun n hn ↦ (hstep n ((ha (n + 1) (by omega)).trans (ha n hn.le).symm)).1)
    (hlim.mono fun _ h ↦ h.1))
  have hh : MartingaleOnCover (f - g) ℱ μ := hf.sub hg
  have hhm (j : ℤ) : StronglyMeasurable ((f - g) j) := (hh.stronglyAdapted j).mono (ℱ.le j)
  refine ⟨g, f - g, windowMajorant f a, hg, hh, add_sub_cancel g f, hga,
    stronglyMeasurable_windowMajorant hfa, fun j hj ↦ ?_, fun {p} hp ↦ ⟨?_, ?_⟩⟩
  · -- The jump bound of the decomposition, with the running maximum taken from time `a`.
    filter_upwards [hjump (j - 1), hgg₀, hclamp] with ω hω hgω hcl
    rw [sub_add_cancel] at hω
    rw [hgω, hgω, coe_windowMajorant]
    exact hω.trans (mul_le_mul_right (iSup_le_eNorm_le_of_clamp hcl
      (by have := (mem_Ioc.1 hj).1; omega) (min_le_left _ _)) 2)
  · -- The variation in the window is part of the variation of the decomposition.
    refine le_trans (eLpNorm_mono_eNorm_ae ((hfa a).mono (ℱ.le a) |>.eNorm.add
      (Finset.measurable_sum _ fun j _ ↦ ((hhm j).sub (hhm (j - 1))).eNorm)).aestronglyMeasurable
      (hgg₀.mono fun ω hω ↦ ?_)) ((hbd b hp).1.trans_eq (by rw [hMeq]))
    have hhω (j : ℤ) : (f - g) j ω = h₀ j ω := by simp [← sub_eq_of_eq_add' hgh₀.symm, hω]
    simp only [eNorm_eq_self, hhω]
    gcongr
    exact sum_Ioc_le_tsum_sub hab _
  · -- The maxima over the window are at most those of the decomposition.
    refine le_trans (eLpNorm_mono_eNorm_ae ((Measurable.iSup fun j ↦ Measurable.iSup fun _ ↦
      ((hg.stronglyAdapted j).mono (ℱ.le j)).eNorm).max (Measurable.iSup fun j ↦
        Measurable.iSup fun _ ↦ measurable_coe_nnreal_ennreal.comp
          ((stronglyMeasurable_windowMajorant hfa j).measurable.mono (ℱ.le _) le_rfl))
      ).aestronglyMeasurable (hgg₀.mono fun ω hω ↦ ?_)) ((hbd b hp).2.trans_eq (by rw [hMeq]))
    simp only [eNorm_eq_self]
    refine max_le_max (iSup₂_le fun j hj ↦ ?_) (iSup₂_le fun j hj ↦ ?_)
    · rw [hω j]
      exact le_iSup₂ (f := fun j (_ : j ≤ b) ↦ ‖g₀ j ω‖ₑ) j (mem_Icc.1 hj).2
    · rw [coe_windowMajorant]
      exact mul_le_mul_right (biSup_mono fun i hi ↦ by
        have := (mem_Ioc.1 hj).2; have := (mem_Icc.1 hi).2; omega) 2

end Window

end TauCeti
