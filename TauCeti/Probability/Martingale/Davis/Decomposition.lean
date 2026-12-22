/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Centering
public import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.MeasureTheory.Function.ConditionalLExpectation
import TauCeti.MeasureTheory.Order.Lattice
import TauCeti.Probability.Process.Adapted
import TauCeti.Probability.Martingale.MaximalInequality.DualDoob

/-!
# The Davis decomposition of a Banach-valued martingale

Let `f` be a martingale indexed by `ℕ` with values in a real Banach space, and write
`Mₙ = max_{j ≤ n} ‖f j‖` for its running maximum. The **Davis decomposition** splits
`f = g + h` into two martingales on the same filtration such that

* the jumps of `g` are bounded by a predictable majorant: `‖g (n + 1) - g n‖ ≤ 2 Mₙ` almost
  everywhere, where `Mₙ` is `ℱ n`-measurable;
* `h` has controlled variation: for every `1 ≤ p`,
  `‖ ‖h 0‖ + ∑_{i < n} ‖h (i + 1) - h i‖ ‖ₚ ≤ (p + 1) ‖Mₙ‖ₚ`;
* the running maxima of `g` and of the majorant are controlled as well:
  `‖ max (max_{j ≤ n} ‖g j‖) (2 M_{n-1}) ‖ₚ ≤ (p + 2) ‖Mₙ‖ₚ`.

The construction truncates the levels rather than the increments. Let `yₙ` be the radial retraction
of `f n` onto the closed ball of radius `max_{j < n} ‖f j‖` (radius zero for `n = 0`) and let
`zₙ = f n - yₙ` be the **Davis jump** (`TauCeti.davisJump`). Then `‖zₙ‖` is exactly the increase
of the running maximum at time `n`, so `∑_{j ≤ n} ‖zⱼ‖ = Mₙ`. The variation part `h`
(`TauCeti.davisVariationPart`) is the martingale part, in the sense of Doob's decomposition
`MeasureTheory.martingalePart`, of the cumulative jumps: `h 0 = f 0` and
`h (n + 1) - h n = z (n + 1) - E[z (n + 1) | ℱ n]`. The remaining part
`g = f - h` (`TauCeti.davisBoundedPart`) starts at zero. When `f` is a martingale, the increments
of `g` are almost everywhere equal to `y (n + 1) - E[y (n + 1) | ℱ n]`, whose norm is almost
everywhere at most `2 Mₙ` because `‖y (n + 1)‖ ≤ Mₙ`.

Almost everywhere, the variation of `h` up to time `n` is at most `Mₙ + Aₙ`, where
`Aₙ = ∑_{i < n} E[‖z (i + 1)‖ | ℱ i]`, and the dual Doob inequality
`TauCeti.eLpNorm_sum_condLExp_le` gives `‖Aₙ‖ₚ ≤ p ‖∑_{i < n} ‖z (i + 1)‖‖ₚ ≤ p ‖Mₙ‖ₚ`. Both
`max_{j ≤ n} ‖g j‖` and the majorant are almost everywhere bounded by `2 Mₙ + Aₙ`. The two `Lᵖ`
estimates do not use the martingale property and hold for every process whose levels are a.e.
strongly measurable.

Finally the decomposition preserves steps at which `f` does not move: if `f (n + 1) = f n` almost
everywhere then the same holds for `g` and `h`.

## Main definitions

* `TauCeti.davisJump`: the part of `f n` outside the closed ball of radius `max_{j < n} ‖f j‖`.
* `TauCeti.davisVariationPart`: the variation part `h` of the Davis decomposition.
* `TauCeti.davisBoundedPart`: the part `g = f - h` with predictably bounded jumps.

## Main results

* `TauCeti.sum_range_eNorm_davisJump`: the norms of the Davis jumps up to time `n` add up to the
  running maximum `Mₙ`.
* `MeasureTheory.StronglyAdapted.martingale_davisVariationPart`,
  `MeasureTheory.Martingale.davisBoundedPart`: both parts are martingales.
* `MeasureTheory.Martingale.ae_eNorm_davisBoundedPart_succ_sub_le`: `‖g (n + 1) - g n‖ ≤ 2 Mₙ`
  almost everywhere; the majorant is `ℱ n`-measurable by
  `MeasureTheory.StronglyAdapted.measurable_biSup_eNorm`.
* `TauCeti.eLpNorm_variation_davisVariationPart_le`: the `Lᵖ` bound `(p + 1) ‖Mₙ‖ₚ` on the
  variation of `h`.
* `TauCeti.eLpNorm_max_biSup_davisBoundedPart_le`: the `Lᵖ` bound `(p + 2) ‖Mₙ‖ₚ` on the running
  maximum of `g` together with its jump majorant.
* `TauCeti.davisVariationPart_succ_ae_eq`, `TauCeti.davisBoundedPart_succ_ae_eq`: steps at which
  `f` is constant are preserved.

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

open MeasureTheory Filter Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m₀ : MeasurableSpace Ω}
  {μ : Measure Ω} {ℱ : Filtration ℕ m₀} {f : ℕ → Ω → E}

/-! ### The Davis jumps -/

/-- The **Davis jump** of `f` at time `n`: the vector `f n ω` minus its radial retraction onto the
closed ball of radius `max_{j < n} ‖f j ω‖` (the ball `{0}` when `n = 0`). Its norm is the increase
of the running maximum of `‖f‖` at time `n` (`TauCeti.eNorm_davisJump`). -/
def davisJump (f : ℕ → Ω → E) (n : ℕ) (ω : Ω) : E :=
  f n ω - radialRetraction ((range n).sup fun j ↦ ‖f j ω‖₊ : ℝ≥0) (f n ω)

/-- Unfold `TauCeti.davisJump`. -/
theorem davisJump_def (f : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    davisJump f n ω = f n ω - radialRetraction ((range n).sup fun j ↦ ‖f j ω‖₊ : ℝ≥0) (f n ω) :=
  (rfl)

omit [NormedSpace ℝ E] in
/-- The previous running maximum, written as a supremum in `ℝ≥0∞`. -/
private theorem coe_sup_range_nnnorm (f : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    (((range n).sup fun j ↦ ‖f j ω‖₊ : ℝ≥0) : ℝ≥0∞) = ⨆ j < n, ‖f j ω‖ₑ := by
  rw [ENNReal.coe_finset_sup, Finset.sup_eq_iSup]
  simp only [mem_range, eNorm_eq_nnNorm]

omit [NormedSpace ℝ E] in
/-- The running maximum up to time `n`, written as a supremum in `ℝ≥0∞`. -/
private theorem coe_sup_range_succ_nnnorm (f : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    (((range (n + 1)).sup fun j ↦ ‖f j ω‖₊ : ℝ≥0) : ℝ≥0∞) = ⨆ j ≤ n, ‖f j ω‖ₑ := by
  simp_rw [coe_sup_range_nnnorm, Nat.lt_succ_iff]

/-- At time zero there is no previous maximum, so the whole of `f 0` is a jump. -/
@[simp]
theorem davisJump_zero (f : ℕ → Ω → E) : davisJump f 0 = f 0 := by
  funext ω
  simp [davisJump]

/-- The norm of the Davis jump is the amount by which `‖f n‖` exceeds the previous running
maximum. -/
theorem eNorm_davisJump (f : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    ‖davisJump f n ω‖ₑ = ‖f n ω‖ₑ - ⨆ j < n, ‖f j ω‖ₑ := by
  rw [davisJump, enorm_sub_radialRetraction NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal,
    coe_sup_range_nnnorm]

/-- The Davis jump is no larger than the level it is cut from. -/
theorem norm_davisJump_le (f : ℕ → Ω → E) (n : ℕ) (ω : Ω) : ‖davisJump f n ω‖ ≤ ‖f n ω‖ := by
  rw [davisJump, norm_sub_radialRetraction NNReal.zero_le_coe]
  exact max_le (sub_le_self _ NNReal.zero_le_coe) (norm_nonneg _)

/-- There is no Davis jump at time `n` when `‖f n‖` does not exceed an earlier norm. -/
theorem davisJump_eq_zero_of_norm_le {n j : ℕ} {ω : Ω} (hj : j < n) (h : ‖f n ω‖ ≤ ‖f j ω‖) :
    davisJump f n ω = 0 := by
  rw [davisJump, radialRetraction_of_norm_le, sub_self]
  exact h.trans (by exact_mod_cast Finset.le_sup (f := fun j ↦ ‖f j ω‖₊) (mem_range.2 hj))

/-- **Telescoping of the Davis jumps.** The norms of the Davis jumps up to time `n` add up to the
running maximum of `‖f‖` up to time `n`. -/
theorem sum_range_eNorm_davisJump (f : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    ∑ j ∈ range (n + 1), ‖davisJump f j ω‖ₑ = ⨆ j ≤ n, ‖f j ω‖ₑ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, eNorm_davisJump, Nat.iSup_le_succ]
    simp_rw [← Nat.lt_succ_iff]
    exact add_tsub_eq_max

/-- The Davis jump, unfolded into operations whose measurability is known. -/
private theorem davisJump_eq_sub_smul (f : ℕ → Ω → E) (n : ℕ) :
    davisJump f n = fun ω ↦ f n ω -
      min 1 ((((range n).sup fun j ↦ ‖f j ω‖₊ : ℝ≥0) : ℝ) / ‖f n ω‖) • f n ω := by
  funext ω
  rw [davisJump, radialRetraction_def]

/-- The Davis jump at time `n` is measurable for every σ-algebra for which the levels up to
time `n` are. -/
theorem stronglyMeasurable_davisJump {m : MeasurableSpace Ω} {n : ℕ}
    (hf : ∀ j ≤ n, StronglyMeasurable[m] (f j)) : StronglyMeasurable[m] (davisJump f n) := by
  have hn := hf n le_rfl
  rw [davisJump_eq_sub_smul]
  refine hn.sub (Measurable.stronglyMeasurable ?_ |>.smul hn)
  exact measurable_const.min (measurable_coe_nnreal_real.comp ((range n).measurable_sup_apply
    fun j hj ↦ (hf j (mem_range.1 hj).le).nnNorm.measurable) |>.div hn.norm.measurable)

/-- The Davis jump at time `n` is a.e. strongly measurable when the levels up to time `n` are. -/
theorem aestronglyMeasurable_davisJump {n : ℕ} (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ) :
    AEStronglyMeasurable (davisJump f n) μ := by
  have hn := hf n le_rfl
  rw [davisJump_eq_sub_smul]
  refine hn.sub (AEMeasurable.aestronglyMeasurable ?_ |>.smul hn)
  exact aemeasurable_const.min (measurable_coe_nnreal_real.comp_aemeasurable
    ((range n).aemeasurable_sup_apply fun j hj ↦ (hf j (mem_range.1 hj).le).nnNorm.aemeasurable)
    |>.div hn.norm.aemeasurable)

/-- The Davis jumps of an adapted process form an adapted process. -/
theorem _root_.MeasureTheory.StronglyAdapted.davisJump (hf : StronglyAdapted ℱ f) :
    StronglyAdapted ℱ (davisJump f) :=
  fun _ ↦ stronglyMeasurable_davisJump fun j hj ↦ (hf j).mono (ℱ.mono hj)

/-- The Davis jump of an integrable level is integrable. -/
theorem integrable_davisJump {n : ℕ} (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ)
    (hint : Integrable (f n) μ) : Integrable (davisJump f n) μ :=
  hint.mono (aestronglyMeasurable_davisJump hf) (ae_of_all _ fun ω ↦ by
    simpa using norm_davisJump_le f n ω)

/-! ### The two parts of the decomposition -/

/-- The **variation part** `h` of the Davis decomposition of `f`: the martingale part, in the
sense of Doob's decomposition, of the cumulative Davis jumps `∑_{j ≤ n} davisJump f j`. Thus
`h 0 = f 0` and `h (n + 1) - h n = z (n + 1) - E[z (n + 1) | ℱ n]` with `z = davisJump f`. -/
def davisVariationPart (f : ℕ → Ω → E) (ℱ : Filtration ℕ m₀) (μ : Measure Ω) : ℕ → Ω → E :=
  martingalePart (fun n ω ↦ ∑ j ∈ range (n + 1), davisJump f j ω) ℱ μ

/-- The **bounded-jump part** `g = f - h` of the Davis decomposition of `f`, where `h` is
`TauCeti.davisVariationPart f ℱ μ`. For a martingale its jumps satisfy
`‖g (n + 1) - g n‖ ≤ 2 max_{j ≤ n} ‖f j‖` almost everywhere. -/
def davisBoundedPart (f : ℕ → Ω → E) (ℱ : Filtration ℕ m₀) (μ : Measure Ω) : ℕ → Ω → E :=
  f - davisVariationPart f ℱ μ

/-- Unfold `TauCeti.davisVariationPart`. -/
theorem davisVariationPart_def :
    davisVariationPart f ℱ μ =
      martingalePart (fun n ω ↦ ∑ j ∈ range (n + 1), davisJump f j ω) ℱ μ :=
  (rfl)

/-- Unfold `TauCeti.davisBoundedPart`. -/
theorem davisBoundedPart_eq_sub :
    davisBoundedPart f ℱ μ = f - davisVariationPart f ℱ μ :=
  (rfl)

@[simp]
theorem davisBoundedPart_add_davisVariationPart (n : ℕ) :
    davisBoundedPart f ℱ μ n + davisVariationPart f ℱ μ n = f n := by
  rw [davisBoundedPart_eq_sub, Pi.sub_apply, sub_add_cancel]

@[simp]
theorem davisVariationPart_zero : davisVariationPart f ℱ μ 0 = f 0 := by
  simp [davisVariationPart, martingalePart_zero]

@[simp]
theorem davisBoundedPart_zero : davisBoundedPart f ℱ μ 0 = 0 := by
  simp [davisBoundedPart_eq_sub]

/-- The increments of the variation part are the centred Davis jumps. -/
theorem davisVariationPart_succ_sub (n : ℕ) :
    davisVariationPart f ℱ μ (n + 1) - davisVariationPart f ℱ μ n =
      davisJump f (n + 1) - μ[davisJump f (n + 1) | ℱ n] := by
  have hZ : ((fun ω ↦ ∑ j ∈ range (n + 1 + 1), davisJump f j ω) -
      fun ω ↦ ∑ j ∈ range (n + 1), davisJump f j ω) = davisJump f (n + 1) := by
    funext ω
    simp [sum_range_succ _ (n + 1)]
  -- Write the jump as the increment of the cumulative jumps, then unfold Doob's decomposition.
  rw [← hZ]
  simp only [davisVariationPart, martingalePart, predictablePart_add_one]
  abel

/-- The increments of the bounded part are the increments of `f` minus the centred Davis jumps. -/
theorem davisBoundedPart_succ_sub (n : ℕ) :
    davisBoundedPart f ℱ μ (n + 1) - davisBoundedPart f ℱ μ n =
      (f (n + 1) - f n) - (davisJump f (n + 1) - μ[davisJump f (n + 1) | ℱ n]) := by
  rw [← davisVariationPart_succ_sub, davisBoundedPart_eq_sub, Pi.sub_apply, Pi.sub_apply]
  abel

/-- The variation part is a.e. strongly measurable when the levels of `f` are. -/
theorem aestronglyMeasurable_davisVariationPart (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (n : ℕ) : AEStronglyMeasurable (davisVariationPart f ℱ μ n) μ := by
  rw [davisVariationPart, martingalePart, predictablePart]
  refine .sub ?_ (Finset.aestronglyMeasurable_sum _ fun i _ ↦
    (stronglyMeasurable_condExp.mono (ℱ.le i)).aestronglyMeasurable)
  exact Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
    aestronglyMeasurable_davisJump fun i _ ↦ hf i

/-- The bounded part is a.e. strongly measurable when the levels of `f` are. -/
theorem aestronglyMeasurable_davisBoundedPart (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (n : ℕ) : AEStronglyMeasurable (davisBoundedPart f ℱ μ n) μ :=
  (hf n).sub (aestronglyMeasurable_davisVariationPart hf n)

/-- The variation part of the Davis decomposition is a martingale. -/
theorem _root_.MeasureTheory.StronglyAdapted.martingale_davisVariationPart [CompleteSpace E]
    [SigmaFiniteFiltration μ ℱ] (hf : StronglyAdapted ℱ f) (hint : ∀ n, Integrable (f n) μ) :
    Martingale (davisVariationPart f ℱ μ) ℱ μ := by
  refine martingale_martingalePart (fun n ↦ ?_) fun n ↦ ?_
  · exact Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      hf.davisJump j |>.mono (ℱ.mono (Nat.lt_succ_iff.1 (mem_range.1 hj)))
  · exact integrable_finsetSum _ fun j _ ↦
      integrable_davisJump (fun i _ ↦ (hf i).mono (ℱ.le i) |>.aestronglyMeasurable) (hint j)

/-- The bounded-jump part of the Davis decomposition of a martingale is a martingale. -/
theorem _root_.MeasureTheory.Martingale.davisBoundedPart [CompleteSpace E]
    [SigmaFiniteFiltration μ ℱ] (hf : Martingale f ℱ μ) :
    Martingale (davisBoundedPart f ℱ μ) ℱ μ :=
  hf.sub (hf.stronglyAdapted.martingale_davisVariationPart hf.integrable)

/-! ### The predictable jump bound -/

/-- For a martingale `f`, the increment of the bounded part at time `n + 1` is almost everywhere
`y - E[y | ℱ n]`, where `y = f (n + 1) - davisJump f (n + 1)` is the radial retraction of
`f (n + 1)` onto the closed ball of radius `max_{j ≤ n} ‖f j‖`. -/
theorem _root_.MeasureTheory.Martingale.davisBoundedPart_succ_sub_ae_eq [CompleteSpace E]
    (hf : Martingale f ℱ μ) (n : ℕ) :
    davisBoundedPart f ℱ μ (n + 1) - davisBoundedPart f ℱ μ n =ᵐ[μ]
      (f (n + 1) - davisJump f (n + 1)) - μ[f (n + 1) - davisJump f (n + 1) | ℱ n] := by
  have hz_int : Integrable (davisJump f (n + 1)) μ := integrable_davisJump
    (fun j _ ↦ ((hf.stronglyAdapted j).mono (ℱ.le j)).aestronglyMeasurable) (hf.integrable _)
  filter_upwards [hf.condExp_ae_eq n.le_succ, condExp_sub (hf.integrable (n + 1)) hz_int (ℱ n)]
    with ω hfω hsubω
  rw [davisBoundedPart_succ_sub]
  simp only [Pi.sub_apply] at hsubω ⊢
  rw [hsubω, hfω]
  abel

/-- **The jumps of the bounded part are predictably bounded.** For a martingale `f`, the jump of
`g = davisBoundedPart f ℱ μ` at time `n + 1` is almost everywhere at most twice the running maximum
of `‖f‖` up to time `n`, which is `ℱ n`-measurable
(`MeasureTheory.StronglyAdapted.measurable_biSup_eNorm`). -/
theorem _root_.MeasureTheory.Martingale.ae_eNorm_davisBoundedPart_succ_sub_le [CompleteSpace E]
    [SigmaFiniteFiltration μ ℱ] (hf : Martingale f ℱ μ) (n : ℕ) :
    ∀ᵐ ω ∂μ, ‖davisBoundedPart f ℱ μ (n + 1) ω - davisBoundedPart f ℱ μ n ω‖ₑ ≤
      2 * ⨆ j ≤ n, ‖f j ω‖ₑ := by
  -- `y` is the truncated level, `R` the radius of the truncation.
  set R : Ω → ℝ≥0 := fun ω ↦ (range (n + 1)).sup fun j ↦ ‖f j ω‖₊ with hR_def
  set y : Ω → E := fun ω ↦ radialRetraction (R ω : ℝ) (f (n + 1) ω) with hy_def
  have hyz : y = f (n + 1) - davisJump f (n + 1) := by
    funext ω
    simp [hy_def, hR_def, davisJump]
  have hR_meas : Measurable[ℱ n] fun ω ↦ (R ω : ℝ≥0∞) := by
    simp_rw [hR_def, coe_sup_range_succ_nnnorm]
    exact hf.stronglyAdapted.measurable_biSup_eNorm n
  have hy_le : ∀ ω, ‖y ω‖ₑ ≤ R ω := fun ω ↦ by
    rw [hy_def, enorm_radialRetraction NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal]
    exact min_le_right _ _
  -- The conditional expectation of `y` is bounded by the `ℱ n`-measurable radius.
  have hEy : ∀ᵐ ω ∂μ, ‖μ[y | ℱ n] ω‖ₑ ≤ R ω := by
    filter_upwards [TauCeti.MeasureTheory.eNorm_condExp_le (m := ℱ n) (P := μ) y,
      condLExp_mono (mΩ := ℱ n) (ae_of_all μ hy_le)] with ω h1 h2
    rw [condLExp_eq_self (ℱ.le n) μ hR_meas] at h2
    exact h1.trans h2
  -- The jump of `g` is `y - E[y | ℱ n]`.
  filter_upwards [hEy, hf.davisBoundedPart_succ_sub_ae_eq n] with ω hEyω hjump
  rw [← Pi.sub_apply, hjump, ← hyz, ← coe_sup_range_succ_nnnorm f n ω]
  calc ‖y ω - μ[y | ℱ n] ω‖ₑ ≤ ‖y ω‖ₑ + ‖μ[y | ℱ n] ω‖ₑ := eNorm_sub_le
    _ ≤ R ω + R ω := add_le_add (hy_le ω) hEyω
    _ = 2 * R ω := (two_mul _).symm

/-! ### Steps at which `f` does not move -/

/-- If `f` does not move at time `n + 1`, neither does the variation part. -/
theorem davisVariationPart_succ_ae_eq [CompleteSpace E] {n : ℕ} (h : f (n + 1) =ᵐ[μ] f n) :
    davisVariationPart f ℱ μ (n + 1) =ᵐ[μ] davisVariationPart f ℱ μ n := by
  have hz : davisJump f (n + 1) =ᵐ[μ] 0 := h.mono fun ω hω ↦
    davisJump_eq_zero_of_norm_le n.lt_succ_self (by rw [hω])
  have hE : μ[davisJump f (n + 1) | ℱ n] =ᵐ[μ] 0 := (condExp_congr_ae hz).trans (by simp)
  filter_upwards [hz, hE] with ω h1 h2
  have h3 := congrFun (davisVariationPart_succ_sub (f := f) (ℱ := ℱ) (μ := μ) n) ω
  simpa only [Pi.sub_apply, h1, h2, Pi.zero_apply, sub_zero, sub_eq_zero] using h3

/-- If `f` does not move at time `n + 1`, neither does the bounded-jump part. -/
theorem davisBoundedPart_succ_ae_eq [CompleteSpace E] {n : ℕ} (h : f (n + 1) =ᵐ[μ] f n) :
    davisBoundedPart f ℱ μ (n + 1) =ᵐ[μ] davisBoundedPart f ℱ μ n :=
  EventuallyEq.sub h (davisVariationPart_succ_ae_eq h)

/-! ### The `Lᵖ` estimates -/

section Estimates

variable [CompleteSpace E]

/-- Almost everywhere, the variation of `h` up to time `n` is at most `Mₙ + Aₙ`, where
`Aₙ = ∑_{i < n} E[‖z (i + 1)‖ | ℱ i]` is the compensator of the jump norms. -/
private theorem ae_variation_davisVariationPart_le (n : ℕ) :
    ∀ᵐ ω ∂μ, ‖davisVariationPart f ℱ μ 0 ω‖ₑ +
        ∑ i ∈ range n, ‖davisVariationPart f ℱ μ (i + 1) ω - davisVariationPart f ℱ μ i ω‖ₑ ≤
      (⨆ j ≤ n, ‖f j ω‖ₑ) + ∑ i ∈ range n, μ⁻[fun ω ↦ ‖davisJump f (i + 1) ω‖ₑ | ℱ i] ω := by
  filter_upwards [ae_all_iff.2 fun i ↦
    TauCeti.MeasureTheory.eNorm_condExp_le (m := ℱ i) (P := μ) (davisJump f (i + 1))] with ω hω
  calc _ ≤ ‖davisJump f 0 ω‖ₑ + ∑ i ∈ range n, (‖davisJump f (i + 1) ω‖ₑ +
          μ⁻[fun ω ↦ ‖davisJump f (i + 1) ω‖ₑ | ℱ i] ω) := by
        rw [davisVariationPart_zero, davisJump_zero]
        gcongr with i
        rw [← Pi.sub_apply (davisVariationPart f ℱ μ (i + 1)), davisVariationPart_succ_sub,
          Pi.sub_apply]
        exact eNorm_sub_le.trans (add_le_add le_rfl (hω i))
    _ = _ := by
        rw [sum_add_distrib, ← sum_range_eNorm_davisJump, sum_range_succ']
        ac_rfl

/-- Almost everywhere, the running maximum of `g` up to time `n` and its jump majorant are at most
`2 Mₙ + Aₙ`. -/
private theorem ae_max_biSup_davisBoundedPart_le (n : ℕ) :
    ∀ᵐ ω ∂μ, max (⨆ j ≤ n, ‖davisBoundedPart f ℱ μ j ω‖ₑ) (2 * ⨆ j < n, ‖f j ω‖ₑ) ≤
      2 * (⨆ j ≤ n, ‖f j ω‖ₑ) +
        ∑ i ∈ range n, μ⁻[fun ω ↦ ‖davisJump f (i + 1) ω‖ₑ | ℱ i] ω := by
  filter_upwards [ae_variation_davisVariationPart_le (f := f) (ℱ := ℱ) (μ := μ) n] with ω hω
  set h := davisVariationPart f ℱ μ
  refine max_le (iSup₂_le fun k hk ↦ ?_) ?_
  · have hfk : ‖f k ω‖ₑ ≤ ⨆ j ≤ n, ‖f j ω‖ₑ := le_iSup₂ (f := fun j _ ↦ ‖f j ω‖ₑ) k hk
    -- `‖h k‖` is at most the variation of `h` up to time `k`, hence up to time `n`.
    have hhk : ‖h k ω‖ₑ ≤ ‖h 0 ω‖ₑ + ∑ i ∈ range n, ‖h (i + 1) ω - h i ω‖ₑ := by
      rw [Finset.eq_sum_range_sub (fun i ↦ h i ω) k]
      refine (eNorm_add_le _ _).trans (add_le_add le_rfl ((eNorm_sum_le _ _).trans ?_))
      exact sum_le_sum_of_subset (range_mono hk)
    calc ‖davisBoundedPart f ℱ μ k ω‖ₑ = ‖f k ω - h k ω‖ₑ := by
          rw [davisBoundedPart_eq_sub, Pi.sub_apply, Pi.sub_apply]
      _ ≤ ‖f k ω‖ₑ + ‖h k ω‖ₑ := eNorm_sub_le
      _ ≤ (⨆ j ≤ n, ‖f j ω‖ₑ) + ((⨆ j ≤ n, ‖f j ω‖ₑ) +
          ∑ i ∈ range n, μ⁻[fun ω ↦ ‖davisJump f (i + 1) ω‖ₑ | ℱ i] ω) :=
        add_le_add hfk (hhk.trans hω)
      _ = _ := by rw [← add_assoc, two_mul]
  · refine le_add_right (mul_le_mul_right ?_ 2)
    exact biSup_mono fun j hj ↦ hj.le

variable [SigmaFiniteFiltration μ ℱ]

omit [CompleteSpace E] in
/-- The common `Lᵖ` estimate: `‖c Mₙ + Aₙ‖ₚ ≤ (c + p) ‖Mₙ‖ₚ`, by the dual Doob inequality for the
compensator `Aₙ` of the jump norms. -/
private theorem eLpNorm_mul_biSup_add_sum_condLExp_le (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (n : ℕ) (c : ℝ≥0∞) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ c * (⨆ j ≤ n, ‖f j ω‖ₑ) +
        ∑ i ∈ range n, μ⁻[fun ω ↦ ‖davisJump f (i + 1) ω‖ₑ | ℱ i] ω) p μ ≤
      (c + p) * eLpNorm (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) p μ := by
  have hM : AEMeasurable (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) μ := by
    exact .iSup fun j ↦ .iSup fun _ ↦ (hf j).eNorm
  have hz (i : ℕ) : AEMeasurable (fun ω ↦ ‖davisJump f (i + 1) ω‖ₑ) μ :=
    (aestronglyMeasurable_davisJump fun j _ ↦ hf j).eNorm
  calc _ ≤ eLpNorm (fun ω ↦ c * (⨆ j ≤ n, ‖f j ω‖ₑ)) p μ +
        eLpNorm (fun ω ↦ ∑ i ∈ range n, μ⁻[fun ω ↦ ‖davisJump f (i + 1) ω‖ₑ | ℱ i] ω) p μ :=
        eLpNorm_add_le hp
    _ ≤ c * eLpNorm (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) p μ +
        p * eLpNorm (fun ω ↦ ∑ i ∈ range n, ‖davisJump f (i + 1) ω‖ₑ) p μ := by
        rw [eLpNorm_const_mul_ennreal hM.aestronglyMeasurable]
        gcongr
        exact eLpNorm_sum_condLExp_le (ℱ := ℱ) (g := fun i ω ↦ ‖davisJump f (i + 1) ω‖ₑ)
          (fun i _ ↦ hz i) hp
    _ ≤ c * eLpNorm (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) p μ +
        p * eLpNorm (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) p μ := by
        gcongr
        refine eLpNorm_mono_eNorm
          (Finset.aemeasurable_fun_sum _ fun i _ ↦ hz i).aestronglyMeasurable fun ω ↦ ?_
        rw [eNorm_eq_self, eNorm_eq_self, ← sum_range_eNorm_davisJump, sum_range_succ']
        exact le_self_add
    _ = _ := (add_mul _ _ _).symm

/-- **The variation part has `Lᵖ`-controlled variation.** For every `1 ≤ p`, the variation of
`h = davisVariationPart f ℱ μ` up to time `n`, including its initial value, has `Lᵖ` norm at most
`(p + 1)` times that of the running maximum of `‖f‖` up to time `n`. The martingale property of `f`
is not needed. -/
theorem eLpNorm_variation_davisVariationPart_le (hf : ∀ n, AEStronglyMeasurable (f n) μ) (n : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ‖davisVariationPart f ℱ μ 0 ω‖ₑ +
        ∑ i ∈ range n, ‖davisVariationPart f ℱ μ (i + 1) ω - davisVariationPart f ℱ μ i ω‖ₑ) p μ ≤
      (p + 1) * eLpNorm (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) p μ := by
  have hh := aestronglyMeasurable_davisVariationPart (ℱ := ℱ) hf
  have hV : AEStronglyMeasurable (fun ω ↦ ‖davisVariationPart f ℱ μ 0 ω‖ₑ +
      ∑ i ∈ range n, ‖davisVariationPart f ℱ μ (i + 1) ω - davisVariationPart f ℱ μ i ω‖ₑ) μ :=
    ((hh 0).eNorm.add (Finset.aemeasurable_fun_sum _ fun i _ ↦
      ((hh (i + 1)).sub (hh i)).eNorm)).aestronglyMeasurable
  rw [add_comm p]
  refine (eLpNorm_mono_eNorm_ae hV ?_).trans
    (eLpNorm_mul_biSup_add_sum_condLExp_le (ℱ := ℱ) hf n 1 hp)
  filter_upwards [ae_variation_davisVariationPart_le (f := f) (ℱ := ℱ) (μ := μ) n] with ω hω
  simpa only [eNorm_eq_self, one_mul] using hω

/-- **The bounded part has `Lᵖ`-controlled running maximum.** For every `1 ≤ p`, the larger of the
running maximum of `‖g‖` up to time `n`, where `g = davisBoundedPart f ℱ μ`, and of the jump
majorant `2 max_{j < n} ‖f j‖` has `Lᵖ` norm at most `(p + 2)` times that of the running maximum of
`‖f‖` up to time `n`. The martingale property of `f` is not needed. -/
theorem eLpNorm_max_biSup_davisBoundedPart_le (hf : ∀ n, AEStronglyMeasurable (f n) μ) (n : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ max (⨆ j ≤ n, ‖davisBoundedPart f ℱ μ j ω‖ₑ) (2 * ⨆ j < n, ‖f j ω‖ₑ)) p μ ≤
      (p + 2) * eLpNorm (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) p μ := by
  have hg := aestronglyMeasurable_davisBoundedPart (ℱ := ℱ) hf
  have hmax : AEStronglyMeasurable
      (fun ω ↦ max (⨆ j ≤ n, ‖davisBoundedPart f ℱ μ j ω‖ₑ) (2 * ⨆ j < n, ‖f j ω‖ₑ)) μ := by
    refine AEMeasurable.aestronglyMeasurable (AEMeasurable.max ?_ (AEMeasurable.const_mul ?_ _))
    · exact .iSup fun j ↦ .iSup fun _ ↦ (hg j).eNorm
    · exact .iSup fun j ↦ .iSup fun _ ↦ (hf j).eNorm
  rw [add_comm p]
  refine (eLpNorm_mono_eNorm_ae hmax ?_).trans
    (eLpNorm_mul_biSup_add_sum_condLExp_le (ℱ := ℱ) hf n 2 hp)
  filter_upwards [ae_max_biSup_davisBoundedPart_le (f := f) (ℱ := ℱ) (μ := μ) n] with ω hω
  simpa only [eNorm_eq_self] using hω

end Estimates

end TauCeti
