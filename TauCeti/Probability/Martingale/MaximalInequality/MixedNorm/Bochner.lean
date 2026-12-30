/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Probability.Martingale.OnCover.Submartingale
import TauCeti.Analysis.Normed.Lp.Supremum
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.SequenceValued.Integral
import TauCeti.MeasureTheory.Function.StronglyMeasurable.SequenceValued
import TauCeti.Probability.Martingale.MaximalInequality.MixedNorm.BelowDiagonal
import TauCeti.Probability.Martingale.OnCover.OperatorField

/-!
# Doob's inequality in the Bochner spaces `Lᵖ(Ω; ℓ^q)` for finite `q`

Let `f` be a process with values in `ℓ^q(T; E)`, for an arbitrary coordinate set `T`, normed
groups `E t` and `1 < q < ∞`, on a σ-finite filtration indexed by a linear order, and let `n` be a
time with countably many times `j ≤ n`. Suppose that up to time `n`

* the levels `f j` are almost everywhere strongly measurable,
* the coordinate norms `‖f j · t‖` are measurable at time `j`, and
* each coordinate process `j ↦ ‖f j · t‖` is dominated by its value at time `n` in set integrals
  over the sets measurable at time `j`.

The last two conditions hold when every `E t` is `ℝ` and the coordinates are real submartingales on
a cover that are nonnegative before time `n`. All three hold when every `E t` is a real Banach space
and `f` is a martingale on a cover. The coordinatewise running maximum
`ω ↦ (t ↦ ⨆ j ≤ n, ‖f j ω t‖)` then satisfies Doob's inequality in the Bochner space
`Lᵖ(Ω; ℓ^q(T))`:

`‖(⨆ j ≤ n, ‖f j · t‖)ₜ‖_{Lᵖ(ℓ^q)} ≤ C ‖f n‖_{Lᵖ(ℓ^q)}` for `1 < p < ∞`,

with `C = max (p / (p - 1)) (q / (q - 1) · (p / q) ^ (1 / q))`. If `f n ∈ Lᵖ(Ω; ℓ^q(T; E))`, then
almost everywhere the running maxima are finite in every coordinate and form an element of
`ℓ^q(T)`, and the coordinatewise running maximum lies in `Lᵖ(Ω; ℓ^q(T))`. The constant does not
depend on `T`, on the filtration or on the length of the past before `n`, and the measure may be
infinite.

The coordinatewise running maximum is written `lp.ofCoeffs q fun t ↦ ⨆ j : Iic n, ‖f j ω t‖`. This
has two default values: the real supremum is zero at a coordinate where the norms are unbounded, and
`lp.ofCoeffs` is the zero vector if the resulting real sequence does not lie in `ℓ^q(T)`. If
`f n ∈ Lᵖ(Ω; ℓ^q(T; E))`, then almost everywhere neither is used
(`TauCeti.ae_isLUB_ofCoeffs_iSup_norm_Iic`). The running maximum is almost everywhere strongly
measurable for every process with almost everywhere strongly measurable levels
(`TauCeti.aestronglyMeasurable_ofCoeffs_iSup_norm`). This is where finite `q` differs from
`q = ∞`: in `ℓ^∞(T)` the coordinatewise running maximum need not be strongly measurable, even for
bounded nonnegative submartingales
(`TauCeti.BoundedFn.exists_submartingale_not_aestronglyMeasurable_iSupAbs_Iic`), and Doob's
inequality `TauCeti.BoundedFn.eLpNorm_iSupAbs_Iic_le` assumes a totally bounded past. For finite
`q` no condition on the past is needed. Almost everywhere strong measurability of the levels is a
hypothesis because `T` may be uncountable; for countable `T` it follows from that of the coordinates
(`MeasureTheory.aestronglyMeasurable_lp_iff`).

Since `q` is finite, the countably many levels `f j` with `j ≤ n` almost everywhere vanish outside a
common countable set of coordinates (`MeasureTheory.exists_countable_ae_forall_lp_support`), and the
bound follows from Doob's inequality in mixed norms for countable families,
`TauCeti.eLpNorm_tsum_biSup_rpow_rpow_inv_le_max`.

## Main results

* `TauCeti.eLpNorm_ofCoeffs_iSup_norm_Iic_le`: Doob's inequality in `Lᵖ(Ω; ℓ^q(T))` for the
  coordinatewise running maximum, `1 < p, q < ∞`.
* `TauCeti.ae_isLUB_ofCoeffs_iSup_norm_Iic`: if `f n ∈ Lᵖ`, then almost everywhere every
  coordinate of the running maximum is the least upper bound of the norms up to time `n`.
* `TauCeti.memLp_ofCoeffs_iSup_norm_Iic`: if `f n ∈ Lᵖ`, then the coordinatewise running maximum
  lies in `Lᵖ(Ω; ℓ^q(T))`.
* The same three results with the suffix `_of_submartingaleOnCover` when every `E t` is `ℝ` and the
  coordinates are real submartingales on a cover that are nonnegative before time `n`, and with the
  suffix `_of_martingaleOnCover` when every `E t` is a real Banach space and `f` is an
  `ℓ^q(T; E)`-valued martingale on a cover.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, Section 3.2.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {Ω ι T : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [LinearOrder ι]
  {ℱ : Filtration ι m0} [SigmaFiniteFiltration μ ℱ] {n : ι} [Countable (Iic n)] {E : T → Type*}
  [∀ t, NormedAddCommGroup (E t)] {q : ℝ≥0∞} [Fact (1 ≤ q)] {f : ι → Ω → lp E q}

/-- **Reduction to countably many coordinates.** The mixed norm of the running maxima of all
coordinates, computed in `[0, ∞]`, satisfies Doob's inequality. -/
private theorem eLpNorm_tsum_iSup_Iic_le (hq : 1 < q) (hq_top : q ≠ ∞)
    (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ)
    (hmeas : ∀ t, ∀ j ≤ n, Measurable[ℱ j] fun ω ↦ ‖f j ω t‖ₑ)
    (hsub : ∀ t, ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s →
      ∫⁻ ω in s, ‖f j ω t‖ₑ ∂μ ≤ ∫⁻ ω in s, ‖f n ω t‖ₑ ∂μ) {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun ω ↦ (∑' t, (⨆ j : Iic n, ‖f j ω t‖ₑ) ^ q.toReal) ^ q.toReal⁻¹)
        (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (max (p / (p - 1))
          (q.toReal / (q.toReal - 1) * (p / q.toReal) ^ q.toReal⁻¹)) *
        eLpNorm (f n) (ENNReal.ofReal p) μ := by
  have hq1 : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq_top hq
  have hq0 : 0 < q.toReal := zero_lt_one.trans hq1
  -- Almost everywhere all levels vanish outside a countable set `T₀` of coordinates.
  obtain ⟨T₀, hT₀, hsupp⟩ := exists_countable_ae_forall_lp_support
    (F := fun j : Iic n ↦ f j) (fun j ↦ hf j j.property) hq_top
  have := hT₀.to_subtype
  have hmax : (fun ω ↦ (∑' t, (⨆ j : Iic n, ‖f j ω t‖ₑ) ^ q.toReal) ^ q.toReal⁻¹) =ᵐ[μ]
      fun ω ↦ (∑' t : T₀, (⨆ j ≤ n, ‖f j ω t‖ₑ) ^ q.toReal) ^ q.toReal⁻¹ := by
    filter_upwards [hsupp] with ω hω
    simp only [iSup_subtype, mem_Iic]
    congr 1
    refine (tsum_subtype_eq_of_support_subset (f := fun t ↦ (⨆ j ≤ n, ‖f j ω t‖ₑ) ^ q.toReal)
      (Function.support_subset_iff'.2 fun t ht ↦ ?_)).symm
    have h0 : ⨆ j ≤ n, ‖f j ω t‖ₑ = 0 := nonpos_iff_eq_zero.1 <| iSup₂_le fun j hj ↦ by
      have h : f j ω t = 0 := hω ⟨j, hj⟩ t ht
      rw [h, eNorm_zero]
    simp only [h0, ENNReal.zero_rpow_of_pos hq0]
  have hterm : (fun ω ↦ ‖f n ω‖ₑ) =ᵐ[μ]
      fun ω ↦ (∑' t : T₀, ‖f n ω t‖ₑ ^ q.toReal) ^ q.toReal⁻¹ := by
    filter_upwards [hsupp] with ω hω
    rw [← ENNReal.rpow_rpow_inv hq0.ne' ‖f n ω‖ₑ, lp.enorm_rpow_eq_tsum hq0]
    congr 1
    refine (tsum_subtype_eq_of_support_subset (f := fun t ↦ ‖f n ω t‖ₑ ^ q.toReal)
      (Function.support_subset_iff'.2 fun t ht ↦ ?_)).symm
    have h : f n ω t = 0 := hω ⟨n, mem_Iic.2 le_rfl⟩ t ht
    simp only [h, eNorm_zero, ENNReal.zero_rpow_of_pos hq0]
  rw [eLpNorm_congr_ae hmax, ← eLpNorm_eNorm (f n) (hf n le_rfl), eLpNorm_congr_ae hterm]
  exact eLpNorm_tsum_biSup_rpow_rpow_inv_le_max (u := fun (t : T₀) j ω ↦ ‖f j ω t‖ₑ)
    (fun t ↦ hmeas t) (fun t ↦ hsub t) hp hq1

/-- The mixed norm of the running maxima, computed in `[0, ∞]`, is finite when `f n ∈ Lᵖ`. -/
private theorem eLpNorm_tsum_iSup_Iic_lt_top (hq : 1 < q) (hq_top : q ≠ ∞)
    (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ)
    (hmeas : ∀ t, ∀ j ≤ n, Measurable[ℱ j] fun ω ↦ ‖f j ω t‖ₑ)
    (hsub : ∀ t, ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s →
      ∫⁻ ω in s, ‖f j ω t‖ₑ ∂μ ≤ ∫⁻ ω in s, ‖f n ω t‖ₑ ∂μ) {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ∞) (hfn : MemLp (f n) p μ) :
    eLpNorm (fun ω ↦ (∑' t, (⨆ j : Iic n, ‖f j ω t‖ₑ) ^ q.toReal) ^ q.toReal⁻¹) p μ < ∞ := by
  have hp1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  rw [memLp_iff_eLpNorm_of_pos (zero_lt_one.trans hp)] at hfn
  rw [← ENNReal.ofReal_toReal hp_top] at hfn ⊢
  exact (eLpNorm_tsum_iSup_Iic_le hq hq_top hf hmeas hsub hp1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfn)

/-! ### Dominated coordinates -/

/-- **Doob's inequality in `Lᵖ(Ω; ℓ^q)` for finite `q`.** On a σ-finite filtration indexed by a
linear order with countably many times `j ≤ n`, let `f` be a process with values in `ℓ^q(T; E)`,
`1 < q < ∞`, whose levels up to time `n` are almost everywhere strongly measurable and whose
coordinates `j ↦ ‖f j · t‖ₑ` are measurable at each time `j ≤ n` and dominated by their values at
`n` in set integrals over the sets measurable at time `j`. For `1 < p < ∞`, the coordinatewise
running maximum `ω ↦ (t ↦ ⨆ j ≤ n, ‖f j ω t‖)` has `Lᵖ(Ω; ℓ^q(T))` norm at most
`max (p / (p - 1)) (q / (q - 1) · (p / q) ^ (1 / q))` times the `Lᵖ(Ω; ℓ^q(T; E))` norm of `f n`. No
condition on the past is needed. -/
theorem eLpNorm_ofCoeffs_iSup_norm_Iic_le (hq : 1 < q) (hq_top : q ≠ ∞)
    (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ)
    (hmeas : ∀ t, ∀ j ≤ n, Measurable[ℱ j] fun ω ↦ ‖f j ω t‖ₑ)
    (hsub : ∀ t, ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s →
      ∫⁻ ω in s, ‖f j ω t‖ₑ ∂μ ≤ ∫⁻ ω in s, ‖f n ω t‖ₑ ∂μ) {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun ω ↦ lp.ofCoeffs (E := fun _ ↦ ℝ) q fun t ↦ ⨆ j : Iic n, ‖f j ω t‖)
        (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (max (p / (p - 1))
          (q.toReal / (q.toReal - 1) * (p / q.toReal) ^ q.toReal⁻¹)) *
        eLpNorm (f n) (ENNReal.ofReal p) μ :=
  (eLpNorm_ofCoeffs_iSup_norm_le hq_top (x := fun j : Iic n ↦ f j)
    (fun j ↦ hf j j.property) _).trans
    (eLpNorm_tsum_iSup_Iic_le hq hq_top hf hmeas hsub hp)

/-- **The running maxima form an element of `ℓ^q` almost everywhere.** In the setting of
`TauCeti.eLpNorm_ofCoeffs_iSup_norm_Iic_le`, let `f n ∈ Lᵖ(Ω; ℓ^q(T; E))` for some `1 < p < ∞`.
Then on almost every path every coordinate `t` of the coordinatewise running maximum, an element
of `ℓ^q(T)`, is the least upper bound of the norms `‖f j ω t‖`, `j ≤ n`. -/
theorem ae_isLUB_ofCoeffs_iSup_norm_Iic (hq : 1 < q) (hq_top : q ≠ ∞)
    (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ)
    (hmeas : ∀ t, ∀ j ≤ n, Measurable[ℱ j] fun ω ↦ ‖f j ω t‖ₑ)
    (hsub : ∀ t, ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s →
      ∫⁻ ω in s, ‖f j ω t‖ₑ ∂μ ≤ ∫⁻ ω in s, ‖f n ω t‖ₑ ∂μ) {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ∞) (hfn : MemLp (f n) p μ) :
    ∀ᵐ ω ∂μ, ∀ t, IsLUB (range fun j : Iic n ↦ ‖f j ω t‖)
      (lp.ofCoeffs (E := fun _ ↦ ℝ) q (fun t ↦ ⨆ j : Iic n, ‖f j ω t‖) t) := by
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq).ne' hq_top
  have : Nonempty (Iic n) := ⟨⟨n, mem_Iic.2 le_rfl⟩⟩
  filter_upwards [ae_lt_top_of_eLpNorm_ne_top (zero_lt_one.trans hp).ne'
    (eLpNorm_tsum_iSup_Iic_lt_top hq hq_top hf hmeas hsub hp hp_top hfn).ne] with ω hω
  have hsum : ∑' t, (⨆ j : Iic n, ‖f j ω t‖ₑ) ^ q.toReal ≠ ∞ :=
    ((ENNReal.rpow_lt_top_iff_of_pos (inv_pos.2 hq0)).1 hω).ne
  exact lp.isLUB_ofCoeffs_iSup_norm hq0 hsum

/-- **The coordinatewise running maximum lies in `Lᵖ(Ω; ℓ^q)`.** In the setting of
`TauCeti.eLpNorm_ofCoeffs_iSup_norm_Iic_le`, if `f n` lies in the Bochner space
`Lᵖ(Ω; ℓ^q(T; E))` for some `1 < p < ∞`, then the coordinatewise running maximum
`ω ↦ (t ↦ ⨆ j ≤ n, ‖f j ω t‖)` lies in `Lᵖ(Ω; ℓ^q(T))`. -/
theorem memLp_ofCoeffs_iSup_norm_Iic (hq : 1 < q) (hq_top : q ≠ ∞)
    (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ)
    (hmeas : ∀ t, ∀ j ≤ n, Measurable[ℱ j] fun ω ↦ ‖f j ω t‖ₑ)
    (hsub : ∀ t, ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s →
      ∫⁻ ω in s, ‖f j ω t‖ₑ ∂μ ≤ ∫⁻ ω in s, ‖f n ω t‖ₑ ∂μ) {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ∞) (hfn : MemLp (f n) p μ) :
    MemLp (fun ω ↦ lp.ofCoeffs (E := fun _ ↦ ℝ) q fun t ↦ ⨆ j : Iic n, ‖f j ω t‖) p μ :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans hp)).2 <|
    (eLpNorm_ofCoeffs_iSup_norm_le hq_top (x := fun j : Iic n ↦ f j)
      (fun j ↦ hf j j.property) p).trans_lt
      (eLpNorm_tsum_iSup_Iic_lt_top hq hq_top hf hmeas hsub hp hp_top hfn)

/-! ### Submartingale coordinates -/

section Submartingale

variable {f : ι → Ω → lp (fun _ : T ↦ ℝ) q}

/-- **Doob's inequality in `Lᵖ(Ω; ℓ^q)` for submartingale coordinates.** On a σ-finite filtration
indexed by a linear order with countably many times `j ≤ n`, let `f` be a process with values in
`ℓ^q(T)`, `1 < q < ∞`, whose levels up to time `n` are almost everywhere strongly measurable and
whose coordinates are submartingales on a cover, almost everywhere nonnegative at every time
`j < n`. For `1 < p < ∞`, the coordinatewise running maximum `ω ↦ (t ↦ ⨆ j ≤ n, |f j ω t|)` has
`Lᵖ(Ω; ℓ^q(T))` norm at most `max (p / (p - 1)) (q / (q - 1) · (p / q) ^ (1 / q))` times that of
`f n`. -/
theorem eLpNorm_ofCoeffs_iSup_norm_Iic_le_of_submartingaleOnCover (hq : 1 < q) (hq_top : q ≠ ∞)
    (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ)
    (hu : ∀ t, SubmartingaleOnCover (fun j ω ↦ f j ω t) ℱ μ)
    (hnn : ∀ t, ∀ j < n, 0 ≤ᵐ[μ] fun ω ↦ f j ω t) {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun ω ↦ lp.ofCoeffs (E := fun _ ↦ ℝ) q fun t ↦ ⨆ j : Iic n, ‖f j ω t‖)
        (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (max (p / (p - 1))
          (q.toReal / (q.toReal - 1) * (p / q.toReal) ^ q.toReal⁻¹)) *
        eLpNorm (f n) (ENNReal.ofReal p) μ :=
  eLpNorm_ofCoeffs_iSup_norm_Iic_le hq hq_top hf
    (fun t j _ ↦ measurable_eNorm.comp ((hu t).stronglyAdapted j).measurable)
    (fun t j hj _ hs ↦ (hu t).setLIntegral_eNorm_le hj (fun h ↦ ae_restrict_of_ae (hnn t j h)) hs)
    hp

/-- In the setting of `TauCeti.eLpNorm_ofCoeffs_iSup_norm_Iic_le_of_submartingaleOnCover`, let
`f n ∈ Lᵖ(Ω; ℓ^q(T))` for some `1 < p < ∞`. Then on almost every path every coordinate `t` of the
coordinatewise running maximum, an element of `ℓ^q(T)`, is the least upper bound of the values
`|f j ω t|`, `j ≤ n`. -/
theorem ae_isLUB_ofCoeffs_iSup_norm_Iic_of_submartingaleOnCover (hq : 1 < q) (hq_top : q ≠ ∞)
    (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ)
    (hu : ∀ t, SubmartingaleOnCover (fun j ω ↦ f j ω t) ℱ μ)
    (hnn : ∀ t, ∀ j < n, 0 ≤ᵐ[μ] fun ω ↦ f j ω t) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    (hfn : MemLp (f n) p μ) :
    ∀ᵐ ω ∂μ, ∀ t, IsLUB (range fun j : Iic n ↦ ‖f j ω t‖)
      (lp.ofCoeffs (E := fun _ ↦ ℝ) q (fun t ↦ ⨆ j : Iic n, ‖f j ω t‖) t) :=
  ae_isLUB_ofCoeffs_iSup_norm_Iic hq hq_top hf
    (fun t j _ ↦ measurable_eNorm.comp ((hu t).stronglyAdapted j).measurable)
    (fun t j hj _ hs ↦ (hu t).setLIntegral_eNorm_le hj (fun h ↦ ae_restrict_of_ae (hnn t j h)) hs)
    hp hp_top hfn

/-- **The coordinatewise running maximum lies in `Lᵖ(Ω; ℓ^q)` for submartingale coordinates.** In
the setting of `TauCeti.eLpNorm_ofCoeffs_iSup_norm_Iic_le_of_submartingaleOnCover`, if `f n` lies in
the Bochner space `Lᵖ(Ω; ℓ^q(T))` for some `1 < p < ∞`, then so does the coordinatewise running
maximum. -/
theorem memLp_ofCoeffs_iSup_norm_Iic_of_submartingaleOnCover (hq : 1 < q) (hq_top : q ≠ ∞)
    (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ)
    (hu : ∀ t, SubmartingaleOnCover (fun j ω ↦ f j ω t) ℱ μ)
    (hnn : ∀ t, ∀ j < n, 0 ≤ᵐ[μ] fun ω ↦ f j ω t) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    (hfn : MemLp (f n) p μ) :
    MemLp (fun ω ↦ lp.ofCoeffs (E := fun _ ↦ ℝ) q fun t ↦ ⨆ j : Iic n, ‖f j ω t‖) p μ :=
  memLp_ofCoeffs_iSup_norm_Iic hq hq_top hf
    (fun t j _ ↦ measurable_eNorm.comp ((hu t).stronglyAdapted j).measurable)
    (fun t j hj _ hs ↦ (hu t).setLIntegral_eNorm_le hj (fun h ↦ ae_restrict_of_ae (hnn t j h)) hs)
    hp hp_top hfn

end Submartingale

/-! ### Martingales -/

section Martingale

variable [∀ t, NormedSpace ℝ (E t)] [∀ t, CompleteSpace (E t)]

omit [SigmaFiniteFiltration μ ℱ] in
/-- The coordinates of an `ℓ^q(T; E)`-valued martingale on a cover are martingales on a cover. -/
private theorem martingaleOnCover_apply (hf : MartingaleOnCover f ℱ μ) (t : T) :
    MartingaleOnCover (fun j ω ↦ f j ω t) ℱ μ := by
  simpa only [lp.evalCLM_apply] using hf.continuousLinearMap_comp (lp.evalCLM ℝ E q t)

/-- **Doob's inequality in `Lᵖ(Ω; ℓ^q)` for martingales.** On a σ-finite filtration indexed by a
linear order with countably many times `j ≤ n`, let `f` be a martingale on a cover with values in
`ℓ^q(T; E)`, `1 < q < ∞`. For `1 < p < ∞`, the coordinatewise running maximum
`ω ↦ (t ↦ ⨆ j ≤ n, ‖f j ω t‖)` has `Lᵖ(Ω; ℓ^q(T))` norm at most
`max (p / (p - 1)) (q / (q - 1) · (p / q) ^ (1 / q))` times the `Lᵖ(Ω; ℓ^q(T; E))` norm of `f n`. -/
theorem eLpNorm_ofCoeffs_iSup_norm_Iic_le_of_martingaleOnCover (hq : 1 < q) (hq_top : q ≠ ∞)
    (hf : MartingaleOnCover f ℱ μ) {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun ω ↦ lp.ofCoeffs (E := fun _ ↦ ℝ) q fun t ↦ ⨆ j : Iic n, ‖f j ω t‖)
        (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (max (p / (p - 1))
          (q.toReal / (q.toReal - 1) * (p / q.toReal) ^ q.toReal⁻¹)) *
        eLpNorm (f n) (ENNReal.ofReal p) μ :=
  eLpNorm_ofCoeffs_iSup_norm_Iic_le hq hq_top
    (fun j _ ↦ ((hf.stronglyAdapted j).mono (ℱ.le j)).aestronglyMeasurable)
    (fun t j _ ↦ ((martingaleOnCover_apply hf t).stronglyAdapted j).eNorm)
    (fun t _ hj _ hs ↦ (martingaleOnCover_apply hf t).setLIntegral_eNorm_le hj hs) hp

/-- In the setting of `TauCeti.eLpNorm_ofCoeffs_iSup_norm_Iic_le_of_martingaleOnCover`, let
`f n ∈ Lᵖ(Ω; ℓ^q(T; E))` for some `1 < p < ∞`. Then on almost every path every coordinate `t` of
the coordinatewise running maximum, an element of `ℓ^q(T)`, is the least upper bound of the norms
`‖f j ω t‖`, `j ≤ n`. -/
theorem ae_isLUB_ofCoeffs_iSup_norm_Iic_of_martingaleOnCover (hq : 1 < q) (hq_top : q ≠ ∞)
    (hf : MartingaleOnCover f ℱ μ) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    (hfn : MemLp (f n) p μ) :
    ∀ᵐ ω ∂μ, ∀ t, IsLUB (range fun j : Iic n ↦ ‖f j ω t‖)
      (lp.ofCoeffs (E := fun _ ↦ ℝ) q (fun t ↦ ⨆ j : Iic n, ‖f j ω t‖) t) :=
  ae_isLUB_ofCoeffs_iSup_norm_Iic hq hq_top
    (fun j _ ↦ ((hf.stronglyAdapted j).mono (ℱ.le j)).aestronglyMeasurable)
    (fun t j _ ↦ ((martingaleOnCover_apply hf t).stronglyAdapted j).eNorm)
    (fun t _ hj _ hs ↦ (martingaleOnCover_apply hf t).setLIntegral_eNorm_le hj hs) hp hp_top hfn

/-- **The coordinatewise running maximum of a martingale lies in `Lᵖ(Ω; ℓ^q)`.** In the setting of
`TauCeti.eLpNorm_ofCoeffs_iSup_norm_Iic_le_of_martingaleOnCover`, if `f n` lies in the Bochner
space `Lᵖ(Ω; ℓ^q(T; E))` for some `1 < p < ∞`, then the coordinatewise running maximum
`ω ↦ (t ↦ ⨆ j ≤ n, ‖f j ω t‖)` lies in `Lᵖ(Ω; ℓ^q(T))`. -/
theorem memLp_ofCoeffs_iSup_norm_Iic_of_martingaleOnCover (hq : 1 < q) (hq_top : q ≠ ∞)
    (hf : MartingaleOnCover f ℱ μ) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    (hfn : MemLp (f n) p μ) :
    MemLp (fun ω ↦ lp.ofCoeffs (E := fun _ ↦ ℝ) q fun t ↦ ⨆ j : Iic n, ‖f j ω t‖) p μ :=
  memLp_ofCoeffs_iSup_norm_Iic hq hq_top
    (fun j _ ↦ ((hf.stronglyAdapted j).mono (ℱ.le j)).aestronglyMeasurable)
    (fun t j _ ↦ ((martingaleOnCover_apply hf t).stronglyAdapted j).eNorm)
    (fun t _ hj _ hs ↦ (martingaleOnCover_apply hf t).setLIntegral_eNorm_le hj hs) hp hp_top hfn

end Martingale

end TauCeti
