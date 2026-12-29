/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.TailFunction
import TauCeti.Analysis.Asymptotics.RegularVariation.Norming
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence
import TauCeti.Analysis.Asymptotics.RegularVariation.TailFunction
import TauCeti.Probability.Distributions.Stable.PDF
import TauCeti.Probability.Independence.DistinguishedSummand
import TauCeti.Probability.LocalLimit.UniformBound
import TauCeti.Probability.Renewal.StableLimit

/-!
# Renewal sums with a large gap at small indices

Let `X 0, X 1, …` be independent nonnegative gaps with common law `F`, whose tail
`G(x) = F((x, ∞))` is regularly varying with index `-α`, `0 < α < 1`, and let
`S n = X 0 + ⋯ + X (n - 1)`. The sum `S n` reaches the level `x` typically when `n` is of the order
of `1 / G(x)`. This file bounds the contribution of the much smaller indices `n ≤ 1 / G(δ x)` to
the mass of a window, on the event that one of the gaps exceeds `γ x`:

```text
∑_{1 ≤ n ≤ 1 / G(δ x)} n ^ ℓ P(S n ∈ (z n - h, z n], max_{i < n} X i > γ x)
  ≤ C (1 + h) δ ^ η / (x G(x) ^ (ℓ + 1)),
```

for some `η > 0`, provided that `ℓ ≥ ⌊1 / α⌋ - 1`. The bound vanishes as `δ → 0`, uniformly in the
positions `z n` of the windows. For `α > 1/2` it applies with `ℓ = 0`. For `α ≤ 1/2` it does not,
and the first few sums may charge a window near `x` too much: this is why the strong renewal theorem
`x G(x) U((x - h, x]) → h sin(πα) / π` for the renewal measure `U` needs a condition on `F` when
`α ≤ 1/2`. The weights `n ^ ℓ` appear when the small indices are treated by induction on `ℓ`.

## Main results

* `ProbabilityTheory.iIndepFun.exists_sum_bigJump_le`: the bound displayed above.

## Implementation notes

Conditioning on the gap that exceeds `γ x` leaves a sum of `n - 1` gaps, whose windows have mass of
order `(1 + h) / a n` for a norming `a` with `n G(a n) → 1`. This gives `n G(γ x) (1 + h) / a n` for
each probability, and the sum of `n ^ (ℓ + 1) / a n` over `n ≤ 1 / G(δ x)` is dominated by its last
terms because `ℓ + 2 > 1 / α`. Potter's bound for `G` between `δ x` and `x` gives the power of `δ`.

## References

* F. Caravenna and R. Doney, *Local large deviations and the strong renewal theorem*, Electron. J.
  Probab. 24 (2019), paper no. 72, Lemma 4.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ≥0} {α : ℝ}

/-- For some norming `a`, the convolution powers `F^{∗n}` give windows of length `h` a mass of order
`(1 + h) / a (n + 1)`, uniformly in the position of the window. -/
private theorem exists_norming_mul_measureReal_convolutionPower_Ioc_le (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn (P.map (X 0)))) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧
      Tendsto (fun n : ℕ ↦ n * tailFn (P.map (X 0)) (a n)) atTop (𝓝 1) ∧
      ∃ C > 0, ∀ (n : ℕ) (y h : ℝ), 0 ≤ h → a (n + 1) *
        ((P.map (X 0)).convolutionPower n).real {p : ℝ≥0 | (p : ℝ) ∈ Ioc (y - h) y} ≤
          C * (1 + h) := by
  have := hindep.isProbabilityMeasure
  have := isProbabilityMeasure_positiveStableMeasure hα (Real.Gamma (1 - α))
  obtain ⟨⟨a, hpos, ha⟩, -⟩ := exists_norming_tendstoInDistribution hindep hid hα hF
  have hν : ¬ IsDegenerate (positiveStableMeasure α (Real.Gamma (1 - α))) := by
    rw [positiveStableMeasure_def]
    exact not_isDegenerate_stableMeasure
      (positiveStableScale_pos hα (Real.Gamma_pos_of_pos (sub_pos.2 hα.2))) _
  obtain ⟨C, hC⟩ := (hindep.comp (fun _ ↦ ((↑) : ℝ≥0 → ℝ))
    fun _ ↦ measurable_coe_nnreal_real).exists_abs_mul_measureReal_Icc_le (a := a) (b := 0)
      (fun i ↦ (hid i).comp measurable_coe_nnreal_real) hν
      (by simpa [arrival_def] using tendstoInDistribution_arrival_div hindep hid hα hF ha)
  -- Consecutive terms of the norming are comparable, as their ratio tends to `1`.
  have hratio : Tendsto (fun n ↦ a (n + 1) / a n) atTop (𝓝 1) := by
    simpa using (hF.isRegularlyVarying_natCeil_of_tendsto_mul (antitone_tailFn _)
      (neg_neg_of_pos hα.1) one_ne_zero ha).tendsto_div_of_natCeil (.inl one_ne_zero) tendsto_id
        (m := (· + 1)) (by
          simpa [inv_div] using (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero)
  obtain ⟨K, hK⟩ := hratio.bddAbove_range
  have hK (n : ℕ) : a (n + 1) ≤ K * a n := (div_le_iff₀ (hpos n)).1 (hK ⟨n, rfl⟩)
  have hK0 : 0 < K := pos_of_mul_pos_left ((hpos 1).trans_le (hK 0)) (hpos 0).le
  refine ⟨a, hpos, ha, K * |C| + 1, by positivity, fun n y h hh ↦ ?_⟩
  have hs : MeasurableSet {p : ℝ≥0 | (p : ℝ) ∈ Ioc (y - h) y} :=
    measurable_coe_nnreal_real measurableSet_Ioc
  have hwin : a n * ((P.map (X 0)).convolutionPower n).real {p : ℝ≥0 | (p : ℝ) ∈ Ioc (y - h) y} ≤
      C * (1 + h) := by
    rw [← (hasLaw_arrival hindep hid n).measureReal_eq hs]
    refine le_trans ?_ (hC n (y - h) h hh)
    rw [abs_of_pos (hpos n)]
    refine mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω ↦ ?_) (hpos n).le
    simpa [arrival_def] using Ioc_subset_Icc_self hω
  set p := ((P.map (X 0)).convolutionPower n).real {p : ℝ≥0 | (p : ℝ) ∈ Ioc (y - h) y}
  have hp : 0 ≤ p := measureReal_nonneg
  calc a (n + 1) * p ≤ K * (a n * p) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hK n) hp
    _ ≤ K * (|C| * (1 + h)) := by
        exact mul_le_mul_of_nonneg_left (hwin.trans (by gcongr; exact le_abs_self C)) hK0.le
    _ ≤ _ := by linarith

/-- The probability that `S n` lies in a window of length `h` while some gap exceeds `u` is at most
of order `n F((u, ∞)) (1 + h) / a n`. -/
private theorem measureReal_sum_mem_Ioc_and_exists_lt_le (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {a : ℕ → ℝ} (hpos : ∀ n, 0 < a n) {C h : ℝ}
    (hC : ∀ (n : ℕ) (y : ℝ), a (n + 1) *
      ((P.map (X 0)).convolutionPower n).real {p : ℝ≥0 | (p : ℝ) ∈ Ioc (y - h) y} ≤ C)
    {n : ℕ} (hn : n ≠ 0) (z u : ℝ) :
    P.real {ω | ∑ i ∈ Finset.range n, (X i ω : ℝ) ∈ Ioc (z - h) z ∧ ∃ i < n, u < X i ω} ≤
      tailFn (P.map (X 0)) u * C * (n / a n) := by
  have := hindep.isProbabilityMeasure
  have hX (i : ℕ) : HasLaw (X i) (P.map (X 0)) P := ⟨(hid i).aemeasurable_fst, (hid i).map_eq⟩
  have := (hX 0).isProbabilityMeasure_iff.1 ‹_›
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hC0 : 0 ≤ C := (mul_nonneg (hpos _).le measureReal_nonneg).trans (hC 0 0)
  have hle := hindep.measure_sum_mem_and_exists_mem_le hX (Finset.range (m + 1))
    (A := {p : ℝ≥0 | (p : ℝ) ∈ Ioc (z - h) z}) (E := {p : ℝ≥0 | u < p})
    (b := ENNReal.ofReal (C / a (m + 1))) (measurable_coe_nnreal_real measurableSet_Ioc)
    (measurableSet_lt measurable_const measurable_coe_nnreal_real) fun y ↦ by
      rw [Finset.card_range, Nat.add_sub_cancel,
        ENNReal.le_ofReal_iff_toReal_le (by finiteness) (div_nonneg hC0 (hpos _).le),
        le_div_iff₀' (hpos _)]
      refine le_of_eq_of_le ?_ (hC m (z - y))
      have hset : {r : ℝ≥0 | y + r ∈ {p : ℝ≥0 | (p : ℝ) ∈ Ioc (z - h) z}} =
          {p : ℝ≥0 | (p : ℝ) ∈ Ioc (z - y - h) (z - y)} := by
        ext p
        simp only [mem_ofPred_eq, NNReal.coe_add, mem_Ioc]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [hset, measureReal_def]
  have h := ENNReal.toReal_mono (by finiteness) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, Finset.card_range, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (div_nonneg hC0 (hpos _).le)] at h
  simp only [mem_ofPred_eq, NNReal.coe_sum, Finset.mem_range] at h
  refine h.trans_eq ?_
  rw [tailFn_def, measureReal_def]
  ring

/-- Potter's bound for `1 / F((·, ∞))` between `δ x` and `x`, for `0 < δ ≤ 1` and `δ x ≥ 1`. -/
private theorem exists_inv_tailFn_mul_le (F : Measure ℝ≥0) [IsFiniteMeasure F]
    (hF : IsRegularlyVarying (-α) (tailFn F)) {s : ℝ} (hs : s < α) :
    ∃ B > 0, ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ x, 1 ≤ δ * x →
      (tailFn F (δ * x))⁻¹ ≤ B * δ ^ s * (tailFn F x)⁻¹ := by
  have hFpos := hF.pos_of_antitone (antitone_tailFn F)
  obtain ⟨B, hB0, hB⟩ := hF.exists_forall_le_mul_rpow_mul_of_antitone (antitone_tailFn F) one_pos
    (neg_lt_neg hs)
  refine ⟨B, hB0, fun δ hδ x hx ↦ ?_⟩
  have hδ0 := hδ.1
  have hx0 : 0 < x := pos_of_mul_pos_right (one_pos.trans_le hx) hδ0.le
  have hGx := hFpos x
  have hGy := hFpos (δ * x)
  have h := hB (δ * x) x hx (mul_le_of_le_one_left hx0.le hδ.2)
  rw [show x / (δ * x) = δ⁻¹ by field_simp, Real.inv_rpow hδ0.le, Real.rpow_neg hδ0.le,
    inv_inv] at h
  rwa [← div_eq_mul_inv, inv_le_comm₀ hGy (by positivity), inv_div, div_le_iff₀' (by positivity)]

/-- The sum of the bounds `n ^ (ℓ + 1) F((γ x, ∞)) / a n` over `n ≤ 1 / F((δ x, ∞))`. The exponent
`η` depends on `α` only. -/
private theorem exists_tailFn_mul_sum_div_le (F : Measure ℝ≥0) [IsFiniteMeasure F] (hα : 0 < α)
    (hF : IsRegularlyVarying (-α) (tailFn F)) {a : ℕ → ℝ} (hpos : ∀ n, 0 < a n)
    (ha : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1)) :
    ∃ η > (0 : ℝ), ∀ γ > (0 : ℝ), ∀ ℓ : ℕ, ⌊α⁻¹⌋₊ ≤ ℓ + 1 → ∃ K > 0, ∀ δ ∈ Ioc (0 : ℝ) 1,
      ∀ x, 1 ≤ δ * x →
      tailFn F (γ * x) * ∑ n ∈ Finset.Icc 1 ⌊(tailFn F (δ * x))⁻¹⌋₊, (n : ℝ) ^ (ℓ + 1) / a n ≤
        K * (δ ^ η / (x * tailFn F x ^ (ℓ + 1))) := by
  have hanti := antitone_tailFn F
  have hFpos := hF.pos_of_antitone hanti
  -- Choose `s < α` with `s (⌊1 / α⌋ + 1) > 1`.
  have hκ : α⁻¹ < ⌊α⁻¹⌋₊ + 1 := Nat.lt_floor_add_one _
  have hκ0 : (0 : ℝ) < ⌊α⁻¹⌋₊ + 1 := by positivity
  obtain ⟨s, hs, hsα⟩ := exists_between (inv_lt_of_inv_lt₀ hα hκ)
  have hs0 : 0 < s := (inv_pos.2 hκ0).trans hs
  refine ⟨s * (⌊α⁻¹⌋₊ + 1) - 1, sub_pos.2 ((inv_lt_iff_one_lt_mul₀ hκ0).1 hs), fun γ hγ ℓ hℓ ↦ ?_⟩
  have hℓ' : (⌊α⁻¹⌋₊ : ℝ) ≤ ℓ + 1 := by exact_mod_cast hℓ
  obtain ⟨A, hA0, hA⟩ := exists_tailFn_mul_le_mul_tailFn F hF hγ
  obtain ⟨B, hB0, hB⟩ := exists_inv_tailFn_mul_le F hF hsα
  obtain ⟨K, hK0, hK⟩ := hF.exists_forall_sum_Icc_natFloor_inv_rpow_div_le hanti
    (neg_neg_of_pos hα) hpos one_ne_zero ha (β := ℓ + 1) (by rw [inv_neg, neg_neg]; linarith)
  refine ⟨A * K * B ^ (ℓ + 2), by positivity, fun δ hδ x hx ↦ ?_⟩
  have hδ0 := hδ.1
  have hx0 : 0 < x := pos_of_mul_pos_right (one_pos.trans_le hx) hδ0.le
  have hGx := hFpos x
  have hGy := hFpos (δ * x)
  have hpotter := hB δ hδ x hx
  have hsum := hK (δ * x) (one_pos.trans_le hx)
  rw [show ((ℓ : ℝ) + 1 + 1) = ((ℓ + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at hsum
  have hpow (n : ℕ) : (n : ℝ) ^ ((ℓ : ℝ) + 1) = (n : ℝ) ^ (ℓ + 1) := by
    rw [← Real.rpow_natCast]
    push_cast
    rfl
  simp only [hpow] at hsum
  have hδpow : (δ ^ s) ^ (ℓ + 2) / δ ≤ δ ^ (s * (⌊α⁻¹⌋₊ + 1) - 1) := by
    rw [← Real.rpow_mul_natCast hδ0.le, ← Real.rpow_sub_one hδ0.ne']
    refine Real.rpow_le_rpow_of_exponent_ge hδ0 hδ.2 ?_
    push_cast
    have := mul_le_mul_of_nonneg_left (show (⌊α⁻¹⌋₊ : ℝ) + 1 ≤ ℓ + 2 by linarith) hs0.le
    linarith
  calc _ ≤ A * tailFn F x * (K * ((B * δ ^ s * (tailFn F x)⁻¹) ^ (ℓ + 2) / (δ * x))) := by
        refine mul_le_mul (hA x) (hsum.trans ?_) (Finset.sum_nonneg fun n _ ↦ ?_) (by positivity)
        · gcongr
        · have := hpos n
          positivity
    _ = A * K * B ^ (ℓ + 2) * ((δ ^ s) ^ (ℓ + 2) / δ / (x * tailFn F x ^ (ℓ + 1))) := by
        rw [mul_pow, mul_pow, inv_pow, pow_succ (tailFn F x) (ℓ + 1)]
        field_simp
    _ ≤ _ := by gcongr

/-- **Sums with a large gap at small indices.** Let `X 0, X 1, …` be independent identically
distributed nonnegative random variables whose tail `G(x) = F((x, ∞))` is regularly varying with
index `-α`, `0 < α < 1`. There is `η > 0` such that for every `γ > 0` and every natural number
`ℓ ≥ ⌊1 / α⌋ - 1` some `C` satisfies

`∑_{1 ≤ n ≤ 1 / G(δ x)} n ^ ℓ P(X 0 + ⋯ + X (n - 1) ∈ (z n - h, z n], ∃ i < n, X i > γ x)`
`≤ C (1 + h) δ ^ η / (x G(x) ^ (ℓ + 1))`

for all `0 < δ ≤ 1`, all `x` with `δ x ≥ 1`, all `h ≥ 0` and all real sequences `z`. -/
theorem _root_.ProbabilityTheory.iIndepFun.exists_sum_bigJump_le (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn (P.map (X 0)))) :
    ∃ η > (0 : ℝ), ∀ γ > (0 : ℝ), ∀ ℓ : ℕ, ⌊α⁻¹⌋₊ ≤ ℓ + 1 → ∃ C > 0, ∀ δ ∈ Ioc (0 : ℝ) 1,
      ∀ x, 1 ≤ δ * x → ∀ h : ℝ, 0 ≤ h → ∀ z : ℕ → ℝ,
        ∑ n ∈ Finset.Icc 1 ⌊(tailFn (P.map (X 0)) (δ * x))⁻¹⌋₊, (n : ℝ) ^ ℓ *
          P.real {ω | ∑ i ∈ Finset.range n, (X i ω : ℝ) ∈ Ioc (z n - h) (z n) ∧
            ∃ i < n, γ * x < X i ω} ≤
          C * (1 + h) * δ ^ η / (x * tailFn (P.map (X 0)) x ^ (ℓ + 1)) := by
  have := hindep.isProbabilityMeasure
  obtain ⟨a, hpos, ha, C, hC0, hC⟩ :=
    exists_norming_mul_measureReal_convolutionPower_Ioc_le hindep hid hα hF
  obtain ⟨η, hη, hsum⟩ := exists_tailFn_mul_sum_div_le _ hα.1 hF hpos ha
  refine ⟨η, hη, fun γ hγ ℓ hℓ ↦ ?_⟩
  obtain ⟨K, hK0, hK⟩ := hsum γ hγ ℓ hℓ
  refine ⟨C * K, by positivity, fun δ hδ x hx h hh z ↦ ?_⟩
  set F := P.map (X 0)
  calc _ ≤ ∑ n ∈ Finset.Icc 1 ⌊(tailFn F (δ * x))⁻¹⌋₊,
        C * (1 + h) * (tailFn F (γ * x) * ((n : ℝ) ^ (ℓ + 1) / a n)) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
        refine (mul_le_mul_of_nonneg_left (measureReal_sum_mem_Ioc_and_exists_lt_le hindep hid hpos
          (fun n y ↦ hC n y h hh) hn0 (z n) (γ * x)) (by positivity)).trans_eq ?_
        ring
    _ = C * (1 + h) * (tailFn F (γ * x) *
        ∑ n ∈ Finset.Icc 1 ⌊(tailFn F (δ * x))⁻¹⌋₊, (n : ℝ) ^ (ℓ + 1) / a n) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ C * (1 + h) * (K * (δ ^ η / (x * tailFn F x ^ (ℓ + 1)))) := by
        exact mul_le_mul_of_nonneg_left (hK δ hδ x hx) (by positivity)
    _ = _ := by ring

end TauCeti.Probability
