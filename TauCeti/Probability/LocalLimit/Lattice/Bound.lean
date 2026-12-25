/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.MaximalSpan.Basic
public import Mathlib.Probability.IdentDistrib
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.LocalLimit.RealLattice
import TauCeti.Probability.Moments.Bernstein.Basic

/-!
# Bounds for the point probabilities of lattice sums

Let `X 0, X 1, …` be independent, identically distributed and integer valued, not almost surely
constant, and let `Sₙ = X 0 + ⋯ + X (n - 1)`. The lattice local limit theorem describes
`√n P(Sₙ = k)` up to an error that tends to `0` as `n → ∞`, uniformly in `k`. This file records
three bounds that hold for every `n ≥ 1`.

* `P(Sₙ = k) ≤ C / √n` for every `k`, without any moment hypothesis.
* `P(Sₙ = k) ≤ C √n / (n + (k - n m)²)` for every `k`, when `X 0` is square integrable of mean `m`.
  For `k` at distance at most `√n` from the mean this is the first bound; farther away it gains the
  factor `n / (k - n m)²`, which the error term of the local limit theorem hides.
* `P(Sₙ = k) ≤ (C / √n) exp (-(n m - k)² / (8 n E[X 0 ²]))` for `k ≤ n m` when `X 0` is moreover
  nonnegative. Below the mean, a square-integrable nonnegative variable has Gaussian tails.

For real variables in a domain of attraction, `TauCeti.Probability.LocalLimit.UniformBound` bounds
the mass of every interval at the scale of the norming constants. The first bound here does not
assume that the normalized sums converge in distribution.

## Main results

* `TauCeti.Probability.exists_sqrt_mul_measureReal_sum_le`: the uniform bound.
* `TauCeti.Probability.exists_add_sq_mul_measureReal_sum_le`: the bound with the decay in `k`.
* `TauCeti.Probability.exists_sqrt_mul_measureReal_sum_le_mul_exp`: the exponential bound below the
  mean, for nonnegative variables.

## References

* V. V. Petrov, *Sums of Independent Random Variables*, Springer (1975), Chapter III, for the
  uniform bound (as a bound for the concentration function of a sum), and Chapter VII, for local
  limit theorems.
* L. Addario-Berry, L. Devroye and S. Janson, *Sub-Gaussian tail bounds for the width and height of
  conditioned Galton–Watson trees*, arXiv:1011.4121v1, Lemma 2.1, p. 6, for the
  exponential bound below the mean, for variables of mean `1`; it is attributed there to S. Janson,
  *Random cutting and records in deterministic and random trees* (2006).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℤ} {d : ℕ}

/-- **The point probabilities of a lattice sum are `O(1 / √n)`.** Let `X 0, X 1, …` be independent,
identically distributed and integer valued, with a maximal span, that is, not almost surely
constant. Then `√n P(X 0 + ⋯ + X (n - 1) = k)` is bounded uniformly in `n` and `k`. No moment is
assumed. -/
theorem exists_sqrt_mul_measureReal_sum_le (X : ℕ → Ω → ℤ) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hspan : (P.map (X 0)).HasMaximalSpan c d) :
    ∃ C : ℝ, ∀ (n : ℕ) (k : ℤ),
      √(n : ℝ) * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} ≤ C := by
  have := hindep.isProbabilityMeasure
  have hd : (0 : ℝ) < d := by exact_mod_cast hspan.pos
  set v := (Var[fun ω ↦ (X 0 ω : ℝ); P]).toNNReal
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (localLimit_lattice_of_hasMaximalSpan X hindep hident hspan 1 one_pos)
  refine ⟨max √(N : ℝ) (d * (gaussianPDFReal 0 v 0 + 1)), fun n k ↦ ?_⟩
  rcases le_total n N with hn | hn
  · refine le_max_of_le_left ?_
    calc √(n : ℝ) * P.real _ ≤ √(n : ℝ) * 1 := by gcongr; exact measureReal_le_one
      _ ≤ √(N : ℝ) := by rw [mul_one]; gcongr
  refine le_max_of_le_right ?_
  by_cases hk : (d : ℤ) ∣ k - n * c
  · obtain ⟨j, hj⟩ := hk
    obtain rfl : k = n * c + d * j := by rw [← hj]; ring
    have h := (abs_le.1 (hN n hn j)).2
    have hg := gaussianPDFReal_le_self 0 v
      ((n * c + d * j - n * P[fun ω ↦ (X 0 ω : ℝ)]) / √(n : ℝ))
    rw [← div_le_iff₀' hd, mul_div_right_comm]
    linarith
  · -- The sum lies in `n c + dℤ` almost surely.
    rw [measureReal_sum_eq_zero_of_not_dvd hident (ae_iff.1 hspan.ae_dvd_sub) hk, mul_zero]
    have := gaussianPDFReal_nonneg 0 v 0
    positivity

/-- The uniform bound for the sum over a finite set of indices of independent, identically
distributed integer variables, with `#t + 1` in place of `#t` to include the empty set. -/
private theorem measure_sum_eq_le {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {C : ℝ}
    (hC : ∀ (n : ℕ) (k : ℤ), √(n : ℝ) * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} ≤ C)
    (t : Finset ℕ) (j : ℤ) :
    P {ω | ∑ i ∈ t, X i ω = j} ≤ ENNReal.ofReal ((C + 1) / √(t.card + 1 : ℝ)) := by
  have := hindep.isProbabilityMeasure
  have hlaw (t : Finset ℕ) := (hindep.hasLaw_finset_sum_convolutionPower
    (fun i ↦ ⟨(hident i).aemeasurable_fst, (hident i).map_eq⟩) t).measureReal_eq (p := (· = j))
      .of_discrete
  have h := hC t.card j
  have ht := hlaw t
  have hr := hlaw (Finset.range t.card)
  rw [Finset.card_range] at hr
  simp only [Finset.sum_apply] at ht hr
  rw [hr, ← ht] at h
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀' (by positivity)).2 ?_)
  calc √(t.card + 1 : ℝ) * P.real {ω | ∑ i ∈ t, X i ω = j}
      ≤ (√(t.card : ℝ) + 1) * P.real {ω | ∑ i ∈ t, X i ω = j} := by
        gcongr
        simpa using Real.sqrt_add_le_add_sqrt (t.card : ℝ) 1
    _ ≤ C + 1 := by
        rw [add_mul, one_mul]
        exact add_le_add h measureReal_le_one

/-- The mean square deviation of a sum of independent, identically distributed, square-integrable
integer variables from its mean, as a lower Lebesgue integral. -/
private theorem lintegral_sq_sum_sub_eq {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX : MemLp (fun ω ↦ (X 0 ω : ℝ)) 2 P)
    (s : Finset ℕ) :
    ∫⁻ ω, ENNReal.ofReal
        ((((∑ i ∈ s, X i ω : ℤ) : ℝ) - s.card * P[fun ω ↦ (X 0 ω : ℝ)]) ^ 2) ∂P =
      ENNReal.ofReal (s.card * Var[fun ω ↦ (X 0 ω : ℝ); P]) := by
  have := hindep.isProbabilityMeasure
  have hcast (i : ℕ) : IdentDistrib (fun ω ↦ (X i ω : ℝ)) (fun ω ↦ (X 0 ω : ℝ)) P P :=
    (hident i).comp (measurable_of_countable _)
  have hmem (i : ℕ) : MemLp (fun ω ↦ (X i ω : ℝ)) 2 P := (hcast i).memLp_iff.2 hX
  have hmean : ∫ ω, (∑ i ∈ s, fun ω ↦ (X i ω : ℝ)) ω ∂P = s.card * P[fun ω ↦ (X 0 ω : ℝ)] := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ ↦ (hmem i).integrable one_le_two,
      Finset.sum_congr rfl fun i _ ↦ (hcast i).integral_eq, Finset.sum_const, nsmul_eq_mul]
  have hvar : Var[∑ i ∈ s, fun ω ↦ (X i ω : ℝ); P] = s.card * Var[fun ω ↦ (X 0 ω : ℝ); P] := by
    rw [IndepFun.variance_sum (fun i _ ↦ hmem i) fun i _ j _ hij ↦ (hindep.indepFun hij).comp
        (measurable_of_countable Int.cast) (measurable_of_countable Int.cast),
      Finset.sum_congr rfl fun i _ ↦ (hcast i).variance_eq, Finset.sum_const, nsmul_eq_mul]
  rw [← hvar, ofReal_variance (memLp_finsetSum' s fun i _ ↦ hmem i), evariance_eq_lintegral_ofReal,
    hmean]
  simp

/-- Split the first `n` indices into `s` and a set `t` with `n ≤ 2 (#t + 1)`. On the event that the
sum of all `n` variables is `k`, a function `f` of the sum over `s` has integral at most
`(C + 1) √2 / √n` times its integral over the whole space: whatever the sum over `s` is, the sum
over `t` then has a prescribed value. -/
private theorem setLIntegral_comp_sum_le {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {C : ℝ}
    (hC : ∀ (n : ℕ) (k : ℤ), √(n : ℝ) * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} ≤ C)
    {n : ℕ} (hn : 0 < n) {s t : Finset ℕ} (hst : Disjoint s t) (hun : s ∪ t = Finset.range n)
    (ht : n ≤ 2 * (t.card + 1)) (k : ℤ) (f : ℤ → ℝ≥0∞) :
    ∫⁻ ω in {ω | ∑ i ∈ Finset.range n, X i ω = k}, f (∑ i ∈ s, X i ω) ∂P ≤
      ENNReal.ofReal ((C + 1) * √2 / √(n : ℝ)) * ∫⁻ ω, f (∑ i ∈ s, X i ω) ∂P := by
  have := hindep.isProbabilityMeasure
  have hm (i : ℕ) : AEMeasurable (X i) P := (hident i).aemeasurable_fst
  have hsm (s : Finset ℕ) : AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) P :=
    Finset.aemeasurable_fun_sum s fun i _ ↦ hm i
  have hind : IndepFun (fun ω ↦ ∑ i ∈ s, X i ω) (fun ω ↦ ∑ i ∈ t, X i ω) P := by
    have h := (hindep.indepFun_finset₀ s t hst hm).comp
      (φ := fun x : s → ℤ ↦ ∑ i, x i) (ψ := fun x : t → ℤ ↦ ∑ i, x i)
      (measurable_of_countable _) (measurable_of_countable _)
    have hsum (u : Finset ℕ) (ω : Ω) : ∑ i : u, X i ω = ∑ i ∈ u, X i ω :=
      Finset.sum_coe_sort u fun i ↦ X i ω
    simpa only [Function.comp_def, hsum] using h
  have hC0 : 0 ≤ C := by simpa using hC 0 0
  have hb : ENNReal.ofReal ((C + 1) / √(t.card + 1 : ℝ)) ≤
      ENNReal.ofReal ((C + 1) * √2 / √(n : ℝ)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← Real.sqrt_mul zero_le_two]
    gcongr
    exact_mod_cast ht
  simp only [← hun, Finset.sum_union hst]
  refine hind.setLIntegral_comp_le_mul_lintegral (hsm s) (hsm t)
    (s := {p : ℤ × ℤ | p.1 + p.2 = k}) .of_discrete (f := f)
    (measurable_of_countable _) (.of_forall fun j ↦ ?_)
  rw [Measure.map_apply_of_aemeasurable (hsm t) .of_discrete]
  simpa only [Set.preimage_ofPred_eq, ← eq_sub_iff_add_eq'] using
    (measure_sum_eq_le hindep hident hC t (k - j)).trans hb

/-- On the event that the sum of all `n` variables is `k`, the squared deviation from its mean of
the sum over `s` has integral at most `#s Var[X 0] (C + 1) √2 / √n`; see
`setLIntegral_comp_sum_le` for the conditions on `s`. -/
private theorem setLIntegral_sq_sum_sub_le {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX : MemLp (fun ω ↦ (X 0 ω : ℝ)) 2 P) {C : ℝ}
    (hC : ∀ (n : ℕ) (k : ℤ), √(n : ℝ) * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} ≤ C)
    {n : ℕ} (hn : 0 < n) {s t : Finset ℕ} (hst : Disjoint s t) (hun : s ∪ t = Finset.range n)
    (ht : n ≤ 2 * (t.card + 1)) (k : ℤ) :
    ∫⁻ ω in {ω | ∑ i ∈ Finset.range n, X i ω = k},
        ENNReal.ofReal ((((∑ i ∈ s, X i ω : ℤ) : ℝ) - s.card * P[fun ω ↦ (X 0 ω : ℝ)]) ^ 2) ∂P ≤
      ENNReal.ofReal (s.card * Var[fun ω ↦ (X 0 ω : ℝ); P]) *
        ENNReal.ofReal ((C + 1) * √2 / √(n : ℝ)) := by
  rw [← lintegral_sq_sum_sub_eq hindep hident hX,
    mul_comm _ (ENNReal.ofReal ((C + 1) * √2 / √(n : ℝ)))]
  exact setLIntegral_comp_sum_le hindep hident hC hn hst hun ht k
    fun j ↦ ENNReal.ofReal (((j : ℝ) - s.card * P[fun ω ↦ (X 0 ω : ℝ)]) ^ 2)

/-- The bound of `sq_mul_measureReal_sum_le` in `ℝ≥0∞`. The sum is split into two halves: if it is
`k`, one half is far from its mean, and the other half takes a prescribed value with probability
`O(1 / √n)`. -/
private theorem ofReal_sq_mul_measure_sum_le {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX : MemLp (fun ω ↦ (X 0 ω : ℝ)) 2 P) {C : ℝ}
    (hC : ∀ (n : ℕ) (k : ℤ), √(n : ℝ) * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} ≤ C)
    {n : ℕ} (hn : 0 < n) (k : ℤ) :
    ENNReal.ofReal ((k - n * P[fun ω ↦ (X 0 ω : ℝ)]) ^ 2) *
        P {ω | ∑ i ∈ Finset.range n, X i ω = k} ≤
      ENNReal.ofReal (2 * (n * Var[fun ω ↦ (X 0 ω : ℝ); P] * ((C + 1) * √2 / √(n : ℝ)))) := by
  have := hindep.isProbabilityMeasure
  have _hC0 : 0 ≤ C := by simpa using hC 0 0
  set m := P[fun ω ↦ (X 0 ω : ℝ)]
  set v := Var[fun ω ↦ (X 0 ω : ℝ); P]
  set E := {ω | ∑ i ∈ Finset.range n, X i ω = k}
  let D (s : Finset ℕ) (ω : Ω) := ((∑ i ∈ s, X i ω : ℤ) : ℝ) - s.card * m
  have hD (s : Finset ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal (D s ω ^ 2)) P :=
    (measurable_of_countable fun j : ℤ ↦
      ENNReal.ofReal (((j : ℝ) - s.card * m) ^ 2)).comp_aemeasurable
        (Finset.aemeasurable_fun_sum s fun i _ ↦ (hident i).aemeasurable_fst)
  let s := Finset.range (n / 2)
  let t := Finset.Ico (n / 2) n
  have hst : Disjoint s t := by
    simpa only [s, Finset.range_eq_Ico] using Finset.Ico_disjoint_Ico_consecutive 0 (n / 2) n
  have hun : s ∪ t = Finset.range n := by
    simpa only [s, Finset.range_eq_Ico] using
      Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.div_le_self n 2)
  have hs : s.card = n / 2 := Finset.card_range _
  have ht : t.card = n - n / 2 := Nat.card_Ico _ _
  have hcard : (s.card : ℝ) + t.card = n := by norm_cast; omega
  have hsplit : ∀ ω ∈ E, (k - n * m : ℝ) = D s ω + D t ω := fun ω hω ↦ by
    rw [← hcard, ← hω.out, ← hun, Finset.sum_union hst]
    push_cast [D]
    ring
  have _hv : 0 ≤ v := variance_nonneg _ _
  calc ENNReal.ofReal ((k - n * m) ^ 2) * P E
      = ∫⁻ _ in E, ENNReal.ofReal ((k - n * m) ^ 2) ∂P := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ ω in E, 2 * (ENNReal.ofReal (D s ω ^ 2) + ENNReal.ofReal (D t ω ^ 2)) ∂P := by
        refine setLIntegral_mono_ae (((hD s).add (hD t)).const_mul 2).restrict
          (.of_forall fun ω hω ↦ ?_)
        rw [hsplit ω hω, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
          ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
        exact ENNReal.ofReal_le_ofReal add_sq_le
    _ = 2 * (∫⁻ ω in E, ENNReal.ofReal (D s ω ^ 2) ∂P +
          ∫⁻ ω in E, ENNReal.ofReal (D t ω ^ 2) ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left' (hD s).restrict]
    _ ≤ 2 * (ENNReal.ofReal (s.card * v) * ENNReal.ofReal ((C + 1) * √2 / √(n : ℝ)) +
          ENNReal.ofReal (t.card * v) * ENNReal.ofReal ((C + 1) * √2 / √(n : ℝ))) := by
        gcongr
        · exact setLIntegral_sq_sum_sub_le hindep hident hX hC hn hst hun (by omega) k
        · exact setLIntegral_sq_sum_sub_le hindep hident hX hC hn hst.symm
            (Finset.union_comm s t ▸ hun) (by omega) k
    _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, hcard,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_mul zero_le_two]

/-- The part of the bound that decays in `k`: `(k - n m)² P(Sₙ = k) ≤ 2 √2 Var[X 0] (C + 1) √n` for
`n ≥ 1`, where `m` is the mean and `C` is a constant for the uniform bound. -/
private theorem sq_mul_measureReal_sum_le {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX : MemLp (fun ω ↦ (X 0 ω : ℝ)) 2 P) {C : ℝ}
    (hC : ∀ (n : ℕ) (k : ℤ), √(n : ℝ) * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} ≤ C)
    {n : ℕ} (hn : 0 < n) (k : ℤ) :
    (k - n * P[fun ω ↦ (X 0 ω : ℝ)]) ^ 2 * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} ≤
      2 * √2 * Var[fun ω ↦ (X 0 ω : ℝ); P] * (C + 1) * √(n : ℝ) := by
  have := hindep.isProbabilityMeasure
  have hC0 : 0 ≤ C := by simpa using hC 0 0
  have hE := ofReal_sq_mul_measure_sum_le hindep hident hX hC hn k
  set v := Var[fun ω ↦ (X 0 ω : ℝ); P]
  have _hv : 0 ≤ v := variance_nonneg _ _
  rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hE
  refine hE.trans_eq ?_
  calc 2 * (n * v * ((C + 1) * √2 / √(n : ℝ))) = 2 * √2 * v * (C + 1) * (n / √(n : ℝ)) := by ring
    _ = 2 * √2 * v * (C + 1) * √(n : ℝ) := by rw [Real.div_sqrt]

/-- **The point probabilities of a lattice sum away from the mean.** Let `X 0, X 1, …` be
independent, identically distributed, integer valued and square integrable, with a maximal span,
that is, not almost surely constant, and let `m` be their mean. Then
`(n + (k - n m)²) P(X 0 + ⋯ + X (n - 1) = k) ≤ C √n` for a constant `C`, all `n` and all `k`. -/
theorem exists_add_sq_mul_measureReal_sum_le (X : ℕ → Ω → ℤ) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hspan : (P.map (X 0)).HasMaximalSpan c d)
    (hX : MemLp (fun ω ↦ (X 0 ω : ℝ)) 2 P) :
    ∃ C : ℝ, ∀ (n : ℕ) (k : ℤ),
      (n + (k - n * P[fun ω ↦ (X 0 ω : ℝ)]) ^ 2) *
        P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} ≤ C * √(n : ℝ) := by
  obtain ⟨C, hC⟩ := exists_sqrt_mul_measureReal_sum_le X hindep hident hspan
  refine ⟨C + 2 * √2 * Var[fun ω ↦ (X 0 ω : ℝ); P] * (C + 1), fun n k ↦ ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [hk.symm]
  have hfar := sq_mul_measureReal_sum_le hindep hident hX hC hn k
  set p := P.real {ω | ∑ i ∈ Finset.range n, X i ω = k}
  have hnear : n * p ≤ C * √(n : ℝ) := by
    calc n * p = √(n : ℝ) * p * √(n : ℝ) := by
          rw [mul_right_comm, Real.mul_self_sqrt n.cast_nonneg]
      _ ≤ C * √(n : ℝ) := by gcongr; exact hC n k
  linarith

/-- Split the first `n` indices as in `setLIntegral_comp_sum_le`. For nonnegative variables, the sum
of all `n` variables is `k` while the sum over `s` is at least `ε` below its mean with probability
at most `(C + 1) √2 / √n · exp (-ε² / (2 n E[X 0 ²]))`. If `X 0` is not square integrable, then
`E[X 0 ²] = 0` by the convention of the integral, and the exponential factor is `1`. -/
private theorem measureReal_sum_eq_inter_le {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (h0 : ∀ᵐ ω ∂P, 0 ≤ X 0 ω) {C : ℝ}
    (hC : ∀ (n : ℕ) (k : ℤ), √(n : ℝ) * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} ≤ C)
    {n : ℕ} (hn : 0 < n) {s t : Finset ℕ} (hst : Disjoint s t) (hun : s ∪ t = Finset.range n)
    (ht : n ≤ 2 * (t.card + 1)) (k : ℤ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real ({ω | ((∑ i ∈ s, X i ω : ℤ) : ℝ) ≤ s.card * P[fun ω ↦ (X 0 ω : ℝ)] - ε} ∩
        {ω | ∑ i ∈ Finset.range n, X i ω = k}) ≤
      (C + 1) * √2 / √(n : ℝ) * Real.exp (-ε ^ 2 / (2 * (n * P[fun ω ↦ (X 0 ω : ℝ) ^ 2]))) := by
  have := hindep.isProbabilityMeasure
  have _hC0 : 0 ≤ C := by simpa using hC 0 0
  have hcast (i : ℕ) : IdentDistrib (fun ω ↦ (X i ω : ℝ)) (fun ω ↦ (X 0 ω : ℝ)) P P :=
    (hident i).comp (measurable_of_countable _)
  set A := {j : ℤ | (j : ℝ) ≤ s.card * P[fun ω ↦ (X 0 ω : ℝ)] - ε}
  have hA : NullMeasurableSet {ω | ∑ i ∈ s, X i ω ∈ A} P :=
    (Finset.aemeasurable_fun_sum s fun i _ ↦ (hident i).aemeasurable_fst).nullMeasurable
      .of_discrete
  -- The sum over `s` alone is far below its mean with small probability.
  have htail : P.real {ω | ∑ i ∈ s, X i ω ∈ A} ≤
      Real.exp (-ε ^ 2 / (2 * (n * P[fun ω ↦ (X 0 ω : ℝ) ^ 2]))) := by
    by_cases hX : MemLp (fun ω ↦ (X 0 ω : ℝ)) 2 P
    swap
    · rw [integral_undef (mt (memLp_two_iff_integrable_sq
        (hcast 0).aemeasurable_fst.aestronglyMeasurable).2 hX)]
      simp
    have hcard : (s.card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_card (hun ▸ Finset.subset_union_left)).trans_eq
        (Finset.card_range n)
    have h := (hindep.comp (fun _ ↦ (Int.cast : ℤ → ℝ)) fun _ ↦
      measurable_of_countable _).measureReal_sum_le_sub_le_of_nonneg (s := s) (ε := ε)
        (v := n * P[fun ω ↦ (X 0 ω : ℝ) ^ 2]) (fun i _ ↦ (hcast i).memLp_iff.2 hX)
        (fun i _ ↦ (hcast i).symm.ae_snd (p := fun x ↦ 0 ≤ x) measurableSet_Ici
          (h0.mono fun ω hω ↦ Int.cast_nonneg hω)) ?_ hε
    · simpa [A, Function.comp_def, (hcast _).integral_eq] using h
    · have hsq (i : ℕ) : ∫ ω, (X i ω : ℝ) ^ 2 ∂P = P[fun ω ↦ (X 0 ω : ℝ) ^ 2] :=
        ((hcast i).comp (measurable_id.pow_const 2)).integral_eq
      simp only [Function.comp_apply, hsq, Finset.sum_const, nsmul_eq_mul]
      gcongr
  have h := setLIntegral_comp_sum_le hindep hident hC hn hst hun ht k (A.indicator 1)
  have hind (ω : Ω) : A.indicator (1 : ℤ → ℝ≥0∞) (∑ i ∈ s, X i ω) =
      {ω | ∑ i ∈ s, X i ω ∈ A}.indicator 1 ω := by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  simp only [hind] at h
  have hA' := hA.mono_ac (Measure.restrict_le_self (s :=
    {ω | ∑ i ∈ Finset.range n, X i ω = k})).absolutelyContinuous
  rw [lintegral_indicator_one₀ hA, lintegral_indicator_one₀ hA', Measure.restrict_apply₀ hA'] at h
  have h' := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h'
  exact h'.trans (by gcongr; exact htail)

/-- **The point probabilities of a sum of nonnegative variables below the mean.** Let
`X 0, X 1, …` be independent, identically distributed, with values in `ℕ` almost surely, and with a
maximal span, that is, not almost surely constant, and let `m` be their mean. Then
`√n P(X 0 + ⋯ + X (n - 1) = k) ≤ C exp (-(n m - k)² / (8 n E[X 0 ²]))` for a constant `C`, all `n`
and all `k ≤ n m`. If `X 0` is not square integrable, then `E[X 0 ²] = 0` by the convention of the
integral, and the exponential factor is `1`. -/
theorem exists_sqrt_mul_measureReal_sum_le_mul_exp (X : ℕ → Ω → ℤ) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hspan : (P.map (X 0)).HasMaximalSpan c d)
    (h0 : ∀ᵐ ω ∂P, 0 ≤ X 0 ω) :
    ∃ C : ℝ, ∀ (n : ℕ) (k : ℤ), (k : ℝ) ≤ n * P[fun ω ↦ (X 0 ω : ℝ)] →
      √(n : ℝ) * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} ≤
        C * Real.exp (-(n * P[fun ω ↦ (X 0 ω : ℝ)] - k) ^ 2 /
          (8 * n * P[fun ω ↦ (X 0 ω : ℝ) ^ 2])) := by
  have := hindep.isProbabilityMeasure
  obtain ⟨C, hC⟩ := exists_sqrt_mul_measureReal_sum_le X hindep hident hspan
  have _hC0 : 0 ≤ C := by simpa using hC 0 0
  refine ⟨2 * ((C + 1) * √2), fun n k hk ↦ ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [CharP.cast_eq_zero, Real.sqrt_zero, zero_mul]
    positivity
  set m := P[fun ω ↦ (X 0 ω : ℝ)]
  set M := P[fun ω ↦ (X 0 ω : ℝ) ^ 2]
  set E := {ω | ∑ i ∈ Finset.range n, X i ω = k}
  let s := Finset.range (n / 2)
  let t := Finset.Ico (n / 2) n
  let A (s : Finset ℕ) := {ω | ((∑ i ∈ s, X i ω : ℤ) : ℝ) ≤ s.card * m - (n * m - k) / 2}
  have hst : Disjoint s t := by
    simpa only [s, Finset.range_eq_Ico] using Finset.Ico_disjoint_Ico_consecutive 0 (n / 2) n
  have hun : s ∪ t = Finset.range n := by
    simpa only [s, Finset.range_eq_Ico] using
      Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.div_le_self n 2)
  have hs : s.card = n / 2 := Finset.card_range _
  have ht : t.card = n - n / 2 := Nat.card_Ico _ _
  have hcard : (s.card : ℝ) + t.card = n := by norm_cast; omega
  have hε : 0 ≤ (n * m - k) / 2 := by linarith
  -- One of the two halves is at least `(n m - k) / 2` below its mean.
  have hsub : E ⊆ (A s ∩ E) ∪ (A t ∩ E) := fun ω hω ↦ by
    have hsum : ((∑ i ∈ s, X i ω : ℤ) : ℝ) + (∑ i ∈ t, X i ω : ℤ) = k := by
      rw [← hω.out, ← hun, Finset.sum_union hst, Int.cast_add]
    have hm : (s.card : ℝ) * m + t.card * m = n * m := by rw [← add_mul, hcard]
    have h : ((∑ i ∈ s, X i ω : ℤ) : ℝ) ≤ s.card * m - (n * m - k) / 2 ∨
        ((∑ i ∈ t, X i ω : ℤ) : ℝ) ≤ t.card * m - (n * m - k) / 2 := by
      by_contra! h
      linarith
    exact h.imp (⟨·, hω⟩) (⟨·, hω⟩)
  have hhalf := (measureReal_mono hsub).trans <| (measureReal_union_le _ _).trans <| add_le_add
    (measureReal_sum_eq_inter_le hindep hident h0 hC hn hst hun (by omega) k hε)
    (measureReal_sum_eq_inter_le hindep hident h0 hC hn hst.symm
      (Finset.union_comm s t ▸ hun) (by omega) k hε)
  have hexp : -((n * m - k) / 2) ^ 2 / (2 * (n * M)) = -(n * m - k) ^ 2 / (8 * n * M) := by
    rw [div_pow, ← neg_div, div_div]
    congr 1
    ring
  rw [hexp] at hhalf
  generalize Real.exp _ = e at hhalf ⊢
  calc √(n : ℝ) * P.real E
      ≤ √(n : ℝ) * ((C + 1) * √2 / √(n : ℝ) * e + (C + 1) * √2 / √(n : ℝ) * e) := by gcongr
    _ = 2 * ((C + 1) * √2) * e := by field_simp; ring

end TauCeti.Probability
