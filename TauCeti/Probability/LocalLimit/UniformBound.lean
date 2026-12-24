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

/-!
# Bounds for the point probabilities of lattice sums

Let `X 0, X 1, …` be independent, identically distributed and integer valued, not almost surely
constant, and let `Sₙ = X 0 + ⋯ + X (n - 1)`. The lattice local limit theorem describes
`√n P(Sₙ = k)` up to an error that tends to `0` as `n → ∞`, uniformly in `k`. This file records two
bounds that hold for every `n ≥ 1` and every `k`.

* `P(Sₙ = k) ≤ C / √n`, without any moment hypothesis.
* `P(Sₙ = k) ≤ C √n / (n + (k - n m)²)` when `X 0` is square integrable of mean `m`. For `k` at
  distance at most `√n` from the mean this is the first bound; farther away it gains the factor
  `n / (k - n m)²`, which the error term of the local limit theorem hides.

## Main results

* `TauCeti.Probability.exists_sqrt_mul_measureReal_sum_le`: the uniform bound.
* `TauCeti.Probability.exists_add_sq_mul_measureReal_sum_le`: the bound with the decay in `k`.

## References

* V. V. Petrov, *Sums of Independent Random Variables*, Springer (1975), Chapter III, for the
  uniform bound (as a bound for the concentration function of a sum), and Chapter VII, for local
  limit theorems.
-/

public section

open MeasureTheory ProbabilityTheory Filter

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
    have hdvd (i : ℕ) : ∀ᵐ ω ∂P, (d : ℤ) ∣ X i ω - c :=
      ae_of_ae_map (hident i).aemeasurable_fst ((hident i).map_eq ▸ hspan.ae_dvd_sub)
    have h0 : P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} = 0 := by
      rw [measureReal_eq_zero_iff, ← nonpos_iff_eq_zero, ← ae_iff.1 (ae_all_iff.2 hdvd)]
      refine measure_mono fun ω hω h ↦ hk ?_
      simpa [← hω.out, Finset.sum_sub_distrib] using
        Finset.dvd_sum fun i (_ : i ∈ Finset.range n) ↦ h i
    rw [h0, mul_zero]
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
sum of all `n` variables is `k`, the squared deviation from its mean of the sum over `s` has
integral at most `#s Var[X 0] (C + 1) √2 / √n`. -/
private theorem setLIntegral_sq_sum_sub_le {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX : MemLp (fun ω ↦ (X 0 ω : ℝ)) 2 P) {C : ℝ}
    (hC : ∀ (n : ℕ) (k : ℤ), √(n : ℝ) * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} ≤ C)
    {n : ℕ} (hn : 0 < n) {s t : Finset ℕ} (hst : Disjoint s t) (hun : s ∪ t = Finset.range n)
    (ht : n ≤ 2 * (t.card + 1)) (k : ℤ) :
    ∫⁻ ω in {ω | ∑ i ∈ Finset.range n, X i ω = k},
        ENNReal.ofReal ((((∑ i ∈ s, X i ω : ℤ) : ℝ) - s.card * P[fun ω ↦ (X 0 ω : ℝ)]) ^ 2) ∂P ≤
      ENNReal.ofReal (s.card * Var[fun ω ↦ (X 0 ω : ℝ); P]) *
        ENNReal.ofReal ((C + 1) * √2 / √(n : ℝ)) := by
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
  rw [← lintegral_sq_sum_sub_eq hindep hident hX,
    mul_comm _ (ENNReal.ofReal ((C + 1) * √2 / √(n : ℝ)))]
  simp only [← hun, Finset.sum_union hst]
  refine hind.setLIntegral_comp_le_mul_lintegral (hsm s) (hsm t)
    (s := {p : ℤ × ℤ | p.1 + p.2 = k}) .of_discrete
    (f := fun j ↦ ENNReal.ofReal (((j : ℝ) - s.card * P[fun ω ↦ (X 0 ω : ℝ)]) ^ 2))
    (measurable_of_countable _) (.of_forall fun j ↦ ?_)
  rw [Measure.map_apply_of_aemeasurable (hsm t) .of_discrete]
  simpa only [Set.preimage_ofPred_eq, ← eq_sub_iff_add_eq'] using
    (measure_sum_eq_le hindep hident hC t (k - j)).trans hb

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

end TauCeti.Probability
