/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.HiddenMarkovModel.Forward
public import Mathlib.Probability.ProbabilityMassFunction.Monad
import TauCeti.Data.ENNReal.Inv

/-!
# Filtering in hidden Markov models

The filter normalizes the forward weights at the current time. Starting from this vector,
one can predict the next state, weight by its emission density and normalize again
(`filter_succ`). The successive normalizers recover the likelihood of the entire observation
record (`likelihood_eq_prod_normalizer`).

All identities are pointwise in the observations. The filter is the zero vector exactly at
zero or infinite likelihood. A zero likelihood persists under extension of the record, whereas
an infinite likelihood can be followed by a positive finite one. This is why the recursion
requires finiteness of the preceding likelihood. No structure on the state space is needed
for the recursion.

## References

* L. R. Rabiner, *A tutorial on hidden Markov models and selected applications in speech
  recognition*, Proc. IEEE **77** (1989), equations (91)–(103). The scaling coefficients there
  are the reciprocals of the normalizers here.
* R. van Handel, *Hidden Markov models*, lecture notes, Princeton University (2008),
  Corollary 2.10 and Algorithm 3.1.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace TauCeti.HMM

variable {S Y : Type*} [MeasurableSpace Y] (M : HMM S Y)

/-- The filter at time `t` is the forward weight of each state divided by the likelihood of the
observations through time `t`. -/
def filter (y : ℕ → Y) (t : ℕ) (s : S) : ℝ≥0∞ :=
  M.forward y t s / M.likelihood y t

/-- The normalizer at time zero is the initial likelihood. At each subsequent time it is the
total mass after moving the previous filter by the transition law and weighting the resulting
prediction by the new emission density. -/
def normalizer (y : ℕ → Y) : ℕ → ℝ≥0∞
  | 0 => M.likelihood y 0
  | t + 1 => ∑' s', (∑' s, M.filter y t s * M.trans s s') * M.dens s' (y (t + 1))

/-- The filter is the normalized forward variable. -/
theorem filter_def (y : ℕ → Y) (t : ℕ) (s : S) :
    M.filter y t s = M.forward y t s / M.likelihood y t :=
  (rfl)

/-- The initial filter weights the initial law by the first emission density. -/
@[simp]
theorem filter_zero (y : ℕ → Y) (s : S) :
    M.filter y 0 s = M.init s * M.dens s (y 0) / M.likelihood y 0 := by
  rw [filter_def, forward_zero]

/-- The first normalizer accounts for the observation at time zero. -/
@[simp]
theorem normalizer_zero (y : ℕ → Y) : M.normalizer y 0 = M.likelihood y 0 :=
  (rfl)

/-- Each subsequent normalizer sums the weighted prediction over the new state. -/
@[simp]
theorem normalizer_succ (y : ℕ → Y) (t : ℕ) :
    M.normalizer y (t + 1) =
      ∑' s', (∑' s, M.filter y t s * M.trans s s') * M.dens s' (y (t + 1)) :=
  (rfl)

/-! ### Total mass and exceptional records -/

/-- The total mass of the filter, including the cases `0 / 0` and `∞ / ∞`. -/
theorem tsum_filter_eq_div (y : ℕ → Y) (t : ℕ) :
    ∑' s, M.filter y t s = M.likelihood y t / M.likelihood y t := by
  simp only [filter_def, likelihood_def, div_eq_mul_inv, ENNReal.tsum_mul_right]

/-- The filter is a probability vector exactly when the likelihood is positive and finite. -/
@[simp]
theorem tsum_filter_eq_one_iff (y : ℕ → Y) (t : ℕ) :
    ∑' s, M.filter y t s = 1 ↔ M.likelihood y t ≠ 0 ∧ M.likelihood y t ≠ ∞ := by
  rw [tsum_filter_eq_div]
  exact ⟨fun h ↦ ENNReal.div_ne_zero.mp (h.trans_ne one_ne_zero),
    fun h ↦ ENNReal.div_self h.1 h.2⟩

/-- The filter vanishes exactly when the likelihood is zero or infinite. -/
@[simp]
theorem filter_eq_zero_iff (y : ℕ → Y) (t : ℕ) :
    M.filter y t = 0 ↔ M.likelihood y t = 0 ∨ M.likelihood y t = ∞ := by
  simp only [funext_iff, Pi.zero_apply, ← tsum_eq_zero_iff, tsum_filter_eq_div,
    ENNReal.div_eq_zero_iff]

/-- The filter has total mass at most one for every observation record. -/
theorem tsum_filter_le_one (y : ℕ → Y) (t : ℕ) : ∑' s, M.filter y t s ≤ 1 := by
  rw [tsum_filter_eq_div]
  exact ENNReal.div_self_le_one

/-- Each filter weight is at most one, even on exceptional records. -/
theorem filter_le_one (y : ℕ → Y) (t : ℕ) (s : S) : M.filter y t s ≤ 1 :=
  (le_tsum _ s).trans (M.tsum_filter_le_one y t)

/-! ### The normalized recursion -/

/-- The weighted prediction for a new state is its new forward weight divided by the previous
likelihood. This identity holds even when the previous likelihood is zero or infinite. -/
theorem forward_succ_div_likelihood (y : ℕ → Y) (t : ℕ) (s' : S) :
    M.forward y (t + 1) s' / M.likelihood y t =
      (∑' s, M.filter y t s * M.trans s s') * M.dens s' (y (t + 1)) := by
  simp only [forward_succ, filter_def, ENNReal.div_eq_inv_mul, mul_assoc, ENNReal.tsum_mul_left]

/-- The normalizer is the ratio of consecutive likelihoods, with the conventions of `ℝ≥0∞`. -/
theorem normalizer_succ_eq_div (y : ℕ → Y) (t : ℕ) :
    M.normalizer y (t + 1) = M.likelihood y (t + 1) / M.likelihood y t := by
  simp only [normalizer_succ, ← forward_succ_div_likelihood, div_eq_mul_inv,
    ENNReal.tsum_mul_right, likelihood_def]

/-- Multiplying by the normalizer updates a finite likelihood, including a zero one. -/
theorem normalizer_succ_mul_likelihood {y : ℕ → Y} {t : ℕ} (h : M.likelihood y t ≠ ∞) :
    M.normalizer y (t + 1) * M.likelihood y t = M.likelihood y (t + 1) := by
  rw [normalizer_succ_eq_div]
  refine ENNReal.div_mul_cancel' (fun h₀ ↦ ?_) (fun ht ↦ (h ht).elim)
  rw [likelihood_def, tsum_eq_zero_iff]
  intro s
  exact nonpos_iff_eq_zero.mp (by simpa [h₀] using M.forward_succ_le y t s)

/-- Extending a record of likelihood zero preserves likelihood zero. -/
theorem likelihood_eq_zero_of_le {y : ℕ → Y} {t n : ℕ} (h : M.likelihood y t = 0)
    (htn : t ≤ n) : M.likelihood y n = 0 := by
  induction n, htn using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    rw [← M.normalizer_succ_mul_likelihood (ih.trans_ne ENNReal.zero_ne_top), ih, mul_zero]

/-- The normalizers vanish from the first zero likelihood onwards. -/
theorem normalizer_eq_zero_of_likelihood_eq_zero {y : ℕ → Y} {t n : ℕ}
    (h : M.likelihood y t = 0) (htn : t ≤ n) : M.normalizer y n = 0 := by
  have hn := M.likelihood_eq_zero_of_le h htn
  cases n with
  | zero => rwa [normalizer_zero]
  | succ n => rw [normalizer_succ_eq_div, hn, ENNReal.zero_div]

/-- The normalized recursion predicts with the transition law, weights by the new emission
density, then divides by the total weight. Only the previous likelihood must be finite. -/
theorem filter_succ (y : ℕ → Y) (t : ℕ) (ht : M.likelihood y t ≠ ∞) (s' : S) :
    M.filter y (t + 1) s' =
      (∑' s, M.filter y t s * M.trans s s') * M.dens s' (y (t + 1)) / M.normalizer y (t + 1) := by
  by_cases h₀ : M.likelihood y t = 0
  · have hn := M.likelihood_eq_zero_of_le h₀ (Nat.le_succ t)
    simp only [(M.filter_eq_zero_iff y t).2 (.inl h₀),
      (M.filter_eq_zero_iff y (t + 1)).2 (.inl hn), Pi.zero_apply, zero_mul, tsum_zero,
      ENNReal.zero_div]
  rw [filter_def, ← forward_succ_div_likelihood, normalizer_succ_eq_div,
    ENNReal.div_div_div_cancel_right h₀ ht]

/-- The product of all normalizers through time `n` recovers the likelihood. It suffices that
the likelihoods strictly before `n` are finite. -/
theorem likelihood_eq_prod_normalizer (y : ℕ → Y) (n : ℕ) (h : ∀ t < n, M.likelihood y t ≠ ∞) :
    M.likelihood y n = ∏ t ∈ Finset.range (n + 1), M.normalizer y t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih (fun t ht ↦ h t (by omega)), mul_comm,
      M.normalizer_succ_mul_likelihood (h n (Nat.lt_succ_self n))]

/-! ### Dependence on the observation record -/

/-- The filter only depends on observations through the current time. -/
theorem filter_congr {y y' : ℕ → Y} {t : ℕ} (hy : ∀ i ≤ t, y i = y' i) :
    M.filter y t = M.filter y' t := by
  funext s
  rw [filter_def, filter_def, M.forward_congr hy, M.likelihood_congr hy]

/-- The normalizer only depends on observations through the current time. -/
theorem normalizer_congr {y y' : ℕ → Y} {t : ℕ} (hy : ∀ i ≤ t, y i = y' i) :
    M.normalizer y t = M.normalizer y' t := by
  cases t with
  | zero => simp only [normalizer_zero, M.likelihood_congr hy]
  | succ t =>
    simp only [normalizer_succ_eq_div, M.likelihood_congr hy,
      M.likelihood_congr (fun i (hi : i ≤ t) ↦ hy i (by omega))]

/-- On a countable state space the filter weights are measurable in the observations. -/
@[fun_prop]
theorem measurable_filter [Countable S] (t : ℕ) (s : S) :
    Measurable fun y : ℕ → Y ↦ M.filter y t s := by
  simp only [filter_def]
  fun_prop

/-- On a countable state space the normalizers are measurable in the observations. -/
@[fun_prop]
theorem measurable_normalizer [Countable S] (t : ℕ) :
    Measurable fun y : ℕ → Y ↦ M.normalizer y t := by
  cases t <;> simp only [normalizer_zero, normalizer_succ_eq_div] <;> fun_prop

/-! ### Uninformative observations -/

/-- If the density at each observed value is positive and independent of the state, filtering
simply evolves the initial law by the transition probabilities. -/
theorem filter_eq_iterate_bind_of_dens_eq {y : ℕ → Y} {n : ℕ} {d : ℕ → ℝ≥0}
    (hd : ∀ i ≤ n, ∀ s, M.dens s (y i) = d i) (hpos : ∀ i ≤ n, d i ≠ 0) :
    M.filter y n = ⇑((fun p : PMF S ↦ p.bind M.trans)^[n] M.init) := by
  induction n with
  | zero =>
    funext s
    simp only [filter_zero, likelihood_def, forward_zero, hd 0 le_rfl, ENNReal.tsum_mul_right,
      PMF.tsum_coe, one_mul, Function.iterate_zero_apply]
    exact ENNReal.mul_div_cancel_right (by exact_mod_cast hpos 0 le_rfl) ENNReal.coe_ne_top
  | succ n ih =>
    have hf := M.likelihood_ne_top_of_bddAbove (y := y) (n := n) fun i hi ↦ by
      refine ⟨d i, ?_⟩
      rintro _ ⟨s, rfl⟩
      exact (hd i (by omega) s).le
    have he := ih (fun i hi ↦ hd i (by omega)) (fun i hi ↦ hpos i (by omega))
    funext s
    rw [M.filter_succ y n hf, normalizer_succ, he, Function.iterate_succ_apply']
    simp only [hd (n + 1) le_rfl, ← PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    exact ENNReal.mul_div_cancel_right (by exact_mod_cast hpos (n + 1) le_rfl) ENNReal.coe_ne_top

end TauCeti.HMM
