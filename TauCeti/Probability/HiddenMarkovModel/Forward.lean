/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.HiddenMarkovModel.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# The forward variable and the likelihood of a hidden Markov model

For a hidden Markov model `M : HMM S Y` and an observation sequence `y : ℕ → Y`, the
**forward variable** is defined by the forward recursion
```
forward M y 0 s = init s * dens s (y 0),
forward M y (t + 1) s' = (∑' s, forward M y t s * trans s s') * dens s' (y (t + 1)),
```
and the **likelihood** of the observations up to time `n` is `∑' s, forward M y n s`. The sums
are in `ℝ≥0∞`, so no structure on the state space `S` is needed.

The forward variable `forward M y t s` is the sum of the joint density `M.jointDensity` over the
state paths that are at `s` at time `t` (`forward_eq_tsum`), and the likelihood is the sum of the
joint density over all state paths (`likelihood_eq_tsum`); the paths are the finite records
`Fin (t + 1) → S`, read as sequences through `Fin.clamp`. The recursion computes these sums over
exponentially many paths with a number of operations linear in the horizon. On a finite state
space the recursion is a product of matrices (`forward_eq_vecMul`, `likelihood_eq_matrix`).

## Main definitions

* `TauCeti.HMM.forward`: the forward variable.
* `TauCeti.HMM.likelihood`: the likelihood of the observations up to a given time.

## Main statements

* `TauCeti.HMM.forward_eq_tsum`: the forward variable is the sum of the joint density over the
  state paths ending in the given state.
* `TauCeti.HMM.likelihood_eq_tsum`: the likelihood is the sum of the joint density over all state
  paths.
* `TauCeti.HMM.forward_le_likelihood`: the forward variable at a time is at most the likelihood
  at that time.
* `TauCeti.HMM.forward_succ_le`: the forward variable at time `t + 1` is at most the likelihood at
  time `t` times the emission density, so it is finite wherever that likelihood is.
* `TauCeti.HMM.likelihood_ne_top_of_bddAbove`, `TauCeti.HMM.likelihood_ne_top`: the likelihood is
  finite when the emission densities at the observations are bounded over the states, in
  particular on a finite state space, where the forward variable is finite too
  (`TauCeti.HMM.forward_ne_top`).
* `TauCeti.HMM.likelihood_eq_matrix`: on a finite state space the likelihood is the product of the
  row vector of initial weights, one matrix `A * D (y (t + 1))` per time step, and the all-ones
  column vector, where `A` is the transition matrix and `D v` the diagonal matrix of the emission
  densities at `v`.

## References

* L. R. Rabiner, *A tutorial on hidden Markov models and selected applications in speech
  recognition*, Proc. IEEE **77** (1989), equations (18)–(21).
* R. van Handel, *Hidden Markov models*, lecture notes, Princeton University (2008),
  Definition 2.8, Theorem 2.9 and Section 3.1.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal Matrix

namespace TauCeti

namespace HMM

variable {S Y : Type*} [MeasurableSpace Y] (M : HMM S Y)

/-- The forward variable of the model `M` along the observation sequence `y`:
`forward y 0 s = init s * dens s (y 0)` and
`forward y (t + 1) s' = (∑' s, forward y t s * trans s s') * dens s' (y (t + 1))`.
It is the sum of the joint density over the state paths that are at `s` at time `t`
(`forward_eq_tsum`). -/
def forward (y : ℕ → Y) : ℕ → S → ℝ≥0∞
  | 0, s => M.init s * M.dens s (y 0)
  | t + 1, s' => (∑' s, forward y t s * M.trans s s') * M.dens s' (y (t + 1))

/-- The likelihood of the observations `y 0, …, y n` under the model `M`: the sum over the states
of the forward variable at time `n`. It is the sum of the joint density over all state paths
(`likelihood_eq_tsum`). -/
def likelihood (y : ℕ → Y) (n : ℕ) : ℝ≥0∞ :=
  ∑' s, M.forward y n s

/-- At time `0` the forward variable is the initial probability times the emission density of
the observation at time `0`. -/
@[simp]
theorem forward_zero (y : ℕ → Y) (s : S) : M.forward y 0 s = M.init s * M.dens s (y 0) :=
  (rfl)

/-- The forward recursion: the forward variable at time `t` moved one step by the transition law,
weighted by the emission density of the new state at the observation at time `t + 1`. -/
@[simp]
theorem forward_succ (y : ℕ → Y) (t : ℕ) (s' : S) :
    M.forward y (t + 1) s' = (∑' s, M.forward y t s * M.trans s s') * M.dens s' (y (t + 1)) :=
  (rfl)

/-- The likelihood is the sum over the states of the forward variable. -/
theorem likelihood_def (y : ℕ → Y) (n : ℕ) : M.likelihood y n = ∑' s, M.forward y n s :=
  (rfl)

/-- The forward variable at time `t` only depends on the observations at times `≤ t`. -/
theorem forward_congr {y y' : ℕ → Y} {t : ℕ} (hy : ∀ u ≤ t, y u = y' u) :
    M.forward y t = M.forward y' t := by
  induction t with
  | zero => ext s; simp [hy 0 le_rfl]
  | succ t ih =>
    ext s
    simp [ih fun u hu ↦ hy u (by omega), hy (t + 1) le_rfl]

/-- The likelihood of the observations up to time `n` only depends on the observations at
times `≤ n`. -/
theorem likelihood_congr {y y' : ℕ → Y} {n : ℕ} (hy : ∀ u ≤ n, y u = y' u) :
    M.likelihood y n = M.likelihood y' n := by
  simp [likelihood, M.forward_congr hy]

/-! ### Sums over state paths -/

/-- The forward variable `forward y t s` is the sum of the joint density up to time `t` over the
state paths that are at `s` at time `t`: over the records `Fin.snoc x s` of length `t + 1`, for
`x : Fin t → S` the states at the times `< t`. -/
theorem forward_eq_tsum (y : ℕ → Y) (t : ℕ) (s : S) :
    M.forward y t s = ∑' x : Fin t → S,
      M.jointDensity (fun i ↦ (Fin.snoc x s : Fin (t + 1) → S) (Fin.clamp i t)) y t := by
  induction t generalizing s with
  | zero =>
    rw [tsum_eq_single (Fin.elim0 : Fin 0 → S) fun x hx ↦ (hx (Subsingleton.elim _ _)).elim]
    simp [Fin.clamp_eq_last, Fin.snoc_zero]
  | succ t ih =>
    conv_rhs => rw [← (Fin.snocEquiv fun _ ↦ S).tsum_eq, tsum_prod']
    simp only [Fin.snocEquiv_apply, M.jointDensity_snoc_clamp, Fin.snoc_last, forward_succ, ih,
      ENNReal.tsum_mul_right]

/-- The likelihood of the observations up to time `n` is the sum of the joint density up to time
`n` over all state paths, the records `x : Fin (n + 1) → S`. -/
theorem likelihood_eq_tsum (y : ℕ → Y) (n : ℕ) :
    M.likelihood y n = ∑' x : Fin (n + 1) → S, M.jointDensity (fun i ↦ x (Fin.clamp i n)) y n := by
  conv_rhs => rw [← (Fin.snocEquiv fun _ ↦ S).tsum_eq, tsum_prod']
  simp [likelihood, M.forward_eq_tsum]

/-! ### Bounds and finiteness -/

/-- At time `0` the forward variable is at most the emission density at the observation. -/
theorem forward_zero_le (y : ℕ → Y) (s : S) : M.forward y 0 s ≤ M.dens s (y 0) := by
  simpa using mul_le_of_le_one_left (by positivity) (M.init.coe_le_one s)

/-- The forward variable at time `t` is at most the likelihood at time `t`. -/
theorem forward_le_likelihood (y : ℕ → Y) (t : ℕ) (s : S) :
    M.forward y t s ≤ M.likelihood y t :=
  le_tsum _ s

/-- The forward variable at time `t + 1` is at most the likelihood at time `t` times the emission
density at the observation at time `t + 1`. -/
theorem forward_succ_le (y : ℕ → Y) (t : ℕ) (s' : S) :
    M.forward y (t + 1) s' ≤ M.likelihood y t * M.dens s' (y (t + 1)) := by
  rw [forward_succ, likelihood]
  gcongr with s
  exact mul_le_of_le_one_right (by positivity) (PMF.coe_le_one _ _)

/-- The forward variable at time `0` is finite. -/
@[aesop (rule_sets := [finiteness]) safe apply]
theorem forward_zero_ne_top (y : ℕ → Y) (s : S) : M.forward y 0 s ≠ ∞ :=
  ((M.forward_zero_le y s).trans_lt ENNReal.coe_lt_top).ne

/-- The forward variable at time `t + 1` is finite when the likelihood at time `t` is. -/
theorem forward_succ_ne_top {y : ℕ → Y} {t : ℕ} (h : M.likelihood y t ≠ ∞) (s' : S) :
    M.forward y (t + 1) s' ≠ ∞ :=
  ((M.forward_succ_le y t s').trans_lt (ENNReal.mul_lt_top h.lt_top ENNReal.coe_lt_top)).ne

/-- The likelihood up to time `n` is finite when at each time `t ≤ n` the emission densities at
the observation `y t` are bounded over the states. -/
theorem likelihood_ne_top_of_bddAbove {y : ℕ → Y} {n : ℕ}
    (h : ∀ t ≤ n, BddAbove (Set.range fun s ↦ M.dens s (y t))) : M.likelihood y n ≠ ∞ := by
  induction n with
  | zero =>
    obtain ⟨C, hC⟩ := h 0 le_rfl
    refine ne_top_of_le_ne_top (b := C) ENNReal.coe_ne_top ?_
    calc M.likelihood y 0 ≤ ∑' s, M.init s * C := by
          simp only [likelihood, forward_zero]
          gcongr with s
          exact hC ⟨s, rfl⟩
      _ = C := by rw [ENNReal.tsum_mul_right, M.init.tsum_coe, one_mul]
  | succ n ih =>
    obtain ⟨C, hC⟩ := h (n + 1) le_rfl
    refine ne_top_of_le_ne_top (b := M.likelihood y n * C)
      (ENNReal.mul_ne_top (ih fun t ht ↦ h t (by omega)) ENNReal.coe_ne_top) ?_
    calc M.likelihood y (n + 1)
        ≤ ∑' s', (∑' s, M.forward y n s * M.trans s s') * C := by
          simp only [likelihood, forward_succ]
          gcongr with s'
          exact hC ⟨s', rfl⟩
      _ = M.likelihood y n * C := by
          rw [ENNReal.tsum_mul_right, tsum_comm]
          simp_rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one, likelihood]

/-- On a finite state space the likelihood is finite. -/
@[aesop (rule_sets := [finiteness]) safe apply]
theorem likelihood_ne_top [Finite S] (y : ℕ → Y) (n : ℕ) : M.likelihood y n ≠ ∞ :=
  M.likelihood_ne_top_of_bddAbove fun _ _ ↦ (Set.finite_range _).bddAbove

/-- On a finite state space the forward variable is finite. -/
@[aesop (rule_sets := [finiteness]) safe apply]
theorem forward_ne_top [Finite S] (y : ℕ → Y) (t : ℕ) (s : S) : M.forward y t s ≠ ∞ :=
  ne_top_of_le_ne_top (M.likelihood_ne_top y t) (M.forward_le_likelihood y t s)

/-! ### Reachable hidden states and measurability -/

/-- States reachable in exactly `n` transitions from the support of the initial law. This set
depends only on the model and can be used uniformly for all observation sequences. -/
def reachableStates : ℕ → Set S
  | 0 => M.init.support
  | n + 1 => ⋃ s ∈ reachableStates n, (M.trans s).support

/-- At each finite time only countably many hidden states are reachable. -/
theorem countable_reachableStates (n : ℕ) : (M.reachableStates n).Countable := by
  induction n with
  | zero => exact M.init.support_countable
  | succ n ih => exact ih.biUnion fun s _ ↦ (M.trans s).support_countable

/-- Forward mass vanishes outside the reachable hidden states for every observation sequence. -/
theorem forward_eq_zero_of_notMem_reachableStates (y : ℕ → Y) {n : ℕ} {s : S}
    (hs : s ∉ M.reachableStates n) : M.forward y n s = 0 := by
  induction n generalizing s with
  | zero => rw [forward_zero, (M.init.apply_eq_zero_iff s).2 hs, zero_mul]
  | succ n ih =>
    have hzero (r : S) : M.forward y n r * M.trans r s = 0 := by
      by_cases hr : r ∈ M.reachableStates n
      · have ht : s ∉ (M.trans r).support := fun h ↦ hs (Set.mem_iUnion₂.mpr ⟨r, hr, h⟩)
        rw [((M.trans r).apply_eq_zero_iff s).2 ht, mul_zero]
      · rw [ih hr, zero_mul]
    simp [forward_succ, hzero]

/-- The forward variable is measurable in the observations on any hidden state type. Only the
countably many reachable predecessors can contribute to the recursion. -/
@[fun_prop]
theorem measurable_forward (t : ℕ) (s : S) :
    Measurable fun y : ℕ → Y ↦ M.forward y t s := by
  induction t generalizing s with
  | zero => simp only [forward_zero]; fun_prop
  | succ t ih =>
    have : Countable (M.reachableStates t) := (M.countable_reachableStates t).to_subtype
    have hsum (y : ℕ → Y) : (∑' r : M.reachableStates t, M.forward y t r * M.trans r s) =
        ∑' r, M.forward y t r * M.trans r s := by
      apply tsum_subtype_eq_of_support_subset (f := fun r : S ↦ M.forward y t r * M.trans r s)
      intro r hr
      by_contra hn
      exact hr (by simp [M.forward_eq_zero_of_notMem_reachableStates y hn])
    simp only [forward_succ, ← hsum]
    exact (Measurable.tsum fun r : M.reachableStates t ↦ (ih r).mul_const _).mul (by fun_prop)

/-- The likelihood is measurable in the observations on any hidden state type. -/
@[fun_prop]
theorem measurable_likelihood (n : ℕ) : Measurable fun y : ℕ → Y ↦ M.likelihood y n := by
  have : Countable (M.reachableStates n) := (M.countable_reachableStates n).to_subtype
  have hsum (y : ℕ → Y) : (∑' r : M.reachableStates n, M.forward y n r) = M.likelihood y n := by
    rw [likelihood_def]
    apply tsum_subtype_eq_of_support_subset
    intro r hr
    exact not_imp_comm.mp (M.forward_eq_zero_of_notMem_reachableStates y) hr
  simp only [← hsum]
  exact Measurable.tsum fun r ↦ M.measurable_forward n r


/-! ### Matrix form -/

section Matrix

variable [Fintype S] [DecidableEq S]

/-- On a finite state space the forward variable at time `t` is the row vector of initial weights
`fun s ↦ init s * dens s (y 0)` times the ordered product of the matrices `A * D (y (u + 1))`,
`u < t`, where `A` is the transition matrix and `D v` the diagonal matrix of the emission densities
at `v`. -/
theorem forward_eq_vecMul (y : ℕ → Y) (t : ℕ) :
    M.forward y t = (fun s ↦ M.init s * M.dens s (y 0)) ᵥ*
      (List.ofFn fun u : Fin t ↦ Matrix.of (fun s s' ↦ M.trans s s') *
        Matrix.diagonal fun s ↦ (M.dens s (y (u + 1)) : ℝ≥0∞)).prod := by
  induction t with
  | zero => ext s; simp
  | succ t ih =>
    rw [List.ofFn_succ', List.prod_concat, ← Matrix.vecMul_vecMul]
    simp only [Fin.val_castSucc, ← ih, Fin.val_last, ← Matrix.vecMul_vecMul]
    ext s'
    rw [Matrix.vecMul_diagonal]
    simp [Matrix.vecMul, dotProduct, tsum_fintype]

/-- On a finite state space the likelihood of the observations up to time `n` is the matrix
product of the row vector of initial weights `fun s ↦ init s * dens s (y 0)`, the matrices
`A * D (y (t + 1))` for `t < n` in order, and the all-ones column vector, where `A` is the
transition matrix and `D v` the diagonal matrix of the emission densities at `v`. -/
theorem likelihood_eq_matrix (y : ℕ → Y) (n : ℕ) :
    M.likelihood y n = (fun s ↦ M.init s * M.dens s (y 0)) ᵥ*
      (List.ofFn fun t : Fin n ↦ Matrix.of (fun s s' ↦ M.trans s s') *
        Matrix.diagonal fun s ↦ (M.dens s (y (t + 1)) : ℝ≥0∞)).prod ⬝ᵥ 1 := by
  rw [← M.forward_eq_vecMul, dotProduct_one, likelihood, tsum_fintype]

end Matrix

end HMM

end TauCeti
