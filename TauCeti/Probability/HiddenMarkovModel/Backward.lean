/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.HiddenMarkovModel.PrefixLaw
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Order.Fin.Clamp

/-!
# The backward variable and forward–backward identity

For a hidden Markov model `M : HMM S Y` and an observation sequence `y : ℕ → Y`, the
**backward variable** is defined by recursion on the number `k` of future observations after
time `t`:
```
backward M y t 0 s = 1,
backward M y t (k + 1) s = ∑' s', trans s s' * dens s' (y (t + 1)) * backward M y (t + 1) k s'.
```
For a horizon `n ≥ t`, the backward variable at time `t` is `backward M y t (n - t)`. All sums
are in `ℝ≥0∞`, so the recursion, sum-over-paths formula and forward–backward identity require no
structure on the state space `S`.

The backward variable `backward M y t k s` is the sum over all future state records
`x : Fin k → S` of `∏ u : Fin k, trans (x_u) (x_{u + 1}) * dens (x_{u + 1}) (y (t + u + 1))`
starting from `s` at time `t` (`backward_eq_tsum`). Combining the past and future paths yields the
**forward–backward identity** (`tsum_forward_mul_backward`): for all `t` and `k`,
`∑' s, forward M y t s * backward M y t k s = likelihood M y (t + k)`. On a finite state space the
backward variable is the matrix-vector product of `A * D (y (t + u + 1))` against the all-ones
vector (`backward_eq_mulVec`).

On a countable discrete state space with a σ-finite reference measure, `backward M y t (k + 1) s`
is a probability density with respect to `Measure.pi fun _ : Fin (k + 1) ↦ M.ref`
(`lintegral_backward`) and is the conditional density of the `k + 1` observations after time `t`
given that the state at time `t` is `s` (`jointLaw_state_futureObs_eq_mul_lintegral_backward`,
`jointLaw_map_state_futureObs`, `condDistrib_futureObs_state_ae_eq`).

## Main definitions

* `TauCeti.HMM.backward`: the backward variable indexed by the current time and the number of
  future observations.
* `TauCeti.HMM.futureObsKernel`: the Markov kernel giving the conditional law of the next `k + 1`
  observations from each state, defined as the product reference measure weighted by the backward
  variable.

## Main statements

* `TauCeti.HMM.backward_eq_tsum`: the backward variable as a sum over future state paths.
* `TauCeti.HMM.forward_mul_backward_eq_tsum`: the product `forward y t s * backward y t k s` as
  the sum of the joint density over all state paths passing through `s` at time `t`.
* `TauCeti.HMM.tsum_forward_mul_backward`: the forward–backward likelihood identity.
* `TauCeti.HMM.backward_ne_top_of_bddAbove`, `TauCeti.HMM.backward_ne_top`: finiteness of the
  backward variable under bounded future emission densities, in particular on a finite state space.
* `TauCeti.HMM.backward_eq_mulVec`: the matrix-vector product form on a finite state space.
* `TauCeti.HMM.lintegral_backward`: the backward variable integrates to `1` over future
  observation records.
* `TauCeti.HMM.jointLaw_state_obs_eq_lintegral_forward_mul_backward`: the probability that the
  state at time `t` is `s` and the observations through `t + k` lie in `B` is the integral of
  `forward * backward` over `B`.
* `TauCeti.HMM.jointLaw_state_futureObs_eq_mul_lintegral_backward`,
  `TauCeti.HMM.jointLaw_map_state_futureObs`,
  `TauCeti.HMM.condDistrib_futureObs_state_ae_eq`: the backward variable is the conditional density
  of the observations at times `t + 1, …, t + k + 1` given the state at time `t`.

## References

* L. R. Rabiner, *A tutorial on hidden Markov models and selected applications in speech
  recognition*, Proc. IEEE **77** (1989), equations (23)–(25).
* R. van Handel, *Hidden Markov models*, lecture notes, Princeton University (2008),
  Definition 2.11 and Theorem 2.12.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

namespace TauCeti

namespace HMM

section Basic

variable {S Y : Type*} [MeasurableSpace Y] (M : HMM S Y)

/-- The backward variable of the model `M` along the observation sequence `y`, indexed by the
current time `t` and the number `k` of future observations:
`backward y t 0 s = 1` and
`backward y t (k + 1) s = ∑' s', trans s s' * dens s' (y (t + 1)) * backward y (t + 1) k s'`.
It is the sum over future state paths starting at `s` (`backward_eq_tsum`) and, for a σ-finite
reference measure, the conditional density of the next observations given that the state at time
`t` is `s` (`jointLaw_state_futureObs_eq_mul_lintegral_backward`). -/
def backward (y : ℕ → Y) : ℕ → ℕ → S → ℝ≥0∞
  | _, 0, _ => 1
  | t, k + 1, s => ∑' s', M.trans s s' * M.dens s' (y (t + 1)) * backward y (t + 1) k s'

/-- With zero future observations the backward variable is `1`. -/
@[simp]
theorem backward_zero (y : ℕ → Y) (t : ℕ) (s : S) : M.backward y t 0 s = 1 :=
  (rfl)

/-- The backward recursion: sum over the next state `s'` the transition probability from `s` to
`s'`, the emission density of `s'` at the next observation `y (t + 1)`, and the backward variable
from `(t + 1, s')` over the remaining `k` observations. -/
@[simp]
theorem backward_succ (y : ℕ → Y) (t k : ℕ) (s : S) :
    M.backward y t (k + 1) s =
      ∑' s', M.trans s s' * M.dens s' (y (t + 1)) * M.backward y (t + 1) k s' :=
  (rfl)

/-- With one future observation the backward variable weights each transition by the emission
density of the new state at `y (t + 1)`. -/
theorem backward_one (y : ℕ → Y) (t : ℕ) (s : S) :
    M.backward y t 1 s = ∑' s', M.trans s s' * M.dens s' (y (t + 1)) := by
  simp

/-- The backward variable `backward y t k` only depends on the observations at times `u` with
`t < u ≤ t + k`. -/
theorem backward_congr {y y' : ℕ → Y} {t k : ℕ} (hy : ∀ u, t < u → u ≤ t + k → y u = y' u) :
    M.backward y t k = M.backward y' t k := by
  induction k generalizing t with
  | zero => ext s; simp
  | succ k ih =>
    ext s
    simp only [backward_succ, hy (t + 1) (by omega) (by omega)]
    rw [ih (t := t + 1) fun u h1 h2 ↦ hy u (by omega) (by omega)]

/-- Time homogeneity of the backward variable: shifting the observation sequence by `d` is the
same as advancing the starting time by `d`. -/
theorem backward_comp_add (y : ℕ → Y) (d t k : ℕ) :
    M.backward (fun i ↦ y (i + d)) t k = M.backward y (t + d) k := by
  induction k generalizing t with
  | zero => ext s; simp
  | succ k ih =>
    ext s
    simp only [backward_succ, ih (t + 1)]
    congr 1; funext s'
    rw [Nat.add_right_comm]

/-- Shifting the observation sequence so that time `t` becomes time `0` preserves the backward
variable. -/
theorem backward_shift (y : ℕ → Y) (t k : ℕ) :
    M.backward y t k = M.backward (fun i ↦ y (t + i)) 0 k := by
  simpa [add_comm] using (M.backward_comp_add y t 0 k).symm

/-! ### Sums over state paths -/

/-- The backward variable `backward y t k s` is the sum over the future state records
`x : Fin k → S` of
`∏ u : Fin k, trans (Fin.cons s x u.castSucc) (x u) * dens (x u) (y (t + u + 1))`,
corresponding to paths starting at `s` at time `t` and visiting `x 0, …, x (k - 1)` at times
`t + 1, …, t + k`. -/
theorem backward_eq_tsum (y : ℕ → Y) (t k : ℕ) (s : S) :
    M.backward y t k s = ∑' x : Fin k → S, ∏ u : Fin k,
      M.trans ((Fin.cons s x : Fin (k + 1) → S) u.castSucc) (x u) *
        M.dens (x u) (y (t + u + 1)) := by
  induction k generalizing t s with
  | zero =>
    rw [tsum_eq_single (Fin.elim0 : Fin 0 → S) fun x hx ↦ (hx (Subsingleton.elim _ _)).elim]
    simp
  | succ k ih =>
    conv_rhs => rw [← (Fin.consEquiv fun _ ↦ S).tsum_eq, tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.cons_zero,
      Fin.val_zero, add_zero, Fin.castSucc_succ, Fin.cons_succ, Fin.val_succ, backward_succ, ih]
    refine tsum_congr fun s' ↦ ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun x ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [Nat.add_right_comm t 1 u.val, Nat.add_assoc t u.val 1]

/-- Factoring the joint density at horizon `t + k` into the joint density up to time `t` times
the product of transition probabilities and emission densities over `t ≤ u < t + k`. -/
theorem jointDensity_add (x : ℕ → S) (y : ℕ → Y) (t k : ℕ) :
    M.jointDensity x y (t + k) = M.jointDensity x y t *
      ∏ u ∈ Finset.Ico t (t + k), M.trans (x u) (x (u + 1)) * M.dens (x (u + 1)) (y (u + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, jointDensity_succ, ih, Finset.prod_Ico_succ_top (Nat.le_add_right t k),
      mul_assoc, mul_assoc]

/-- Evaluating the joint density on a state record split at time `t` into past states `x₀`, current
state `s`, and future states `x₁`. -/
theorem jointDensity_append_cons_clamp (y : ℕ → Y) (t k : ℕ) (s : S)
    (x₀ : Fin t → S) (x₁ : Fin k → S) :
    M.jointDensity (fun i ↦ Fin.append x₀ (Fin.cons s x₁) (Fin.clamp i (t + k))) y (t + k) =
      M.jointDensity (fun i ↦ (Fin.snoc x₀ s : Fin (t + 1) → S) (Fin.clamp i t)) y t *
        ∏ u : Fin k, M.trans ((Fin.cons s x₁ : Fin (k + 1) → S) u.castSucc) (x₁ u) *
          M.dens (x₁ u) (y (t + u + 1)) := by
  rw [M.jointDensity_add]
  congr 1
  · refine M.jointDensity_congr (fun i hi ↦ ?_) fun _ _ ↦ rfl
    rcases lt_or_eq_of_le hi with hi' | hi'
    · have h1 : Fin.clamp i (t + k) = Fin.castAdd (k + 1) ⟨i, hi'⟩ :=
        Fin.ext (by simp [Nat.min_eq_left (by omega : i ≤ t + k)])
      have h2 : Fin.clamp i t = (⟨i, hi'⟩ : Fin t).castSucc :=
        Fin.ext (by simp [Nat.min_eq_left hi])
      rw [h1, h2, Fin.append_left, Fin.snoc_castSucc]
    · subst hi'
      have h1 : Fin.clamp i (i + k) = Fin.natAdd i (0 : Fin (k + 1)) :=
        Fin.ext (by simp)
      rw [h1, Fin.clamp_eq_last i i le_rfl, Fin.append_right, Fin.cons_zero, Fin.snoc_last]
  · rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_left, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    have h1 : Fin.clamp (t + u) (t + k) = Fin.natAdd t u.castSucc :=
      Fin.ext (by simp)
    have h2 : Fin.clamp (t + u + 1) (t + k) = Fin.natAdd t u.succ :=
      Fin.ext (by simp; omega)
    rw [h1, h2, Fin.append_right, Fin.append_right, Fin.cons_succ]

/-- The product `forward y t s * backward y t k s` is the sum of the joint density up to time
`t + k` over all state paths that are at `s` at time `t`. -/
theorem forward_mul_backward_eq_tsum (y : ℕ → Y) (t k : ℕ) (s : S) :
    M.forward y t s * M.backward y t k s =
      ∑' p : (Fin t → S) × (Fin k → S),
        M.jointDensity
          (fun i ↦ Fin.append p.1 (Fin.cons s p.2) (Fin.clamp i (t + k))) y (t + k) := by
  rw [M.forward_eq_tsum, M.backward_eq_tsum, tsum_prod', ← ENNReal.tsum_mul_right]
  refine tsum_congr fun x₀ ↦ ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun x₁ ↦ (M.jointDensity_append_cons_clamp y t k s x₀ x₁).symm

/-! ### The forward–backward identity -/

/-- **The forward–backward identity.** At any time `t` and any number `k` of future observations,
summing `forward y t s * backward y t k s` over the state `s` gives the likelihood of the
observations through time `t + k`. -/
theorem tsum_forward_mul_backward (y : ℕ → Y) (t k : ℕ) :
    ∑' s, M.forward y t s * M.backward y t k s = M.likelihood y (t + k) := by
  induction k generalizing t with
  | zero => simp [likelihood_def]
  | succ k ih =>
    calc ∑' s, M.forward y t s * M.backward y t (k + 1) s
        = ∑' s, ∑' s', M.forward y t s *
            (M.trans s s' * M.dens s' (y (t + 1)) * M.backward y (t + 1) k s') := by
          simp_rw [backward_succ, ENNReal.tsum_mul_left]
      _ = ∑' s', ∑' s, M.forward y t s * M.trans s s' *
            (M.dens s' (y (t + 1)) * M.backward y (t + 1) k s') := by
          rw [tsum_comm]
          exact tsum_congr fun s' ↦ tsum_congr fun s ↦ by ring
      _ = ∑' s', M.forward y (t + 1) s' * M.backward y (t + 1) k s' := by
          refine tsum_congr fun s' ↦ ?_
          rw [ENNReal.tsum_mul_right, forward_succ, mul_assoc]
      _ = M.likelihood y (t + (k + 1)) := by
          rw [ih (t + 1), Nat.add_right_comm]
          rfl

/-- Horizon form of the forward–backward identity: for `t ≤ n`, summing
`forward y t s * backward y t (n - t) s` over `s` gives `likelihood y n`. -/
theorem tsum_forward_mul_backward_sub (y : ℕ → Y) {t n : ℕ} (ht : t ≤ n) :
    ∑' s, M.forward y t s * M.backward y t (n - t) s = M.likelihood y n := by
  rw [M.tsum_forward_mul_backward, Nat.add_sub_cancel' ht]

/-- Each forward–backward product is at most the total likelihood at time `t + k`. -/
theorem forward_mul_backward_le_likelihood (y : ℕ → Y) (t k : ℕ) (s : S) :
    M.forward y t s * M.backward y t k s ≤ M.likelihood y (t + k) := by
  rw [← M.tsum_forward_mul_backward y t k]
  exact le_tsum (fun s ↦ M.forward y t s * M.backward y t k s) s

/-- Summing the unnormalized pairwise smoothing weight over the earlier state `s` gives the
unnormalized marginal smoothing weight at time `t + 1` and state `s'`. -/
theorem tsum_forward_mul_trans_mul_dens_mul_backward (y : ℕ → Y) (t k : ℕ) (s' : S) :
    ∑' s, M.forward y t s * M.trans s s' * M.dens s' (y (t + 1)) * M.backward y (t + 1) k s' =
      M.forward y (t + 1) s' * M.backward y (t + 1) k s' := by
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, forward_succ]

/-- Summing the unnormalized pairwise smoothing weight over both states gives the total likelihood
at horizon `t + k + 1`. -/
theorem tsum_tsum_forward_mul_trans_mul_dens_mul_backward (y : ℕ → Y) (t k : ℕ) :
    ∑' s, ∑' s', M.forward y t s * M.trans s s' * M.dens s' (y (t + 1)) *
        M.backward y (t + 1) k s' =
      M.likelihood y (t + k + 1) := by
  calc ∑' s, ∑' s', M.forward y t s * M.trans s s' * M.dens s' (y (t + 1)) *
          M.backward y (t + 1) k s'
      = ∑' s, M.forward y t s * M.backward y t (k + 1) s := by
        refine tsum_congr fun s ↦ ?_
        rw [backward_succ, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun s' ↦ by ring
    _ = M.likelihood y (t + k + 1) := M.tsum_forward_mul_backward y t (k + 1)

/-! ### Bounds, uninformative observations, and finiteness -/

/-- If the emission densities at each future observation `y (t + u + 1)` are bounded above over
the states by `C u`, then `backward y t k s` is at most `∏ u, C u`. -/
theorem backward_le_prod {y : ℕ → Y} {t k : ℕ} {C : Fin k → ℝ≥0∞}
    (hC : ∀ u : Fin k, ∀ s', (M.dens s' (y (t + u + 1)) : ℝ≥0∞) ≤ C u) (s : S) :
    M.backward y t k s ≤ ∏ u : Fin k, C u := by
  induction k generalizing t s with
  | zero => simp
  | succ k ih =>
    rw [backward_succ, Fin.prod_univ_succ]
    calc ∑' s', M.trans s s' * M.dens s' (y (t + 1)) * M.backward y (t + 1) k s'
        ≤ ∑' s', M.trans s s' * C 0 * ∏ u : Fin k, C u.succ := by
          gcongr with s'
          · simpa using hC 0 s'
          · refine ih (C := fun u ↦ C u.succ) (fun u s'' ↦ ?_) s'
            have hidx : t + 1 + (u : ℕ) + 1 = t + (u.succ : ℕ) + 1 := by
              simp only [Fin.val_succ]; omega
            rw [hidx]
            exact hC u.succ s''
      _ = (∑' s', M.trans s s') * (C 0 * ∏ u : Fin k, C u.succ) := by
          simp_rw [mul_assoc, ENNReal.tsum_mul_right]
      _ = C 0 * ∏ u : Fin k, C u.succ := by rw [PMF.tsum_coe, one_mul]

/-- The backward variable `backward y t k s` is finite when at each future time `t < u ≤ t + k`
the emission densities at `y u` are bounded above over the states. -/
theorem backward_ne_top_of_bddAbove {y : ℕ → Y} {t k : ℕ}
    (h : ∀ u, t < u → u ≤ t + k → BddAbove (Set.range fun s ↦ M.dens s (y u))) (s : S) :
    M.backward y t k s ≠ ∞ := by
  choose C hC using fun u : Fin k ↦ h (t + u + 1) (by omega) (by omega)
  refine ne_top_of_le_ne_top (b := ∏ u : Fin k, (C u : ℝ≥0∞))
    (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.coe_ne_top) ?_
  exact M.backward_le_prod (fun u s' ↦ ENNReal.coe_le_coe.mpr (hC u ⟨s', rfl⟩)) s

/-- On a finite state space the backward variable is finite. -/
@[aesop (rule_sets := [finiteness]) safe apply]
theorem backward_ne_top [Finite S] (y : ℕ → Y) (t k : ℕ) (s : S) : M.backward y t k s ≠ ∞ :=
  M.backward_ne_top_of_bddAbove (fun _ _ _ ↦ (Set.finite_range _).bddAbove) s

/-- If the emission density at each future observation `y u` (`t < u ≤ t + k`) does not depend on
the state, the backward variable is the product of those densities, independent of the state. -/
theorem backward_eq_prod_of_dens_eq {y : ℕ → Y} {t k : ℕ} {d : ℕ → ℝ≥0}
    (hd : ∀ u, t < u → u ≤ t + k → ∀ s', M.dens s' (y u) = d u) (s : S) :
    M.backward y t k s = ∏ u : Fin k, (d (t + u + 1) : ℝ≥0∞) := by
  induction k generalizing t s with
  | zero => simp
  | succ k ih =>
    rw [backward_succ, Fin.prod_univ_succ]
    simp_rw [hd (t + 1) (by omega) (by omega),
      ih (t := t + 1) (fun u h1 h2 ↦ hd u (by omega) (by omega)), mul_assoc, ENNReal.tsum_mul_right,
      PMF.tsum_coe, one_mul]
    congr 1
    exact Finset.prod_congr rfl fun u _ ↦ by congr 2; simp only [Fin.val_succ]; omega

/-! ### Measurability -/

/-- On a countable state space, the backward variable is a measurable function of the observation
sequence. -/
@[fun_prop]
theorem measurable_backward [Countable S] (t k : ℕ) (s : S) :
    Measurable fun y : ℕ → Y ↦ M.backward y t k s := by
  induction k generalizing t s with
  | zero => simp only [backward_zero]; exact measurable_const
  | succ k ih =>
    simp only [backward_succ]
    exact Measurable.tsum fun s' ↦ (measurable_const.mul (by fun_prop)).mul (ih (t + 1) s')

/-! ### Matrix form -/

section Matrix

variable [Fintype S] [DecidableEq S]

/-- On a finite state space the backward variable `backward y t k` is the ordered product of the
matrices `A * D (y (t + u + 1))` for `u < k`, applied to the all-ones column vector, where `A` is
the transition matrix and `D v` the diagonal matrix of emission densities at `v`. -/
theorem backward_eq_mulVec (y : ℕ → Y) (t k : ℕ) :
    M.backward y t k =
      (List.ofFn fun u : Fin k ↦ Matrix.of (fun s s' ↦ M.trans s s') *
        Matrix.diagonal fun s ↦ (M.dens s (y (t + u + 1)) : ℝ≥0∞)).prod *ᵥ 1 := by
  induction k generalizing t with
  | zero => ext s; simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, ← Matrix.mulVec_mulVec]
    have hshift :
        (List.ofFn fun u : Fin k ↦ Matrix.of (fun s s' ↦ M.trans s s') *
          Matrix.diagonal fun s ↦ (M.dens s (y (t + u.succ + 1)) : ℝ≥0∞)).prod *ᵥ 1 =
        M.backward y (t + 1) k := by
      rw [ih (t + 1)]
      congr 3; funext u; congr 2; funext s
      simp only [Fin.val_succ]
      congr 3; omega
    rw [hshift, ← Matrix.mulVec_mulVec]
    ext s
    rw [Matrix.mulVec, dotProduct]
    simp only [backward_succ, Matrix.of_apply, Matrix.mulVec_diagonal, tsum_fintype, mul_assoc,
      Fin.val_zero, add_zero]

end Matrix

/-! ### Normalization and conditional density of future observations -/

/-- The probabilities of all `k`-step state trajectories starting at `s` sum to `1`. -/
private theorem tsum_prod_trans_cons (k : ℕ) (s : S) :
    ∑' x : Fin k → S, ∏ u : Fin k,
      M.trans ((Fin.cons s x : Fin (k + 1) → S) u.castSucc) (x u) = 1 := by
  induction k generalizing s with
  | zero =>
    rw [tsum_eq_single (Fin.elim0 : Fin 0 → S) fun x hx ↦ (hx (Subsingleton.elim _ _)).elim]
    simp
  | succ k ih =>
    conv_lhs => rw [← (Fin.consEquiv fun _ ↦ S).tsum_eq, tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.cons_zero,
      Fin.castSucc_succ, Fin.cons_succ, ENNReal.tsum_mul_left, ih, mul_one, PMF.tsum_coe]

/-- Integrating the one-step backward variable against the reference measure gives `1` for every
state `s`, without assuming σ-finiteness of `M.ref`. -/
theorem lintegral_backward_one [Countable S] (t : ℕ) (s : S) :
    ∫⁻ v, M.backward (fun _ ↦ v) t 1 s ∂M.ref = 1 := by
  simp_rw [backward_one]
  rw [lintegral_tsum (f := fun s' v ↦ M.trans s s' * (M.dens s' v : ℝ≥0∞))
    fun s' ↦ (measurable_const.mul (by fun_prop)).aemeasurable]
  simp_rw [lintegral_const_mul _ (M.measurable_dens _).coe_nnreal_ennreal, M.lintegral_dens,
    mul_one, PMF.tsum_coe]

/-- For a σ-finite reference measure on a countable state space, the backward variable over `k + 1`
future observations integrates to `1` against the product of the reference measure. -/
theorem lintegral_backward [Countable S] [SigmaFinite M.ref] (t k : ℕ) (s : S) :
    ∫⁻ w : Fin (k + 1) → Y,
      M.backward (fun i ↦ w (Fin.clamp (i - (t + 1)) k)) t (k + 1) s
      ∂(Measure.pi fun _ ↦ M.ref) = 1 := by
  simp_rw [backward_eq_tsum]
  have hclamp (u : Fin (k + 1)) : Fin.clamp (t + u + 1 - (t + 1)) k = u := by
    have hsub : t + u + 1 - (t + 1) = u := by omega
    rw [hsub, Fin.clamp_val_self]
  simp_rw [hclamp, Finset.prod_mul_distrib]
  rw [lintegral_tsum (f := fun (x : Fin (k + 1) → S) (w : Fin (k + 1) → Y) ↦
      (∏ u : Fin (k + 1), M.trans ((Fin.cons s x : Fin (k + 2) → S) u.castSucc) (x u)) *
        ∏ u : Fin (k + 1), (M.dens (x u) (w u) : ℝ≥0∞)) fun x ↦
    (measurable_const.mul (Finset.measurable_prod _ fun u _ ↦
      (M.measurable_dens _).coe_nnreal_ennreal.comp (measurable_pi_apply u))).aemeasurable]
  refine (tsum_congr fun x ↦ ?_).trans (M.tsum_prod_trans_cons (k + 1) s)
  rw [lintegral_const_mul _ (f := fun w : Fin (k + 1) → Y ↦
      ∏ u : Fin (k + 1), (M.dens (x u) (w u) : ℝ≥0∞)) (by fun_prop),
    lintegral_fintype_prod_eq_prod _ fun u ↦ (M.measurable_dens _).coe_nnreal_ennreal]
  simp [M.lintegral_dens]

/-- For a σ-finite reference measure on a countable state space, the backward variable is finite for
almost every future observation record with respect to the product reference measure. -/
theorem ae_backward_lt_top [Countable S] [SigmaFinite M.ref] (t k : ℕ) (s : S) :
    ∀ᵐ w ∂(Measure.pi fun _ : Fin (k + 1) ↦ M.ref),
      M.backward (fun i ↦ w (Fin.clamp (i - (t + 1)) k)) t (k + 1) s < ∞ :=
  ae_lt_top (by fun_prop) (by rw [M.lintegral_backward]; exact ENNReal.one_ne_top)

/-- Reindexing `Fin (t + 1) ⊕ Fin (k + 1)` onto `Fin (t + (k + 1) + 1)` so that `.inl i` maps to
time `i` and `.inr j` maps to time `t + j + 1`. -/
private def splitIndexEquiv (t k : ℕ) : Fin (t + 1) ⊕ Fin (k + 1) ≃ Fin (t + (k + 1) + 1) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Splitting an observation record through time `t + (k + 1)` into the past/present record
through time `t` and the future record over `t + 1, …, t + (k + 1)`. -/
private def splitObsEquiv (t k : ℕ) :
    (Fin (t + 1) → Y) × (Fin (k + 1) → Y) ≃ᵐ (Fin (t + (k + 1) + 1) → Y) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (t + 1) ⊕ Fin (k + 1) ↦ Y)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (t + (k + 1) + 1) ↦ Y) (splitIndexEquiv t k))

/-- Splitting the product reference measure into its past/present and future blocks is measure
preserving. -/
private theorem measurePreserving_splitObsEquiv [SigmaFinite M.ref] (t k : ℕ) :
    MeasurePreserving (splitObsEquiv (Y := Y) t k)
      ((Measure.pi fun _ : Fin (t + 1) ↦ M.ref).prod (Measure.pi fun _ : Fin (k + 1) ↦ M.ref))
      (Measure.pi fun _ : Fin (t + (k + 1) + 1) ↦ M.ref) :=
  (measurePreserving_piCongrLeft (fun _ : Fin (t + (k + 1) + 1) ↦ M.ref)
    (splitIndexEquiv t k)).comp
    (measurePreserving_sumPiEquivProdPi_symm fun _ : Fin (t + 1) ⊕ Fin (k + 1) ↦ M.ref)

private theorem splitObsEquiv_apply_inl (t k : ℕ) (p : (Fin (t + 1) → Y) × (Fin (k + 1) → Y))
    (i : Fin (t + 1)) : splitObsEquiv t k p (splitIndexEquiv t k (.inl i)) = p.1 i := by
  simp only [splitObsEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

private theorem splitObsEquiv_apply_inr (t k : ℕ) (p : (Fin (t + 1) → Y) × (Fin (k + 1) → Y))
    (j : Fin (k + 1)) : splitObsEquiv t k p (splitIndexEquiv t k (.inr j)) = p.2 j := by
  simp only [splitObsEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

/-- Evaluating `forward * backward` on a glued observation record separates the past/present block
`p.1` from the future block `p.2`. -/
private theorem forward_mul_backward_splitObsEquiv (t k : ℕ) (s : S)
    (p : (Fin (t + 1) → Y) × (Fin (k + 1) → Y)) :
    M.forward (fun i ↦ splitObsEquiv t k p (Fin.clamp i (t + (k + 1)))) t s *
      M.backward (fun i ↦ splitObsEquiv t k p (Fin.clamp i (t + (k + 1)))) t (k + 1) s =
    M.forward (fun i ↦ p.1 (Fin.clamp i t)) t s *
      M.backward (fun i ↦ p.2 (Fin.clamp (i - (t + 1)) k)) t (k + 1) s := by
  congr 1
  · refine congrFun (M.forward_congr fun u hu ↦ ?_) s
    have hidx : Fin.clamp u (t + (k + 1)) = splitIndexEquiv t k (.inl (Fin.clamp u t)) :=
      Fin.ext (by simp [splitIndexEquiv, Nat.min_eq_left hu,
        Nat.min_eq_left (by omega : u ≤ t + (k + 1))])
    rw [hidx, splitObsEquiv_apply_inl]
  · refine congrFun (M.backward_congr fun u h1 h2 ↦ ?_) s
    have hidx : Fin.clamp u (t + (k + 1)) =
        splitIndexEquiv t k (.inr (Fin.clamp (u - (t + 1)) k)) :=
      Fin.ext (by
        simp only [splitIndexEquiv, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
          Fin.val_cast, Fin.val_natAdd, Fin.val_clamp]
        omega)
    rw [hidx, splitObsEquiv_apply_inr]

section Law

variable [MeasurableSpace S] [Countable S] [DiscreteMeasurableSpace S]

/-- The probability that the state at time `t` is `s` and the observations through time `t + k`
lie in a measurable set `B` is the integral over `B` of `forward · t s * backward · t k s` with
respect to the product reference measure. -/
theorem jointLaw_state_obs_eq_lintegral_forward_mul_backward [SigmaFinite M.ref]
    (t k : ℕ) (s : S) {B : Set (Fin (t + k + 1) → Y)} (hB : MeasurableSet B) :
    M.jointLaw ((fun ω ↦ (ω t).1) ⁻¹' {s} ∩
        (fun ω (i : Fin (t + k + 1)) ↦ (ω i).2) ⁻¹' B) =
      ∫⁻ w in B,
        M.forward (fun i ↦ w (Fin.clamp i (t + k))) t s *
          M.backward (fun i ↦ w (Fin.clamp i (t + k))) t k s
        ∂(Measure.pi fun _ ↦ M.ref) := by
  set X := fun (ω : ℕ → S × Y) (i : Fin (t + k + 1)) ↦ (ω i).1
  set O := fun (ω : ℕ → S × Y) (i : Fin (t + k + 1)) ↦ (ω i).2
  set a := fun ω : ℕ → S × Y ↦
    ((fun i : Fin t ↦ (ω i).1), fun j : Fin k ↦ (ω (t + j + 1)).1)
  rw [← tsum_measure_inter_preimage_singleton (μ := M.jointLaw) (a := a) (by fun_prop)]
  simp_rw [forward_mul_backward_eq_tsum]
  rw [lintegral_tsum fun p ↦ (M.measurable_jointDensity_clamp _ (t + k)).aemeasurable]
  refine tsum_congr fun p ↦ ?_
  have hset : (fun ω : ℕ → S × Y ↦ (ω t).1) ⁻¹' {s} ∩ O ⁻¹' B ∩ a ⁻¹' {p} =
      X ⁻¹' {Fin.append p.1 (Fin.cons s p.2)} ∩ O ⁻¹' B := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Prod.ext_iff, funext_iff, X, a]
    constructor
    · rintro ⟨⟨ht, hO⟩, hp1, hp2⟩
      refine ⟨fun i ↦ ?_, hO⟩
      refine Fin.addCases (m := t) (n := k + 1) (fun i₀ ↦ ?_) (fun j ↦ ?_) i
      · simp [Fin.append_left, hp1 i₀]
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · simp [Fin.append_right, ht]
        · simpa [Fin.append_right, Nat.add_assoc] using hp2 j'
    · rintro ⟨hX, hO⟩
      refine ⟨⟨?_, hO⟩, fun i₀ ↦ ?_, fun j' ↦ ?_⟩
      · simpa [Fin.append_right] using hX (Fin.natAdd t (0 : Fin (k + 1)))
      · simpa [Fin.append_left] using hX (Fin.castAdd (k + 1) i₀)
      · simpa [Fin.append_right, Nat.add_assoc] using hX (Fin.natAdd t j'.succ)
  rw [hset, ← M.jointLaw_prefix_apply (t + k) _ hB]
  simp [X, O]

/-- Given that the state at time `t` is `s`, the past/present observations up to time `t` and the
future observations at times `t + 1, …, t + (k + 1)` are conditionally independent, and the future
observations have density `backward` with respect to the product reference measure. -/
theorem jointLaw_state_past_futureObs_eq [SigmaFinite M.ref] (t k : ℕ) (s : S)
    {A : Set (Fin (t + 1) → Y)} (hA : MeasurableSet A)
    {B : Set (Fin (k + 1) → Y)} (hB : MeasurableSet B) :
    M.jointLaw ((fun ω ↦ (ω t).1) ⁻¹' {s} ∩
        (fun ω (i : Fin (t + 1)) ↦ (ω i).2) ⁻¹' A ∩
        (fun ω (j : Fin (k + 1)) ↦ (ω (t + j + 1)).2) ⁻¹' B) =
      M.jointLaw ((fun ω ↦ (ω t).1) ⁻¹' {s} ∩
          (fun ω (i : Fin (t + 1)) ↦ (ω i).2) ⁻¹' A) *
        ∫⁻ w in B, M.backward (fun i ↦ w (Fin.clamp (i - (t + 1)) k)) t (k + 1) s
          ∂(Measure.pi fun _ ↦ M.ref) := by
  let D : Set (Fin (t + (k + 1) + 1) → Y) :=
    (fun w (i : Fin (t + 1)) ↦ w (splitIndexEquiv t k (.inl i))) ⁻¹' A ∩
    (fun w (j : Fin (k + 1)) ↦ w (splitIndexEquiv t k (.inr j))) ⁻¹' B
  have hD : MeasurableSet D :=
    (hA.preimage (by fun_prop)).inter (hB.preimage (by fun_prop))
  have hEv : (fun ω : ℕ → S × Y ↦ (ω t).1) ⁻¹' {s} ∩
      (fun ω (i : Fin (t + 1)) ↦ (ω i).2) ⁻¹' A ∩
      (fun ω (j : Fin (k + 1)) ↦ (ω (t + j + 1)).2) ⁻¹' B =
      (fun ω : ℕ → S × Y ↦ (ω t).1) ⁻¹' {s} ∩
      (fun ω (i : Fin (t + (k + 1) + 1)) ↦ (ω i).2) ⁻¹' D := by
    ext ω
    simp only [D, splitIndexEquiv, mem_inter_iff, mem_preimage, Equiv.trans_apply,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
      Fin.val_castAdd, Fin.val_natAdd, Nat.add_right_comm]
    tauto
  rw [hEv, M.jointLaw_state_obs_eq_lintegral_forward_mul_backward t (k + 1) s hD,
    M.jointLaw_state_obs_eq_lintegral_forward t s hA]
  have hpre : splitObsEquiv (Y := Y) t k ⁻¹' D = A ×ˢ B := by
    ext p
    simp [D, splitObsEquiv_apply_inl, splitObsEquiv_apply_inr]
  rw [← (M.measurePreserving_splitObsEquiv t k).setLIntegral_comp_preimage_emb
    (splitObsEquiv t k).measurableEmbedding _ D, hpre, ← Measure.prod_restrict]
  simp_rw [M.forward_mul_backward_splitObsEquiv t k s]
  exact lintegral_prod_mul
    (f := fun w : Fin (t + 1) → Y ↦ M.forward (fun i ↦ w (Fin.clamp i t)) t s)
    (g := fun w : Fin (k + 1) → Y ↦
      M.backward (fun i ↦ w (Fin.clamp (i - (t + 1)) k)) t (k + 1) s)
    (Measurable.aemeasurable (by fun_prop)) (Measurable.aemeasurable (by fun_prop))

/-- **Conditional density of future observations.** For a σ-finite reference measure, the
probability that the state at time `t` is `s` and the next `k + 1` observations lie in `B` is the
probability that the state at time `t` is `s` times the integral over `B` of the backward
variable. -/
theorem jointLaw_state_futureObs_eq_mul_lintegral_backward [SigmaFinite M.ref]
    (t k : ℕ) (s : S) {B : Set (Fin (k + 1) → Y)} (hB : MeasurableSet B) :
    M.jointLaw ((fun ω ↦ (ω t).1) ⁻¹' {s} ∩
        (fun ω (j : Fin (k + 1)) ↦ (ω (t + j + 1)).2) ⁻¹' B) =
      M.jointLaw ((fun ω ↦ (ω t).1) ⁻¹' {s}) *
        ∫⁻ w in B, M.backward (fun i ↦ w (Fin.clamp (i - (t + 1)) k)) t (k + 1) s
          ∂(Measure.pi fun _ ↦ M.ref) := by
  simpa using M.jointLaw_state_past_futureObs_eq t k s MeasurableSet.univ hB

/-- On the event that the state at time `t` is `s`, the next `k + 1` observations have density
`backward` with respect to the product reference measure, scaled by the probability of the state
event. -/
theorem jointLaw_restrict_state_map_futureObs [SigmaFinite M.ref] (t k : ℕ) (s : S) :
    (M.jointLaw.restrict ((fun ω ↦ (ω t).1) ⁻¹' {s})).map
        (fun ω (j : Fin (k + 1)) ↦ (ω (t + j + 1)).2) =
      M.jointLaw ((fun ω ↦ (ω t).1) ⁻¹' {s}) •
        (Measure.pi fun _ : Fin (k + 1) ↦ M.ref).withDensity
          fun w ↦ M.backward (fun i ↦ w (Fin.clamp (i - (t + 1)) k)) t (k + 1) s := by
  ext B hB
  rw [Measure.map_apply (by fun_prop) hB, Measure.restrict_apply (hB.preimage (by fun_prop)),
    inter_comm, M.jointLaw_state_futureObs_eq_mul_lintegral_backward t k s hB, smul_apply,
    withDensity_apply _ hB, smul_eq_mul]

/-- The Markov kernel giving the conditional law of the next `k + 1` observations from each state
`s`: the product reference measure weighted by the backward variable. -/
def futureObsKernel (k : ℕ) : Kernel S (Fin (k + 1) → Y) :=
  Kernel.ofFunOfCountable fun s ↦
    (Measure.pi fun _ : Fin (k + 1) ↦ M.ref).withDensity
      fun w ↦ M.backward (fun i ↦ w (Fin.clamp (i - 1) k)) 0 (k + 1) s

/-- Evaluating `futureObsKernel k` at a state `s` gives the product reference measure weighted by
the backward variable over `k + 1` future observations. -/
@[simp]
theorem futureObsKernel_apply (k : ℕ) (s : S) :
    M.futureObsKernel k s =
      (Measure.pi fun _ : Fin (k + 1) ↦ M.ref).withDensity
        fun w ↦ M.backward (fun i ↦ w (Fin.clamp (i - 1) k)) 0 (k + 1) s :=
  (rfl)

/-- By time homogeneity, the density of `futureObsKernel k s` is `backward · t (k + 1) s` for any
starting time `t`. -/
theorem futureObsKernel_apply_eq_withDensity (t k : ℕ) (s : S) :
    M.futureObsKernel k s =
      (Measure.pi fun _ : Fin (k + 1) ↦ M.ref).withDensity
        fun w ↦ M.backward (fun i ↦ w (Fin.clamp (i - (t + 1)) k)) t (k + 1) s := by
  rw [futureObsKernel_apply]
  congr 1; funext w
  have h := congrFun (M.backward_comp_add (fun i ↦ w (Fin.clamp (i - (t + 1)) k)) t 0 (k + 1)) s
  rw [zero_add] at h
  refine (congrFun (M.backward_congr fun u h1 _ ↦ ?_) s).trans h
  congr 2; omega

instance [SigmaFinite M.ref] (k : ℕ) : IsMarkovKernel (M.futureObsKernel k) :=
  ⟨fun s ↦ ⟨by
    rw [futureObsKernel_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simpa using M.lintegral_backward 0 k s⟩⟩

/-- The joint law of the state at time `t` and the next `k + 1` observations is the law of the
state at time `t` composed with `futureObsKernel k`. -/
theorem jointLaw_map_state_futureObs [SigmaFinite M.ref] (t k : ℕ) :
    M.jointLaw.map (fun ω ↦ ((ω t).1, fun j : Fin (k + 1) ↦ (ω (t + j + 1)).2)) =
      (M.jointLaw.map fun ω ↦ (ω t).1) ⊗ₘ M.futureObsKernel k := by
  set X := fun ω : ℕ → S × Y ↦ (ω t).1
  set F := fun (ω : ℕ → S × Y) (j : Fin (k + 1)) ↦ (ω (t + j + 1)).2
  have hX : Measurable X := by fun_prop
  have hF : Measurable F := by fun_prop
  ext A hA
  rw [Measure.map_apply (hX.prodMk hF) hA,
    ← tsum_measure_inter_preimage_singleton (μ := M.jointLaw) hX, Measure.compProd_apply hA,
    lintegral_countable']
  refine tsum_congr fun s ↦ ?_
  have hset : (fun ω ↦ (X ω, F ω)) ⁻¹' A ∩ X ⁻¹' {s} = X ⁻¹' {s} ∩ F ⁻¹' (Prod.mk s ⁻¹' A) := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨h, hs⟩ ↦ ⟨hs, hs ▸ h⟩, fun ⟨hs, h⟩ ↦ ⟨hs ▸ h, hs⟩⟩
  rw [hset, M.jointLaw_state_futureObs_eq_mul_lintegral_backward t k s (measurable_prodMk_left hA),
    Measure.map_apply hX (measurableSet_singleton s), M.futureObsKernel_apply_eq_withDensity t k s,
    withDensity_apply _ (measurable_prodMk_left hA), mul_comm]

/-- **The conditional distribution of future observations given the current state.** For a
σ-finite reference measure on a standard Borel nonempty observation space, the conditional law of
the observations at times `t + 1, …, t + (k + 1)` given the state at time `t` is almost surely
`futureObsKernel k`, whose density against the product reference measure is the backward
variable. -/
theorem condDistrib_futureObs_state_ae_eq [SigmaFinite M.ref] [StandardBorelSpace Y] [Nonempty Y]
    (t k : ℕ) :
    condDistrib (fun ω (j : Fin (k + 1)) ↦ (ω (t + j + 1)).2) (fun ω ↦ (ω t).1) M.jointLaw
      =ᵐ[M.jointLaw.map fun ω ↦ (ω t).1] M.futureObsKernel k :=
  condDistrib_ae_eq_of_measure_eq_compProd (Measurable.aemeasurable (by fun_prop))
    (Measurable.aemeasurable (by fun_prop)) (M.jointLaw_map_state_futureObs t k)

end Law

end Basic

/-! ### Sharpness examples -/

/-- Sharpness of `ht : t ≤ n` in `tsum_forward_mul_backward_sub`: when `t = 1 > 0 = n`, the
truncated difference `n - t` is `0`, so `backward y 1 0 = 1` and the sum equals `likelihood y 1`
rather than `likelihood y 0`. -/
example : ∃ (M : HMM Unit Bool) (y : ℕ → Bool),
    ∑' s, M.forward y 1 s * M.backward y 1 (0 - 1) s ≠ M.likelihood y 0 := by
  have hu : HasSum (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞)) 1 := by
    convert hasSum_fintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞))
    simp [← two_mul, ENNReal.mul_inv_cancel]
  let u : PMF Bool := ⟨fun _ ↦ 2⁻¹, hu⟩
  let M : HMM Unit Bool := HMM.ofPMF (PMF.pure ()) (fun _ ↦ PMF.pure ()) (fun _ ↦ u)
  refine ⟨M, fun _ ↦ true, ?_⟩
  rw [Nat.zero_sub, likelihood_def]
  simp only [backward_zero, mul_one, tsum_fintype, Fintype.univ_punit, Finset.sum_singleton,
    forward_succ, forward_zero]
  dsimp only [M]
  simp only [ofPMF_init, ofPMF_trans, coe_ofPMF_dens, PMF.pure_apply_self, one_mul, mul_one]
  change (2⁻¹ : ℝ≥0∞) * 2⁻¹ ≠ 2⁻¹
  intro h
  have := congrArg ENNReal.toReal h
  norm_num at this

/-- Sharpness of the bounded-density hypothesis in `backward_ne_top_of_bddAbove` and `[Finite S]`
in `backward_ne_top`: on `S = ℕ` with unbounded densities at a `ref`-null observation `true`, the
one-step backward variable is `∞`. -/
example : ∃ (M : HMM ℕ Bool) (y : ℕ → Bool), M.backward y 0 1 0 = ∞ := by
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  have hsum : HasSum (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1)) 1 := by
    rw [CompleteLattice.summable.hasSum_iff]
    simp_rw [pow_succ']
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have h : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
      refine ENNReal.sub_eq_of_eq_add h2 ?_
      rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    rw [h, ENNReal.mul_inv_cancel (by norm_num) h2]
  let geom : PMF ℕ := ⟨fun n ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1), hsum⟩
  let M : HMM ℕ Bool :=
    { init := PMF.pure 0
      trans := fun _ ↦ geom
      ref := Measure.dirac false
      dens := fun n b ↦ if b then (2 : ℝ≥0) ^ (n + 1) else 1
      measurable_dens := fun _ ↦ .of_discrete
      lintegral_dens := fun n ↦ by simp }
  refine ⟨M, fun _ ↦ true, ?_⟩
  rw [backward_one]
  have hterm : ∀ n : ℕ, M.trans 0 n * M.dens n true = 1 := fun n ↦ by
    change (2⁻¹ : ℝ≥0∞) ^ (n + 1) * ((2 : ℝ≥0) ^ (n + 1) : ℝ≥0∞) = 1
    rw [ENNReal.coe_ofNat, ← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  simp_rw [hterm]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- The emission density in `backward_one` is evaluated at the new state, not the old state: moving
deterministically from `false` to `true` yields `1`, whereas evaluating at `false` gives `0`. -/
example : ∃ (M : HMM Bool Bool) (y : ℕ → Bool),
    M.backward y 0 1 false = 1 ∧ (M.dens false (y 1) : ℝ≥0∞) = 0 := by
  let M : HMM Bool Bool :=
    HMM.ofPMF (PMF.pure false) (fun _ ↦ PMF.pure true) (fun s ↦ PMF.pure s)
  refine ⟨M, fun _ ↦ true, ?_, ?_⟩
  · rw [backward_one, tsum_eq_single true (fun s hs ↦ by simp [M, PMF.pure_apply_of_ne _ _ hs])]
    simp [M]
  · simp [M]

end HMM

end TauCeti
