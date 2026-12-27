/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.HiddenMarkovModel.PrefixLaw
public import TauCeti.Probability.HiddenMarkovModel.WordProb
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi.Append
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Order.Fin.Clamp
import TauCeti.Probability.Kernel.Disintegration.Countable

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
starting from `s` at time `t` (`backward_eq_tsum`), and it is the suffix density `M.suffixDensity`
of the next `k` observations preceded by one transition step
(`backward_eq_tsum_trans_mul_suffixDensity`). Combining the past and future paths yields the
**forward–backward identity** (`tsum_forward_mul_backward`): for all `t` and `k`,
`∑' s, forward M y t s * backward M y t k s = likelihood M y (t + k)`. On a finite state space the
backward variable is the matrix-vector product of `A * D (y (t + u + 1))` against the all-ones
vector (`backward_eq_mulVec`).

For any state space and any reference measure (with neither countability of `S` nor σ-finiteness
of `M.ref`), `backward M y t (k + 1) s` is measurable in the observation sequence
(`measurable_backward`) and is a probability density with respect to
`Measure.pi fun _ : Fin (k + 1) ↦ M.ref` (`lintegral_backward`), hence finite almost everywhere
(`ae_backward_lt_top`). On a countable discrete state space it is the conditional density of the
`k + 1` observations after time `t` given that the state at time `t` is `s`, for arbitrary
(not necessarily measurable) observation sets and arbitrary reference measures
(`jointLaw_state_obs_futureObs_eq_mul_lintegral_backward`,
`jointLaw_state_futureObs_eq_mul_lintegral_backward`, `jointLaw_map_state_futureObs`,
`condDistrib_futureObs_state_ae_eq`).

## Main definitions

* `TauCeti.HMM.backward`: the backward variable indexed by the current time and the number of
  future observations.
* `TauCeti.HMM.futureObsKernel`: the Markov kernel giving the conditional law of the next `k + 1`
  observations from each state, defined as the product reference measure weighted by the backward
  variable.

## Main statements

* `TauCeti.HMM.backward_eq_tsum`: the backward variable as a sum over future state paths.
* `TauCeti.HMM.backward_eq_tsum_trans_mul_suffixDensity`: bridge between `backward` and
  `suffixDensity`.
* `TauCeti.HMM.forward_mul_backward_eq_tsum`: the product `forward y t s * backward y t k s` as
  the sum of the joint density over all state paths passing through `s` at time `t`.
* `TauCeti.HMM.tsum_forward_mul_backward`: the forward–backward likelihood identity.
* `TauCeti.HMM.tsum_forward_mul_trans_mul_dens_mul_backward_left`,
  `TauCeti.HMM.tsum_forward_mul_trans_mul_dens_mul_backward_right`,
  `TauCeti.HMM.tsum_tsum_forward_mul_trans_mul_dens_mul_backward`: left, right, and total
  marginals of the unnormalized pairwise smoothing weights.
* `TauCeti.HMM.backward_ne_top_of_bddAbove`, `TauCeti.HMM.backward_ne_top`: finiteness of the
  backward variable under bounded future emission densities, in particular on a finite state space.
* `TauCeti.HMM.backward_eq_mulVec`: the matrix-vector product form on a finite state space.
* `TauCeti.HMM.lintegral_backward`: the backward variable integrates to `1` over future
  observation records.
* `TauCeti.HMM.jointLaw_state_obs_eq_lintegral_forward_mul_backward`: the probability that the
  state at time `t` is `s` and the observations through `t + k` lie in `B` is the integral of
  `forward * backward` over `B`.
* `TauCeti.HMM.jointLaw_state_obs_futureObs_eq_mul_lintegral_backward`,
  `TauCeti.HMM.jointLaw_state_futureObs_eq_mul_lintegral_backward`,
  `TauCeti.HMM.jointLaw_map_state_futureObs`,
  `TauCeti.HMM.condDistrib_futureObs_state_ae_eq`: conditional independence of past/present and
  future observations given the current state, and the backward variable as the conditional
  density of the observations at times `t + 1, …, t + k + 1` given the state at time `t`.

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
It is the sum over future state paths starting at `s` (`backward_eq_tsum`) and the conditional
density of the next observations given that the state at time `t` is `s`
(`jointLaw_state_futureObs_eq_mul_lintegral_backward`). -/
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

/-! ### Sums over state paths and bridge to `suffixDensity` -/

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

/-- The backward variable over `k` future observations is the suffix density of those observations
preceded by one transition step. -/
theorem backward_eq_tsum_trans_mul_suffixDensity (y : ℕ → Y) (t k : ℕ) (s : S) :
    M.backward y t k s =
      ∑' s', M.trans s s' * M.suffixDensity (List.ofFn fun i : Fin k ↦ y (t + 1 + i)) s' := by
  induction k generalizing t s with
  | zero => simp
  | succ k ih =>
    rw [backward_succ, List.ofFn_succ]
    refine tsum_congr fun s' ↦ ?_
    simp only [Fin.val_zero, add_zero, Fin.val_succ, suffixDensity_cons, ih (t + 1) s', mul_assoc]
    have hlist : (List.ofFn fun i : Fin k ↦ y (t + 1 + 1 + i)) =
        List.ofFn fun i : Fin k ↦ y (t + 1 + (i + 1)) := by
      congr 1; funext i; congr 1; omega
    rw [hlist]

/-! ### The forward–backward identity -/

/-- **The forward–backward identity.** At any time `t` and any number `k` of future observations,
summing `forward y t s * backward y t k s` over the state `s` gives the likelihood of the
observations through time `t + k`. -/
theorem tsum_forward_mul_backward (y : ℕ → Y) (t k : ℕ) :
    ∑' s, M.forward y t s * M.backward y t k s = M.likelihood y (t + k) := by
  simp_rw [M.backward_eq_tsum_trans_mul_suffixDensity]
  simpa [List.length_ofFn] using
    M.tsum_forward_mul_suffixDensity y (List.ofFn fun i : Fin k ↦ y (t + 1 + i)) t
      fun i hi ↦ by simp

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

/-- Summing the unnormalized pairwise smoothing weight over the earlier (left) state `s` gives the
unnormalized marginal smoothing weight at time `t + 1` and state `s'`. -/
theorem tsum_forward_mul_trans_mul_dens_mul_backward_left (y : ℕ → Y) (t k : ℕ) (s' : S) :
    ∑' s, M.forward y t s * M.trans s s' * M.dens s' (y (t + 1)) * M.backward y (t + 1) k s' =
      M.forward y (t + 1) s' * M.backward y (t + 1) k s' := by
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, forward_succ]

/-- Summing the unnormalized pairwise smoothing weight over the later (right) state `s'` gives the
unnormalized marginal smoothing weight at time `t` and state `s`. -/
theorem tsum_forward_mul_trans_mul_dens_mul_backward_right (y : ℕ → Y) (t k : ℕ) (s : S) :
    ∑' s', M.forward y t s * M.trans s s' * M.dens s' (y (t + 1)) * M.backward y (t + 1) k s' =
      M.forward y t s * M.backward y t (k + 1) s := by
  rw [backward_succ, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun s' ↦ by ring

/-- Summing the unnormalized pairwise smoothing weight over both states gives the total likelihood
at horizon `t + k + 1`. -/
theorem tsum_tsum_forward_mul_trans_mul_dens_mul_backward (y : ℕ → Y) (t k : ℕ) :
    ∑' s, ∑' s', M.forward y t s * M.trans s s' * M.dens s' (y (t + 1)) *
        M.backward y (t + 1) k s' =
      M.likelihood y (t + k + 1) := by
  simp_rw [M.tsum_forward_mul_trans_mul_dens_mul_backward_right]
  exact M.tsum_forward_mul_backward y t (k + 1)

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

/-- For any state space `S`, the backward variable is a measurable function of the observation
sequence (since each transition law `M.trans s` has countable support). -/
@[fun_prop]
theorem measurable_backward (t k : ℕ) (s : S) :
    Measurable fun y : ℕ → Y ↦ M.backward y t k s := by
  induction k generalizing t s with
  | zero => simp only [backward_zero]; exact measurable_const
  | succ k ih =>
    have : Countable (M.trans s).support := (M.trans s).support_countable.to_subtype
    have hfun : (fun y : ℕ → Y ↦ M.backward y t (k + 1) s) =
        fun y ↦ ∑' s' : (M.trans s).support,
          M.trans s s' * M.dens s' (y (t + 1)) * M.backward y (t + 1) k s' := by
      funext y
      rw [backward_succ, ← tsum_subtype_eq_of_support_subset]
      intro s' hs'
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hs'
      exact ((M.trans s).mem_support_iff s').2 hs'.1.1
    rw [hfun]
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

/-- Integrating the one-step backward variable against the reference measure gives `1` for every
state `s`, with no countability assumption on `S` and no σ-finiteness assumption on `M.ref`. -/
theorem lintegral_backward_one (t : ℕ) (s : S) :
    ∫⁻ v, M.backward (fun _ ↦ v) t 1 s ∂M.ref = 1 := by
  have : Countable (M.trans s).support := (M.trans s).support_countable.to_subtype
  have hfun : (fun v ↦ M.backward (fun _ ↦ v) t 1 s) =
      fun v ↦ ∑' s' : (M.trans s).support, M.trans s s' * (M.dens s' v : ℝ≥0∞) := by
    funext v
    rw [backward_one, ← tsum_subtype_eq_of_support_subset]
    intro s' hs'
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hs'
    exact ((M.trans s).mem_support_iff s').2 hs'.1
  rw [hfun, lintegral_tsum (f := fun (s' : (M.trans s).support) (v : Y) ↦
      M.trans s s' * (M.dens s' v : ℝ≥0∞))
    fun s' ↦ (measurable_const.mul (by fun_prop)).aemeasurable]
  simp_rw [lintegral_const_mul _ (M.measurable_dens _).coe_nnreal_ennreal, M.lintegral_dens,
    mul_one]
  rw [tsum_subtype_eq_of_support_subset fun s' hs' ↦ ((M.trans s).mem_support_iff s').2 hs',
    PMF.tsum_coe]

/-- The set of states reachable from `s₀` in finitely many positive-probability transitions. -/
private def reachableStates (s₀ : S) : Set S :=
  ⋃ n : ℕ, (fun R : Set S ↦ R ∪ ⋃ r ∈ R, (M.trans r).support)^[n] {s₀}

/-- The reachable state set from `s₀` is countable and closed under positive-probability
transitions. -/
private theorem reachableStates_countable_closed (s₀ : S) :
    (M.reachableStates s₀).Countable ∧
      ∀ r ∈ M.reachableStates s₀, ∀ r', M.trans r r' ≠ 0 → r' ∈ M.reachableStates s₀ := by
  refine ⟨countable_iUnion fun n ↦ ?_, fun r hr r' htr ↦ ?_⟩
  · induction n with
    | zero => exact countable_singleton s₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.union (ih.biUnion fun r _ ↦ (M.trans r).support_countable)
  · obtain ⟨n, hn⟩ := mem_iUnion.1 hr
    refine mem_iUnion.2 ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Or.inr (mem_biUnion hn (((M.trans r).mem_support_iff r').2 htr))

/-- Any state path starting at `s` with positive transition product stays inside
`M.reachableStates s`. -/
private theorem mem_reachableStates_of_prod_trans_ne_zero {n : ℕ} {s : S} {x : Fin n → S}
    (hx : (∏ u : Fin n, M.trans ((Fin.cons s x : Fin (n + 1) → S) u.castSucc) (x u)) ≠ 0)
    (u : Fin n) : x u ∈ M.reachableStates s := by
  have hsR : s ∈ M.reachableStates s := mem_iUnion.2 ⟨0, mem_singleton s⟩
  have hclosed := (M.reachableStates_countable_closed s).2
  have hv (v : Fin n) : M.trans ((Fin.cons s x : Fin (n + 1) → S) v.castSucc) (x v) ≠ 0 :=
    fun h0 ↦ hx (Finset.prod_eq_zero (Finset.mem_univ v) h0)
  cases n with
  | zero => exact Fin.elim0 u
  | succ m =>
    induction u using Fin.induction with
    | zero => exact hclosed s hsR (x 0) (by simpa using hv 0)
    | succ v ih => exact hclosed (x v.castSucc) ih (x v.succ) (by simpa using hv v.succ)

/-- Expressing the backward variable on a clamped observation record as a sum over paths in the
countable reachable state set `M.reachableStates s`. -/
private theorem backward_clamp_eq_tsum_reachable (t k : ℕ) (s : S) (w : Fin (k + 1) → Y) :
    M.backward (fun i ↦ w (Fin.clamp (i - (t + 1)) k)) t (k + 1) s =
      ∑' x : Fin (k + 1) → M.reachableStates s,
        (∏ u : Fin (k + 1), M.trans
            ((Fin.cons s (fun v ↦ (x v : S)) : Fin (k + 2) → S) u.castSucc) (x u)) *
          ∏ u : Fin (k + 1), (M.dens (x u) (w u) : ℝ≥0∞) := by
  have hclamp (u : Fin (k + 1)) : Fin.clamp (t + u + 1 - (t + 1)) k = u := by
    rw [show t + u + 1 - (t + 1) = u by omega, Fin.clamp_val_self]
  rw [backward_eq_tsum]
  simp_rw [hclamp, Finset.prod_mul_distrib]
  refine tsum_eq_tsum_of_ne_zero_bij (fun x u ↦ (x.val u : S))
    (fun x₁ x₂ h ↦ Subtype.ext (funext fun u ↦ Subtype.ext (congrFun h u))) ?_ fun _ ↦ rfl
  intro x hx
  have htr : (∏ u : Fin (k + 1),
      M.trans ((Fin.cons s x : Fin (k + 2) → S) u.castSucc) (x u)) ≠ 0 :=
    fun h0 ↦ hx (by simp [h0])
  exact ⟨⟨fun u ↦ ⟨x u, M.mem_reachableStates_of_prod_trans_ne_zero htr u⟩, hx⟩, rfl⟩

/-- The transition probabilities over all `n`-step paths in `M.reachableStates s` sum to `1`. -/
private theorem tsum_prod_trans_reachable (n : ℕ) (s : S) :
    ∑' x : Fin n → M.reachableStates s,
      ∏ u : Fin n, M.trans ((Fin.cons s (fun v ↦ (x v : S)) : Fin (n + 1) → S) u.castSucc) (x u) =
        1 := by
  have hsum_all (m : ℕ) (r : S) :
      ∑' x : Fin m → S, ∏ u : Fin m,
        M.trans ((Fin.cons r x : Fin (m + 1) → S) u.castSucc) (x u) = 1 := by
    induction m generalizing r with
    | zero =>
      rw [tsum_eq_single (Fin.elim0 : Fin 0 → S) fun x hx ↦ (hx (Subsingleton.elim _ _)).elim]; simp
    | succ m ih =>
      conv_lhs => rw [← (Fin.consEquiv fun _ ↦ S).tsum_eq, tsum_prod']
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.cons_zero,
        Fin.castSucc_succ, Fin.cons_succ, ENNReal.tsum_mul_left, ih, mul_one, PMF.tsum_coe]
  rw [← hsum_all n s]
  symm
  refine tsum_eq_tsum_of_ne_zero_bij (fun x u ↦ (x.val u : S))
    (fun x₁ x₂ h ↦ Subtype.ext (funext fun u ↦ Subtype.ext (congrFun h u))) ?_ fun _ ↦ rfl
  exact fun x hx ↦ ⟨⟨fun u ↦ ⟨x u, M.mem_reachableStates_of_prod_trans_ne_zero hx u⟩, hx⟩, rfl⟩

/-- The clamped backward variable vanishes outside the product of the positive-density supports of
states reachable from `s`. -/
private theorem support_backward_clamp_subset (t k : ℕ) (s : S) :
    Function.support (fun w : Fin (k + 1) → Y ↦
        M.backward (fun i ↦ w (Fin.clamp (i - (t + 1)) k)) t (k + 1) s) ⊆
      univ.pi fun _ : Fin (k + 1) ↦ ⋃ r ∈ M.reachableStates s, {y | 0 < (M.dens r y : ℝ≥0∞)} := by
  intro w hw u _
  rw [Function.mem_support, M.backward_clamp_eq_tsum_reachable, ne_eq, tsum_eq_zero_iff] at hw
  push Not at hw
  obtain ⟨x, hx⟩ := hw
  have hu : (M.dens (x u) (w u) : ℝ≥0∞) ≠ 0 := fun h0 ↦
    hx (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ u) h0))
  exact mem_biUnion (x u).property (pos_iff_ne_zero.mpr hu)

/-- The backward variable over `k + 1` future observations integrates to `1` against the product of
the reference measure, for any state space `S` and any reference measure `M.ref`. -/
theorem lintegral_backward (t k : ℕ) (s : S) :
    ∫⁻ w : Fin (k + 1) → Y,
      M.backward (fun i ↦ w (Fin.clamp (i - (t + 1)) k)) t (k + 1) s
      ∂(Measure.pi fun _ ↦ M.ref) = 1 := by
  set A : Set Y := ⋃ r ∈ M.reachableStates s, {y | 0 < (M.dens r y : ℝ≥0∞)}
  have hcnt := (M.reachableStates_countable_closed s).1
  have hA : MeasurableSet A :=
    MeasurableSet.biUnion hcnt fun r _ ↦ measurableSet_lt measurable_const (by fun_prop)
  have : SigmaFinite (M.ref.restrict A) := M.sigmaFinite_restrict_biUnion_dens_pos hcnt
  have : Countable (M.reachableStates s) := hcnt.to_subtype
  rw [← setLIntegral_eq_of_support_subset (M.support_backward_clamp_subset t k s),
    Measure.restrict_pi_pi_of_measurableSet _ fun _ ↦ hA]
  simp_rw [M.backward_clamp_eq_tsum_reachable]
  rw [lintegral_tsum (f := fun (x : Fin (k + 1) → M.reachableStates s) (w : Fin (k + 1) → Y) ↦
      (∏ u : Fin (k + 1), M.trans
          ((Fin.cons s (fun v ↦ (x v : S)) : Fin (k + 2) → S) u.castSucc) (x u)) *
        ∏ u : Fin (k + 1), (M.dens (x u) (w u) : ℝ≥0∞))
    fun x ↦ (measurable_const.mul (by fun_prop)).aemeasurable]
  have hterm (x : Fin (k + 1) → M.reachableStates s) :
      ∫⁻ w : Fin (k + 1) → Y,
          (∏ u : Fin (k + 1), M.trans
              ((Fin.cons s (fun v ↦ (x v : S)) : Fin (k + 2) → S) u.castSucc) (x u)) *
            ∏ u : Fin (k + 1), (M.dens (x u) (w u) : ℝ≥0∞)
          ∂(Measure.pi fun _ ↦ M.ref.restrict A) =
        ∏ u : Fin (k + 1), M.trans
          ((Fin.cons s (fun v ↦ (x v : S)) : Fin (k + 2) → S) u.castSucc) (x u) := by
    rw [lintegral_const_mul _ (f := fun w : Fin (k + 1) → Y ↦
        ∏ u : Fin (k + 1), (M.dens (x u) (w u) : ℝ≥0∞)) (by fun_prop),
      lintegral_fintype_prod_eq_prod _ fun u ↦ (M.measurable_dens _).coe_nnreal_ennreal]
    have hdens (u : Fin (k + 1)) : ∫⁻ y, (M.dens (x u) y : ℝ≥0∞) ∂(M.ref.restrict A) = 1 :=
      (setLIntegral_eq_of_support_subset fun y hy ↦
        mem_biUnion (x u).property (pos_iff_ne_zero.mpr hy)).trans (M.lintegral_dens (x u))
    simp [hdens]
  simp_rw [hterm]
  exact M.tsum_prod_trans_reachable (k + 1) s

/-- The backward variable is finite for almost every future observation record with respect to the
product reference measure, with no countability assumption on `S` and no σ-finiteness assumption
on `M.ref`. -/
theorem ae_backward_lt_top (t k : ℕ) (s : S) :
    ∀ᵐ w ∂(Measure.pi fun _ : Fin (k + 1) ↦ M.ref),
      M.backward (fun i ↦ w (Fin.clamp (i - (t + 1)) k)) t (k + 1) s < ∞ :=
  ae_lt_top (by fun_prop) (by rw [M.lintegral_backward]; exact ENNReal.one_ne_top)

/-- Evaluating `forward * backward` on a concatenated observation record separates the past/present
block `p.1` from the future block `p.2`. -/
private theorem forward_mul_backward_finAppend (t k : ℕ) (s : S)
    (p : (Fin (t + 1) → Y) × (Fin (k + 1) → Y)) :
    M.forward (fun i ↦ (Fin.append p.1 p.2 ∘ Fin.cast (by omega : t + (k + 1) + 1 =
        (t + 1) + (k + 1))) (Fin.clamp i (t + (k + 1)))) t s *
      M.backward (fun i ↦ (Fin.append p.1 p.2 ∘ Fin.cast (by omega : t + (k + 1) + 1 =
        (t + 1) + (k + 1))) (Fin.clamp i (t + (k + 1)))) t (k + 1) s =
    M.forward (fun i ↦ p.1 (Fin.clamp i t)) t s *
      M.backward (fun i ↦ p.2 (Fin.clamp (i - (t + 1)) k)) t (k + 1) s := by
  congr 1
  · refine congrFun (M.forward_congr fun u hu ↦ ?_) s
    have hidx : (Fin.clamp u (t + (k + 1))).cast (by omega : t + (k + 1) + 1 = (t + 1) + (k + 1)) =
        Fin.castAdd (k + 1) (Fin.clamp u t) :=
      Fin.ext (by simp [Nat.min_eq_left hu, Nat.min_eq_left (by omega : u ≤ t + (k + 1))])
    simp only [Function.comp_apply, hidx, Fin.append_left]
  · refine congrFun (M.backward_congr fun u h1 h2 ↦ ?_) s
    have hidx : (Fin.clamp u (t + (k + 1))).cast (by omega : t + (k + 1) + 1 = (t + 1) + (k + 1)) =
        Fin.natAdd (t + 1) (Fin.clamp (u - (t + 1)) k) :=
      Fin.ext (by simp only [Fin.val_cast, Fin.val_clamp, Fin.val_natAdd]; omega)
    simp only [Function.comp_apply, hidx, Fin.append_right]

/-- The clamped forward–backward product vanishes outside the product of the positive-density
supports. -/
private theorem support_forward_mul_backward_clamp_subset (t k : ℕ) (s : S) :
    Function.support (fun w : Fin (t + k + 1) → Y ↦
        M.forward (fun i ↦ w (Fin.clamp i (t + k))) t s *
          M.backward (fun i ↦ w (Fin.clamp i (t + k))) t k s) ⊆
      univ.pi fun _ : Fin (t + k + 1) ↦ ⋃ r : S, {y | 0 < (M.dens r y : ℝ≥0∞)} := by
  intro w hw
  rw [Function.mem_support, forward_mul_backward_eq_tsum, ne_eq, tsum_eq_zero_iff] at hw
  push Not at hw; exact M.support_jointDensity_clamp_subset _ _ hw.choose_spec

section FutureObsKernel

variable [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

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

instance (k : ℕ) : IsMarkovKernel (M.futureObsKernel k) :=
  ⟨fun s ↦ ⟨by
    rw [futureObsKernel_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simpa using M.lintegral_backward 0 k s⟩⟩

end FutureObsKernel

section Law

variable [MeasurableSpace S] [Countable S] [DiscreteMeasurableSpace S]

/-- The probability that the state at time `t` is `s` and the observations through time `t + k`
lie in a set `B` is the integral over `B` of `forward · t s * backward · t k s` with respect to
the product reference measure, with no measurability assumption on `B` and no σ-finiteness
assumption on `M.ref`. -/
theorem jointLaw_state_obs_eq_lintegral_forward_mul_backward
    (t k : ℕ) (s : S) (B : Set (Fin (t + k + 1) → Y)) :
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
  rw [hset, ← M.jointLaw_prefix_apply (t + k) _ B]
  simp [X, O]

/-- Given that the state at time `t` is `s`, the observations up to time `t` and the future
observations at times `t + 1, …, t + (k + 1)` are conditionally independent, and the future
observations have density `backward` with respect to the product reference measure. Holds for
arbitrary sets `A`, `B` and arbitrary reference measures `M.ref`. -/
theorem jointLaw_state_obs_futureObs_eq_mul_lintegral_backward (t k : ℕ) (s : S)
    (A : Set (Fin (t + 1) → Y)) (B : Set (Fin (k + 1) → Y)) :
    M.jointLaw ((fun ω ↦ (ω t).1) ⁻¹' {s} ∩
        (fun ω (i : Fin (t + 1)) ↦ (ω i).2) ⁻¹' A ∩
        (fun ω (j : Fin (k + 1)) ↦ (ω (t + j + 1)).2) ⁻¹' B) =
      M.jointLaw ((fun ω ↦ (ω t).1) ⁻¹' {s} ∩
          (fun ω (i : Fin (t + 1)) ↦ (ω i).2) ⁻¹' A) *
        ∫⁻ w in B, M.backward (fun i ↦ w (Fin.clamp (i - (t + 1)) k)) t (k + 1) s
          ∂(Measure.pi fun _ ↦ M.ref) := by
  let hN : t + (k + 1) + 1 = (t + 1) + (k + 1) := by omega
  let D : Set (Fin (t + (k + 1) + 1) → Y) :=
    (fun w (i : Fin (t + 1)) ↦ w ((Fin.castAdd (k + 1) i).cast hN.symm)) ⁻¹' A ∩
    (fun w (j : Fin (k + 1)) ↦ w ((Fin.natAdd (t + 1) j).cast hN.symm)) ⁻¹' B
  have hEv : (fun ω : ℕ → S × Y ↦ (ω t).1) ⁻¹' {s} ∩ (fun ω (i : Fin (t + 1)) ↦ (ω i).2) ⁻¹' A ∩
      (fun ω (j : Fin (k + 1)) ↦ (ω (t + j + 1)).2) ⁻¹' B =
      (fun ω : ℕ → S × Y ↦ (ω t).1) ⁻¹' {s} ∩
      (fun ω (i : Fin (t + (k + 1) + 1)) ↦ (ω i).2) ⁻¹' D := by
    ext ω; simp only [D, mem_inter_iff, mem_preimage, Fin.val_cast, Fin.val_castAdd,
      Fin.val_natAdd, Nat.add_right_comm]; tauto
  rw [hEv, M.jointLaw_state_obs_eq_lintegral_forward_mul_backward t (k + 1) s D,
    M.jointLaw_state_obs_eq_lintegral_forward t s A]
  let S_y : Set Y := ⋃ r : S, {y | 0 < (M.dens r y : ℝ≥0∞)}
  have hSy : MeasurableSet S_y := .iUnion fun _ ↦ measurableSet_lt measurable_const (by fun_prop)
  have : SigmaFinite (M.ref.restrict S_y) := by
    simpa [S_y] using M.sigmaFinite_restrict_biUnion_dens_pos (Set.to_countable univ)
  have hres {n : ℕ} {f : (Fin n → Y) → ℝ≥0∞} (hf : Function.support f ⊆ univ.pi fun _ ↦ S_y)
      (E : Set (Fin n → Y)) :
      ∫⁻ w in E, f w ∂(Measure.pi fun _ ↦ M.ref) =
        ∫⁻ w in E, f w ∂(Measure.pi fun _ ↦ M.ref.restrict S_y) := by
    have hbox : MeasurableSet (univ.pi fun _ : Fin n ↦ S_y) := .univ_pi fun _ ↦ hSy
    rw [← setLIntegral_eq_of_support_subset hf, Measure.restrict_restrict hbox,
      inter_comm (univ.pi fun _ ↦ S_y) E, ← Measure.restrict_restrict' hbox,
      Measure.restrict_pi_pi_of_measurableSet _ fun _ ↦ hSy]
  rw [hres (M.support_forward_mul_backward_clamp_subset t (k + 1) s) D,
    hres (by simpa [S_y] using M.support_forward_mul_backward_clamp_subset t 0 s) A,
    hres ((M.support_backward_clamp_subset t k s).trans fun w hw u hu ↦
        let ⟨r, _, hr⟩ := mem_iUnion₂.1 (hw u hu); mem_iUnion.2 ⟨r, hr⟩) B]
  have hpre : (fun p : (Fin (t + 1) → Y) × (Fin (k + 1) → Y) ↦
      Fin.append p.1 p.2 ∘ Fin.cast hN) ⁻¹' D = A ×ˢ B := by
    ext p; simp [D, Fin.append_left, Fin.append_right]
  have hmp := measurePreserving_finAppend_comp_cast hN fun _ ↦ M.ref.restrict S_y
  rw [← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_finAppend_comp_cast hN) _ D,
    hpre, ← Measure.prod_restrict]
  simp_rw [M.forward_mul_backward_finAppend t k s]
  exact lintegral_prod_mul
    (f := fun w : Fin (t + 1) → Y ↦ M.forward (fun i ↦ w (Fin.clamp i t)) t s)
    (g := fun w : Fin (k + 1) → Y ↦ M.backward (fun i ↦ w (Fin.clamp (i - (t + 1)) k)) t (k + 1) s)
    (Measurable.aemeasurable (by fun_prop)) (Measurable.aemeasurable (by fun_prop))

/-- **Conditional density of future observations.** The probability that the state at time `t` is
`s` and the next `k + 1` observations lie in `B` is the probability that the state at time `t` is
`s` times the integral over `B` of the backward variable. Holds for arbitrary sets `B` and
arbitrary reference measures `M.ref`. -/
theorem jointLaw_state_futureObs_eq_mul_lintegral_backward
    (t k : ℕ) (s : S) (B : Set (Fin (k + 1) → Y)) :
    M.jointLaw ((fun ω ↦ (ω t).1) ⁻¹' {s} ∩
        (fun ω (j : Fin (k + 1)) ↦ (ω (t + j + 1)).2) ⁻¹' B) =
      M.jointLaw ((fun ω ↦ (ω t).1) ⁻¹' {s}) *
        ∫⁻ w in B, M.backward (fun i ↦ w (Fin.clamp (i - (t + 1)) k)) t (k + 1) s
          ∂(Measure.pi fun _ ↦ M.ref) := by
  simpa using M.jointLaw_state_obs_futureObs_eq_mul_lintegral_backward t k s univ B

/-- On the event that the state at time `t` is `s`, the next `k + 1` observations have density
`backward` with respect to the product reference measure, scaled by the probability of the state
event. -/
theorem jointLaw_restrict_state_map_futureObs (t k : ℕ) (s : S) :
    (M.jointLaw.restrict ((fun ω ↦ (ω t).1) ⁻¹' {s})).map
        (fun ω (j : Fin (k + 1)) ↦ (ω (t + j + 1)).2) =
      M.jointLaw ((fun ω ↦ (ω t).1) ⁻¹' {s}) •
        (Measure.pi fun _ : Fin (k + 1) ↦ M.ref).withDensity
          fun w ↦ M.backward (fun i ↦ w (Fin.clamp (i - (t + 1)) k)) t (k + 1) s := by
  ext B hB
  rw [Measure.map_apply (by fun_prop) hB, Measure.restrict_apply (hB.preimage (by fun_prop)),
    inter_comm, M.jointLaw_state_futureObs_eq_mul_lintegral_backward t k s B, smul_apply,
    withDensity_apply _ hB, smul_eq_mul]

/-- The joint law of the state at time `t` and the next `k + 1` observations is the law of the
state at time `t` composed with `futureObsKernel k`. -/
theorem jointLaw_map_state_futureObs (t k : ℕ) :
    M.jointLaw.map (fun ω ↦ ((ω t).1, fun j : Fin (k + 1) ↦ (ω (t + j + 1)).2)) =
      (M.jointLaw.map fun ω ↦ (ω t).1) ⊗ₘ M.futureObsKernel k :=
  Measure.map_prodMk_eq_compProd_of_countable (Measurable.aemeasurable (by fun_prop))
    (Measurable.aemeasurable (by fun_prop)) fun s B hB ↦ by
      rw [M.jointLaw_state_futureObs_eq_mul_lintegral_backward t k s B,
        M.futureObsKernel_apply_eq_withDensity t k s, withDensity_apply _ hB]

/-- **The conditional distribution of future observations given the current state.** On a standard
Borel nonempty observation space, the conditional law of the observations at times
`t + 1, …, t + (k + 1)` given the state at time `t` is almost surely `futureObsKernel k`, whose
density against the product reference measure is the backward variable. -/
theorem condDistrib_futureObs_state_ae_eq [StandardBorelSpace Y] [Nonempty Y] (t k : ℕ) :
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
  -- Evaluation of the anonymous-constructor PMF `u`.
  have hu_apply : u true = 2⁻¹ := rfl
  let M : HMM Unit Bool := HMM.ofPMF (PMF.pure ()) (fun _ ↦ PMF.pure ()) (fun _ ↦ u)
  refine ⟨M, fun _ ↦ true, ?_⟩
  rw [Nat.zero_sub, likelihood_def]
  simp only [backward_zero, mul_one, tsum_fintype, Fintype.univ_punit, Finset.sum_singleton,
    forward_succ, forward_zero]
  dsimp only [M]
  simp only [ofPMF_init, ofPMF_trans, coe_ofPMF_dens, PMF.pure_apply_self, one_mul, mul_one,
    hu_apply]
  intro h
  have := congrArg ENNReal.toReal h
  norm_num at this

/-- Sharpness of the bounded-density hypothesis in `backward_ne_top_of_bddAbove` and `[Finite S]`
in `backward_ne_top`: on `S = ℕ` with unbounded densities at a `ref`-null observation `true`, the
one-step backward variable is `∞`. -/
example : ∃ (M : HMM ℕ Bool) (y : ℕ → Bool), M.backward y 0 1 0 = ∞ := by
  have hsum : HasSum (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1)) 1 := by
    rw [CompleteLattice.summable.hasSum_iff, ENNReal.tsum_geometric_add_one,
      ENNReal.one_sub_inv_two, inv_inv, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  let geom : PMF ℕ := ⟨fun n ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1), hsum⟩
  -- Evaluation of the anonymous-constructor PMF `geom`.
  have hgeom (n : ℕ) : geom n = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := rfl
  let M : HMM ℕ Bool :=
    { init := PMF.pure 0
      trans := fun _ ↦ geom
      ref := Measure.dirac false
      dens := fun n b ↦ if b then (2 : ℝ≥0) ^ (n + 1) else 1
      measurable_dens := fun _ ↦ .of_discrete
      lintegral_dens := fun n ↦ by simp }
  have htrans (n : ℕ) : M.trans 0 n = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by simp only [M, hgeom]
  have hdens (n : ℕ) : M.dens n true = (2 : ℝ≥0) ^ (n + 1) := by simp [M]
  refine ⟨M, fun _ ↦ true, ?_⟩
  rw [backward_one]
  have hterm (n : ℕ) : M.trans 0 n * M.dens n true = 1 := by
    rw [htrans, hdens, ENNReal.coe_pow, ENNReal.coe_ofNat, ← mul_pow,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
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
