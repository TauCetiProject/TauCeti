/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import TauCeti.Probability.HiddenMarkovModel.Forward
public import TauCeti.Probability.HiddenMarkovModel.PathLaw
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.Probability.HiddenMarkovModel.PrefixLaw
import TauCeti.Probability.Kernel.CondDistrib.RadonNikodym

/-!
# Viterbi decoding in hidden Markov models

For a hidden Markov model `M : HMM S Y` and an observation sequence `y : ℕ → Y`, the **Viterbi
variable** in max-product form is defined by the recursion
```
viterbi M y 0 s = init s * dens s (y 0),
viterbi M y (t + 1) s' = (⨆ s, viterbi M y t s * trans s s') * dens s' (y (t + 1)),
```
and in max-sum form, with values in `EReal` using `ENNReal.log`, by
```
viterbiLog M y 0 s = log (init s) + log (dens s (y 0)),
viterbiLog M y (t + 1) s' =
  (⨆ s, viterbiLog M y t s + log (trans s s')) + log (dens s' (y (t + 1))).
```
No structure on the state space `S` is needed for the recursions or their basic identities.

`viterbi M y t s` is the supremum of the joint density over all state paths ending at `s` at
time `t` (`viterbi_eq_iSup`), is bounded above by the forward variable `forward M y t s`
(`viterbi_le_forward`) with equality whenever at most one path ending at `s` has positive joint
density (`viterbi_eq_forward_of_unique_pos`), and satisfies
`viterbiLog M y t s = log (viterbi M y t s)` (`viterbiLog_eq`).

A state path `x` is a **Viterbi path** up to time `n` (`IsViterbiPath M y n x`) if `x n` maximizes
`viterbi M y n` and each earlier state `x t` (`t < n`) maximizes
`s ↦ viterbi M y t s * trans s (x (t + 1))`. Every Viterbi path maximizes the joint density over
all state paths, with value `⨆ s, viterbi M y n s`, without assuming positivity
(`IsViterbiPath.isGreatest`). On a finite state space, backtracking from time `n` yields a Viterbi
path (`exists_isViterbiPath`). Conversely, any maximizer of the joint density with positive value
is a Viterbi path (`isViterbiPath_of_isGreatest`). On a countable discrete state space, a Viterbi
path for the observed sequence almost surely maximizes the conditional probability that the hidden
path agrees with it up to time `n` (`ae_isGreatest_condDistrib_of_isViterbiPath`).

## Main definitions

* `TauCeti.HMM.viterbi`: the Viterbi variable in max-product form.
* `TauCeti.HMM.viterbiLog`: the Viterbi variable in max-sum form.
* `TauCeti.HMM.IsViterbiPath`: the backtracking characterization of a Viterbi path.

## Main statements

* `TauCeti.HMM.viterbi_eq_iSup`: the Viterbi variable is the supremum of the joint density over
  state paths ending in the given state.
* `TauCeti.HMM.viterbi_le_forward`, `TauCeti.HMM.viterbi_eq_forward_of_unique_pos`: comparison with
  the forward variable, and equality when at most one path ending in the state has positive joint
  density.
* `TauCeti.HMM.viterbiLog_eq`: the max-sum recursion computes `ENNReal.log` of the max-product one.
* `TauCeti.HMM.IsViterbiPath.isGreatest`: a Viterbi path maximizes the joint density over all state
  paths, attaining `⨆ s, viterbi M y n s`.
* `TauCeti.HMM.exists_isViterbiPath`: on a finite state space a Viterbi path exists.
* `TauCeti.HMM.isViterbiPath_of_isGreatest`: a maximizer of the joint density with positive value
  is a Viterbi path.
* `TauCeti.HMM.ae_isGreatest_condDistrib_of_isViterbiPath`: almost surely, every Viterbi path for
  the observed sequence maximizes the posterior probability of the hidden path prefix.

## References

* L. R. Rabiner, *A tutorial on hidden Markov models and selected applications in speech
  recognition*, Proc. IEEE **77** (1989), equations (30)–(35) and (105a)–(105c).
* R. van Handel, *Hidden Markov models*, lecture notes, Princeton University (2008),
  Algorithm 3.4 and Theorem 3.6.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

namespace HMM

variable {S Y : Type*} [MeasurableSpace Y] (M : HMM S Y)

/-! ### The Viterbi variable in max-product and max-sum form -/

/-- The Viterbi variable of the model `M` along the observation sequence `y` in max-product form:
`viterbi y 0 s = init s * dens s (y 0)` and
`viterbi y (t + 1) s' = (⨆ s, viterbi y t s * trans s s') * dens s' (y (t + 1))`.
It is the supremum of the joint density over all state paths that are at `s` at time `t`
(`viterbi_eq_iSup`). -/
def viterbi (y : ℕ → Y) : ℕ → S → ℝ≥0∞
  | 0, s => M.init s * M.dens s (y 0)
  | t + 1, s' => (⨆ s, viterbi y t s * M.trans s s') * M.dens s' (y (t + 1))

/-- The Viterbi variable of the model `M` along the observation sequence `y` in max-sum form,
taking values in `EReal` via `ENNReal.log`. It equals `ENNReal.log (M.viterbi y t s)`
(`viterbiLog_eq`). -/
def viterbiLog (y : ℕ → Y) : ℕ → S → EReal
  | 0, s => ENNReal.log (M.init s) + ENNReal.log (M.dens s (y 0))
  | t + 1, s' =>
      (⨆ s, viterbiLog y t s + ENNReal.log (M.trans s s')) + ENNReal.log (M.dens s' (y (t + 1)))

/-- At time `0` the Viterbi variable is the initial probability times the emission density of the
observation at time `0`. -/
@[simp]
theorem viterbi_zero (y : ℕ → Y) (s : S) : M.viterbi y 0 s = M.init s * M.dens s (y 0) :=
  (rfl)

/-- The max-product Viterbi recursion. -/
@[simp]
theorem viterbi_succ (y : ℕ → Y) (t : ℕ) (s' : S) :
    M.viterbi y (t + 1) s' = (⨆ s, M.viterbi y t s * M.trans s s') * M.dens s' (y (t + 1)) :=
  (rfl)

/-- At time `0` the max-sum Viterbi variable is the sum of the log initial probability and the log
emission density of the observation at time `0`. -/
@[simp]
theorem viterbiLog_zero (y : ℕ → Y) (s : S) :
    M.viterbiLog y 0 s = ENNReal.log (M.init s) + ENNReal.log (M.dens s (y 0)) :=
  (rfl)

/-- The max-sum Viterbi recursion. -/
@[simp]
theorem viterbiLog_succ (y : ℕ → Y) (t : ℕ) (s' : S) :
    M.viterbiLog y (t + 1) s' =
      (⨆ s, M.viterbiLog y t s + ENNReal.log (M.trans s s')) +
        ENNReal.log (M.dens s' (y (t + 1))) :=
  (rfl)

/-- The Viterbi variable at time `t` only depends on the observations at times `≤ t`. -/
theorem viterbi_congr {y y' : ℕ → Y} {t : ℕ} (hy : ∀ u ≤ t, y u = y' u) :
    M.viterbi y t = M.viterbi y' t := by
  induction t with
  | zero => ext s; simp [hy 0 le_rfl]
  | succ t ih =>
    ext s
    simp [ih fun u hu ↦ hy u (by omega), hy (t + 1) le_rfl]

/-- The max-sum Viterbi variable at time `t` only depends on the observations at times `≤ t`. -/
theorem viterbiLog_congr {y y' : ℕ → Y} {t : ℕ} (hy : ∀ u ≤ t, y u = y' u) :
    M.viterbiLog y t = M.viterbiLog y' t := by
  induction t with
  | zero => ext s; simp [hy 0 le_rfl]
  | succ t ih =>
    ext s
    simp [ih fun u hu ↦ hy u (by omega), hy (t + 1) le_rfl]

/-! ### Suprema over state paths and comparison with the forward variable -/

/-- The Viterbi variable `viterbi y t s` is the supremum of the joint density up to time `t` over
the finite state records `Fin.snoc x s` ending at `s`, for `x : Fin t → S`. -/
theorem viterbi_eq_iSup_snoc (y : ℕ → Y) (t : ℕ) (s : S) :
    M.viterbi y t s = ⨆ x : Fin t → S,
      M.jointDensity (fun i ↦ (Fin.snoc x s : Fin (t + 1) → S) (Fin.clamp i t)) y t := by
  induction t generalizing s with
  | zero =>
    have hconst : ∀ x : Fin 0 → S,
        M.jointDensity (fun i ↦ (Fin.snoc x s : Fin 1 → S) (Fin.clamp i 0)) y 0 =
          M.viterbi y 0 s := fun x ↦ by
      simp [Fin.clamp_eq_last, Fin.snoc_zero]
    simp [hconst]
  | succ t ih =>
    conv_rhs =>
      rw [← (Fin.snocEquiv fun _ ↦ S).iSup_comp, iSup_prod]
    simp only [Fin.snocEquiv_apply, M.jointDensity_snoc_clamp, Fin.snoc_last, viterbi_succ, ih,
      ← ENNReal.iSup_mul]

/-- The Viterbi variable `viterbi y t s` is the supremum of the joint density over all state paths
that are at `s` at time `t`. -/
theorem viterbi_eq_iSup (y : ℕ → Y) (t : ℕ) (s : S) :
    M.viterbi y t s = ⨆ x : {x : ℕ → S // x t = s}, M.jointDensity x y t := by
  rw [M.viterbi_eq_iSup_snoc]
  refine le_antisymm (iSup_le fun r ↦ ?_) (iSup_le fun ⟨x, hx⟩ ↦ ?_)
  · refine le_iSup_of_le ⟨fun i ↦ (Fin.snoc r s : Fin (t + 1) → S) (Fin.clamp i t), ?_⟩ le_rfl
    simp [Fin.clamp_eq_last]
  · refine le_iSup_of_le (fun i : Fin t ↦ x i) (le_of_eq ?_)
    refine M.jointDensity_congr (fun i hi ↦ ?_) fun _ _ ↦ rfl
    rcases hi.eq_or_lt with rfl | hlt
    · simp [Fin.clamp_eq_last, hx]
    · have hcl : Fin.clamp i t = Fin.castSucc ⟨i, hlt⟩ := Fin.ext (by simp [Nat.min_eq_left hi])
      rw [hcl, Fin.snoc_castSucc]

/-- The supremum of the Viterbi variable over the final state is the supremum of the joint density
over all state paths. -/
theorem iSup_viterbi_eq_iSup (y : ℕ → Y) (n : ℕ) :
    ⨆ s, M.viterbi y n s = ⨆ x : ℕ → S, M.jointDensity x y n := by
  refine le_antisymm (iSup_le fun s ↦ ?_) (iSup_le fun x ↦ ?_)
  · rw [M.viterbi_eq_iSup]
    exact iSup_le fun ⟨x, _⟩ ↦ le_iSup (fun x' ↦ M.jointDensity x' y n) x
  · refine le_iSup_of_le (x n) ?_
    rw [M.viterbi_eq_iSup]
    exact le_iSup (fun p : {x' : ℕ → S // x' n = x n} ↦ M.jointDensity p y n) ⟨x, rfl⟩

/-- The joint density of any state path up to time `t` is at most the Viterbi variable at its
state at time `t`. -/
theorem jointDensity_le_viterbi (x : ℕ → S) (y : ℕ → Y) (t : ℕ) :
    M.jointDensity x y t ≤ M.viterbi y t (x t) := by
  rw [M.viterbi_eq_iSup]
  exact le_iSup (fun p : {x' : ℕ → S // x' t = x t} ↦ M.jointDensity p y t) ⟨x, rfl⟩

/-- Models with the same joint density have the same Viterbi variable. -/
theorem viterbi_eq_of_jointDensity_eq {N : HMM S Y} (h : M.jointDensity = N.jointDensity) :
    M.viterbi = N.viterbi := by
  funext y t s
  rw [M.viterbi_eq_iSup, N.viterbi_eq_iSup, h]

/-- The Viterbi variable is at most the forward variable. -/
theorem viterbi_le_forward (y : ℕ → Y) (t : ℕ) (s : S) : M.viterbi y t s ≤ M.forward y t s := by
  rw [M.viterbi_eq_iSup_snoc, M.forward_eq_tsum]
  exact iSup_le (le_tsum _)

/-- The supremum of the Viterbi variable at horizon `n` is at most the likelihood at horizon `n`. -/
theorem iSup_viterbi_le_likelihood (y : ℕ → Y) (n : ℕ) :
    ⨆ s, M.viterbi y n s ≤ M.likelihood y n :=
  iSup_le fun s ↦ (M.viterbi_le_forward y n s).trans (M.forward_le_likelihood y n s)

/-- If at most one state path up to time `t` ending in `s` has positive joint density, then the
Viterbi variable and the forward variable agree at `(t, s)`. -/
theorem viterbi_eq_forward_of_unique_pos {y : ℕ → Y} {t : ℕ} {s : S}
    (h : ∀ x x' : ℕ → S, x t = s → x' t = s →
      M.jointDensity x y t ≠ 0 → M.jointDensity x' y t ≠ 0 → ∀ i ≤ t, x i = x' i) :
    M.viterbi y t s = M.forward y t s := by
  rw [M.viterbi_eq_iSup_snoc, M.forward_eq_tsum]
  let f : (Fin t → S) → ℝ≥0∞ := fun r ↦
    M.jointDensity (fun i ↦ (Fin.snoc r s : Fin (t + 1) → S) (Fin.clamp i t)) y t
  change (⨆ r, f r) = ∑' r, f r
  by_cases hzero : ∀ r, f r = 0
  · simp [hzero]
  · push Not at hzero
    obtain ⟨r₀, hr₀⟩ := hzero
    have huniq : ∀ r, r ≠ r₀ → f r = 0 := by
      intro r hne
      by_contra hr
      apply hne
      funext i
      have hi : (i : ℕ) ≤ t := i.isLt.le
      have heq := h _ _ (by simp [Fin.clamp_eq_last]) (by simp [Fin.clamp_eq_last]) hr hr₀ i hi
      have hcl : Fin.clamp (i : ℕ) t = i.castSucc := Fin.ext (by simp)
      rw [hcl, Fin.snoc_castSucc, Fin.snoc_castSucc] at heq
      exact heq
    rw [tsum_eq_single r₀ huniq]
    refine le_antisymm (iSup_le fun r ↦ ?_) (le_iSup f r₀)
    by_cases hr : r = r₀
    · simp [hr]
    · simp [huniq r hr]

/-- In a deterministic model (whose initial and transition laws each have at most one state in
their support), the Viterbi variable equals the forward variable at every time and state. -/
theorem viterbi_eq_forward_of_deterministic (hinit : M.init.support.Subsingleton)
    (htrans : ∀ s, (M.trans s).support.Subsingleton) (y : ℕ → Y) (t : ℕ) (s : S) :
    M.viterbi y t s = M.forward y t s := by
  refine M.viterbi_eq_forward_of_unique_pos fun x x' _ _ hx hx' i hi ↦ ?_
  have hpos : ∀ z : ℕ → S, M.jointDensity z y t ≠ 0 →
      M.init (z 0) ≠ 0 ∧ ∀ u < t, M.trans (z u) (z (u + 1)) ≠ 0 := by
    intro z hz
    rw [M.jointDensity_eq_prod] at hz
    refine ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hz), fun u hu ↦ ?_⟩
    have hprod : ∏ k ∈ range t, M.trans (z k) (z (k + 1)) ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul hz)
    exact fun h0 ↦ hprod (Finset.prod_eq_zero (Finset.mem_range.2 hu) h0)
  obtain ⟨hx0, hxt⟩ := hpos x hx
  obtain ⟨hx'0, hx't⟩ := hpos x' hx'
  induction i with
  | zero => exact hinit ((M.init.mem_support_iff _).2 hx0) ((M.init.mem_support_iff _).2 hx'0)
  | succ i ih =>
    have heq := ih (by omega)
    have hstep := hx't i (by omega)
    rw [← heq] at hstep
    exact htrans (x i) ((PMF.mem_support_iff _ _).2 (hxt i (by omega)))
      ((PMF.mem_support_iff _ _).2 hstep)

/-! ### The max-sum recursion -/

/-- The max-sum Viterbi recursion computes `ENNReal.log` of the max-product Viterbi variable. -/
theorem viterbiLog_eq (y : ℕ → Y) (t : ℕ) (s : S) :
    M.viterbiLog y t s = ENNReal.log (M.viterbi y t s) := by
  induction t generalizing s with
  | zero => simp [ENNReal.log_mul_add]
  | succ t ih =>
    simp only [viterbiLog_succ, viterbi_succ, ENNReal.log_mul_add, ih]
    congr 1
    rw [← ENNReal.logOrderIso_apply, OrderIso.map_iSup]
    simp [ENNReal.log_mul_add]

/-- The max-sum Viterbi variable is the supremum of the log joint density over all state paths
ending in the given state. -/
theorem viterbiLog_eq_iSup (y : ℕ → Y) (t : ℕ) (s : S) :
    M.viterbiLog y t s = ⨆ x : {x : ℕ → S // x t = s}, ENNReal.log (M.jointDensity x y t) := by
  rw [M.viterbiLog_eq, M.viterbi_eq_iSup, ← ENNReal.logOrderIso_apply, OrderIso.map_iSup]
  rfl

/-! ### Bounds, finiteness, attainment and measurability -/

/-- At time `0` the Viterbi variable is at most the emission density at the observation. -/
theorem viterbi_zero_le (y : ℕ → Y) (s : S) : M.viterbi y 0 s ≤ M.dens s (y 0) := by
  rw [viterbi_zero, ← forward_zero]
  exact M.forward_zero_le y s

/-- The Viterbi variable at time `0` is finite. -/
@[aesop (rule_sets := [finiteness]) safe apply]
theorem viterbi_zero_ne_top (y : ℕ → Y) (s : S) : M.viterbi y 0 s ≠ ∞ := by
  rw [viterbi_zero, ← forward_zero]
  exact M.forward_zero_ne_top y s

/-- The Viterbi variable at time `t + 1` is at most the supremum of the Viterbi variable at
time `t` times the emission density at time `t + 1`. -/
theorem viterbi_succ_le (y : ℕ → Y) (t : ℕ) (s' : S) :
    M.viterbi y (t + 1) s' ≤ (⨆ s, M.viterbi y t s) * M.dens s' (y (t + 1)) := by
  rw [viterbi_succ]
  refine mul_le_mul_left (iSup_le fun s ↦ ?_) _
  exact (mul_le_of_le_one_right (by positivity) (PMF.coe_le_one _ _)).trans
    (le_iSup (M.viterbi y t) s)

/-- The supremum of the Viterbi variable up to time `n` is finite when at each time `u ≤ n` the
emission densities at `y u` are bounded over the states. -/
theorem iSup_viterbi_ne_top_of_bddAbove {y : ℕ → Y} {n : ℕ}
    (h : ∀ u ≤ n, BddAbove (Set.range fun s ↦ M.dens s (y u))) :
    (⨆ s, M.viterbi y n s) ≠ ∞ :=
  ne_top_of_le_ne_top (M.likelihood_ne_top_of_bddAbove h) (M.iSup_viterbi_le_likelihood y n)

/-- The Viterbi variable at time `t` is finite when at each time `u ≤ t` the emission densities
at `y u` are bounded over the states. -/
theorem viterbi_ne_top_of_bddAbove {y : ℕ → Y} {t : ℕ}
    (h : ∀ u ≤ t, BddAbove (Set.range fun s ↦ M.dens s (y u))) (s : S) :
    M.viterbi y t s ≠ ∞ :=
  ne_top_of_le_ne_top (M.iSup_viterbi_ne_top_of_bddAbove h) (le_iSup (M.viterbi y t) s)

/-- On a finite state space the supremum of the Viterbi variable is finite. -/
@[aesop (rule_sets := [finiteness]) safe apply]
theorem iSup_viterbi_ne_top [Finite S] (y : ℕ → Y) (n : ℕ) : (⨆ s, M.viterbi y n s) ≠ ∞ :=
  ne_top_of_le_ne_top (M.likelihood_ne_top y n) (M.iSup_viterbi_le_likelihood y n)

/-- On a finite state space the Viterbi variable is finite. -/
@[aesop (rule_sets := [finiteness]) safe apply]
theorem viterbi_ne_top [Finite S] (y : ℕ → Y) (t : ℕ) (s : S) : M.viterbi y t s ≠ ∞ :=
  ne_top_of_le_ne_top (M.forward_ne_top y t s) (M.viterbi_le_forward y t s)

/-- On a finite state space the max-sum Viterbi variable is not `⊤`. -/
theorem viterbiLog_ne_top [Finite S] (y : ℕ → Y) (t : ℕ) (s : S) : M.viterbiLog y t s ≠ ⊤ := by
  rw [M.viterbiLog_eq, ne_eq, ENNReal.log_eq_top_iff]
  exact M.viterbi_ne_top y t s

/-- On a finite state space, the supremum in each step of the Viterbi recursion is attained. -/
theorem exists_viterbi_succ_eq [Finite S] (y : ℕ → Y) (t : ℕ) (s' : S) :
    ∃ s, M.viterbi y (t + 1) s' = M.viterbi y t s * M.trans s s' * M.dens s' (y (t + 1)) := by
  have : Nonempty S := by
    obtain ⟨s₀, _⟩ := M.init.support_nonempty
    exact ⟨s₀⟩
  obtain ⟨s, hs⟩ := Finite.exists_max fun s ↦ M.viterbi y t s * M.trans s s'
  refine ⟨s, ?_⟩
  rw [viterbi_succ, le_antisymm (iSup_le hs) (le_iSup (fun r ↦ M.viterbi y t r * M.trans r s') s)]

/-- On a finite state space, the supremum defining the Viterbi variable is attained by a state
path ending in `s`. -/
theorem exists_jointDensity_eq_viterbi [Finite S] (y : ℕ → Y) (t : ℕ) (s : S) :
    ∃ x : ℕ → S, x t = s ∧ M.jointDensity x y t = M.viterbi y t s := by
  have : Nonempty S := by
    obtain ⟨s₀, _⟩ := M.init.support_nonempty
    exact ⟨s₀⟩
  obtain ⟨r, hr⟩ := Finite.exists_max fun r : Fin t → S ↦
    M.jointDensity (fun i ↦ (Fin.snoc r s : Fin (t + 1) → S) (Fin.clamp i t)) y t
  refine ⟨fun i ↦ (Fin.snoc r s : Fin (t + 1) → S) (Fin.clamp i t), by simp [Fin.clamp_eq_last], ?_⟩
  rw [M.viterbi_eq_iSup_snoc]
  exact le_antisymm (le_iSup_of_le r le_rfl) (iSup_le hr)

/-- On a countable state space, the Viterbi variable is a measurable function of the observation
sequence. -/
@[fun_prop]
theorem measurable_viterbi [Countable S] (t : ℕ) (s : S) :
    Measurable fun y : ℕ → Y ↦ M.viterbi y t s := by
  induction t generalizing s with
  | zero => simp only [viterbi_zero]; fun_prop
  | succ t ih =>
    simp only [viterbi_succ]
    exact (Measurable.iSup fun s ↦ (ih s).mul_const _).mul (by fun_prop)

/-! ### Viterbi paths and backtracking -/

/-- A state path `x` is a **Viterbi path** up to time `n` for the observations `y` if `x n`
maximizes `M.viterbi y n` and for each `t < n` the state `x t` maximizes
`s ↦ M.viterbi y t s * M.trans s (x (t + 1))`. -/
def IsViterbiPath (y : ℕ → Y) (n : ℕ) (x : ℕ → S) : Prop :=
  (∀ s, M.viterbi y n s ≤ M.viterbi y n (x n)) ∧
    ∀ t < n, ∀ s, M.viterbi y t s * M.trans s (x (t + 1)) ≤
      M.viterbi y t (x t) * M.trans (x t) (x (t + 1))

/-- Whether a path is a Viterbi path up to time `n` depends only on the states and observations at
times `≤ n`. -/
theorem isViterbiPath_congr {y y' : ℕ → Y} {x x' : ℕ → S} {n : ℕ}
    (hy : ∀ t ≤ n, y t = y' t) (hx : ∀ t ≤ n, x t = x' t) :
    M.IsViterbiPath y n x ↔ M.IsViterbiPath y' n x' := by
  have hv : ∀ t ≤ n, M.viterbi y t = M.viterbi y' t := fun t ht ↦
    M.viterbi_congr fun u hu ↦ hy u (hu.trans ht)
  simp only [IsViterbiPath, hv n le_rfl, hx n le_rfl]
  refine and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  rw [hv t (by omega), hx t (by omega), hx (t + 1) (by omega)]

/-- Along a Viterbi path up to time `n`, the joint density at every time `t ≤ n` equals the
Viterbi variable at `(t, x t)`. -/
theorem IsViterbiPath.jointDensity_eq_viterbi {M : HMM S Y} {y : ℕ → Y} {n : ℕ} {x : ℕ → S}
    (h : M.IsViterbiPath y n x) {t : ℕ} (ht : t ≤ n) :
    M.jointDensity x y t = M.viterbi y t (x t) := by
  obtain ⟨_, hstep⟩ := h
  induction t with
  | zero => simp
  | succ t ih =>
    have hlt : t < n := by omega
    rw [jointDensity_succ, ih (by omega), viterbi_succ]
    congr 1
    exact le_antisymm (le_iSup (fun s ↦ M.viterbi y t s * M.trans s (x (t + 1))) (x t))
      (iSup_le (hstep t hlt))

/-- A Viterbi path maximizes the joint density over all state paths, and its joint density equals
the supremum of the Viterbi variable at the final time. -/
theorem IsViterbiPath.isGreatest {M : HMM S Y} {y : ℕ → Y} {n : ℕ} {x : ℕ → S}
    (h : M.IsViterbiPath y n x) :
    IsGreatest (Set.range fun x' : ℕ → S ↦ M.jointDensity x' y n) (M.jointDensity x y n) ∧
      M.jointDensity x y n = ⨆ s, M.viterbi y n s := by
  have hval : M.jointDensity x y n = ⨆ s, M.viterbi y n s := by
    rw [h.jointDensity_eq_viterbi le_rfl]
    exact le_antisymm (le_iSup (M.viterbi y n) (x n)) (iSup_le h.left)
  refine ⟨⟨⟨x, rfl⟩, ?_⟩, hval⟩
  rintro _ ⟨x', rfl⟩
  rw [hval, M.iSup_viterbi_eq_iSup]
  exact le_iSup (fun x'' : ℕ → S ↦ M.jointDensity x'' y n) x'

/-- Backtracking yields a Viterbi path whenever the final supremum and every one-step supremum
before time `n` are attained. -/
theorem exists_isViterbiPath_of_exists_max {y : ℕ → Y} {n : ℕ}
    (hlast : ∃ s₀, ∀ s, M.viterbi y n s ≤ M.viterbi y n s₀)
    (hstep : ∀ t < n, ∀ s', ∃ s₀, ∀ s,
      M.viterbi y t s * M.trans s s' ≤ M.viterbi y t s₀ * M.trans s₀ s') :
    ∃ x, M.IsViterbiPath y n x := by
  classical
  let sLast : S := hlast.choose
  let prev : ℕ → S → S := fun t s' ↦
    if ht : t < n then (hstep t ht s').choose else sLast
  let back : ℕ → S := Nat.rec sLast fun k s' ↦ prev (n - (k + 1)) s'
  refine ⟨fun t ↦ back (n - t), ?_, ?_⟩
  · simpa [back, sLast] using hlast.choose_spec
  · intro t ht s
    have hsub : n - t = (n - (t + 1)) + 1 := by omega
    have hidx : n - ((n - (t + 1)) + 1) = t := by omega
    have hbt : back (n - t) = prev t (back (n - (t + 1))) := by
      rw [hsub]
      change prev (n - ((n - (t + 1)) + 1)) (back (n - (t + 1))) = _
      rw [hidx]
    dsimp only
    rw [hbt]
    simp only [prev, dite_eq_left, ht]
    exact (hstep t ht (back (n - (t + 1)))).choose_spec s

/-- On a finite state space, a Viterbi path exists for every observation sequence and horizon. -/
theorem exists_isViterbiPath [Finite S] (y : ℕ → Y) (n : ℕ) : ∃ x, M.IsViterbiPath y n x := by
  have : Nonempty S := by
    obtain ⟨s₀, _⟩ := M.init.support_nonempty
    exact ⟨s₀⟩
  exact M.exists_isViterbiPath_of_exists_max (Finite.exists_max _)
    fun t _ s' ↦ Finite.exists_max fun s ↦ M.viterbi y t s * M.trans s s'

/-- The product of transition probabilities and emission densities along a path `x` from time `t`
to time `n`. -/
private def pathTail (x : ℕ → S) (y : ℕ → Y) (t n : ℕ) : ℝ≥0∞ :=
  ∏ u ∈ Ico t n, (M.trans (x u) (x (u + 1)) * M.dens (x (u + 1)) (y (u + 1)))

/-- Splitting the joint density at an intermediate time `t ≤ n`. -/
private theorem jointDensity_eq_mul_pathTail (x : ℕ → S) (y : ℕ → Y) {t n : ℕ} (htn : t ≤ n) :
    M.jointDensity x y n = M.jointDensity x y t * M.pathTail x y t n := by
  induction n, htn using Nat.le_induction with
  | base => simp [pathTail]
  | succ n htn ih =>
    simp only [jointDensity_succ, ih, pathTail, Finset.prod_Ico_succ_top htn, mul_assoc]

/-- The path tail from `t` to `n` depends only on the states at times `t ≤ i ≤ n`. -/
private theorem pathTail_congr {x x' : ℕ → S} {y : ℕ → Y} {t n : ℕ}
    (hx : ∀ i, t ≤ i → i ≤ n → x i = x' i) : M.pathTail x y t n = M.pathTail x' y t n := by
  refine Finset.prod_congr rfl fun u hu ↦ ?_
  rw [Finset.mem_Ico] at hu
  rw [hx u hu.left (by omega), hx (u + 1) (by omega) hu.right]

/-- The path tail is finite. -/
private theorem pathTail_ne_top (x : ℕ → S) (y : ℕ → Y) (t n : ℕ) : M.pathTail x y t n ≠ ∞ :=
  ENNReal.prod_ne_top fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.coe_ne_top

/-- Splicing a prefix `x'` up to time `t` with a suffix `x` after time `t` multiplies the prefix
joint density and step transition by the emission density at `t + 1` and the remaining tail. -/
private theorem jointDensity_splice (x' x : ℕ → S) (y : ℕ → Y) {t n : ℕ} (ht : t < n) :
    M.jointDensity (fun i ↦ if i ≤ t then x' i else x i) y n =
      (M.jointDensity x' y t * M.trans (x' t) (x (t + 1))) *
        (M.dens (x (t + 1)) (y (t + 1)) * M.pathTail x y (t + 1) n) := by
  set z : ℕ → S := fun i ↦ if i ≤ t then x' i else x i
  rw [M.jointDensity_eq_mul_pathTail z y ht, jointDensity_succ,
    M.jointDensity_congr (x' := x') (y' := y) (fun i hi ↦ by simp [z, hi]) fun _ _ ↦ rfl,
    M.pathTail_congr (x' := x) fun i hi _ ↦ by
      have hnot : ¬ i ≤ t := by omega
      simp [z, hnot]]
  have hnot : ¬ t + 1 ≤ t := by omega
  simp [z, hnot, mul_assoc]

/-- Any maximizer of the joint density with positive value is a Viterbi path. -/
theorem isViterbiPath_of_isGreatest {y : ℕ → Y} {n : ℕ} {x : ℕ → S}
    (h : IsGreatest (Set.range fun x' : ℕ → S ↦ M.jointDensity x' y n) (M.jointDensity x y n))
    (hpos : 0 < M.jointDensity x y n) : M.IsViterbiPath y n x := by
  refine ⟨fun s ↦ ?_, fun t ht s ↦ ?_⟩
  · rw [M.viterbi_eq_iSup]
    exact (iSup_le fun ⟨x', _⟩ ↦ h.right ⟨x', rfl⟩).trans (M.jointDensity_le_viterbi x y n)
  · set c : ℝ≥0∞ := M.dens (x (t + 1)) (y (t + 1)) * M.pathTail x y (t + 1) n
    have hsplit : M.jointDensity x y n =
        (M.jointDensity x y t * M.trans (x t) (x (t + 1))) * c := by
      rw [M.jointDensity_eq_mul_pathTail x y ht, jointDensity_succ]
      simp [c, mul_assoc]
    have hc0 : c ≠ 0 := fun h0 ↦ hpos.ne' (by simp [hsplit, h0])
    have hctop : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top (M.pathTail_ne_top x y (t + 1) n)
    rw [M.viterbi_eq_iSup, ENNReal.iSup_mul]
    refine iSup_le fun ⟨x', hx'⟩ ↦ ?_
    refine ((ENNReal.mul_le_mul_iff_left hc0 hctop).mp ?_).trans
      (mul_le_mul_left (M.jointDensity_le_viterbi x y t) _)
    dsimp only
    rw [← hsplit, ← hx', ← M.jointDensity_splice x' x y ht]
    exact h.right ⟨fun i ↦ if i ≤ t then x' i else x i, rfl⟩

/-- When the largest joint density up to time `n` is positive, the Viterbi paths are precisely the
maximizers of the joint density. -/
theorem isViterbiPath_iff_isGreatest {y : ℕ → Y} {n : ℕ} {x : ℕ → S}
    (hpos : 0 < ⨆ s, M.viterbi y n s) :
    M.IsViterbiPath y n x ↔
      IsGreatest (Set.range fun x' : ℕ → S ↦ M.jointDensity x' y n) (M.jointDensity x y n) := by
  refine ⟨fun h ↦ h.isGreatest.left, fun h ↦ M.isViterbiPath_of_isGreatest h ?_⟩
  refine hpos.trans_le ?_
  rw [M.iSup_viterbi_eq_iSup]
  exact iSup_le fun x' ↦ h.right ⟨x', rfl⟩

/-! ### Posterior optimality of Viterbi paths -/

section ConditionalLaw

variable [MeasurableSpace S] [DiscreteMeasurableSpace S] [Countable S]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] [Countable S] in
/-- A finite-prefix cylinder of state paths written as a finite intersection of coordinate
preimages. -/
private theorem states_cylinder_eq_iInter (n : ℕ) (r : Fin (n + 1) → S) :
    {x' : ℕ → S | ∀ i ≤ n, x' i = r (Fin.clamp i n)} =
      ⋂ i : Fin (n + 1), (fun x' : ℕ → S ↦ x' i) ⁻¹' {r i} := by
  have hclamp : ∀ i : Fin (n + 1), Fin.clamp (i : ℕ) n = i := fun i ↦
    Fin.ext (by simp [Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)])
  ext x'
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨fun h i ↦ by simpa [hclamp i] using h i (Nat.le_of_lt_succ i.isLt), fun h i hi ↦ ?_⟩
  have hcl : Fin.clamp i n = ⟨i, Nat.lt_succ_of_le hi⟩ := Fin.ext (by simp [Nat.min_eq_left hi])
  simpa [hcl] using h ⟨i, Nat.lt_succ_of_le hi⟩

/-- On the event that the hidden states up to time `n` follow the finite record `r`, the
observation record has density `jointDensity` against the product of the σ-finite reference
measure `N.ref`. -/
private theorem restrict_states_cylinder_map_obs (N : HMM S Y) [SigmaFinite N.ref]
    (hjoint : N.jointLaw = M.jointLaw) (hd : N.jointDensity = M.jointDensity) (n : ℕ)
    (r : Fin (n + 1) → S) :
    (M.jointLaw.restrict ((fun ω i ↦ (ω i).fst) ⁻¹'
        {x' : ℕ → S | ∀ i ≤ n, x' i = r (Fin.clamp i n)})).map
        (fun ω (i : Fin (n + 1)) ↦ (ω i).snd) =
      (Measure.pi fun _ : Fin (n + 1) ↦ N.ref).withDensity fun w ↦
        M.jointDensity (fun i ↦ r (Fin.clamp i n)) (fun i ↦ w (Fin.clamp i n)) n := by
  have hpre : (fun ω : ℕ → S × Y ↦ fun i ↦ (ω i).fst) ⁻¹'
      {x' : ℕ → S | ∀ i ≤ n, x' i = r (Fin.clamp i n)} =
        (fun ω (i : Fin (n + 1)) ↦ (ω i).fst) ⁻¹' {r} := by
    rw [states_cylinder_eq_iInter]
    ext ω
    simp [funext_iff]
  have hobs : Measurable fun (ω : ℕ → S × Y) (i : Fin (n + 1)) ↦ (ω i).snd := by fun_prop
  ext B hB
  rw [Measure.map_apply hobs hB, Measure.restrict_apply (hobs hB), Set.inter_comm,
    withDensity_apply _ hB, hpre, ← hjoint, ← hd]
  have hr : (fun i : Fin (n + 1) ↦ r (Fin.clamp (i : ℕ) n)) = r := funext fun i ↦
    congrArg r (Fin.ext (by simp [Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)]))
  simpa [hr] using N.jointLaw_prefix_apply n (fun i ↦ r (Fin.clamp i n)) hB

/-- For a fixed finite state prefix `r`, the conditional probability that the hidden path follows
`r` up to time `n` given the observations up to time `n` is almost surely the ratio of joint
density to likelihood. -/
private theorem ae_condDistrib_states_cylinder_record [Nonempty S] (n : ℕ) (r : Fin (n + 1) → S) :
    ∀ᵐ ω ∂M.jointLaw,
      condDistrib (fun ω i ↦ (ω i).fst) (fun ω (i : Fin (n + 1)) ↦ (ω i).snd) M.jointLaw
          (fun i ↦ (ω i).snd) {x' : ℕ → S | ∀ i ≤ n, x' i = r (Fin.clamp i n)} =
        M.jointDensity (fun i ↦ r (Fin.clamp i n)) (fun i ↦ (ω i).snd) n /
          M.likelihood (fun i ↦ (ω i).snd) n := by
  obtain ⟨N, hσ, hjoint, hd⟩ := M.exists_sigmaFinite_ref_jointLaw_eq_jointDensity_eq
  let obs := fun (ω : ℕ → S × Y) (i : Fin (n + 1)) ↦ (ω i).snd
  let states := fun (ω : ℕ → S × Y) i ↦ (ω i).fst
  let extend := fun (w : Fin (n + 1) → Y) i ↦ w (Fin.clamp i n)
  let ρ := Measure.pi fun _ : Fin (n + 1) ↦ N.ref
  let cyl : Set (ℕ → S) := {x' : ℕ → S | ∀ i ≤ n, x' i = r (Fin.clamp i n)}
  have hobs : Measurable obs := by fun_prop
  have hcyl_meas : MeasurableSet cyl := by
    rw [show cyl = _ from states_cylinder_eq_iInter n r]
    exact MeasurableSet.iInter fun i ↦ (measurableSet_singleton _).preimage (measurable_pi_apply _)
  have hnum := M.restrict_states_cylinder_map_obs N hjoint hd n r
  have hlaw : M.jointLaw.map obs = ρ.withDensity fun w ↦ M.likelihood (extend w) n := by
    rw [← hjoint, ← N.likelihood_eq_of_jointDensity_eq hd]
    exact N.jointLaw_map_obs n
  have hac : M.jointLaw.map obs ≪ ρ :=
    hlaw.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have hratio : (fun w ↦ condDistrib states obs M.jointLaw w cyl) =ᵐ[M.jointLaw.map obs]
      fun w ↦ M.jointDensity (fun i ↦ r (Fin.clamp i n)) (extend w) n /
        M.likelihood (extend w) n := by
    refine (condDistrib_apply_ae_eq_rnDeriv (g := states) _ hobs.aemeasurable
      (by fun_prop : Measurable states).aemeasurable hcyl_meas).trans ?_
    have hsub := hnum.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
    refine (Measure.rnDeriv_eq_div hsub hac).trans (hac.ae_eq ?_)
    simp only [hnum, hlaw]
    exact (Measure.rnDeriv_withDensity ρ (M.measurable_jointDensity_clamp _ n)).fun_div
      (Measure.rnDeriv_withDensity ρ (by fun_prop))
  filter_upwards [ae_of_ae_map hobs.aemeasurable hratio] with ω hω
  refine hω.trans ?_
  have hobs_eq : ∀ i ≤ n, extend (obs ω) i = (ω i).snd := fun i hi ↦ by
    simp [extend, obs, Fin.val_clamp, min_eq_left hi]
  rw [M.jointDensity_congr (fun _ _ ↦ rfl) hobs_eq, M.likelihood_congr hobs_eq]

/-- Almost surely under the path law, simultaneously for every state path `x`, the conditional
probability that the hidden path agrees with `x` up to time `n` given the observations up to
time `n` is `jointDensity x (obs ω) n / likelihood (obs ω) n`. -/
private theorem ae_forall_condDistrib_states_cylinder [Nonempty S] (n : ℕ) :
    ∀ᵐ ω ∂M.jointLaw, ∀ x : ℕ → S,
      condDistrib (fun ω i ↦ (ω i).fst) (fun ω (i : Fin (n + 1)) ↦ (ω i).snd) M.jointLaw
          (fun i ↦ (ω i).snd) {x' : ℕ → S | ∀ i ≤ n, x' i = x i} =
        M.jointDensity x (fun i ↦ (ω i).snd) n / M.likelihood (fun i ↦ (ω i).snd) n := by
  have hall : ∀ᵐ ω ∂M.jointLaw, ∀ r : Fin (n + 1) → S,
      condDistrib (fun ω i ↦ (ω i).fst) (fun ω (i : Fin (n + 1)) ↦ (ω i).snd) M.jointLaw
          (fun i ↦ (ω i).snd) {x' : ℕ → S | ∀ i ≤ n, x' i = r (Fin.clamp i n)} =
        M.jointDensity (fun i ↦ r (Fin.clamp i n)) (fun i ↦ (ω i).snd) n /
          M.likelihood (fun i ↦ (ω i).snd) n :=
    ae_all_iff.2 fun r ↦ M.ae_condDistrib_states_cylinder_record n r
  filter_upwards [hall] with ω hω x
  let r : Fin (n + 1) → S := fun i ↦ x i
  have hagree : ∀ i ≤ n, r (Fin.clamp i n) = x i := fun i hi ↦ by
    simp [r, Fin.val_clamp, min_eq_left hi]
  have hset : {x' : ℕ → S | ∀ i ≤ n, x' i = x i} =
      {x' : ℕ → S | ∀ i ≤ n, x' i = r (Fin.clamp i n)} := by
    ext x'
    simp only [Set.mem_ofPred_eq]
    exact forall₂_congr fun i hi ↦ by rw [hagree i hi]
  rw [hset, hω r, M.jointDensity_congr hagree fun _ _ ↦ rfl]

/-- Almost surely under the path law, every Viterbi path for the observed sequence up to time `n`
maximizes, among all state paths, the conditional probability that the hidden path agrees with it
up to time `n` given the observations up to time `n`. -/
theorem ae_isGreatest_condDistrib_of_isViterbiPath [Nonempty S] (n : ℕ) :
    ∀ᵐ ω ∂M.jointLaw, ∀ x : ℕ → S, M.IsViterbiPath (fun i ↦ (ω i).snd) n x →
      IsGreatest
        (Set.range fun x' : ℕ → S ↦
          condDistrib (fun ω i ↦ (ω i).fst) (fun ω (i : Fin (n + 1)) ↦ (ω i).snd) M.jointLaw
            (fun i ↦ (ω i).snd) {x'' : ℕ → S | ∀ i ≤ n, x'' i = x' i})
        (condDistrib (fun ω i ↦ (ω i).fst) (fun ω (i : Fin (n + 1)) ↦ (ω i).snd) M.jointLaw
          (fun i ↦ (ω i).snd) {x'' : ℕ → S | ∀ i ≤ n, x'' i = x i}) := by
  filter_upwards [M.ae_forall_condDistrib_states_cylinder n] with ω hω x hx
  refine ⟨⟨x, rfl⟩, ?_⟩
  rintro _ ⟨x', rfl⟩
  dsimp only
  rw [hω x', hω x]
  exact ENNReal.div_le_div_right (hx.isGreatest.left.right ⟨x', rfl⟩) _

end ConditionalLaw

/-! ### Sharpness examples -/

section Sharpness

/-- The uniform two-state probability mass function on `Bool`. -/
private def uniformBool : PMF Bool :=
  ⟨fun _ ↦ 2⁻¹, CompleteLattice.summable.hasSum_iff.2 (by
    simp [tsum_fintype, ENNReal.mul_inv_cancel])⟩

private theorem uniformBool_apply (b : Bool) : uniformBool b = 2⁻¹ := rfl

/-- The point-mass probability mass function at `b : Bool`. -/
private def diracBool (b : Bool) : PMF Bool :=
  ⟨fun s ↦ if s = b then 1 else 0, CompleteLattice.summable.hasSum_iff.2 (by
    cases b <;> simp [tsum_fintype])⟩

private theorem diracBool_apply (b s : Bool) : diracBool b s = if s = b then 1 else 0 := rfl

/-- The uniform two-state HMM on `Bool`, showing that `viterbi_le_forward` can be strict when
more than one path has positive joint density (so uniqueness in `viterbi_eq_forward_of_unique_pos`
cannot be dropped). -/
example : ∃ (M : HMM Bool Bool) (y : ℕ → Bool),
    M.viterbi y 1 false < M.forward y 1 false := by
  let M : HMM Bool Bool := ofPMF uniformBool (fun _ ↦ uniformBool) (fun _ ↦ uniformBool)
  refine ⟨M, fun _ ↦ false, ?_⟩
  have hv1 : M.viterbi (fun _ ↦ false) 1 false = 2⁻¹ * 2⁻¹ * 2⁻¹ * 2⁻¹ := by
    simp [M, uniformBool_apply]
  have hf1 : M.forward (fun _ ↦ false) 1 false =
      (2⁻¹ * 2⁻¹ * 2⁻¹ + 2⁻¹ * 2⁻¹ * 2⁻¹) * 2⁻¹ := by
    rw [← two_mul]
    simp [M, tsum_fintype, uniformBool_apply]
  rw [hv1, hf1]
  have h2ne0 : (2⁻¹ : ℝ≥0∞) ≠ 0 := by norm_num
  have h2top : (2⁻¹ : ℝ≥0∞) ≠ ∞ := by finiteness
  have ha0 : (2⁻¹ : ℝ≥0∞) * 2⁻¹ * 2⁻¹ ≠ 0 := by norm_num
  have hatop : (2⁻¹ : ℝ≥0∞) * 2⁻¹ * 2⁻¹ ≠ ∞ := by finiteness
  have hlt : (2⁻¹ : ℝ≥0∞) * 2⁻¹ * 2⁻¹ < 2⁻¹ * 2⁻¹ * 2⁻¹ + 2⁻¹ * 2⁻¹ * 2⁻¹ :=
    ENNReal.lt_add_right hatop ha0
  exact (ENNReal.mul_lt_mul_iff_left h2ne0 h2top).2 hlt

/-- The dead-end model on `Bool` observed along `(false, true)` at horizon `1`: every state path
has joint density `0`, so `(true, false)` maximizes the joint density yet is not a Viterbi path.
This shows the positivity hypothesis `0 < M.jointDensity x y n` in `isViterbiPath_of_isGreatest`
cannot be dropped. -/
example : ∃ (M : HMM Bool Bool) (y : ℕ → Bool) (x : ℕ → Bool),
    IsGreatest (Set.range fun x' : ℕ → Bool ↦ M.jointDensity x' y 1) (M.jointDensity x y 1) ∧
      ¬ M.IsViterbiPath y 1 x := by
  let M : HMM Bool Bool := ofPMF (diracBool false)
    (fun s ↦ if s then diracBool true else uniformBool) (fun _ ↦ diracBool false)
  let y : ℕ → Bool := fun t ↦ t ≠ 0
  let x : ℕ → Bool := fun t ↦ t = 0
  have hzero : ∀ x' : ℕ → Bool, M.jointDensity x' y 1 = 0 := fun x' ↦ by
    simp [M, y, diracBool_apply]
  refine ⟨M, y, x, ⟨⟨x, rfl⟩, ?_⟩, fun h ↦ ?_⟩
  · rintro _ ⟨x', rfl⟩
    dsimp only
    rw [hzero x', hzero x]
  · have hstep := h.right 0 Nat.zero_lt_one false
    have hval : M.viterbi y 0 false * M.trans false (x 1) = 2⁻¹ := by
      simp [M, y, x, diracBool_apply, uniformBool_apply]
    have hval' : M.viterbi y 0 (x 0) * M.trans (x 0) (x 1) = 0 := by
      simp [M, y, x, diracBool_apply]
    rw [hval, hval'] at hstep
    simp at hstep

/-- Geometric initial distribution `s ↦ (2⁻¹) ^ (s + 1)` on `ℕ`. -/
private def geomNat : PMF ℕ :=
  ⟨fun s ↦ (2⁻¹ : ℝ≥0∞) ^ (s + 1), CompleteLattice.summable.hasSum_iff.2 (by
    have h : ∑' s : ℕ, (2⁻¹ : ℝ≥0∞) ^ (s + 1) = 2⁻¹ * ∑' s : ℕ, (2⁻¹ : ℝ≥0∞) ^ s := by
      simp_rw [pow_succ', ENNReal.tsum_mul_left]
    rw [h, ENNReal.tsum_geometric]
    have h1 : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
      ENNReal.sub_eq_of_eq_add (by finiteness)
        (by simpa [one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)).symm)
    rw [h1, ENNReal.mul_inv_cancel (by norm_num) (by finiteness)])⟩

private theorem geomNat_apply (s : ℕ) : geomNat s = (2⁻¹ : ℝ≥0∞) ^ (s + 1) := rfl

/-- Point mass at `0 : ℕ`. -/
private def diracZeroNat : PMF ℕ :=
  ⟨fun s ↦ if s = 0 then 1 else 0, CompleteLattice.summable.hasSum_iff.2 (by
    rw [tsum_eq_single 0] <;> simp)⟩

private theorem diracZeroNat_apply (s : ℕ) : diracZeroNat s = if s = 0 then 1 else 0 := rfl

/-- An infinite-state HMM on `S = ℕ` and `Y = Bool` whose emission density at the `ref`-null
observation `false` grows as `4 ^ (s + 1)`. -/
private def unboundedNatHMM : HMM ℕ Bool where
  init := geomNat
  trans _ := diracZeroNat
  ref := Measure.dirac true
  dens s y := if y then 1 else 4 ^ (s + 1)
  measurable_dens _ := .of_discrete
  lintegral_dens _ := by simp

private theorem unboundedNatHMM_viterbi_zero (s : ℕ) :
    unboundedNatHMM.viterbi (fun _ ↦ false) 0 s = (2 : ℝ≥0∞) ^ (s + 1) := by
  have h4 : ((4 : ℝ≥0) ^ (s + 1) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (s + 1) * (2 : ℝ≥0∞) ^ (s + 1) := by
    push_cast
    rw [← mul_pow]
    norm_num
  rw [viterbi_zero]
  change geomNat s * ((4 : ℝ≥0) ^ (s + 1) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (s + 1)
  rw [geomNat_apply, h4, ← mul_assoc, ← mul_pow,
    ENNReal.inv_mul_cancel (by norm_num) (by finiteness), one_pow, one_mul]

/-- On an infinite state space `S = ℕ`, a Viterbi path need not exist and the Viterbi variable at
horizon `1` can be `∞` (with `viterbiLog = ⊤`). This shows `[Finite S]` cannot be dropped from
`exists_isViterbiPath`, `viterbi_ne_top`, or `viterbiLog_ne_top`. -/
example : ∃ (M : HMM ℕ Bool) (y : ℕ → Bool),
    (¬ ∃ x, M.IsViterbiPath y 0 x) ∧ M.viterbi y 1 0 = ∞ ∧ M.viterbiLog y 1 0 = ⊤ := by
  let y : ℕ → Bool := fun _ ↦ false
  have hno : ¬ ∃ x, unboundedNatHMM.IsViterbiPath y 0 x := by
    rintro ⟨x, hlast, _⟩
    have hle := hlast (x 0 + 1)
    rw [unboundedNatHMM_viterbi_zero, unboundedNatHMM_viterbi_zero] at hle
    have hlt : (2 : ℝ≥0∞) ^ (x 0 + 1) < (2 : ℝ≥0∞) ^ (x 0 + 1 + 1) := by
      exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)
    exact not_lt_of_ge hle hlt
  have hsup : ⨆ s : ℕ, unboundedNatHMM.viterbi y 0 s * unboundedNatHMM.trans s 0 = ∞ := by
    refine eq_top_iff.2 (le_of_forall_lt fun c hc ↦ ?_)
    obtain ⟨k, hk⟩ := exists_nat_gt c.toReal
    refine lt_of_lt_of_le ?_ (le_iSup (fun s ↦ unboundedNatHMM.viterbi y 0 s *
      unboundedNatHMM.trans s 0) k)
    have hval : unboundedNatHMM.viterbi y 0 k * unboundedNatHMM.trans k 0 =
        (2 : ℝ≥0∞) ^ (k + 1) := by
      rw [unboundedNatHMM_viterbi_zero]
      change (2 : ℝ≥0∞) ^ (k + 1) * diracZeroNat 0 = _
      simp [diracZeroNat_apply]
    rw [hval]
    have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt ENNReal.toReal_nonneg hk
    have hck : c < (k : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hc.ne, ← ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_lt_ofReal_iff hkpos).2 hk
    exact hck.trans_le (by exact_mod_cast (Nat.lt_two_pow_self (n := k + 1)).le.trans' (by omega))
  have htop : unboundedNatHMM.viterbi y 1 0 = ∞ := by
    rw [viterbi_succ, hsup]
    change ∞ * ((4 : ℝ≥0) ^ 1 : ℝ≥0∞) = ∞
    rw [ENNReal.top_mul (by norm_num)]
  exact ⟨unboundedNatHMM, y, hno, htop,
    by rw [unboundedNatHMM.viterbiLog_eq, htop, ENNReal.log_top]⟩

/-- Construct a probability mass function on `Fin 3` from three weights summing to `1`. -/
private def pmfFin3 (a b c : ℝ≥0∞) (h : a + b + c = 1) : PMF (Fin 3) :=
  ⟨![a, b, c], CompleteLattice.summable.hasSum_iff.2 (by
    simpa [tsum_fintype, Fin.sum_univ_three, add_assoc] using h)⟩

private theorem pmfFin3_apply (a b c : ℝ≥0∞) (h : a + b + c = 1) (i : Fin 3) :
    pmfFin3 a b c h i = ![a, b, c] i := rfl

/-- Three-state HMM demonstrating that choosing the maximizer of `viterbi y t` independently at
each time `t` need not yield a Viterbi path: `(1, 0)` maximizes `viterbi y t` at `t = 0` and
`t = 1`, yet has joint density `0` whereas `(0, 0)` has joint density `2 / 5`. -/
private def nonGreedyHMM : HMM (Fin 3) Unit where
  init := pmfFin3 ((2 / 5 : ℝ≥0) : ℝ≥0∞) ((3 / 5 : ℝ≥0) : ℝ≥0∞) 0 (by
    norm_cast; norm_num)
  trans
    | 0 => pmfFin3 1 0 0 (by simp)
    | 1 => pmfFin3 0 ((1 / 2 : ℝ≥0) : ℝ≥0∞) ((1 / 2 : ℝ≥0) : ℝ≥0∞) (by norm_cast; norm_num)
    | 2 => pmfFin3 0 0 1 (by simp)
  ref := Measure.dirac ()
  dens _ _ := 1
  measurable_dens _ := measurable_const
  lintegral_dens _ := by simp

/-- Selecting the maximizer of `viterbi y t` separately at each time `t ≤ 1` need not produce a
Viterbi path, showing why backtracking from the final time in `IsViterbiPath` is essential. -/
example : ∃ (M : HMM (Fin 3) Unit) (y : ℕ → Unit) (x : ℕ → Fin 3),
    (∀ t ≤ 1, ∀ s, M.viterbi y t s ≤ M.viterbi y t (x t)) ∧
      M.jointDensity x y 1 = 0 ∧ ¬ M.IsViterbiPath y 1 x := by
  let y : ℕ → Unit := fun _ ↦ ()
  let x : ℕ → Fin 3 := fun t ↦ if t = 0 then 1 else 0
  have hv0 : ∀ s : Fin 3, nonGreedyHMM.viterbi y 0 s =
      ![((2 / 5 : ℝ≥0) : ℝ≥0∞), ((3 / 5 : ℝ≥0) : ℝ≥0∞), 0] s := fun s ↦ by
    fin_cases s <;> simp [nonGreedyHMM, pmfFin3_apply]
  have hmul : (3 : ℝ≥0∞) / 5 * 2⁻¹ = 3 / 10 :=
    (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1 (by simp; norm_num)
  have hle1 : (2 : ℝ≥0∞) / 5 ≤ 3 / 5 :=
    (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).1 (by simp; norm_num)
  have hle2 : (3 : ℝ≥0∞) / 10 ≤ 2 / 5 :=
    (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).1 (by simp; norm_num)
  have hv1 : ∀ s : Fin 3, nonGreedyHMM.viterbi y 1 s =
      ![((2 / 5 : ℝ≥0) : ℝ≥0∞), ((3 / 10 : ℝ≥0) : ℝ≥0∞), ((3 / 10 : ℝ≥0) : ℝ≥0∞)] s := fun s ↦ by
    fin_cases s <;> simp [viterbi_succ, nonGreedyHMM, pmfFin3_apply, hmul]
  refine ⟨nonGreedyHMM, y, x, ?_, ?_, ?_⟩
  · intro t ht s
    interval_cases t
    · rw [hv0, hv0]
      fin_cases s <;> simp [x, hle1]
    · rw [hv1, hv1]
      fin_cases s <;> simp [x, hle2]
  · simp [nonGreedyHMM, x, pmfFin3_apply]
  · intro h
    have hstep := h.right 0 Nat.zero_lt_one 0
    have h0 : nonGreedyHMM.viterbi y 0 0 * nonGreedyHMM.trans 0 (x 1) =
        ((2 / 5 : ℝ≥0) : ℝ≥0∞) := by
      simp [x, nonGreedyHMM, pmfFin3_apply]
    have h1 : nonGreedyHMM.viterbi y 0 (x 0) * nonGreedyHMM.trans (x 0) (x 1) = 0 := by
      simp [x, nonGreedyHMM, pmfFin3_apply]
    rw [h0, h1, ← ENNReal.coe_zero, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hstep
    push_cast at hstep
    norm_num at hstep

end Sharpness

end HMM

end TauCeti
