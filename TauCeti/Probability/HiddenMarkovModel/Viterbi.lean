/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Probability.HiddenMarkovModel.Forward
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Max-product decoding for hidden Markov models

The Viterbi variable of a state is the supremum of the joint densities of paths ending in that
state. The recursion takes the supremum over predecessor states and then applies the emission
density at the new state. A path attains the supremum when the emission densities are
bounded at each observed time.
The extended-real max-sum recursion computes its logarithm, including at a zero score.

## References

* L. Rabiner, *A Tutorial on Hidden Markov Models and Selected Applications in Speech
  Recognition*, Proceedings of the IEEE **77** (1989), equations (30)–(33a) and (105a)–(105c).
* R. van Handel, *Hidden Markov Models*, Princeton lecture notes (2008), Theorem 3.6.
-/

public section
noncomputable section
namespace TauCeti.HMM

open scoped ENNReal

variable {S Y : Type*} [MeasurableSpace Y] (M : HMM S Y) (y : ℕ → Y)

/-- The supremum of joint densities at a prescribed final state, computed by max-product
recursion. -/
def viterbi : ℕ → S → ℝ≥0∞
  | 0, s => M.init s * M.dens s (y 0)
  | n + 1, s => (⨆ r, viterbi n r * M.trans r s) * M.dens s (y (n + 1))

@[simp] theorem viterbi_zero (s : S) : M.viterbi y 0 s = M.init s * M.dens s (y 0) := by rfl

/-- Take the supremum of transition-weighted predecessor scores, then multiply by the
emission density at the new state. -/
@[simp] theorem viterbi_succ (n : ℕ) (s : S) :
    M.viterbi y (n + 1) s = (⨆ r, M.viterbi y n r * M.trans r s) * M.dens s (y (n + 1)) := by
  rfl

/-- The score of any individual path is bounded by the score at its terminal state. -/
theorem jointDensity_le_viterbi (x : ℕ → S) (n : ℕ) :
    M.jointDensity x y n ≤ M.viterbi y n (x n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [jointDensity_succ, viterbi_succ]
    apply mul_le_mul_left
    exact (mul_le_mul_left ih _).trans
      (le_iSup (fun r ↦ M.viterbi y n r * M.trans r (x (n + 1))) (x n))

/-- The supremum over paths with a fixed terminal state equals its Viterbi score. -/
theorem viterbi_eq_iSup_jointDensity (n : ℕ) (s : S) :
    M.viterbi y n s = ⨆ x : {x : ℕ → S // x n = s}, M.jointDensity x.val y n := by
  apply le_antisymm _ (iSup_le fun x ↦ by
    simpa only [x.property] using M.jointDensity_le_viterbi y x.val n)
  induction n generalizing s with
  | zero =>
    exact (le_iSup (fun x : {x : ℕ → S // x 0 = s} ↦ M.jointDensity x.val y 0)
      ⟨fun _ ↦ s, rfl⟩).trans_eq' (by simp)
  | succ n ih =>
    rw [viterbi_succ, ENNReal.iSup_mul]
    refine iSup_le fun r ↦ ?_
    calc
      _ ≤ ((⨆ x : {x : ℕ → S // x n = r}, M.jointDensity x.val y n) * M.trans r s) *
          M.dens s (y (n + 1)) := by gcongr; exact ih r
      _ ≤ _ := by
        rw [ENNReal.iSup_mul, ENNReal.iSup_mul]
        refine iSup_le fun x ↦ ?_
        let z : {z : ℕ → S // z (n + 1) = s} :=
          ⟨Function.update x.val (n + 1) s, Function.update_self ..⟩
        apply le_trans _ (le_iSup (fun z : {z : ℕ → S // z (n + 1) = s} ↦
          M.jointDensity z.val y (n + 1)) z)
        simp only [z, jointDensity_update_succ, x.property, le_refl]

/-- The Viterbi score reads only the observation prefix through its horizon. -/
theorem viterbi_congr {z : ℕ → Y} {n : ℕ} (h : ∀ t ≤ n, y t = z t) (s : S) :
    M.viterbi y n s = M.viterbi z n s := by
  induction n generalizing s with
  | zero => simp [h 0 le_rfl]
  | succ n ih =>
    simp only [viterbi_succ, ih (fun t ht ↦ h t (ht.trans (Nat.le_succ n))), h (n + 1) le_rfl]

/-- A terminal supremum is bounded by the sum of all the terminal path weights. -/
theorem viterbi_le_forward (n : ℕ) (s : S) : M.viterbi y n s ≤ M.forward y n s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [viterbi_succ, forward_succ]
    gcongr
    exact iSup_le fun r ↦ (mul_le_mul_left (ih r) _).trans 
      (le_tsum (fun a ↦ M.forward y n a * M.trans a s) r)

/-- The Viterbi score vanishes outside the reachable hidden states. -/
theorem viterbi_eq_zero_of_notMem_reachableStates {n : ℕ} {s : S}
    (hs : s ∉ M.reachableStates n) : M.viterbi y n s = 0 :=
  nonpos_iff_eq_zero.mp ((M.viterbi_le_forward y n s).trans_eq
    (M.forward_eq_zero_of_notMem_reachableStates y hs))

/-- The Viterbi recursion as a supremum over reachable predecessor states. -/
theorem viterbi_succ_eq_iSup_reachableStates (n : ℕ) (s : S) :
    M.viterbi y (n + 1) s =
      (⨆ r : M.reachableStates n, M.viterbi y n r * M.trans r s) * M.dens s (y (n + 1)) := by
  rw [viterbi_succ]
  congr 1
  apply le_antisymm
  · refine iSup_le fun r ↦ ?_
    by_cases hr : r ∈ M.reachableStates n
    · exact le_iSup (fun u : M.reachableStates n ↦ M.viterbi y n u * M.trans u s) ⟨r, hr⟩
    · simp [M.viterbi_eq_zero_of_notMem_reachableStates y hr]
  · exact iSup_le fun r ↦ le_iSup (fun u ↦ M.viterbi y n u * M.trans u s) r.val

/-- At fixed horizon and terminal state the score is measurable on any hidden state type
as a function of the observations. -/
@[fun_prop] theorem measurable_viterbi (n : ℕ) (s : S) :
    Measurable fun z : ℕ → Y ↦ M.viterbi z n s := by
  induction n generalizing s with
  | zero => simp only [viterbi_zero]; fun_prop
  | succ n ih =>
    have : Countable (M.reachableStates n) := (M.countable_reachableStates n).to_subtype
    simp only [viterbi_succ_eq_iSup_reachableStates]
    exact (Measurable.iSup fun r : M.reachableStates n ↦ (ih r).mul_const _).mul (by fun_prop)

/-- With at most one nonzero terminal path weight, summation agrees with the supremum. -/
theorem viterbi_eq_forward_of_subsingleton (n : ℕ) (s : S)
    (h : Set.Subsingleton {x : Fin n → S |
      M.jointDensity (fun i ↦ (Fin.snoc x s : Fin (n + 1) → S) (Fin.clamp i n)) y n ≠ 0}) :
    M.viterbi y n s = M.forward y n s := by
  classical
  apply le_antisymm (M.viterbi_le_forward y n s)
  rw [M.forward_eq_tsum]
  let path (x : Fin n → S) (i : ℕ) := (Fin.snoc x s : Fin (n + 1) → S) (Fin.clamp i n)
  -- Fold the clamped paths in the forward sum before testing which terms vanish.
  change ∑' x, M.jointDensity (path x) y n ≤ _
  by_cases hz : ∀ x, M.jointDensity (path x) y n = 0
  · simp [hz]
  obtain ⟨x, hx⟩ := not_forall.mp hz
  rw [tsum_eq_single x (fun j hj ↦ by
    by_contra hn
    exact hj (h hn hx))]
  simpa [path, Fin.clamp_eq_last] using M.jointDensity_le_viterbi y (path x) n

/-- The terminal scores agree precisely when the Viterbi score is infinite or at most one
finite history ending at the prescribed state has nonzero weight. -/
theorem viterbi_eq_forward_iff (n : ℕ) (s : S) :
    M.viterbi y n s = M.forward y n s ↔ M.viterbi y n s = ∞ ∨
      Set.Subsingleton {x : Fin n → S |
        M.jointDensity (fun i ↦ (Fin.snoc x s : Fin (n + 1) → S) (Fin.clamp i n)) y n ≠ 0} := by
  classical
  constructor
  · intro heq
    by_cases htop : M.viterbi y n s = ∞
    · exact Or.inl htop
    right
    set weight : (Fin n → S) → ℝ≥0∞ := fun x ↦
      M.jointDensity (fun i ↦ (Fin.snoc x s : Fin (n + 1) → S) (Fin.clamp i n)) y n
    intro x hx z hz
    have hx : weight x ≠ 0 := hx
    have hz : weight z ≠ 0 := hz
    by_contra hne
    -- Two positive histories give a uniform positive gap below the total for every path.
    let gap := min (weight x) (weight z)
    have hgap : gap ≠ 0 := (lt_min (pos_iff_ne_zero.mpr hx) (pos_iff_ne_zero.mpr hz)).ne'
    have hpair (a b : Fin n → S) (hab : a ≠ b) :
        weight a + weight b ≤ M.forward y n s := by
      rw [M.forward_eq_tsum]
      simpa [hab, weight] using sum_le_tsum (f := weight) ({a, b} : Finset (Fin n → S))
    have hbound (a : Fin n → S) : weight a + gap ≤ M.forward y n s := by
      by_cases ha : a = x
      · subst a
        exact (add_le_add_right (min_le_right _ _) _).trans (hpair x z hne)
      · exact (add_le_add_right (min_le_left _ _) _).trans (hpair a x ha)
    have : Nonempty {u : ℕ → S // u n = s} := ⟨⟨fun _ ↦ s, rfl⟩⟩
    have hsup : M.viterbi y n s + gap ≤ M.forward y n s := by
      rw [M.viterbi_eq_iSup_jointDensity, ENNReal.iSup_add]
      refine iSup_le fun u ↦ ?_
      let a (i : Fin n) := u.val i
      have hw : M.jointDensity u.val y n = weight a :=
        M.jointDensity_eq_snoc_clamp y u.property
      rw [hw]
      exact hbound a
    exact (not_lt_of_ge (hsup.trans_eq heq.symm)) (ENNReal.lt_add_right htop hgap)
  · rintro (htop | hs)
    · exact le_antisymm (M.viterbi_le_forward y n s) (htop ▸ le_top)
    · exact M.viterbi_eq_forward_of_subsingleton y n s hs

/-- Given an attaining predecessor at each earlier time, extend an attaining path by one state. -/
private theorem exists_jointDensity_of_predecessor (n : ℕ) (s : S)
    (h : ∀ t < n, ∀ b : S, ∃ a : S, M.viterbi y t a * M.trans a b =
      ⨆ r, M.viterbi y t r * M.trans r b) :
    ∃ x : ℕ → S, x n = s ∧ M.jointDensity x y n = M.viterbi y n s := by
  induction n generalizing s with
  | zero => exact ⟨fun _ ↦ s, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := h n (Nat.lt_succ_self n) s
    obtain ⟨x, hx, hscore⟩ := ih r (fun t ht ↦ h t (ht.trans (Nat.lt_succ_self n)))
    exact ⟨Function.update x (n + 1) s, Function.update_self .., by
      rw [jointDensity_update_succ, hx, hscore, viterbi_succ, hr]⟩

/-- Bounded emission densities before the terminal time ensure attainment even on infinite state
spaces. -/
theorem exists_jointDensity_eq_viterbi_of_bddAbove {n : ℕ} (s : S)
    (h : ∀ t < n, BddAbove (Set.range fun r ↦ M.dens r (y t))) :
    ∃ x : ℕ → S, x n = s ∧ M.jointDensity x y n = M.viterbi y n s := by
  have : Nonempty S := ⟨s⟩
  apply M.exists_jointDensity_of_predecessor
  intro t ht b
  apply ENNReal.exists_eq_iSup_of_tsum_ne_top
  refine ne_top_of_le_ne_top (M.likelihood_ne_top_of_bddAbove
    (n := t) (fun u hu ↦ h u (hu.trans_lt ht))) ?_
  rw [likelihood_def]
  apply tsum_le_tsum
  intro r
  exact (mul_le_of_le_one_right' ((M.trans r).coe_le_one b)).trans (M.viterbi_le_forward y t r)

/-- Boundedness before the terminal time gives a finite attained score. -/
theorem viterbi_ne_top_of_bddAbove {n : ℕ} (s : S)
    (h : ∀ t < n, BddAbove (Set.range fun r ↦ M.dens r (y t))) : M.viterbi y n s ≠ ∞ := by
  obtain ⟨x, _, hx⟩ := M.exists_jointDensity_eq_viterbi_of_bddAbove y s h
  exact hx ▸ M.jointDensity_ne_top x y n

/-- On a finite state space a path attains each terminal score. -/
theorem exists_jointDensity_eq_viterbi [Finite S] (n : ℕ) (s : S) :
    ∃ x : ℕ → S, x n = s ∧ M.jointDensity x y n = M.viterbi y n s :=
  M.exists_jointDensity_eq_viterbi_of_bddAbove y s fun _ _ ↦ (Set.finite_range _).bddAbove

/-- On finite state spaces a Viterbi score is finite, including for unbounded emission densities. -/
@[simp, aesop (rule_sets := [finiteness]) safe apply]
theorem viterbi_ne_top [Finite S] (n : ℕ) (s : S) : M.viterbi y n s ≠ ∞ :=
  M.viterbi_ne_top_of_bddAbove y s fun _ _ ↦ (Set.finite_range _).bddAbove

/-- A finite-state Viterbi score is strictly below infinity. -/
theorem viterbi_lt_top [Finite S] (n : ℕ) (s : S) : M.viterbi y n s < ∞ :=
  (M.viterbi_ne_top y n s).lt_top

/-- The extended-real max-sum recursion, with logarithmic initial, transition and emission
weights. An impossible state or transition has logarithmic weight `⊥`. -/
def viterbiLog : ℕ → S → EReal
  | 0, s => ENNReal.log (M.init s) + ENNReal.log (M.dens s (y 0))
  | n + 1, s => (⨆ r, viterbiLog n r + ENNReal.log (M.trans r s)) +
      ENNReal.log (M.dens s (y (n + 1)))

@[simp] theorem viterbiLog_zero (s : S) :
    M.viterbiLog y 0 s = ENNReal.log (M.init s) + ENNReal.log (M.dens s (y 0)) := by rfl

/-- Take the supremum of transition-adjusted predecessor log scores, then add the new
emission log weight. -/
@[simp] theorem viterbiLog_succ (n : ℕ) (s : S) :
    M.viterbiLog y (n + 1) s = (⨆ r, M.viterbiLog y n r + ENNReal.log (M.trans r s)) +
      ENNReal.log (M.dens s (y (n + 1))) := by rfl

/-- Max-sum decoding is the extended-real logarithm of max-product decoding. -/
theorem viterbiLog_eq_log_viterbi (n : ℕ) (s : S) :
    M.viterbiLog y n s = ENNReal.log (M.viterbi y n s) := by
  induction n generalizing s with
  | zero => simp only [viterbiLog_zero, viterbi_zero, ENNReal.log_mul_add]
  | succ n ih =>
    rw [viterbiLog_succ, viterbi_succ, ENNReal.log_mul_add]
    congr 1
    simpa only [ENNReal.logOrderIso_apply, ENNReal.log_mul_add, ih] using
      (ENNReal.logOrderIso.map_iSup (fun r ↦ M.viterbi y n r * M.trans r s)).symm

/-- The log score depends only on observations through its horizon. -/
theorem viterbiLog_congr {z : ℕ → Y} {n : ℕ} (h : ∀ t ≤ n, y t = z t) (s : S) :
    M.viterbiLog y n s = M.viterbiLog z n s := by
  rw [viterbiLog_eq_log_viterbi, viterbiLog_eq_log_viterbi, M.viterbi_congr y h s]

/-- The log score at a fixed time and state is measurable in the observation sequence. -/
@[fun_prop] theorem measurable_viterbiLog (n : ℕ) (s : S) :
    Measurable fun z : ℕ → Y ↦ M.viterbiLog z n s := by
  simp only [viterbiLog_eq_log_viterbi]
  exact ENNReal.measurable_log.comp (M.measurable_viterbi n s)

end TauCeti.HMM
