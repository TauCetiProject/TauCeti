/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Weak nullity under a disjoint-sum norm bound

A disjoint-sum estimate with factor strictly below two bounds sums over dyadic blocks
of a bounded disjoint sequence. A continuous linear functional that stays away from zero
on a subsequence would force linear growth on such sums.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Lemma 2.8.
* P. van den Bosch, the corresponding Apache-2.0 Lean formalization.
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/blob/d21e468561467f1c8944006c718fea52ce016e4b/GrothendieckMarcinkiewicz/Lattice/QuasiConvex.lean>
-/

public section

open Filter Topology Finset

namespace TauCeti

section Ordered

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

private theorem abs_sum_le_sum_abs_lattice {ι : Type*} (s : Finset ι) (u : ι → E) :
    |∑ i ∈ s, u i| ≤ ∑ i ∈ s, |u i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (abs_add_le _ _).trans (add_le_add_right ih _)

private theorem add_inf_le_of_nonneg {a b c : E} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b) ⊓ c ≤ a ⊓ c + b ⊓ c := by
  rw [inf_add, add_inf, add_inf]
  refine le_inf (le_inf ?_ ?_) (le_inf ?_ ?_)
  · exact inf_le_left
  · calc (a + b) ⊓ c ≤ c := inf_le_right
      _ ≤ a + c := le_add_of_nonneg_left ha
  · calc (a + b) ⊓ c ≤ c := inf_le_right
      _ ≤ c + b := le_add_of_nonneg_right hb
  · calc (a + b) ⊓ c ≤ c := inf_le_right
      _ ≤ c + c := le_add_of_nonneg_left hc

private theorem sum_inf_le {ι : Type*} (S : Finset ι) (u : ι → E) (h0 : ∀ i, 0 ≤ u i) {c : E}
    (hc : 0 ≤ c) : (∑ i ∈ S, u i) ⊓ c ≤ ∑ i ∈ S, u i ⊓ c := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hc]
  | insert j S hj ih =>
    rw [sum_insert hj, sum_insert hj]
    calc (u j + ∑ i ∈ S, u i) ⊓ c ≤ u j ⊓ c + (∑ i ∈ S, u i) ⊓ c :=
          add_inf_le_of_nonneg (h0 j) (sum_nonneg fun i _ => h0 i) hc
      _ ≤ u j ⊓ c + ∑ i ∈ S, u i ⊓ c := by gcongr

/-- Sums over disjoint index sets of a disjoint family are disjoint. -/
private theorem abs_sum_inf_abs_sum_eq_zero {ι : Type*} (u : ι → E) {A B : Finset ι}
    (hdis : ∀ i ∈ A, ∀ j ∈ B, |u i| ⊓ |u j| = 0) :
    |∑ i ∈ A, u i| ⊓ |∑ j ∈ B, u j| = 0 := by
  set a := ∑ i ∈ A, |u i|
  set b := ∑ j ∈ B, |u j|
  have hb0 : 0 ≤ b := sum_nonneg fun j _ => abs_nonneg _
  have hab : a ⊓ b = 0 := by
    apply le_antisymm
    · calc a ⊓ b ≤ ∑ i ∈ A, |u i| ⊓ b := sum_inf_le A _ (fun i => abs_nonneg _) hb0
        _ ≤ ∑ i ∈ A, ∑ j ∈ B, |u i| ⊓ |u j| := by
            refine sum_le_sum fun i _ => ?_
            rw [inf_comm]
            refine (sum_inf_le B _ (fun j => abs_nonneg _) (abs_nonneg _)).trans ?_
            exact le_of_eq (sum_congr rfl fun j _ => inf_comm _ _)
        _ = 0 := sum_eq_zero fun i hi => sum_eq_zero fun j hj => hdis i hi j hj
    · exact le_inf (sum_nonneg fun i _ => abs_nonneg _) hb0
  apply le_antisymm
  · rw [← hab]
    exact inf_le_inf (abs_sum_le_sum_abs_lattice A u) (abs_sum_le_sum_abs_lattice B u)
  · exact le_inf (abs_nonneg _) (abs_nonneg _)

end Ordered

/-- From a sequence along which `φ` does not tend to `0`, extract a subsequence on which `φ`
or `-φ` stays above some `ε > 0`. -/
private theorem exists_subseq_ge {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : StrongDual ℝ F)
    (w : ℕ → F) (h : ¬ Tendsto (fun n => φ (w n)) atTop (𝓝 0)) :
    ∃ ε > 0, ∃ Ψ : StrongDual ℝ F, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ k, ε ≤ Ψ (w (σ k)) := by
  rw [Metric.tendsto_atTop] at h
  push Not at h
  obtain ⟨ε, hε, hfreq⟩ := h
  have hfr : ∃ᶠ n in atTop, ε ≤ φ (w n) ∨ φ (w n) ≤ -ε := by
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hn, hdist⟩ := hfreq N
    refine ⟨n, hn, ?_⟩
    rw [Real.dist_eq, sub_zero] at hdist
    rcases le_abs'.1 hdist with h | h
    · exact Or.inr h
    · exact Or.inl h
  rcases frequently_or_distrib.1 hfr with h | h
  · obtain ⟨σ, hσ, hσ'⟩ := extraction_of_frequently_atTop h
    exact ⟨ε, hε, φ, σ, hσ, hσ'⟩
  · obtain ⟨σ, hσ, hσ'⟩ := extraction_of_frequently_atTop h
    exact ⟨ε, hε, -φ, σ, hσ, fun k => by
      simp only [neg_apply]; linarith [hσ' k]⟩

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

private theorem norm_dyadic_sum_le {b C : ℝ} (hb1 : 0 ≤ b)
    (h : ∀ x y : E, |x| ⊓ |y| = 0 → ‖x + y‖ ≤ b * max ‖x‖ ‖y‖)
    (w : ℕ → E) (hC : ∀ n, ‖w n‖ ≤ C)
    (hwdis : Pairwise (fun i j ↦ |w i| ⊓ |w j| = 0)) :
    ∀ k n, ‖∑ i ∈ Ico (n * 2 ^ k) ((n + 1) * 2 ^ k), w i‖ ≤ b ^ k * C := by
  set S : ℕ → ℕ → E := fun k n => ∑ i ∈ Ico (n * 2 ^ k) ((n + 1) * 2 ^ k), w i
  have hsplit : ∀ k n, S (k + 1) n = S k (2 * n) + S k (2 * n + 1) := by
    intro k n
    simp only [S]
    rw [show n * 2 ^ (k + 1) = 2 * n * 2 ^ k by ring,
      show (n + 1) * 2 ^ (k + 1) = (2 * n + 1 + 1) * 2 ^ k by ring,
      ← sum_Ico_consecutive _ (Nat.mul_le_mul_right (2 ^ k) (show 2 * n ≤ 2 * n + 1 by omega))
        (Nat.mul_le_mul_right (2 ^ k) (show 2 * n + 1 ≤ 2 * n + 1 + 1 by omega))]
  have hnorm : ∀ k n, ‖S k n‖ ≤ b ^ k * C := by
    intro k
    induction k with
    | zero => intro n; simpa [S] using hC n
    | succ k ih =>
      intro n
      rw [hsplit]
      have hd : |S k (2 * n)| ⊓ |S k (2 * n + 1)| = 0 := by
        apply abs_sum_inf_abs_sum_eq_zero
        intro i hi j hj
        apply hwdis
        rintro rfl
        simp only [mem_Ico] at hi hj
        omega
      calc ‖S k (2 * n) + S k (2 * n + 1)‖ ≤ b * max ‖S k (2 * n)‖ ‖S k (2 * n + 1)‖ := h _ _ hd
        _ ≤ b * (b ^ k * C) := by gcongr; exact max_le (ih _) (ih _)
        _ = b ^ (k + 1) * C := by ring
  exact hnorm

/-- A uniform two-term bound with factor below two forces every norm-bounded disjoint
sequence to converge weakly to zero. -/
theorem tendsto_dual_apply_of_disjoint_sum_bound [NormedSpace ℝ E] {β : ℝ} (hβ : β < 2)
    (h : ∀ x y : E, |x| ⊓ |y| = 0 → ‖x + y‖ ≤ β * max ‖x‖ ‖y‖)
    (u : ℕ → E) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C)
    (hdis : Pairwise (fun i j ↦ |u i| ⊓ |u j| = 0)) (φ : StrongDual ℝ E) :
    Tendsto (fun n ↦ φ (u n)) atTop (𝓝 0) := by
  by_contra hnot
  obtain ⟨ε, hε, Ψ, σ, hσ, hΨ⟩ := exists_subseq_ge φ u hnot
  let b := max β 1
  have hb1 : 1 ≤ b := le_max_right _ _
  have hb2 : b < 2 := max_lt hβ one_lt_two
  have h' (x y : E) (hxy : |x| ⊓ |y| = 0) : ‖x + y‖ ≤ b * max ‖x‖ ‖y‖ :=
    (h x y hxy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      ((norm_nonneg x).trans (le_max_left _ _)))
  let w (i : ℕ) := u (σ i)
  let S (k n : ℕ) := ∑ i ∈ Ico (n * 2 ^ k) ((n + 1) * 2 ^ k), w i
  have hnorm := norm_dyadic_sum_le (zero_le_one.trans hb1) h' w (fun n ↦ hC (σ n))
    (fun _ _ hij ↦ hdis (hσ.injective.ne hij))
  have hval : ∀ k, (2 : ℝ) ^ k * ε ≤ Ψ (S k 0) := by
    intro k
    simp only [S, zero_mul, zero_add, one_mul, map_sum]
    calc (2 : ℝ) ^ k * ε = ∑ _i ∈ Ico 0 (2 ^ k), ε := by simp
      _ ≤ ∑ i ∈ Ico 0 (2 ^ k), Ψ (w i) := sum_le_sum fun i _ => hΨ i
  -- `(2/b)^k ε ≤ ‖Ψ‖ C` for all `k`, impossible
  have hbound : ∀ k, (2 / b) ^ k * ε ≤ ‖Ψ‖ * C := by
    intro k
    have h1 := (hval k).trans ((Real.le_norm_self _).trans (Ψ.le_opNorm _))
    have h2 : ‖Ψ‖ * ‖S k 0‖ ≤ ‖Ψ‖ * (b ^ k * C) := mul_le_mul_of_nonneg_left (hnorm k 0)
      (norm_nonneg _)
    have hbk : 0 < b ^ k := by positivity
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ hbk]
    nlinarith
  have htend : Tendsto (fun k => (2 / b) ^ k * ε) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div (by linarith)).2 hb2)).atTop_mul_const hε
  obtain ⟨k, hk⟩ := (htend.eventually_gt_atTop (‖Ψ‖ * C)).exists
  linarith [hbound k]

end TauCeti
