/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Dual
public import TauCeti.Analysis.Normed.Order.DualOrderContinuity
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Topology.Instances.Real.NotTendstoZero
public import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak nullity under a disjoint-sum norm bound

Suppose the norm of the sum of a disjoint pair is at most `β` times the larger of the two norms,
with `β < 2`. Then every norm-bounded disjoint sequence is weakly null. The estimate bounds
sums over dyadic blocks, while a functional separated from zero on a subsequence would force
linear growth in the block length. In a Banach lattice, this makes the dual norm order
continuous.

## Main results

* `TauCeti.tendsto_toWeakSpace_zero_of_disjoint_sum_bound`: norm-bounded disjoint sequences are
  weakly null.
* `TauCeti.hasOrderContinuousDualNorm_of_disjoint_sum_bound`: the dual norm of a Banach lattice is
  order continuous.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Theorem 2.7 and Lemma 2.8.
  <https://resolver.tudelft.nl/uuid:fbb37593-56dd-46ce-af07-92689af74d77>
* P. van den Bosch, the corresponding Apache-2.0 Lean formalization.
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/blob/d21e468561467f1c8944006c718fea52ce016e4b/GrothendieckMarcinkiewicz/Lattice/QuasiConvex.lean>
-/

public section

open Filter Topology Finset

namespace TauCeti

universe v

variable {E : Type*} [SeminormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

private def dyadicBlock (w : ℕ → E) (k n : ℕ) : E :=
  ∑ i ∈ Ico (n * 2 ^ k) ((n + 1) * 2 ^ k), w i

private theorem norm_dyadic_sum_le {b C : ℝ} (hb1 : 0 ≤ b)
    (h : ∀ x y : E, |x| ⊓ |y| = 0 → ‖x + y‖ ≤ b * max ‖x‖ ‖y‖)
    (w : ℕ → E) (hC : ∀ n, ‖w n‖ ≤ C)
    (hwdis : Pairwise (fun i j ↦ |w i| ⊓ |w j| = 0)) :
    ∀ k n, ‖dyadicBlock w k n‖ ≤ b ^ k * C := by
  have hsplit (k n : ℕ) :
      dyadicBlock w (k + 1) n = dyadicBlock w k (2 * n) + dyadicBlock w k (2 * n + 1) := by
    have hstart : n * 2 ^ (k + 1) = 2 * n * 2 ^ k := by ring
    have hend : (n + 1) * 2 ^ (k + 1) = (2 * n + 1 + 1) * 2 ^ k := by ring
    have hleft := Nat.mul_le_mul_right (2 ^ k) (Nat.le_succ (2 * n))
    have hright := Nat.mul_le_mul_right (2 ^ k) (Nat.le_succ (2 * n + 1))
    simpa only [dyadicBlock, hstart, hend] using (sum_Ico_consecutive w hleft hright).symm
  have hnorm : ∀ k n, ‖dyadicBlock w k n‖ ≤ b ^ k * C := by
    intro k
    induction k with
    | zero => intro n; simpa [dyadicBlock] using hC n
    | succ k ih =>
      intro n
      rw [hsplit]
      have hd :
          |dyadicBlock w k (2 * n)| ⊓ |dyadicBlock w k (2 * n + 1)| = 0 := by
        apply abs_sum_inf_abs_sum_eq_zero
        have hblocks :=
          Ico_disjoint_Ico_consecutive (2 * n * 2 ^ k) ((2 * n + 1) * 2 ^ k)
            ((2 * n + 1 + 1) * 2 ^ k)
        intro i hi j hj
        exact hwdis (fun hij => disjoint_left.1 hblocks hi (hij ▸ hj))
      calc ‖dyadicBlock w k (2 * n) + dyadicBlock w k (2 * n + 1)‖
          ≤ b * max ‖dyadicBlock w k (2 * n)‖ ‖dyadicBlock w k (2 * n + 1)‖ := h _ _ hd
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
  obtain ⟨ε, hε, σ, hσ, hbounds⟩ := exists_strictMono_le_or_le_neg_of_not_tendsto_zero hnot
  have hex : ∃ Ψ : StrongDual ℝ E, ∀ k, ε ≤ Ψ (u (σ k)) := by
    rcases hbounds with hpos | hneg
    · exact ⟨φ, hpos⟩
    · exact ⟨-φ, fun k => by simpa only [neg_apply, le_neg] using hneg k⟩
  obtain ⟨Ψ, hΨ⟩ := hex
  let b := max β 1
  have hb1 : 1 ≤ b := le_max_right _ _
  have hb2 : b < 2 := max_lt hβ one_lt_two
  have h' (x y : E) (hxy : |x| ⊓ |y| = 0) : ‖x + y‖ ≤ b * max ‖x‖ ‖y‖ :=
    (h x y hxy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      ((norm_nonneg x).trans (le_max_left _ _)))
  let w (i : ℕ) := u (σ i)
  have hnorm := norm_dyadic_sum_le (zero_le_one.trans hb1) h' w (fun n ↦ hC (σ n))
    (fun _ _ hij ↦ hdis (hσ.injective.ne hij))
  have hval : ∀ k, (2 : ℝ) ^ k * ε ≤ Ψ (dyadicBlock w k 0) := by
    intro k
    simp only [dyadicBlock, zero_mul, zero_add, one_mul, map_sum]
    calc (2 : ℝ) ^ k * ε = ∑ _i ∈ Ico 0 (2 ^ k), ε := by simp
      _ ≤ ∑ i ∈ Ico 0 (2 ^ k), Ψ (w i) := sum_le_sum fun i _ => hΨ i
  -- `(2/b)^k ε ≤ ‖Ψ‖ C` for all `k`, impossible
  have hbound : ∀ k, (2 / b) ^ k * ε ≤ ‖Ψ‖ * C := by
    intro k
    have h1 := (hval k).trans ((Real.le_norm_self _).trans (Ψ.le_opNorm _))
    have h2 : ‖Ψ‖ * ‖dyadicBlock w k 0‖ ≤ ‖Ψ‖ * (b ^ k * C) := mul_le_mul_of_nonneg_left (hnorm k 0)
      (norm_nonneg _)
    have hbk : 0 < b ^ k := by positivity
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ hbk]
    nlinarith
  have htend : Tendsto (fun k => (2 / b) ^ k * ε) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div (by linarith)).2 hb2)).atTop_mul_const hε
  obtain ⟨k, hk⟩ := (htend.eventually_gt_atTop (‖Ψ‖ * C)).exists
  linarith [hbound k]

/-- A norm-bounded disjoint sequence converges to zero in the weak topology under the
two-term estimate with constant strictly below two. -/
theorem tendsto_toWeakSpace_zero_of_disjoint_sum_bound [NormedSpace ℝ E] {β : ℝ} (hβ : β < 2)
    (h : ∀ x y : E, |x| ⊓ |y| = 0 → ‖x + y‖ ≤ β * max ‖x‖ ‖y‖)
    (u : ℕ → E) (hC : Bornology.IsBounded (Set.range u))
    (hdis : Pairwise (fun i j ↦ |u i| ⊓ |u j| = 0)) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 0) := by
  obtain ⟨C, hbound⟩ := isBounded_iff_forall_norm_le.1 hC
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E 0)) :=
    tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun φ => by
      simpa only [map_zero] using
        tendsto_dual_apply_of_disjoint_sum_bound hβ h u (fun n => hbound _ ⟨n, rfl⟩) hdis φ
  simpa only [map_zero] using hweak

/-- Let `E` be a Banach lattice in which disjoint `x` and `y` satisfy
`‖x + y‖ ≤ β * max ‖x‖ ‖y‖` for some `β < 2`. Then the dual norm of `E` is order continuous. -/
theorem hasOrderContinuousDualNorm_of_disjoint_sum_bound {E : Type*} [NormedAddCommGroup E]
    [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] [NormedSpace ℝ E] [PosSMulMono ℝ E]
    [CompleteSpace E] {β : ℝ} (hβ : β < 2)
    (h : ∀ x y : E, |x| ⊓ |y| = 0 → ‖x + y‖ ≤ β * max ‖x‖ ‖y‖) :
    HasOrderContinuousDualNorm.{v} E :=
  hasOrderContinuousDualNorm_of_hasWeaklyNullBoundedDisjointPositiveSequences
    fun u hu₀ hu₁ hu ↦ tendsto_dual_apply_of_disjoint_sum_bound hβ h u hu₁ fun i j hij ↦ by
      simpa only [abs_of_nonneg (hu₀ i), abs_of_nonneg (hu₀ j)] using hu hij

end TauCeti
