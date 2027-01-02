/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.Quasicentral.Graded.Basic
public import TauCeti.Analysis.CStarAlgebra.Multiplier.Grading
public import TauCeti.Analysis.CStarAlgebra.Multiplier.Strict.Series
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commutator
import TauCeti.Analysis.CStarAlgebra.InfiniteSum
import TauCeti.Analysis.Normed.Ring.Commutator
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt.Basic

/-!
# Graded quasicentral partitions of unity

`TauCeti.StarGrading.exists_seq_even_hasSum_mul_self_mul_coe`
constructs even square roots of the increments
of a quasicentral approximate unit. Their squares sum strictly to one. The estimates control
commutators on a sequence of finite sets and products with prescribed elements
of the ideal.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, Theorem 12.4.2.
* Nigel Higson, *On a technical theorem of Kasparov*, J. Funct. Anal. 73 (1987), 107–112.
-/

public section

open Filter Topology
open scoped MultiplierAlgebra

namespace TauCeti.StarGrading

variable {E : Type*} [CStarAlgebra E] [PartialOrder E] [StarOrderedRing E]

private theorem norm_sqrt_mul_le {t z : E} (ht : 0 ≤ t) {c : ℝ} (hc : 0 ≤ c)
    (h : ‖t * z‖ ≤ 5 * c ^ 2) : ‖CFC.sqrt t * z‖ ≤ Real.sqrt (5 * ‖z‖) * c := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have hsq : ‖CFC.sqrt t * z‖ ^ 2 = ‖star z * (t * z)‖ := by
    rw [← mul_assoc]
    exact (CFC.norm_star_mul_mul_self_of_nonneg z ht).symm
  rw [hsq, mul_pow, Real.sq_sqrt (by positivity)]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_star]
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)

omit [PartialOrder E] [StarOrderedRing E] in
private theorem norm_sub_mul_le_five_mul {a b z : E} {m : ℕ}
    (ha : ‖a * z - z‖ ≤ (1 / 4) ^ (m + 1)) (hb : ‖b * z - z‖ ≤ (1 / 4) ^ m) :
    ‖(a - b) * z‖ ≤ 5 * (1 / 4) ^ (m + 1) := by
  rw [show (a - b) * z = (a * z - z) - (b * z - z) by rw [sub_mul]; abel]
  refine (norm_sub_le _ _).trans ?_
  rw [pow_succ (1 / 4 : ℝ) m] at *
  linarith

private theorem norm_increment_commutator_lt {R : Type*} [NonUnitalSeminormedRing R]
    {v : ℕ → R} {X : ℕ → Finset R} [DecidableEq R] {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hv0 : v 0 = 0) (hcomm : ∀ n, ∀ x ∈ X n ∪ X (n + 1),
      ‖v (n + 1) * x - x * v (n + 1)‖ < min (δ n) (δ (n + 1)) / 2)
    (n : ℕ) (x : R) (hx : x ∈ X n) : ‖(v (n + 1) - v n) * x - x * (v (n + 1) - v n)‖ < δ n := by
  refine (norm_commutator_sub_le _ _ _).trans_lt ?_
  apply lt_of_lt_of_eq _ (add_halves (δ n))
  refine add_lt_add ((hcomm n x (Finset.mem_union_left _ hx)).trans_le ?_) ?_
  · gcongr
    exact min_le_left _ _
  cases n with
  | zero => simpa [hv0] using half_pos (hδ 0)
  | succ m =>
    exact (hcomm m x (Finset.mem_union_right _ hx)).trans_le (by gcongr; exact min_le_right _ _)

variable {J : Type*} [NonUnitalCStarAlgebra J]

variable [PartialOrder 𝓜(ℂ, J)] [StarOrderedRing 𝓜(ℂ, J)]

/-- Given a strictly positive element `k` of `J`, finite sets `X n` and elements `z n` of the
embedded ideal, there are even positive contractions `d n` in the ideal. Finite sums of their
squares are contractions and `∑ d n * d n * x = x` for each `x : J`. On `X n` the commutator
norm is at most `2⁻ⁿ`. For `n ≥ 1`, `‖d n * z n‖ ≤ √(5‖z n‖) 2⁻ⁿ`. -/
theorem exists_seq_even_hasSum_mul_self_mul_coe [PartialOrder J] (γ : StarGrading J)
    {k : J} (hk : CStarAlgebra.IsStrictlyPositive k) (X : ℕ → Finset 𝓜(ℂ, J))
    (z : ℕ → 𝓜(ℂ, J))
    (hz : ∀ n, z n ∈ DoubleCentralizer.coeTwoSidedIdeal ℂ J) :
    ∃ d : ℕ → 𝓜(ℂ, J), (∀ n, 0 ≤ d n) ∧ (∀ n, d n ∈ DoubleCentralizer.coeTwoSidedIdeal ℂ J) ∧
      (∀ n, ‖d n‖ ≤ 1) ∧ (∀ n, γ.multiplier (d n) = d n) ∧
      (∀ s : Finset ℕ, ‖∑ n ∈ s, d n * d n‖ ≤ 1) ∧
      (∀ x : J, HasSum (fun n => d n * d n * (x : 𝓜(ℂ, J))) x) ∧
      (∀ n, ∀ x ∈ X n, ‖d n * x - x * d n‖ ≤ (1 / 2) ^ n) ∧
      ∀ n, 1 ≤ n → ‖d n * z n‖ ≤ Real.sqrt (5 * ‖z n‖) * (1 / 2) ^ n := by
  classical
  set γ' := γ.multiplier
  set I := DoubleCentralizer.coeTwoSidedIdeal ℂ J
  have hIc : IsClosed (I : Set 𝓜(ℂ, J)) := DoubleCentralizer.isClosed_coeTwoSidedIdeal
  choose δ hδ hsqrt using fun n : ℕ => (X n).exists_pos_forall_norm_sqrt_commutator_lt 1
    (show (0 : ℝ) < (1 / 2) ^ n by positivity)
  have hkI : (k : 𝓜(ℂ, J)) ∈ I := DoubleCentralizer.mem_coeTwoSidedIdeal.mpr ⟨k, rfl⟩
  obtain ⟨v, hv0, hv, hmono, happ, hcomm⟩ := exists_seq_even_norm_mul_sub_lt_norm_commutator_lt γ' I
    (fun _ ha => γ.multiplier_mem_coeTwoSidedIdeal ha)
    (fun n => {(k : 𝓜(ℂ, J)), z n, z (n + 1)}) (fun n => X n ∪ X (n + 1))
    (by simp [hkI, hz])
    (ε := fun n => (1 / 4) ^ n) (η := fun n => min (δ n) (δ (n + 1)) / 2)
    (fun n => by positivity) (fun n => half_pos (lt_min (hδ _) (hδ _)))
  have ht0 : ∀ n, 0 ≤ v (n + 1) - v n := fun n => sub_nonneg.mpr (hmono n)
  have htsum := CStarAlgebra.norm_sum_sub_le hv0.ge (fun n => (hv n).2.2.2.le) hmono
  have ht1 : ∀ n, ‖v (n + 1) - v n‖ ≤ 1 := fun n => by simpa using htsum {n}
  set d : ℕ → 𝓜(ℂ, J) := fun n => CFC.sqrt (v (n + 1) - v n)
  have hdd : ∀ n, d n * d n = v (n + 1) - v n := fun n => CFC.sqrt_mul_sqrt_self _ (ht0 n)
  have hdsa : ∀ n, IsSelfAdjoint (d n) := fun n => .of_nonneg (CFC.sqrt_nonneg _)
  refine ⟨d, fun n => CFC.sqrt_nonneg _, fun n => ?_, fun n => ?_, fun n => ?_,
    fun s => by simpa only [hdd] using htsum s, fun x => ?_, fun n x hx => ?_, fun n hn => ?_⟩
  · refine (TwoSidedIdeal.star_mul_self_mem_iff_of_isClosed I).mp ?_
    rw [(hdsa n).star_eq, hdd]
    exact I.sub_mem (hv _).1 (hv _).1
  · exact CFC.norm_sqrt_le_one (ht0 n) (ht1 n)
  · dsimp only [d]
    rw [CFC.map_sqrt γ' (ht0 n), map_sub, mem_even.mp (hv _).2.1, mem_even.mp (hv _).2.1]
  · simp only [hdd]
    refine hk.hasSum_sub_mul_coe hv0 (fun n => (hv n).2.2.2.le) hmono
      ((tendsto_add_atTop_iff_nat 1).mp ?_) x
    exact tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (happ n _ (by simp)).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  · exact (hsqrt n _ (ht0 n) (ht1 n)
      (norm_increment_commutator_lt (X := X) hδ hv0 hcomm n) x hx).le
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    refine norm_sqrt_mul_le (ht0 _) (by positivity) ?_
    have hq : ((1 / 2 : ℝ) ^ (m + 1)) ^ 2 = (1 / 4) ^ (m + 1) := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hq]
    exact norm_sub_mul_le_five_mul (happ (m + 1) (z (m + 1)) (by simp)).le
      (happ m (z (m + 1)) (by simp)).le

end TauCeti.StarGrading
