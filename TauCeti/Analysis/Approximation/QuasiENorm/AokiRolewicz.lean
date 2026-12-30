/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Analysis.Approximation.QuasiENorm.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# The Aoki–Rolewicz theorem

Let `N` be a quasi-norm whose quasi-triangle constant satisfies `N.K ≤ 2 ^ (ρ⁻¹ - 1)`, for some
`ρ > 0`. The Aoki–Rolewicz theorem says that `N` is equivalent to a `ρ`-norm: there is a quasi-norm
`N'` with `N' (x + y) ^ ρ ≤ N' x ^ ρ + N' y ^ ρ` and `N' ≤ N ≤ 4 ^ ρ⁻¹ N'`
(`TauCeti.QuasiENorm.exists_isRhoNorm_le_le`). The exponent `ρ = (1 + log₂ K)⁻¹`, for which
`2 ^ (ρ⁻¹ - 1) = K`, is `TauCeti.QuasiENorm.aokiRolewiczExponent`; the constant `4 ^ ρ⁻¹ = 4 K²`
then depends on `K` only (`TauCeti.QuasiENorm.exists_isRhoNorm_aokiRolewiczExponent_le_le`).

The `ρ`-norm is the infimum of `(∑ N (yᵢ) ^ ρ) ^ ρ⁻¹` over all finite decompositions
`x = ∑ yᵢ`; it is at most `N x`, and the `ρ`-triangle inequality holds because decompositions can
be concatenated. The reverse bound rests on a combinatorial lemma of Kalton type
(`List.le_four_mul_sum_of_le_two_mul_max`): `φ = N ^ ρ` satisfies
`φ (a + b) ≤ 2 max (φ a) (φ b)`, and every function `φ ≥ 0` with this property and `φ 0 = 0`
satisfies `φ (∑ yᵢ) ≤ 4 ∑ φ (yᵢ)`. To prove it, the summands are sorted into dyadic levels
`k` with `2 ^ k φ (y) ≤ 4 ∑ φ (yᵢ)` and total weight `∑ 2 ^ (-k) ≤ 1`, and pairs of summands of the
finest level are merged into summands of the next level, until a single level `0` summand is left.

## References

* N. J. Kalton, N. T. Peck and J. W. Roberts, *An F-space sampler*, London Math. Soc. Lecture
  Note Ser. 89, Cambridge University Press, 1984, Theorem 1.3 and its proof.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace List

variable {X : Type*} [AddCommMonoid X]

/-- Sums of consecutive pairs: `[a, b, c, d, e] ↦ [a + b, c + d, e]`. -/
private def pairSums : List X → List X
  | [] => []
  | [a] => [a]
  | a :: b :: l => (a + b) :: pairSums l

private theorem sum_pairSums : ∀ l : List X, (pairSums l).sum = l.sum
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by simp [pairSums, sum_pairSums l, add_assoc]

private theorem length_pairSums : ∀ l : List X, (pairSums l).length = (l.length + 1) / 2
  | [] => by simp [pairSums]
  | [_] => by simp [pairSums]
  | a :: b :: l => by
    simp only [pairSums, length_cons, length_pairSums l]
    omega

private theorem forall_mem_pairSums {P Q : X → Prop} (hP : ∀ a, P a → Q a)
    (hPP : ∀ a b, P a → P b → Q (a + b)) : ∀ l : List X, (∀ a ∈ l, P a) → ∀ z ∈ pairSums l, Q z
  | [], _ => by simp [pairSums]
  | [a], h => by simpa [pairSums] using hP a (h a (by simp))
  | a :: b :: l, h => by
    simp only [pairSums, mem_cons, forall_eq_or_imp]
    exact ⟨hPP a b (h a (by simp)) (h b (by simp)),
      forall_mem_pairSums hP hPP l fun c hc => h c (by simp [hc])⟩

/-- Merging summands of level `L + 1` in pairs gives summands of level `L`: if
`φ (a + b) ≤ 2 max (φ a) (φ b)` and `2 ^ (L + 1) φ (a) ≤ m` for every `a ∈ l`, then
`2 ^ L φ (z) ≤ m` for every `z ∈ pairSums l`. -/
private theorem two_pow_mul_le_of_mem_pairSums {φ : X → ℝ≥0∞}
    (hadd : ∀ a b, φ (a + b) ≤ 2 * max (φ a) (φ b)) {m : ℝ≥0∞} {L : ℕ} {l : List X}
    (hl : ∀ a ∈ l, 2 ^ (L + 1) * φ a ≤ m) : ∀ z ∈ pairSums l, 2 ^ L * φ z ≤ m := by
  refine forall_mem_pairSums (fun a ha => le_trans ?_ ha) (fun a b ha hb => ?_) l hl
  · gcongr
    exacts [one_le_two, L.le_succ]
  · calc 2 ^ L * φ (a + b) ≤ 2 ^ L * (2 * max (φ a) (φ b)) := by gcongr; exact hadd a b
      _ = 2 ^ (L + 1) * max (φ a) (φ b) := by rw [← mul_assoc, ← pow_succ]
      _ ≤ m := by rcases max_choice (φ a) (φ b) with h | h <;> rw [h] <;> assumption

omit [AddCommMonoid X] in
/-- The total weight at scale `L + 1` of summands of level at most `L + 1`, split into those of
level at most `L` and those of level `L + 1`. -/
private theorem sum_map_two_pow_succ_sub (L : ℕ) (l : List (X × ℕ)) (hk : ∀ p ∈ l, p.2 ≤ L + 1) :
    (l.map fun p => 2 ^ (L + 1 - p.2)).sum =
      2 * ((l.filter fun p => p.2 ≤ L).map fun p => 2 ^ (L - p.2)).sum +
        (l.filter fun p => ¬ p.2 ≤ L).length := by
  rw [← sum_map_filter_add_sum_map_filter_not (fun p => p.2 ≤ L), ← sum_map_mul_left]
  congr 1
  · refine congrArg sum (map_congr_left fun p hp => ?_)
    have : p.2 ≤ L := by simpa using (mem_filter.1 hp).2
    rw [show L + 1 - p.2 = L - p.2 + 1 by omega, pow_succ, mul_comm]
  · rw [map_congr_left (g := fun _ => 1) fun p hp => ?_]
    · simp
    have h₁ := hk p (mem_of_mem_filter hp)
    have h₂ : L < p.2 := by simpa using (mem_filter.1 hp).2
    rw [show L + 1 - p.2 = 0 by omega, pow_zero]

/-- The dyadic step of `List.le_four_mul_sum_of_le_two_mul_max`: summands `y` at levels `k ≤ L`
with `2 ^ k φ (y) ≤ m` and total weight `∑ 2 ^ (L - k) ≤ 2 ^ L` have a sum `s` with `φ s ≤ m`. The
induction on `L` merges the summands of level `L` in pairs into summands of level `L - 1`. -/
private theorem le_of_forall_two_pow_mul_le (φ : X → ℝ≥0∞) (h0 : φ 0 = 0)
    (hadd : ∀ a b, φ (a + b) ≤ 2 * max (φ a) (φ b)) (m : ℝ≥0∞) (L : ℕ) :
    ∀ l : List (X × ℕ), (∀ p ∈ l, p.2 ≤ L) → (l.map fun p => 2 ^ (L - p.2)).sum ≤ 2 ^ L →
      (∀ p ∈ l, 2 ^ p.2 * φ p.1 ≤ m) → φ (l.map Prod.fst).sum ≤ m := by
  induction L with
  | zero =>
    intro l hk hw hφ
    have hlen : l.length ≤ 1 := by simpa using hw
    match l, hlen with
    | [], _ => simp [h0]
    | [p], _ =>
      have hp : p.2 = 0 := Nat.le_zero.1 (hk p (by simp))
      simpa [hp] using hφ p (by simp)
  | succ L ih =>
    intro l hk hw hφ
    rw [sum_map_two_pow_succ_sub L l hk, pow_succ] at hw
    -- `lo` keeps the summands of level at most `L`; `hi` collects those of level `L + 1`, which
    -- are merged in pairs into summands of level `L`.
    set lo := l.filter (fun p => p.2 ≤ L)
    set hi := l.filter (fun p => ¬ p.2 ≤ L)
    have hhi : ∀ p ∈ hi, p.2 = L + 1 := fun p hp => by
      have h₁ := hk p (mem_of_mem_filter hp)
      have h₂ : L < p.2 := by simpa using (mem_filter.1 hp).2
      omega
    have hsum : ((lo ++ (pairSums (hi.map Prod.fst)).map fun z => (z, L)).map Prod.fst).sum =
        (l.map Prod.fst).sum := by
      calc _ = (lo.map Prod.fst).sum + (hi.map Prod.fst).sum := by
            rw [map_append, sum_append, map_map]
            simp [Function.comp_def, sum_pairSums]
        _ = (l.map Prod.fst).sum := sum_map_filter_add_sum_map_filter_not _ _ _
    rw [← hsum]
    refine ih _ (fun p hp => ?_) ?_ (fun p hp => ?_)
    · rcases mem_append.1 hp with hp | hp
      · simpa using (mem_filter.1 hp).2
      · obtain ⟨z, -, rfl⟩ := mem_map.1 hp
        exact le_rfl
    · simp only [map_append, sum_append, map_map, Function.comp_def, Nat.sub_self, pow_zero,
        map_const', sum_replicate, smul_eq_mul, mul_one, length_pairSums, length_map]
      omega
    · rcases mem_append.1 hp with hp | hp
      · exact hφ p (mem_of_mem_filter hp)
      obtain ⟨z, hz, rfl⟩ := mem_map.1 hp
      refine two_pow_mul_le_of_mem_pairSums hadd (fun a ha => ?_) z hz
      obtain ⟨p, hp, rfl⟩ := mem_map.1 ha
      simpa [hhi p hp] using hφ p (mem_of_mem_filter hp)

/-- The level of a summand `y`: the largest `k ≤ L` with `2 ^ k φ (y) ≤ m`. -/
private def level (φ : X → ℝ≥0∞) (m : ℝ≥0∞) (L : ℕ) (y : X) : ℕ :=
  Nat.findGreatest (fun k : ℕ => 2 ^ k * φ y ≤ m) L

omit [AddCommMonoid X] in
private theorem level_le (φ : X → ℝ≥0∞) (m : ℝ≥0∞) (L : ℕ) (y : X) : level φ m L y ≤ L :=
  Nat.findGreatest_le L

omit [AddCommMonoid X] in
private theorem two_pow_level_mul_le {φ : X → ℝ≥0∞} {m : ℝ≥0∞} (L : ℕ) {y : X} (h : φ y ≤ m) :
    2 ^ level φ m L y * φ y ≤ m :=
  Nat.findGreatest_spec (P := fun k : ℕ => 2 ^ k * φ y ≤ m) (Nat.zero_le L) (by simpa using h)

omit [AddCommMonoid X] in
/-- The weight `2 ^ (L - k)` of a summand of level `k < L` is at most `2 ^ (L + 1) φ (y) / m`. -/
private theorem two_pow_sub_level_mul_le (φ : X → ℝ≥0∞) (m : ℝ≥0∞) (L : ℕ) (y : X) :
    (2 : ℝ≥0∞) ^ (L - level φ m L y) * m ≤ 2 ^ (L + 1) * φ y + m := by
  rcases (level_le φ m L y).lt_or_eq with hlt | heq
  · have hnot : m < 2 ^ (level φ m L y + 1) * φ y :=
      not_le.1 (Nat.findGreatest_is_greatest (P := fun k : ℕ => 2 ^ k * φ y ≤ m)
        (Nat.lt_succ_self _) hlt)
    calc 2 ^ (L - level φ m L y) * m
        ≤ 2 ^ (L - level φ m L y) * (2 ^ (level φ m L y + 1) * φ y) := by gcongr
      _ = 2 ^ (L + 1) * φ y := by
          rw [← mul_assoc, ← pow_add]
          congr 2
          omega
      _ ≤ _ := le_self_add
  · rw [heq, Nat.sub_self, pow_zero, one_mul]
    exact le_add_self

omit [AddCommMonoid X] in
/-- With `m = 4 ∑ φ (yᵢ)` finite and nonzero and `2 n ≤ 2 ^ L` for the number `n` of summands, the
total weight `∑ 2 ^ (L - kᵢ)` of the levels is at most `2 ^ L`. -/
private theorem sum_two_pow_sub_level_le (φ : X → ℝ≥0∞) (l : List X) (hS0 : (l.map φ).sum ≠ 0)
    (hS : (l.map φ).sum ≠ ∞) {L : ℕ} (hL : 2 * l.length ≤ 2 ^ L) :
    (l.map fun y => 2 ^ (L - level φ (4 * (l.map φ).sum) L y)).sum ≤ 2 ^ L := by
  set S := (l.map φ).sum
  have hm0 : 4 * S ≠ 0 := mul_ne_zero (by norm_num) hS0
  have hmtop : 4 * S ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hS
  have hlen : (l.length : ℝ≥0∞) * (4 * S) ≤ 2 ^ (L + 1) * S := by
    have : ((4 * l.length : ℕ) : ℝ≥0∞) ≤ ((2 ^ (L + 1) : ℕ) : ℝ≥0∞) :=
      Nat.cast_le.2 (by rw [pow_succ]; omega)
    push_cast at this
    calc (l.length : ℝ≥0∞) * (4 * S) = 4 * l.length * S := by ring
      _ ≤ 2 ^ (L + 1) * S := by gcongr
  rw [← Nat.cast_le (α := ℝ≥0∞), ← ENNReal.mul_le_mul_iff_left hm0 hmtop, Nat.cast_list_sum,
    map_map]
  simp only [Function.comp_def, Nat.cast_pow, Nat.cast_ofNat]
  calc (l.map fun y => (2 : ℝ≥0∞) ^ (L - level φ (4 * S) L y)).sum * (4 * S)
      = (l.map fun y => 2 ^ (L - level φ (4 * S) L y) * (4 * S)).sum :=
        (sum_map_mul_right ..).symm
    _ ≤ (l.map fun y => 2 ^ (L + 1) * φ y + 4 * S).sum :=
        sum_le_sum fun y _ => two_pow_sub_level_mul_le φ _ L y
    _ = 2 ^ (L + 1) * S + l.length * (4 * S) := by
        rw [sum_map_add, sum_map_mul_left, map_const', sum_replicate, nsmul_eq_mul]
    _ ≤ 2 ^ (L + 1) * S + 2 ^ (L + 1) * S := add_le_add le_rfl hlen
    _ = 2 ^ L * (4 * S) := by ring

/-- **A summation lemma for quasi-norms.** If `φ ≥ 0` vanishes at `0` and satisfies
`φ (a + b) ≤ 2 max (φ a) (φ b)`, then `φ (∑ yᵢ) ≤ 4 ∑ φ (yᵢ)` for every finite list of summands.
For a quasi-norm `N` with constant `K ≤ 2 ^ (ρ⁻¹ - 1)` this applies to `φ = N ^ ρ`, and it is the
key step of the Aoki–Rolewicz theorem `TauCeti.QuasiENorm.exists_isRhoNorm_le_le`. -/
theorem le_four_mul_sum_of_le_two_mul_max (φ : X → ℝ≥0∞) (h0 : φ 0 = 0)
    (hadd : ∀ a b, φ (a + b) ≤ 2 * max (φ a) (φ b)) (l : List X) :
    φ l.sum ≤ 4 * (l.map φ).sum := by
  set S := (l.map φ).sum
  rcases eq_or_ne S ∞ with hS | hS
  · simp [hS]
  set L := l.length + 1
  have hL : 2 * l.length ≤ 2 ^ L := by
    have := l.length.lt_two_pow_self
    rw [pow_succ]
    omega
  have hle : ∀ y ∈ l, φ y ≤ S := fun y hy => le_sum_of_mem (mem_map_of_mem hy)
  rcases eq_or_ne S 0 with hS0 | hS0
  · -- All summands have `φ = 0`: put them all at the finest level `L`.
    have hzero : ∀ y ∈ l, φ y = 0 := fun y hy => nonpos_iff_eq_zero.1 (hS0 ▸ hle y hy)
    have := le_of_forall_two_pow_mul_le φ h0 hadd 0 L (l.map fun y => (y, L)) (by simp)
      (by simp only [map_map, Function.comp_def, Nat.sub_self, pow_zero, map_const',
        sum_replicate, smul_eq_mul, mul_one]; omega)
      (by simpa using fun y hy => hzero y hy)
    calc φ l.sum ≤ 0 := by simpa [Function.comp_def] using this
      _ ≤ 4 * S := by positivity
  -- Put each summand at its level, the largest `k ≤ L` with `2 ^ k φ (y) ≤ 4 S`.
  have hk : ∀ y ∈ l, 2 ^ level φ (4 * S) L y * φ y ≤ 4 * S := fun y hy =>
    two_pow_level_mul_le L ((hle y hy).trans (le_mul_of_one_le_left' (by norm_num)))
  have := le_of_forall_two_pow_mul_le φ h0 hadd (4 * S) L
    (l.map fun y => (y, level φ (4 * S) L y)) (by simpa using fun y _ => level_le φ _ L y)
    (by simpa [Function.comp_def] using sum_two_pow_sub_level_le φ l hS0 hS hL)
    (by simpa using hk)
  simpa [Function.comp_def] using this

end List

namespace TauCeti.QuasiENorm

variable {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] (N : QuasiENorm 𝕜 X)
  {ρ : ℝ}

/-- If `N.K ≤ 2 ^ (ρ⁻¹ - 1)`, then `N ^ ρ` satisfies `N (x + y) ^ ρ ≤ 2 max (N x ^ ρ) (N y ^ ρ)`. -/
private theorem rpow_add_le_two_mul_max (hρ : 0 < ρ) (hK : (N.K : ℝ≥0∞) ≤ 2 ^ (ρ⁻¹ - 1))
    (x y : X) : N (x + y) ^ ρ ≤ 2 * max (N x ^ ρ) (N y ^ ρ) := by
  have h2 : (2 * (N.K : ℝ≥0∞)) ^ ρ ≤ 2 := by
    calc (2 * (N.K : ℝ≥0∞)) ^ ρ ≤ ((2 : ℝ≥0∞) ^ (1 : ℝ) * 2 ^ (ρ⁻¹ - 1)) ^ ρ := by
          rw [ENNReal.rpow_one]
          gcongr
      _ = 2 := by
          rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, add_sub_cancel,
            ENNReal.rpow_inv_rpow hρ.ne']
  calc N (x + y) ^ ρ ≤ (N.K * (N x + N y)) ^ ρ := ENNReal.rpow_le_rpow (N.add_le x y) hρ.le
    _ ≤ (N.K * (2 * max (N x) (N y))) ^ ρ := by
        gcongr
        rw [two_mul]
        exact add_le_add (le_max_left _ _) (le_max_right _ _)
    _ = (2 * N.K) ^ ρ * max (N x) (N y) ^ ρ := by
        rw [← mul_assoc, mul_comm (N.K : ℝ≥0∞) 2, ENNReal.mul_rpow_of_nonneg _ _ hρ.le]
    _ ≤ 2 * max (N x ^ ρ) (N y ^ ρ) := by
        rw [ENNReal.max_rpow hρ.le]
        gcongr

/-- The infimum of `∑ N (yᵢ) ^ ρ` over all finite decompositions `x = ∑ yᵢ`. -/
private def rpowDecompInf (ρ : ℝ) (x : X) : ℝ≥0∞ :=
  ⨅ l : {l : List X // l.sum = x}, (l.val.map fun y => N y ^ ρ).sum

private theorem rpowDecompInf_le (ρ : ℝ) (l : List X) :
    N.rpowDecompInf ρ l.sum ≤ (l.map fun y => N y ^ ρ).sum :=
  iInf_le (fun l' : {l' : List X // l'.sum = l.sum} => (l'.val.map fun y => N y ^ ρ).sum) ⟨l, rfl⟩

private theorem rpowDecompInf_add_le (ρ : ℝ) (x y : X) :
    N.rpowDecompInf ρ (x + y) ≤ N.rpowDecompInf ρ x + N.rpowDecompInf ρ y :=
  ENNReal.le_iInf_add_iInf fun l₁ l₂ => by
    have := N.rpowDecompInf_le ρ (l₁.val ++ l₂.val)
    rwa [List.sum_append, l₁.property, l₂.property, List.map_append, List.sum_append] at this

private theorem rpowDecompInf_smul_le (hρ : 0 < ρ) (c : 𝕜) (x : X) :
    N.rpowDecompInf ρ (c • x) ≤ ‖c‖ₑ ^ ρ * N.rpowDecompInf ρ x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa [ENNReal.zero_rpow_of_pos hρ] using N.rpowDecompInf_le ρ []
  rw [rpowDecompInf, rpowDecompInf, ENNReal.mul_iInf_of_ne (by simpa [hρ] using hc)
    (ENNReal.rpow_ne_top_of_nonneg hρ.le eNorm_ne_top)]
  refine le_iInf fun l => ?_
  have := N.rpowDecompInf_le ρ (l.val.map (c • ·))
  rw [← List.smul_sum, l.property] at this
  refine this.trans_eq ?_
  rw [List.map_map, ← List.sum_map_mul_left]
  simp [Function.comp_def, ENNReal.mul_rpow_of_nonneg _ _ hρ.le]

private theorem rpowDecompInf_smul (hρ : 0 < ρ) (c : 𝕜) (x : X) :
    N.rpowDecompInf ρ (c • x) = ‖c‖ₑ ^ ρ * N.rpowDecompInf ρ x := by
  refine le_antisymm (N.rpowDecompInf_smul_le hρ c x) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp [ENNReal.zero_rpow_of_pos hρ]
  have h := N.rpowDecompInf_smul_le hρ c⁻¹ (c • x)
  rw [inv_smul_smul₀ hc] at h
  calc ‖c‖ₑ ^ ρ * N.rpowDecompInf ρ x
      ≤ ‖c‖ₑ ^ ρ * (‖c⁻¹‖ₑ ^ ρ * N.rpowDecompInf ρ (c • x)) := by gcongr
    _ = N.rpowDecompInf ρ (c • x) := by
        rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hρ.le, ← eNorm_mul, mul_inv_cancel₀ hc,
          eNorm_one, ENNReal.one_rpow, one_mul]

/-- The `ρ`-norm `x ↦ (inf {∑ N (yᵢ) ^ ρ : x = ∑ yᵢ}) ^ ρ⁻¹` of the Aoki–Rolewicz theorem. -/
private def rhoNormOf (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) : QuasiENorm 𝕜 X :=
  ofRpowAddLe (fun x => N.rpowDecompInf ρ x ^ ρ⁻¹) hρ₀ hρ₁
    (fun c x => by
      rw [N.rpowDecompInf_smul hρ₀, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hρ₀.le),
        ENNReal.rpow_rpow_inv hρ₀.ne'])
    (fun x y => by
      simp only [ENNReal.rpow_inv_rpow hρ₀.ne']
      exact N.rpowDecompInf_add_le ρ x y)

/-- An exponent `ρ` with `N.K ≤ 2 ^ (ρ⁻¹ - 1)` satisfies `1 ≤ ρ⁻¹`, that is `0 < ρ ≤ 1`, since
`N.K ≥ 1`. -/
theorem one_le_inv_of_K_le (hK : (N.K : ℝ≥0∞) ≤ 2 ^ (ρ⁻¹ - 1)) : 1 ≤ ρ⁻¹ := by
  by_contra! h
  have h₁ : (2 : ℝ≥0∞) ^ (ρ⁻¹ - 1) < 1 :=
    ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.2 h)
  exact (hK.trans_lt h₁).not_ge (by exact_mod_cast N.one_le_K)

/-- **Aoki–Rolewicz theorem.** A quasi-norm `N` with `N.K ≤ 2 ^ (ρ⁻¹ - 1)` is equivalent to a
`ρ`-norm `N'`: `N' ≤ N ≤ 4 ^ ρ⁻¹ N'`. Since `N.K ≥ 1`, the hypothesis forces `0 < ρ ≤ 1`. -/
theorem exists_isRhoNorm_le_le (hK : (N.K : ℝ≥0∞) ≤ 2 ^ (ρ⁻¹ - 1)) :
    ∃ N' : QuasiENorm 𝕜 X, N'.IsRhoNorm ρ ∧ (∀ x, N' x ≤ N x) ∧ ∀ x, N x ≤ 4 ^ ρ⁻¹ * N' x := by
  have hinv : 1 ≤ ρ⁻¹ := N.one_le_inv_of_K_le hK
  have hρ : 0 < ρ := inv_pos.1 (zero_lt_one.trans_le hinv)
  have hρ₁ : ρ ≤ 1 := (one_le_inv₀ hρ).1 hinv
  refine ⟨N.rhoNormOf hρ hρ₁, isRhoNorm_ofRpowAddLe _ hρ hρ₁ _ _, fun x => ?_, fun x => ?_⟩
  · simp only [rhoNormOf, coe_ofRpowAddLe]
    calc N.rpowDecompInf ρ x ^ ρ⁻¹ ≤ (N x ^ ρ) ^ ρ⁻¹ := by
          gcongr
          simpa using N.rpowDecompInf_le ρ [x]
      _ = N x := ENNReal.rpow_rpow_inv hρ.ne' _
  · simp only [rhoNormOf, coe_ofRpowAddLe]
    have h : N x ^ ρ ≤ 4 * N.rpowDecompInf ρ x := by
      rw [rpowDecompInf, ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num)]
      refine le_iInf fun ⟨l, hl⟩ => ?_
      subst hl
      exact List.le_four_mul_sum_of_le_two_mul_max (fun y => N y ^ ρ)
        (by simp [ENNReal.zero_rpow_of_pos hρ]) (N.rpow_add_le_two_mul_max hρ hK) l
    calc N x = (N x ^ ρ) ^ ρ⁻¹ := (ENNReal.rpow_rpow_inv hρ.ne' _).symm
      _ ≤ (4 * N.rpowDecompInf ρ x) ^ ρ⁻¹ := by gcongr
      _ = 4 ^ ρ⁻¹ * N.rpowDecompInf ρ x ^ ρ⁻¹ :=
        ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hρ.le)

/-- The **Aoki–Rolewicz exponent** `ρ = (1 + log₂ K)⁻¹` of a quasi-norm with quasi-triangle
constant `K`, the exponent with `2 ^ (ρ⁻¹ - 1) = K`
(`TauCeti.QuasiENorm.two_rpow_inv_aokiRolewiczExponent_sub_one`). -/
def aokiRolewiczExponent : ℝ :=
  (1 + Real.logb 2 N.K)⁻¹

theorem aokiRolewiczExponent_def : N.aokiRolewiczExponent = (1 + Real.logb 2 N.K)⁻¹ :=
  (rfl)

theorem inv_aokiRolewiczExponent : N.aokiRolewiczExponent⁻¹ = 1 + Real.logb 2 N.K := by
  rw [aokiRolewiczExponent_def, inv_inv]

private theorem logb_K_nonneg : 0 ≤ Real.logb 2 N.K :=
  Real.logb_nonneg one_lt_two (by exact_mod_cast N.one_le_K)

theorem aokiRolewiczExponent_pos : 0 < N.aokiRolewiczExponent :=
  inv_pos.2 (by linarith [N.logb_K_nonneg])

theorem aokiRolewiczExponent_le_one : N.aokiRolewiczExponent ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [N.logb_K_nonneg])

theorem two_rpow_inv_aokiRolewiczExponent_sub_one :
    (2 : ℝ≥0∞) ^ (N.aokiRolewiczExponent⁻¹ - 1) = N.K := by
  rw [inv_aokiRolewiczExponent, add_sub_cancel_left, ← ENNReal.ofReal_ofNat 2,
    ENNReal.ofReal_rpow_of_pos two_pos, Real.rpow_logb two_pos (by norm_num)
      (by exact_mod_cast N.K_pos), ENNReal.ofReal_coe_nnreal]

/-- **Aoki–Rolewicz theorem** with the exponent `ρ = (1 + log₂ K)⁻¹`: every quasi-norm `N` is
equivalent to a `ρ`-norm `N'`, with `N' ≤ N ≤ 4 ^ ρ⁻¹ N'`, where `4 ^ ρ⁻¹ = 4 K²` depends on the
quasi-triangle constant `K` of `N` only. -/
theorem exists_isRhoNorm_aokiRolewiczExponent_le_le :
    ∃ N' : QuasiENorm 𝕜 X, N'.IsRhoNorm N.aokiRolewiczExponent ∧ (∀ x, N' x ≤ N x) ∧
      ∀ x, N x ≤ 4 ^ N.aokiRolewiczExponent⁻¹ * N' x :=
  N.exists_isRhoNorm_le_le N.two_rpow_inv_aokiRolewiczExponent_sub_one.ge

end TauCeti.QuasiENorm
