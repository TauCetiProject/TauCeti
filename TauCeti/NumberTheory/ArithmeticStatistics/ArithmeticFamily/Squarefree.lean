/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.NumberTheory.ArithmeticStatistics.ArithmeticFamily.Density
import TauCeti.NumberTheory.Explicit.MultiplicativeFunctions.Squarefree.ResidueClass

/-!
# The positive squarefree integers and their classes modulo eight

Over `ℚ` the square classes are represented by the squarefree integers, the class of `n` having
height `|n|` (`TauCeti.SquareClassGroup.height_squareClass_intCast`). The quadratic twists
`E⁽ⁿ⁾` of an elliptic curve by positive squarefree `n`, ordered by `n`, are therefore counted by
the positive squarefree integers `P` inside the natural numbers ordered by size
(`TauCeti.SquarefreeFamily.natFamily`). Burungale and Tian single out the subfamily `S ⊆ P` of
`n ≡ 1, 2, 3 (mod 8)`: these are the `n` for which the twist of `y² = x³ - x` by `n` has root
number `+1`, and they prove that a subset of `S` of density one has analytic rank zero.

This file proves that `S` is half of `P`. Each of the six classes `1, 2, 3, 5, 6, 7` modulo `8`
contains `X / π² + O(√X)` squarefree `n ≤ X`, while `P` contains `6 X / π² + O(√X)` of them
(the classes `0` and `4` contain no squarefree integer). For the odd classes this is the count of
squarefree integers in a coprime residue class modulo `8`; a squarefree `n ≡ 2` or `6 (mod 8)` is
`2 m` with `m` squarefree and `m ≡ 1` or `3 (mod 4)`. So each class has relative density `1 / 6`
in `P`, and `S` has relative density `1 / 2`. A subset of density one in `S` therefore has density
one half in `P`: this is how a density-one statement about `S` becomes a statement about half of
all positive squarefree integers.

## Main definitions

* `TauCeti.SquarefreeFamily.natFamily`: the natural numbers ordered by size.
* `TauCeti.SquarefreeFamily.posSquarefree`: the positive squarefree integers `P`.
* `TauCeti.SquarefreeFamily.evenParityClasses`: the squarefree `n ≡ 1, 2, 3 (mod 8)`.

## Main results

* `TauCeti.SquarefreeFamily.abs_count_posSquarefree_sub_le`,
  `TauCeti.SquarefreeFamily.abs_count_modEq_eight_inter_posSquarefree_sub_le`: the counts of `P`
  and of its classes modulo `8`, with error at most `2√X + 5/3`.
* `TauCeti.SquarefreeFamily.hasDensity_modEq_eight`: each class `r` modulo `8` with `4 ∤ r` has
  relative density `1 / 6` in `P`.
* `TauCeti.SquarefreeFamily.hasDensity_evenParityClasses`: `S` has relative density `1 / 2`
  in `P`, and so does its complement
  (`TauCeti.SquarefreeFamily.hasDensity_posSquarefree_sdiff_evenParityClasses`).
* `TauCeti.SquarefreeFamily.hasDensity_inter_evenParityClasses_of_hasDensity_one`: a subset of
  density one in `S` has density `1 / 2` in `P`.

## References

* A. Burungale, Y. Tian, *A rank zero p-converse to a theorem of Gross–Zagier, Kolyvagin and
  Rubin*, Ann. of Math. 203 (2026), abstract, Theorem 1.2 and footnote 2.
-/

public section

open Filter Topology Real
open scoped Finset

namespace TauCeti.SquarefreeFamily

open ArithmeticFamily

/-! ### The natural numbers ordered by size -/

/-- The natural numbers ordered by size, as an arithmetic family. -/
noncomputable def natFamily : ArithmeticFamily ℕ :=
  ofNat fun n ↦ n

/-- The height of `n` in `natFamily` is `n`. -/
@[simp]
theorem height_natFamily (n : ℕ) : natFamily.height n = n :=
  height_ofNat _ n

/-- The members of `{n | p n}` counted by `natFamily` at the cutoff `X` are the `n` with
`1 ≤ n ≤ ⌊X⌋₊` and `p n`, provided `p 0` fails. -/
theorem count_natFamily_setOf {p : ℕ → Prop} [DecidablePred p] (h0 : ¬p 0) (X : ℝ) :
    natFamily.count {n | p n} X = #{n ∈ Finset.Icc 1 ⌊X⌋₊ | p n} := by
  rw [count_eq_ncard, ← Set.ncard_coe_finset]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, height_natFamily, Finset.coe_filter, Finset.mem_Icc,
    Nat.one_le_iff_ne_zero]
  refine ⟨fun ⟨hp, hn⟩ ↦ ?_, fun ⟨⟨hn0, hn⟩, hp⟩ ↦ ⟨hp, (Nat.le_floor_iff' hn0).1 hn⟩⟩
  have hn0 : n ≠ 0 := by rintro rfl; exact h0 hp
  exact ⟨⟨hn0, (Nat.le_floor_iff' hn0).2 hn⟩, hp⟩

/-! ### The positive squarefree integers and Burungale–Tian's family -/

/-- The positive squarefree integers `P`. The condition `0 < n` is automatic, since `0` is not
squarefree (`TauCeti.SquarefreeFamily.pos_of_mem_posSquarefree`). -/
def posSquarefree : Set ℕ :=
  {n | Squarefree n}

/-- The squarefree `n` with `n ≡ 1, 2` or `3 (mod 8)`: Burungale and Tian's family `S`. -/
def evenParityClasses : Set ℕ :=
  {n | Squarefree n ∧ (n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3)}

variable {n : ℕ}

/-- `P` as a set comprehension. -/
theorem posSquarefree_def : posSquarefree = {n | Squarefree n} :=
  (rfl)

/-- Membership in `P` is squarefreeness. -/
@[simp]
theorem mem_posSquarefree : n ∈ posSquarefree ↔ Squarefree n :=
  .rfl

/-- Membership in `S` is squarefreeness with residue `1`, `2` or `3` modulo `8`. -/
@[simp]
theorem mem_evenParityClasses :
    n ∈ evenParityClasses ↔ Squarefree n ∧ (n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) :=
  .rfl

/-- Burungale and Tian's family `S` lies in `P`. -/
theorem evenParityClasses_subset_posSquarefree : evenParityClasses ⊆ posSquarefree :=
  fun _ h ↦ h.1

/-- The members of `P` are positive. -/
theorem pos_of_mem_posSquarefree (h : n ∈ posSquarefree) : 0 < n :=
  Nat.pos_of_ne_zero (mem_posSquarefree.1 h).ne_zero

/-- No positive squarefree integer is divisible by `4`; in particular none is `≡ 0` or
`4 (mod 8)`. -/
theorem mod_four_ne_zero_of_mem_posSquarefree (h : n ∈ posSquarefree) : n % 4 ≠ 0 := fun h4 ↦
  Nat.prime_two.not_isUnit (mem_posSquarefree.1 h 2 (Nat.dvd_of_mod_eq_zero h4))

/-- There are infinitely many positive squarefree integers. -/
theorem posSquarefree_infinite : posSquarefree.Infinite :=
  Nat.infinite_setOfPred_prime.mono fun _ hp ↦ mem_posSquarefree.2 (Nat.Prime.prime hp).squarefree

/-! ### Counting the squarefree integers in the classes modulo eight -/

/-- The positive squarefree integers up to `X` number `6 X / π² + O(√X)`. -/
theorem abs_count_posSquarefree_sub_le {X : ℝ} (hX : 0 ≤ X) :
    |(natFamily.count posSquarefree X : ℝ) - 6 / π ^ 2 * X| ≤ 2 * √X + 5 / 3 := by
  have h := abs_squarefreeRemainder_le hX
  rw [squarefreeRemainder_def, squarefreeCount_eq_card, ← count_natFamily_setOf
    not_squarefree_zero] at h
  rw [posSquarefree_def]
  convert h using 3
  ring

/-- The squarefree members of a residue class, as a set comprehension to which
`TauCeti.SquarefreeFamily.count_natFamily_setOf` applies. -/
private theorem modEq_inter_posSquarefree_eq (q r : ℕ) :
    {n | n ≡ r [MOD q]} ∩ posSquarefree = {n | Squarefree n ∧ n ≡ r [MOD q]} := by
  ext n
  simp [and_comm]

/-- The odd classes modulo `8` are coprime to `8`, and so contain `X / π² + O(√X)` squarefree
integers up to `X`. -/
private theorem abs_count_modEq_eight_sub_le_of_odd {r : ℕ} (hr : r % 2 = 1) {X : ℝ}
    (hX : 0 ≤ X) :
    |(natFamily.count ({n | n ≡ r [MOD 8]} ∩ posSquarefree) X : ℝ) - X / π ^ 2| ≤
      2 * √X + 5 / 3 := by
  have hcop : r.Coprime 8 := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
    have : r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7 := by omega
    rcases this with h | h | h | h <;> simp [h]
  have h := abs_card_squarefree_modEq_sub_le hcop hX
  have hpf : Nat.primeFactors 8 = {2} := Nat.primeFactors_prime_pow (k := 3) (by norm_num)
    Nat.prime_two
  have hmain : (6 / π ^ 2 / ((8 : ℕ) : ℝ) * ∏ p ∈ Nat.primeFactors 8, (1 - 1 / (p : ℝ) ^ 2)⁻¹) *
      X = X / π ^ 2 := by
    rw [hpf, Finset.prod_singleton]
    field_simp
    norm_num
  rw [hmain] at h
  rwa [modEq_inter_posSquarefree_eq, count_natFamily_setOf (fun h ↦ not_squarefree_zero h.1)]

/-- A squarefree `n ≡ r (mod 8)` with `r ≡ 2 (mod 4)` is `2 m` with `m` squarefree and
`m ≡ r / 2 (mod 4)`, so the class of `r` up to `X` is counted by the class of `r / 2` modulo `4`
up to `X / 2`. -/
private theorem count_modEq_eight_eq_count_modEq_four {r : ℕ} (hr : r % 4 = 2) (X : ℝ) :
    natFamily.count ({n | n ≡ r [MOD 8]} ∩ posSquarefree) X =
      natFamily.count ({m | m ≡ r / 2 [MOD 4]} ∩ posSquarefree) (X / 2) := by
  rw [count_eq_ncard, count_eq_ncard, eq_comm,
    ← Set.ncard_image_of_injective _ (mul_right_injective₀ (two_ne_zero (α := ℕ)))]
  congr 1
  ext n
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_posSquarefree,
    height_natFamily, Nat.ModEq]
  constructor
  · rintro ⟨m, ⟨⟨hm, hsq⟩, hle⟩, rfl⟩
    have hodd : Odd m := Nat.odd_iff.2 (by omega)
    refine ⟨⟨by omega, Nat.squarefree_mul_iff.2 ⟨Nat.coprime_two_left.2 hodd,
      Nat.squarefree_two, hsq⟩⟩, ?_⟩
    push_cast
    linarith
  · rintro ⟨⟨hn, hsq⟩, hle⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    refine ⟨m, ⟨⟨by omega, (Nat.squarefree_mul_iff.1 hsq).2.2⟩, ?_⟩, rfl⟩
    push_cast at hle
    linarith

/-- The classes `r ≡ 2 (mod 4)` modulo `8` contain `X / π² + O(√X)` squarefree integers up to
`X`, through the classes of `r / 2` modulo `4` up to `X / 2`. -/
private theorem abs_count_modEq_eight_sub_le_of_mod_four_eq_two {r : ℕ} (hr : r % 4 = 2)
    {X : ℝ} (hX : 0 ≤ X) :
    |(natFamily.count ({n | n ≡ r [MOD 8]} ∩ posSquarefree) X : ℝ) - X / π ^ 2| ≤
      2 * √X + 5 / 3 := by
  have hX2 : 0 ≤ X / 2 := by positivity
  have hcop : (r / 2).Coprime 4 := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
    have : r / 2 % 4 = 1 ∨ r / 2 % 4 = 3 := by omega
    rcases this with h | h <;> simp [h]
  have h := abs_card_squarefree_modEq_sub_le hcop hX2
  have hpf : Nat.primeFactors 4 = {2} := Nat.primeFactors_prime_pow (k := 2) (by norm_num)
    Nat.prime_two
  have hmain : (6 / π ^ 2 / ((4 : ℕ) : ℝ) * ∏ p ∈ Nat.primeFactors 4, (1 - 1 / (p : ℝ) ^ 2)⁻¹) *
      (X / 2) = X / π ^ 2 := by
    rw [hpf, Finset.prod_singleton]
    field_simp
    norm_num
    ring
  rw [hmain] at h
  rw [count_modEq_eight_eq_count_modEq_four hr, modEq_inter_posSquarefree_eq,
    count_natFamily_setOf (fun h ↦ not_squarefree_zero h.1)]
  refine h.trans ?_
  gcongr
  linarith

/-- **Squarefree integers in the classes modulo `8`.** For `r` not divisible by `4`, the
squarefree `n ≤ X` with `n ≡ r (mod 8)` number `X / π² + O(√X)`, with error at most
`2√X + 5/3`. -/
theorem abs_count_modEq_eight_inter_posSquarefree_sub_le {r : ℕ} (hr : r % 4 ≠ 0) {X : ℝ}
    (hX : 0 ≤ X) :
    |(natFamily.count ({n | n ≡ r [MOD 8]} ∩ posSquarefree) X : ℝ) - X / π ^ 2| ≤
      2 * √X + 5 / 3 := by
  rcases Nat.mod_two_eq_zero_or_one r with h | h
  · exact abs_count_modEq_eight_sub_le_of_mod_four_eq_two (by omega) hX
  · exact abs_count_modEq_eight_sub_le_of_odd h hX

/-! ### Relative densities -/

/-- A function within `2√X + 5/3` of `c X` is asymptotic to `c X`. -/
private theorem tendsto_div_of_abs_sub_le {f : ℝ → ℝ} {c : ℝ}
    (h : ∀ X, 0 ≤ X → |f X - c * X| ≤ 2 * √X + 5 / 3) :
    Tendsto (fun X ↦ f X / X) atTop (𝓝 c) := by
  have he : Tendsto (fun X : ℝ ↦ 2 * (√X)⁻¹ + 5 / 3 * X⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).const_mul 2).add
      (tendsto_inv_atTop_zero.const_mul (5 / 3 : ℝ))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ he
  filter_upwards [eventually_gt_atTop 0] with X hX
  rw [Real.norm_eq_abs, show f X / X - c = (f X - c * X) / X by field_simp, abs_div,
    abs_of_pos hX, div_le_iff₀ hX]
  calc |f X - c * X| ≤ 2 * √X + 5 / 3 := h X hX.le
    _ = (2 * (√X)⁻¹ + 5 / 3 * X⁻¹) * X := by
      field_simp
      linear_combination 6 * mul_self_sqrt hX.le

/-- The positive squarefree integers have asymptotic density `6 / π²` in the natural
numbers. -/
theorem tendsto_count_posSquarefree_div :
    Tendsto (fun X ↦ (natFamily.count posSquarefree X : ℝ) / X) atTop (𝓝 (6 / π ^ 2)) :=
  tendsto_div_of_abs_sub_le fun _ hX ↦ abs_count_posSquarefree_sub_le hX

/-- For `r` not divisible by `4`, the squarefree `n ≡ r (mod 8)` have asymptotic density
`1 / π²` in the natural numbers. -/
theorem tendsto_count_modEq_eight_inter_posSquarefree_div {r : ℕ} (hr : r % 4 ≠ 0) :
    Tendsto (fun X ↦ (natFamily.count ({n | n ≡ r [MOD 8]} ∩ posSquarefree) X : ℝ) / X) atTop
      (𝓝 (1 / π ^ 2)) :=
  tendsto_div_of_abs_sub_le fun _ hX ↦ by
    simpa [div_eq_inv_mul] using abs_count_modEq_eight_inter_posSquarefree_sub_le hr hX

/-- **The six squarefree classes modulo `8` have equal density.** For `r` not divisible by `4`,
the class of `r` modulo `8` has relative density `1 / 6` in the positive squarefree integers.
(The classes `0` and `4` contain no squarefree integer.) -/
theorem hasDensity_modEq_eight {r : ℕ} (hr : r % 4 ≠ 0) :
    natFamily.HasDensity {n | n ≡ r [MOD 8]} posSquarefree (1 / 6) := by
  have h := hasDensity_of_tendsto_count_div (tendsto_count_modEq_eight_inter_posSquarefree_div hr)
    tendsto_count_posSquarefree_div (by positivity)
  convert h using 1
  field_simp

/-- **The even parity classes have half density.** Burungale and Tian's family of squarefree
`n ≡ 1, 2, 3 (mod 8)` has relative density `1 / 2` in the positive squarefree integers. -/
theorem hasDensity_evenParityClasses :
    natFamily.HasDensity evenParityClasses posSquarefree (1 / 2) := by
  have hdisj {a b : ℕ} (hab : a % 8 ≠ b % 8) :
      Disjoint {n : ℕ | n ≡ a [MOD 8]} {n | n ≡ b [MOD 8]} :=
    Set.disjoint_left.2 fun n ha hb ↦ hab (ha.symm.trans hb)
  have h := ((hasDensity_modEq_eight (r := 1) (by norm_num)).union (hdisj (by norm_num))
    (hasDensity_modEq_eight (r := 2) (by norm_num))).union
    (Set.disjoint_union_left.2 ⟨hdisj (by norm_num), hdisj (by norm_num)⟩)
    (hasDensity_modEq_eight (r := 3) (by norm_num))
  norm_num at h
  refine (hasDensity_congr fun n hn ↦ ?_).2 h
  simp only [mem_posSquarefree] at hn
  simp only [mem_evenParityClasses, hn, true_and, Set.mem_union, Set.mem_ofPred_eq, Nat.ModEq]
  omega

/-- The complementary classes `n ≡ 5, 6, 7 (mod 8)` also make up half of the positive squarefree
integers. -/
theorem hasDensity_posSquarefree_sdiff_evenParityClasses :
    natFamily.HasDensity (posSquarefree \ evenParityClasses) posSquarefree (1 / 2) := by
  have h := hasDensity_evenParityClasses.sdiff posSquarefree_infinite.nonempty
  norm_num at h
  exact h

/-- **Density one in the even parity classes is half of all squarefree integers.** If `A` has
relative density one in the squarefree `n ≡ 1, 2, 3 (mod 8)`, then its members in that family
have relative density `1 / 2` in the positive squarefree integers. For `A` contained in the
family, `A` itself has relative density `1 / 2`. -/
theorem hasDensity_inter_evenParityClasses_of_hasDensity_one {A : Set ℕ}
    (h : natFamily.HasDensity A evenParityClasses 1) :
    natFamily.HasDensity (A ∩ evenParityClasses) posSquarefree (1 / 2) := by
  simpa using h.mul evenParityClasses_subset_posSquarefree hasDensity_evenParityClasses

end TauCeti.SquarefreeFamily
