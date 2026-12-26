/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Subadditive
public import Mathlib.Geometry.Group.WordMetric
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Geometry.Group.WordMetric.Basic

/-!
# Volume growth of a generating family

For a generating family `P` of a group `G`, the ball of radius `n` for the word length is
`B(n) = {g | |g| ≤ n}`. Its cardinality `P.growth n` is the *growth function* of `P`, and the
*volume growth exponent* is `v = inf_{n ≥ 1} log |B(n)| / n`. For a finite family every ball is
finite; over an infinite family a ball may be infinite, and then its cardinality is the junk
value `0` of `Set.ncard` (and `Real.log 0 = 0`).

A word of length at most `m + n` splits into a prefix of length at most `m` and a suffix of
length at most `n`, so `B(m + n) ⊆ B(m) B(n)` and the growth function is submultiplicative. By
Fekete's lemma, `log |B(n)| / n` converges to `v`. The exponent `v` measures the exponential
rate of growth of the group: it is `log (2k - 1)` for a free basis of rank `k ≥ 1` and `0` for
groups of polynomial growth, in particular for finitely generated commutative groups. Through the
limit, every `log |B(n)|` is at most `(v + ε) n` up to an additive constant, which is what bounds
the entropy of a measure on `G` by its mean word length
(`Group.Generators.exists_countablePartitionEntropy_le_mul_lintegral_wordLength_add`).

## Main definitions and results

* `Group.Generators.growth`: the growth function `n ↦ |B(n)|`.
* `Group.Generators.growthExponent`: the volume growth exponent `inf_{n ≥ 1} log |B(n)| / n`.
* `Group.Generators.growth_zero` and `Group.Generators.growth_mono`: `|B(0)| = 1`, and over a
  finite family `n ↦ |B(n)|` is monotone.
* `Group.Generators.growth_add_le_mul`: `|B(m + n)| ≤ |B(m)| |B(n)|`.
* `Group.Generators.tendsto_log_growth_div`: `log |B(n)| / n` tends to the growth exponent.
* `Group.Generators.exists_log_growth_le_mul_add`: for every `ε > 0` there is `C` with
  `log |B(n)| ≤ (v + ε) n + C` for every `n`.
* `Group.Generators.growthExponent_le_log_of_growth_le`: if `|B(n)| ≤ C (n + 1)ᵈ rⁿ` for every `n`,
  then `v ≤ log r`; in particular `v = 0` for polynomial growth
  (`Group.Generators.growthExponent_eq_zero_of_growth_le`).
* `Group.Generators.growth_le_two_mul_add_one_pow_card` and
  `Group.Generators.growthExponent_eq_zero`: a commutative group with a generating family of `d`
  elements has `|B(n)| ≤ (2n + 1)ᵈ`, so its growth exponent is `0`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §14.1, Theorem 14.9 and its proof, p. 475.
-/

public section

open Filter Topology

namespace Group.Generators

variable {G ι : Type*} [Group G] (P : Group.Generators G ι)

/-- The **growth function** of a generating family: the number of elements of word length at most
`n`. A ball that is infinite, which can only happen over an infinite family, has the junk value
`0` of `Set.ncard`. -/
@[to_additive /-- The **growth function** of an additive generating family: the number of
elements of word length at most `n`. A ball that is infinite, which can only happen over an
infinite family, has the junk value `0` of `Set.ncard`. -/]
noncomputable def growth (n : ℕ) : ℕ :=
  {g : G | P.wordLength g ≤ n}.ncard

@[to_additive]
theorem growth_def (n : ℕ) : P.growth n = {g : G | P.wordLength g ≤ n}.ncard :=
  (rfl)

/-- The ball of radius `0` is `{1}`, so it has one element. -/
@[to_additive (attr := simp) /-- The ball of radius `0` is `{0}`, so it has one element. -/]
theorem growth_zero : P.growth 0 = 1 := by
  simp [growth_def]

/-- Over a finite family every ball contains the identity and is finite, so it has at least one
element. -/
@[to_additive one_le_growth /-- Over a finite family every ball contains the identity and is
finite, so it has at least one element. -/]
theorem one_le_growth [Finite ι] (n : ℕ) : 1 ≤ P.growth n :=
  (Set.ncard_pos (P.finite_setOf_wordLength_le n)).2 ⟨1, by simp⟩

/-- Over a finite family the growth function is monotone. Finiteness of the family is needed:
over an infinite family a ball may be infinite and then has the junk cardinality `0`. -/
@[to_additive /-- Over a finite family the growth function is monotone. Finiteness of the family
is needed: over an infinite family a ball may be infinite and then has the junk cardinality
`0`. -/]
theorem growth_mono [Finite ι] : Monotone P.growth := fun _ n hmn ↦
  Set.ncard_le_ncard (fun _ (hg : _ ≤ _) ↦ hg.trans hmn) (P.finite_setOf_wordLength_le n)

/-- The ball of radius `m + n` is contained in the set of products of an element of the ball of
radius `m` with an element of the ball of radius `n`. -/
@[to_additive /-- The ball of radius `m + n` is contained in the set of sums of an element of the
ball of radius `m` with an element of the ball of radius `n`. -/]
theorem setOf_wordLength_le_add_subset_image2_mul (m n : ℕ) :
    {g : G | P.wordLength g ≤ m + n} ⊆
      Set.image2 (· * ·) {g : G | P.wordLength g ≤ m} {g : G | P.wordLength g ≤ n} := by
  intro g hg
  obtain ⟨l, hl, rfl⟩ := (P.wordLength_le_iff g).1 hg
  refine ⟨P.wordProd (l.take m), ?_, P.wordProd (l.drop m), ?_, ?_⟩
  · exact (P.wordLength_le_iff _).2 ⟨l.take m, by simp, rfl⟩
  · exact (P.wordLength_le_iff _).2 ⟨l.drop m, by simp; omega, rfl⟩
  · simp only [← wordProd_append, List.take_append_drop]

/-- **Submultiplicativity of the growth function**: `|B(m + n)| ≤ |B(m)| |B(n)|`. -/
@[to_additive growth_add_le_mul /-- **Submultiplicativity of the growth function**:
`|B(m + n)| ≤ |B(m)| |B(n)|`. -/]
theorem growth_add_le_mul (m n : ℕ) : P.growth (m + n) ≤ P.growth m * P.growth n := by
  by_cases hfin : {g : G | P.wordLength g ≤ m + n}.Finite
  · have hsub : ∀ k ≤ m + n, {g : G | P.wordLength g ≤ k}.Finite := fun k hk ↦
      hfin.subset fun g (hg : P.wordLength g ≤ k) ↦ hg.trans hk
    have hm := hsub m (Nat.le_add_right m n)
    have hn := hsub n (Nat.le_add_left n m)
    exact (Set.ncard_le_ncard (P.setOf_wordLength_le_add_subset_image2_mul m n)
      (hm.image2 _ hn)).trans (Set.ncard_image2_le hm hn)
  · rw [growth_def, Set.Infinite.ncard hfin]
    exact Nat.zero_le _

/-- The logarithm of the growth function is subadditive. -/
@[to_additive /-- The logarithm of the growth function is subadditive. -/]
theorem subadditive_log_growth : Subadditive fun n ↦ Real.log (P.growth n) := by
  intro m n
  dsimp only
  rcases Nat.eq_zero_or_pos (P.growth (m + n)) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  · have hmn := P.growth_add_le_mul m n
    have hm : P.growth m ≠ 0 := fun h0 ↦ by simp [h0] at hmn; omega
    have hn : P.growth n ≠ 0 := fun h0 ↦ by simp [h0] at hmn; omega
    rw [← Real.log_mul (Nat.cast_ne_zero.2 hm) (Nat.cast_ne_zero.2 hn), ← Nat.cast_mul]
    exact Real.log_le_log (Nat.cast_pos.2 h) (Nat.cast_le.2 hmn)

/-- The **volume growth exponent** `v = inf_{n ≥ 1} log |B(n)| / n` of a generating family, the
limit of `log |B(n)| / n` (`Group.Generators.tendsto_log_growth_div`). -/
@[to_additive /-- The **volume growth exponent** `v = inf_{n ≥ 1} log |B(n)| / n` of an additive
generating family, the limit of `log |B(n)| / n`
(`AddGroup.Generators.tendsto_log_growth_div`). -/]
noncomputable def growthExponent : ℝ :=
  ⨅ n : ℕ, Real.log (P.growth (n + 1)) / (n + 1)

@[to_additive]
theorem growthExponent_def :
    P.growthExponent = ⨅ n : ℕ, Real.log (P.growth (n + 1)) / (n + 1) :=
  (rfl)

@[to_additive bddBelow_range_log_growth_div]
private theorem bddBelow_range_log_growth_div :
    BddBelow (Set.range fun n : ℕ ↦ Real.log (P.growth n) / n) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (Real.log_natCast_nonneg _) n.cast_nonneg⟩

/-- The growth exponent is nonnegative. -/
@[to_additive /-- The growth exponent is nonnegative. -/]
theorem growthExponent_nonneg : 0 ≤ P.growthExponent :=
  le_ciInf fun _ ↦ div_nonneg (Real.log_natCast_nonneg _) (by positivity)

/-- The growth exponent is at most `log |B(n)| / n` for every `n ≥ 1`. -/
@[to_additive growthExponent_le_div /-- The growth exponent is at most `log |B(n)| / n` for every
`n ≥ 1`. -/]
theorem growthExponent_le_div {n : ℕ} (hn : n ≠ 0) :
    P.growthExponent ≤ Real.log (P.growth n) / n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.cast_succ]
  exact ciInf_le ⟨0, by
    rintro _ ⟨k, rfl⟩; exact div_nonneg (Real.log_natCast_nonneg _) (by positivity)⟩ m

/-- A real number is at most the growth exponent exactly when it is at most `log |B(n)| / n` for
every `n ≥ 1`. -/
@[to_additive /-- A real number is at most the growth exponent exactly when it is at most
`log |B(n)| / n` for every `n ≥ 1`. -/]
theorem le_growthExponent_iff {c : ℝ} :
    c ≤ P.growthExponent ↔ ∀ n : ℕ, n ≠ 0 → c ≤ Real.log (P.growth n) / n :=
  ⟨fun h _ hn ↦ h.trans (P.growthExponent_le_div hn),
    fun h ↦ le_ciInf fun n ↦ by simpa only [Nat.cast_succ] using h (n + 1) n.succ_ne_zero⟩

/-- **The volume growth exponent is a limit**: `log |B(n)| / n` tends to
`v = inf_{n ≥ 1} log |B(n)| / n`. -/
@[to_additive tendsto_log_growth_div /-- **The volume growth exponent is a limit**:
`log |B(n)| / n` tends to `v = inf_{n ≥ 1} log |B(n)| / n`. -/]
theorem tendsto_log_growth_div :
    Tendsto (fun n : ℕ ↦ Real.log (P.growth n) / n) atTop (𝓝 P.growthExponent) := by
  -- Fekete's lemma gives a limit, which is the infimum over `n ≥ 1`.
  have hu := P.subadditive_log_growth
  have hbdd := P.bddBelow_range_log_growth_div
  have hlim := hu.tendsto_lim hbdd
  convert hlim using 2
  refine le_antisymm (ge_of_tendsto hlim ?_) (le_ciInf fun n ↦ ?_)
  · filter_upwards [eventually_ne_atTop 0] with n hn
    exact P.growthExponent_le_div hn
  · simpa only [Nat.cast_succ] using hu.lim_le_div hbdd n.succ_ne_zero

/-- For every `ε > 0` the logarithm of the growth function is at most `(v + ε) n` up to an
additive constant, where `v` is the growth exponent. -/
@[to_additive exists_log_growth_le_mul_add /-- For every `ε > 0` the logarithm of the growth
function is at most `(v + ε) n` up to an additive constant, where `v` is the growth exponent. -/]
theorem exists_log_growth_le_mul_add {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ n : ℕ, Real.log (P.growth n) ≤ (P.growthExponent + ε) * n + C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 <| (P.tendsto_log_growth_div.eventually
    (gt_mem_nhds (lt_add_of_pos_right P.growthExponent hε))).and (eventually_gt_atTop 0)
  refine ⟨∑ k ∈ Finset.range N, Real.log (P.growth k), fun n ↦ ?_⟩
  have hsum : 0 ≤ ∑ k ∈ Finset.range N, Real.log (P.growth k) :=
    Finset.sum_nonneg fun k _ ↦ Real.log_natCast_nonneg _
  have hv : 0 ≤ (P.growthExponent + ε) * n :=
    mul_nonneg (add_nonneg P.growthExponent_nonneg hε.le) n.cast_nonneg
  rcases lt_or_ge n N with hn | hn
  · exact (Finset.single_le_sum (fun k _ ↦ Real.log_natCast_nonneg (P.growth k))
      (Finset.mem_range.2 hn)).trans (le_add_of_nonneg_left hv)
  · obtain ⟨hlt, hpos⟩ := hN n hn
    have hpos' : (0 : ℝ) < n := Nat.cast_pos.2 hpos
    rw [div_lt_iff₀ hpos'] at hlt
    linarith

/-- If the growth function is at most `C (n + 1)ᵈ rⁿ`, with `r ≥ 1`, then the growth exponent is at
most `log r`. -/
@[to_additive /-- If the growth function is at most `C (n + 1)ᵈ rⁿ`, with `r ≥ 1`, then the growth
exponent is at most `log r`. -/]
theorem growthExponent_le_log_of_growth_le {C r : ℝ} {d : ℕ} (hr : 1 ≤ r)
    (h : ∀ n : ℕ, (P.growth n : ℝ) ≤ C * (n + 1) ^ d * r ^ n) :
    P.growthExponent ≤ Real.log r := by
  have hC : 1 ≤ C := by simpa using h 0
  -- `log (n + 1) / n → 0`, so the logarithm of the bound divided by `n` tends to `log r`.
  have hlog : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n : ℕ ↦ Real.log C / n + d * (Real.log ((n : ℝ) + 1) / n) + Real.log r)
      atTop (𝓝 (Real.log r)) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (Real.log C)).add
      (hlog.const_mul (d : ℝ))).add_const (Real.log r)
  refine le_of_tendsto_of_tendsto P.tendsto_log_growth_div hlim ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hbound : Real.log (P.growth n) ≤ Real.log (C * (n + 1) ^ d * r ^ n) := by
    rcases (P.growth n).eq_zero_or_pos with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC
        (one_le_pow₀ (by linarith))) (one_le_pow₀ hr))
    · exact Real.log_le_log (Nat.cast_pos.2 h0) (h n)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at hbound
  calc Real.log (P.growth n) / n
      ≤ (Real.log C + d * Real.log (n + 1) + n * Real.log r) / n := by gcongr
    _ = Real.log C / n + d * (Real.log (n + 1) / n) + Real.log r := by field_simp

/-- **Polynomial growth has growth exponent zero**: if the growth function is at most
`C (n + 1)ᵈ`, then the growth exponent is `0`. -/
@[to_additive /-- **Polynomial growth has growth exponent zero**: if the growth function is at most
`C (n + 1)ᵈ`, then the growth exponent is `0`. -/]
theorem growthExponent_eq_zero_of_growth_le {C : ℝ} {d : ℕ}
    (h : ∀ n : ℕ, (P.growth n : ℝ) ≤ C * (n + 1) ^ d) : P.growthExponent = 0 :=
  (by simpa using P.growthExponent_le_log_of_growth_le (d := d) le_rfl (by simpa using h) :
    P.growthExponent ≤ 0).antisymm P.growthExponent_nonneg

section CommGroup

variable {A : Type*} [CommGroup A] (Q : Group.Generators A ι)

/-- In a commutative group, the product of a word of length `m` over a finite family is a product
of powers of the generators with exponents of absolute value at most `m`. -/
@[to_additive]
private theorem exists_wordProd_eq_prod_zpow [Fintype ι] (l : List (ι × Bool)) :
    ∃ c : ι → ℤ, (∀ i, |c i| ≤ l.length) ∧ ∏ i, Q.val i ^ c i = Q.wordProd l := by
  classical
  induction l with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons x l ih =>
    obtain ⟨c, hc, hl⟩ := ih
    obtain ⟨i, b⟩ := x
    refine ⟨fun j ↦ Pi.single (M := fun _ ↦ ℤ) i (cond b 1 (-1)) j + c j, fun j ↦ ?_, ?_⟩
    · have hsingle : |Pi.single (M := fun _ ↦ ℤ) i (cond b 1 (-1)) j| ≤ 1 := by
        rcases eq_or_ne j i with rfl | hj
        · cases b <;> simp
        · simp [hj]
      have := (abs_add_le _ _).trans (add_le_add hsingle (hc j))
      simpa [add_comm] using this
    · simp only [zpow_add, Finset.prod_mul_distrib, hl, wordProd_cons]
      congr 1
      rw [Fintype.prod_eq_single i fun j hj ↦ by simp [hj]]
      cases b <;> simp

/-- **Growth of a commutative group is polynomial**: for a finite family of `d` generators the ball
of radius `n` has at most `(2n + 1)ᵈ` elements, one for each choice of exponents between `-n`
and `n`. -/
@[to_additive /-- **Growth of a commutative additive group is polynomial**: for a finite family of
`d` generators the ball of radius `n` has at most `(2n + 1)ᵈ` elements, one for each choice of
coefficients between `-n` and `n`. -/]
theorem growth_le_two_mul_add_one_pow_card [Finite ι] (n : ℕ) :
    Q.growth n ≤ (2 * n + 1) ^ Nat.card ι := by
  classical
  have := Fintype.ofFinite ι
  set box : Finset (ι → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-n : ℤ) n
  have hsub : {g : A | Q.wordLength g ≤ n} ⊆
      (box.image fun c ↦ ∏ i, Q.val i ^ c i : Finset A) := by
    intro g hg
    obtain ⟨l, hl, rfl⟩ := (Q.wordLength_le_iff g).1 hg
    obtain ⟨c, hc, hprod⟩ := Q.exists_wordProd_eq_prod_zpow l
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨c, Fintype.mem_piFinset.2 fun i ↦ ?_, hprod⟩)
    exact Finset.mem_Icc.2 (abs_le.1 ((hc i).trans (by exact_mod_cast hl)))
  calc Q.growth n ≤ (box.image fun c ↦ ∏ i, Q.val i ^ c i).card := by
        rw [growth_def, ← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ ≤ box.card := Finset.card_image_le
    _ = (2 * n + 1) ^ Nat.card ι := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc,
          Nat.card_eq_fintype_card]
        congr 1
        omega

/-- **A finitely generated commutative group has growth exponent zero.** -/
@[to_additive /-- **A finitely generated commutative additive group has growth exponent
zero.** -/]
theorem growthExponent_eq_zero [Finite ι] : Q.growthExponent = 0 := by
  refine Q.growthExponent_eq_zero_of_growth_le (C := 2 ^ Nat.card ι) (d := Nat.card ι) fun n ↦ ?_
  rw [← mul_pow]
  calc (Q.growth n : ℝ) ≤ (2 * n + 1) ^ Nat.card ι := by
        exact_mod_cast Q.growth_le_two_mul_add_one_pow_card n
    _ ≤ (2 * (n + 1)) ^ Nat.card ι := by gcongr; linarith

end CommGroup

end Group.Generators
