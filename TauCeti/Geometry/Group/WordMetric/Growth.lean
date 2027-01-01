/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Subadditive
public import Mathlib.Geometry.Group.WordMetric
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Order
import TauCeti.Algebra.Group.Pointwise.Set.Pow
import TauCeti.Analysis.SpecialFunctions.Log.Limits
import TauCeti.Analysis.SpecificLimits.Basic
import TauCeti.Data.Int.Interval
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
* `Group.Generators.setOf_wordLength_le_eq_pow`: `B(n)` is the `n`-th power of the set consisting
  of `1`, the generators and their inverses.
* `Group.Generators.growth_add_le_mul`: `|B(m + n)| ≤ |B(m)| |B(n)|`.
* `Group.Generators.tendsto_log_growth_div`: `log |B(n)| / n` tends to the growth exponent.
* `Group.Generators.exists_log_growth_le_mul_add`: for every `ε > 0` there is `C` with
  `log |B(n)| ≤ (v + ε) n + C` for every `n`.
* `Group.Generators.growthExponent_le_log_of_growth_le`: if `|B(n)| ≤ C (n + 1)ᵈ rⁿ` for every `n`,
  then `v ≤ log r`; in particular `v = 0` for polynomial growth
  (`Group.Generators.growthExponent_eq_zero_of_growth_le`).
* `Group.Generators.exp_growthExponent_pow_le_growth`: over a finite family, `(eᵛ)ⁿ ≤ |B(n)|` for
  every `n`. So a positive growth exponent means exponential growth.
* `Group.Generators.card_pow_le_growth_mul_of_freeMonoid_lift_injective` and
  `Group.Generators.growthExponent_pos_of_freeMonoid_lift_injective`: `d` elements of length at
  most `ℓ` that freely generate a submonoid give `dⁿ ≤ |B(ℓ n)|`. So a group with a free submonoid
  of rank at least two has positive growth exponent for every finite generating family.
* `Group.Generators.growth_le_two_mul_add_one_pow_card` and
  `Group.Generators.growthExponent_eq_zero`: a commutative group with a generating family of `d`
  elements has `|B(n)| ≤ (2n + 1)ᵈ`, so its growth exponent is `0`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §14.1, Theorem 14.9 and its proof, p. 475.
-/

public section

open Filter Topology
open scoped Pointwise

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

/-- The ball of radius `n` is the `n`-th power of the set consisting of `1`, the generators and
their inverses. -/
@[to_additive /-- The ball of radius `n` is the `n`-fold sum of the set consisting of `0`, the
generators and their negatives. -/]
theorem setOf_wordLength_le_eq_pow (n : ℕ) :
    {g : G | P.wordLength g ≤ n} = insert 1 (Set.range P.val ∪ (Set.range P.val)⁻¹) ^ n := by
  refine Set.Subset.antisymm ?_ fun g hg ↦ ?_
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Set.image2_mul]
      refine (P.setOf_wordLength_le_add_subset_image2_mul n 1).trans
        (Set.image2_subset ih fun g hg ↦ ?_)
      obtain ⟨l, hl, rfl⟩ := (P.wordLength_le_iff g).1 hg
      match l with
      | [] => simp
      | [(i, true)] => simp [wordProd_singleton]
      | [(i, false)] => simp [wordProd_singleton]
      | _ :: _ :: _ => simp at hl
  · refine (Set.le_nsmul_of_mem_pow P.wordLength_one P.wordLength_mul_le (δ := 1) ?_ n
      hg).trans_eq (by simp)
    rintro _ (rfl | ⟨i, rfl⟩ | hg)
    · simp
    · exact P.wordLength_val_le_one i
    · obtain ⟨i, hi⟩ := Set.mem_inv.1 hg
      rw [← P.wordLength_inv, ← hi]
      exact P.wordLength_val_le_one i

/-- Two families give the same word length exactly when adjoining the identity and all
inverse letters gives the same set. Indeed, this set is the unit ball and determines every
ball by taking powers. -/
@[to_additive
/-- Two additive families give the same word length exactly when adjoining zero and all
negatives gives the same set. -/]
theorem wordLength_eq_iff {κ : Type*} (Q : Group.Generators G κ) :
    P.wordLength = Q.wordLength ↔
      insert 1 (Set.range P.val ∪ (Set.range P.val)⁻¹) =
        insert 1 (Set.range Q.val ∪ (Set.range Q.val)⁻¹) := by
  constructor
  · intro h
    simpa only [h, Q.setOf_wordLength_le_eq_pow, pow_one] using
      (P.setOf_wordLength_le_eq_pow 1).symm
  · intro h
    funext g
    apply eq_of_forall_ge_iff
    intro n
    change g ∈ {x | P.wordLength x ≤ n} ↔ g ∈ {x | Q.wordLength x ≤ n}
    rw [P.setOf_wordLength_le_eq_pow, Q.setOf_wordLength_le_eq_pow, h]

/-- Adding the identity to a generating family leaves all word lengths unchanged. -/
@[to_additive
/-- Adding zero to an additive generating family leaves all word lengths unchanged. -/]
theorem wordLength_eq_of_range_eq_insert_one {κ : Type*} (Q : Group.Generators G κ)
    (h : Set.range Q.val = insert 1 (Set.range P.val)) : Q.wordLength = P.wordLength := by
  rw [Q.wordLength_eq_iff, h, Set.inv_insert, inv_one]
  ext g
  simp only [Set.mem_insert_iff, Set.mem_union]
  tauto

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

/-- Over a finite family the ball of radius `n` has at least `(eᵛ)ⁿ` elements, where `v` is the
growth exponent. -/
@[to_additive exp_growthExponent_pow_le_growth /-- Over a finite family the ball of radius `n` has
at least `(eᵛ)ⁿ` elements, where `v` is the growth exponent. -/]
theorem exp_growthExponent_pow_le_growth [Finite ι] (n : ℕ) :
    Real.exp P.growthExponent ^ n ≤ P.growth n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [← Real.exp_natCast_mul, ← Real.le_log_iff_exp_le (Nat.cast_pos.2 (P.one_le_growth n)),
    ← le_div_iff₀' (by positivity)]
  exact P.growthExponent_le_div hn

section FreeSubmonoid

variable {κ : Type*} {f : κ → G}

/-- If `d` elements of word length at most `ℓ` freely generate a submonoid, then the ball of radius
`ℓ n` has at least `dⁿ` elements, the products of `n` of them. -/
@[to_additive card_pow_le_growth_mul_of_freeAddMonoid_lift_injective
/-- If `d` elements of word length at most `ℓ` freely generate an additive submonoid, then the ball
of radius `ℓ n` has at least `dⁿ` elements, the sums of `n` of them. -/]
theorem card_pow_le_growth_mul_of_freeMonoid_lift_injective [Finite ι]
    (hf : Function.Injective (FreeMonoid.lift f)) {ℓ : ℕ} (hℓ : ∀ k, P.wordLength (f k) ≤ ℓ)
    (n : ℕ) : Nat.card κ ^ n ≤ P.growth (ℓ * n) := by
  rcases finite_or_infinite κ with _ | _
  swap
  · rw [Nat.card_eq_zero_of_infinite]
    exact (zero_pow_le_one n).trans (P.one_le_growth _)
  let w (v : Fin n → κ) : G := FreeMonoid.lift f (FreeMonoid.ofList (List.ofFn v))
  have hw : Function.Injective w :=
    hf.comp ((Function.LeftInverse.injective FreeMonoid.toList_ofList).comp List.ofFn_injective)
  have hcard : Nat.card κ ^ n = (Set.range w).ncard := by
    rw [Set.ncard_range_of_injective hw, Nat.card_fun, Nat.card_fin]
  rw [growth_def, hcard]
  refine Set.ncard_le_ncard (Set.range_subset_iff.2 fun v ↦ ?_) (P.finite_setOf_wordLength_le _)
  simpa [w, FreeMonoid.lift_ofList] using
    P.wordLength_prod_le (M := ℓ) (l := (List.ofFn v).map f) (by simp [hℓ])

/-- **A free submonoid forces exponential growth**: if at least two elements of the group freely
generate a submonoid, then the growth exponent of every finite generating family is positive. -/
@[to_additive
/-- **A free additive submonoid forces exponential growth**: if at least two elements of the
additive group freely generate an additive submonoid, then the growth exponent of every finite
generating family is positive. -/]
theorem growthExponent_pos_of_freeMonoid_lift_injective [Finite ι] [Nontrivial κ]
    (hf : Function.Injective (FreeMonoid.lift f)) : 0 < P.growthExponent := by
  -- Two of the generators suffice.
  obtain ⟨i, j, hij⟩ := exists_pair_ne κ
  let s : Set κ := {i, j}
  have hcard : Nat.card s = 2 := (Nat.card_coe_set_eq s).trans (Set.ncard_pair hij)
  let e : s → κ := Subtype.val
  have hfe : Function.Injective (FreeMonoid.lift (f ∘ e)) := by
    have : FreeMonoid.lift (f ∘ e) = (FreeMonoid.lift f).comp (FreeMonoid.map e) :=
      FreeMonoid.hom_eq fun _ ↦ by simp
    rw [this]
    refine hf.comp fun v w h ↦ FreeMonoid.ext (Subtype.val_injective.list_map ?_)
    rw [← FreeMonoid.toList_map, ← FreeMonoid.toList_map, h]
  obtain ⟨ℓ, hℓ0, hℓ⟩ : ∃ ℓ : ℕ, 0 < ℓ ∧ ∀ k, P.wordLength ((f ∘ e) k) ≤ ℓ :=
    ⟨_, Nat.succ_pos _, fun k ↦ (Finite.le_ciSup (fun k ↦ P.wordLength ((f ∘ e) k)) k).trans
      (Nat.le_succ _)⟩
  -- Along the multiples of `ℓ`, `log |B(ℓ n)| / (ℓ n)` is at least `log 2 / ℓ`.
  refine (div_pos (Real.log_pos one_lt_two) (Nat.cast_pos.2 hℓ0)).trans_le <|
    ge_of_tendsto (P.tendsto_log_growth_div.comp (tendsto_id.const_mul_atTop' hℓ0)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hle := P.card_pow_le_growth_mul_of_freeMonoid_lift_injective hfe hℓ n
  rw [hcard] at hle
  have hlog : n * Real.log 2 ≤ Real.log (P.growth (ℓ * n)) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hle)
  simp only [Function.comp_apply, id_eq, Nat.cast_mul]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg' (α := ℝ) ℓ)]

end FreeSubmonoid

/-- For every `ε > 0` the logarithm of the growth function is at most `(v + ε) n` up to an
additive constant, where `v` is the growth exponent. -/
@[to_additive exists_log_growth_le_mul_add /-- For every `ε > 0` the logarithm of the growth
function is at most `(v + ε) n` up to an additive constant, where `v` is the growth exponent. -/]
theorem exists_log_growth_le_mul_add {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ n : ℕ, Real.log (P.growth n) ≤ (P.growthExponent + ε) * n + C :=
  TauCeti.exists_le_mul_add_of_tendsto_div P.tendsto_log_growth_div (lt_add_of_pos_right _ hε)

/-- If the growth function is at most `C (n + 1)ᵈ rⁿ`, with `r ≥ 1`, then the growth exponent is at
most `log r`. -/
@[to_additive /-- If the growth function is at most `C (n + 1)ᵈ rⁿ`, with `r ≥ 1`, then the growth
exponent is at most `log r`. -/]
theorem growthExponent_le_log_of_growth_le {C r : ℝ} {d : ℕ} (hr : 1 ≤ r)
    (h : ∀ n : ℕ, (P.growth n : ℝ) ≤ C * (n + 1) ^ d * r ^ n) :
    P.growthExponent ≤ Real.log r := by
  have hC : 1 ≤ C := by simpa using h 0
  -- `log (n + 1) / n → 0`, so the logarithm of the bound divided by `n` tends to `log r`.
  have hlog : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) :=
    Real.tendsto_log_add_one_div_atTop.comp tendsto_natCast_atTop_atTop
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

/-- **Growth of a commutative group is polynomial**: for a finite family of `d` generators the ball
of radius `n` has at most `(2n + 1)ᵈ` elements, one for each choice of exponents between `-n`
and `n`. -/
@[to_additive growth_le_two_mul_add_one_pow_card
/-- **Growth of a commutative additive group is polynomial**: for a finite family of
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
    obtain ⟨c, hc, hprod⟩ := Q.exists_prod_zpow_eq_wordProd l
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨c, Fintype.mem_piFinset.2 fun i ↦ ?_, hprod⟩)
    exact Finset.mem_Icc.2 (abs_le.1 ((hc i).trans (by exact_mod_cast hl)))
  calc Q.growth n ≤ (box.image fun c ↦ ∏ i, Q.val i ^ c i).card := by
        rw [growth_def, ← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ ≤ box.card := Finset.card_image_le
    _ = (2 * n + 1) ^ Nat.card ι := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Int.card_Icc_neg_natCast_natCast, Nat.card_eq_fintype_card]

/-- **A finitely generated commutative group has growth exponent zero.** -/
@[to_additive (attr := simp) /-- **A finitely generated commutative additive group has growth
exponent zero.** -/]
theorem growthExponent_eq_zero [Finite ι] : Q.growthExponent = 0 := by
  refine Q.growthExponent_eq_zero_of_growth_le (C := 2 ^ Nat.card ι) (d := Nat.card ι) fun n ↦ ?_
  rw [← mul_pow]
  calc (Q.growth n : ℝ) ≤ (2 * n + 1) ^ Nat.card ι := by
        exact_mod_cast Q.growth_le_two_mul_add_one_pow_card n
    _ ≤ (2 * (n + 1)) ^ Nat.card ι := by gcongr; linarith

end CommGroup

end Group.Generators
