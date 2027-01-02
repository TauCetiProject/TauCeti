/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.PrimeCounting
public import TauCeti.NumberTheory.Mertens.Basic

/-!
# Euler-product sieve dimension

A density `g : ℕ → ℝ` on a set `P` of natural numbers has *Euler-product sieve dimension* `κ`
with constant `K` if
`∏_{p ∈ P prime, w ≤ p < z} (1 - g(p))⁻¹ ≤ K (log z / log w) ^ κ` for all reals `2 ≤ w ≤ z`.
This is the dimension hypothesis of Brun's sieve and of the beta sieve: it controls how much the
main term `∏ (1 - g(p))` of a sieve can change when the sifting range is cut down from `[2, z)`
to `[2, w)`. For the sieve of an interval of integers `g(p) = 1 / p`, and the condition holds
with `κ = 1` by Mertens' theorem.

In the formulas of this file, an index `p ∈ P prime, w ≤ p < z` means the primes `p` with
`w ≤ p < z` in `P`: the products run over
`(Nat.primesBelow ⌈z⌉₊).filter (fun p ↦ p ∈ P ∧ w ≤ p)`, so the endpoint `w` is included and
`z` is excluded, and composite members of `P` play no role.

The predicate records only the displayed inequality. In a sieve the densities satisfy
`0 ≤ g(p) < 1`; that is a separate hypothesis wherever it is used, and it is not implied by the
predicate (a factor with `g(p) = 1` is `0⁻¹ = 0`).

## Main definitions

* `TauCeti.HasProductSieveDimension P g κ K`: the bound
  `∏_{p ∈ P prime, w ≤ p < z} (1 - g(p))⁻¹ ≤ K (log z / log w) ^ κ` for all reals `2 ≤ w ≤ z`.

## Main results

* `TauCeti.hasProductSieveDimension_primeFactors_iff`: on the prime factors of `n`, the predicate
  is the bound over the prime factors `p` of `n` with `w ≤ p < z`. With `n = s.prodPrimes` and
  `g = s.nu` it is the dimension hypothesis of a Mathlib `BoundingSieve` `s`.
* `TauCeti.HasProductSieveDimension.one_le`: the constant is at least `1`, from the empty interval
  `w = z = 2`.
* `TauCeti.HasProductSieveDimension.mono_const`, `TauCeti.HasProductSieveDimension.mono_dim`:
  monotonicity in the constant and the dimension.
* `TauCeti.HasProductSieveDimension.subset`: passing to a subset of `P`, when the densities of
  the removed primes lie in `[0, 1)`.
* `TauCeti.HasProductSieveDimension.dim_nonneg`: for densities in `[0, 1)` the dimension is
  nonnegative.
* `TauCeti.hasProductSieveDimension_zero_iff`: the zero density has dimension `κ` with constant
  `K` exactly when `0 ≤ κ` and `1 ≤ K`.
* `TauCeti.hasProductSieveDimension_inv_of_sum_le`: a harmonic interval bound gives the same
  dimension for the density `1 / p`.
* `TauCeti.exists_hasProductSieveDimension_inv`: the density `1 / p` has dimension one on every
  set of primes, with one constant for all of them.

## References

* K. S. Kedlaya, *Notes on analytic number theory*, Chapter 12, §12.3, display (12.3.1).
-/

public section

open Finset

namespace TauCeti

variable {P Q : Set ℕ} {g : ℕ → ℝ} {κ κ' K K' w z : ℝ}

open Classical in
/-- A density `g` on a set `P` of naturals has Euler-product sieve dimension `κ` with constant `K`
if `∏ (1 - g(p))⁻¹ ≤ K (log z / log w) ^ κ` for all reals `2 ≤ w ≤ z`, the product being over
the primes `p` in `P` with `w ≤ p < z`. No sign condition on `g`, `κ` or `K` is part of the
predicate. -/
def HasProductSieveDimension (P : Set ℕ) (g : ℕ → ℝ) (κ K : ℝ) : Prop :=
  ∀ w z : ℝ, 2 ≤ w → w ≤ z →
    ∏ p ∈ (Nat.primesBelow ⌈z⌉₊).filter (fun p ↦ p ∈ P ∧ w ≤ p), (1 - g p)⁻¹ ≤
      K * (Real.log z / Real.log w) ^ κ

open Classical in
/-- The defining property of `TauCeti.HasProductSieveDimension`. -/
theorem hasProductSieveDimension_def :
    HasProductSieveDimension P g κ K ↔ ∀ w z : ℝ, 2 ≤ w → w ≤ z →
      ∏ p ∈ (Nat.primesBelow ⌈z⌉₊).filter (fun p ↦ p ∈ P ∧ w ≤ p), (1 - g p)⁻¹ ≤
        K * (Real.log z / Real.log w) ^ κ :=
  Iff.rfl

open Classical in
/-- The bound of an Euler-product sieve dimension on an interval `[w, z)` with `2 ≤ w ≤ z`. -/
theorem HasProductSieveDimension.prod_le (h : HasProductSieveDimension P g κ K) (hw : 2 ≤ w)
    (hwz : w ≤ z) :
    ∏ p ∈ (Nat.primesBelow ⌈z⌉₊).filter (fun p ↦ p ∈ P ∧ w ≤ p), (1 - g p)⁻¹ ≤
      K * (Real.log z / Real.log w) ^ κ :=
  h w z hw hwz

/-- On the prime factors of a natural number `n`, an Euler-product sieve dimension is the bound
over the prime factors `p` of `n` with `w ≤ p < z`. For a Mathlib `BoundingSieve` `s`, the
specialization `n = s.prodPrimes`, `g = s.nu` is the dimension hypothesis of Brun's sieve. -/
theorem hasProductSieveDimension_primeFactors_iff {n : ℕ} :
    HasProductSieveDimension {p | p ∈ n.primeFactors} g κ K ↔ ∀ w z : ℝ, 2 ≤ w → w ≤ z →
      ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ w ≤ p ∧ (p : ℝ) < z), (1 - g p)⁻¹ ≤
        K * (Real.log z / Real.log w) ^ κ := by
  rw [hasProductSieveDimension_def]
  refine forall₄_congr fun w z _ _ ↦ iff_of_eq <| congrArg (· ≤ _) <| prod_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [mem_filter, Nat.mem_primesBelow, Nat.lt_ceil, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨hpz, _⟩, hpn, hwp⟩ ↦ ⟨hpn, hwp, hpz⟩,
    fun ⟨hpn, hwp, hpz⟩ ↦ ⟨⟨hpz, Nat.prime_of_mem_primeFactors hpn⟩, hpn, hwp⟩⟩

/-- For `2 ≤ w ≤ z` the logarithmic ratio `log z / log w` is at least one. -/
private theorem one_le_log_div_log (hw : 2 ≤ w) (hwz : w ≤ z) :
    1 ≤ Real.log z / Real.log w :=
  (one_le_div (Real.log_pos (by linarith))).2 (Real.log_le_log (by linarith) hwz)

/-- A factor `(1 - a)⁻¹` with `0 ≤ a < 1` is at least one. -/
private theorem one_le_inv_one_sub {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) : 1 ≤ (1 - a)⁻¹ :=
  (one_le_inv₀ (sub_pos.2 h1)).2 (sub_le_self 1 h0)

/-- The constant of an Euler-product sieve dimension is at least one: on the empty interval
`[2, 2)` the product is one and so is the logarithmic ratio. -/
theorem HasProductSieveDimension.one_le (h : HasProductSieveDimension P g κ K) : 1 ≤ K := by
  have h2 := h.prod_le le_rfl le_rfl
  have hceil : ⌈(2 : ℝ)⌉₊ = 2 := by exact_mod_cast Nat.ceil_natCast 2
  simpa [hceil, (Real.log_pos one_lt_two).ne'] using h2

/-- The constant of an Euler-product sieve dimension can be increased. -/
theorem HasProductSieveDimension.mono_const (h : HasProductSieveDimension P g κ K)
    (hK : K ≤ K') : HasProductSieveDimension P g κ K' :=
  fun _ _ hw hwz ↦ (h.prod_le hw hwz).trans <| mul_le_mul_of_nonneg_right hK <|
    Real.rpow_nonneg (zero_le_one.trans (one_le_log_div_log hw hwz)) κ

/-- The dimension of an Euler-product sieve dimension can be increased, since the logarithmic
ratio is at least one. -/
theorem HasProductSieveDimension.mono_dim (h : HasProductSieveDimension P g κ K)
    (hκ : κ ≤ κ') : HasProductSieveDimension P g κ' K :=
  fun _ _ hw hwz ↦ (h.prod_le hw hwz).trans <| mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_log_div_log hw hwz) hκ)
    (zero_le_one.trans h.one_le)

/-- An Euler-product sieve dimension passes to a subset `Q` of `P`, provided that the densities
of the primes of `P` outside `Q` lie in `[0, 1)`, so that the removed factors are at least one. -/
theorem HasProductSieveDimension.subset (h : HasProductSieveDimension P g κ K) (hQP : Q ⊆ P)
    (hg : ∀ p ∈ P, p.Prime → p ∉ Q → 0 ≤ g p ∧ g p < 1) :
    HasProductSieveDimension Q g κ K := by
  classical
  intro w z hw hwz
  set S := (Nat.primesBelow ⌈z⌉₊).filter (fun p ↦ p ∈ Q ∧ w ≤ p)
  set T := (Nat.primesBelow ⌈z⌉₊).filter (fun p ↦ p ∈ P ∧ w ≤ p)
  have hST : S ⊆ T := fun p hp ↦ by
    obtain ⟨hp, hpQ, hwp⟩ := mem_filter.1 hp
    exact mem_filter.2 ⟨hp, hQP hpQ, hwp⟩
  -- The factors at the primes of `T` outside `S` are at least one.
  have hrest : 1 ≤ ∏ p ∈ T \ S, (1 - g p)⁻¹ := one_le_prod₀ fun p hp ↦ by
    obtain ⟨hpT, hpS⟩ := mem_sdiff.1 hp
    obtain ⟨hp, hpP, hwp⟩ := mem_filter.1 hpT
    obtain ⟨hg0, hg1⟩ := hg p hpP (Nat.prime_of_mem_primesBelow hp)
      fun hpQ ↦ hpS (mem_filter.2 ⟨hp, hpQ, hwp⟩)
    exact one_le_inv_one_sub hg0 hg1
  have hbound : 0 ≤ K * (Real.log z / Real.log w) ^ κ := mul_nonneg (zero_le_one.trans h.one_le)
    (Real.rpow_nonneg (zero_le_one.trans (one_le_log_div_log hw hwz)) κ)
  rcases lt_or_ge (∏ p ∈ S, (1 - g p)⁻¹) 0 with hneg | hnonneg
  · exact hneg.le.trans hbound
  · refine (le_mul_of_one_le_right hnonneg hrest).trans ?_
    rw [mul_comm, prod_sdiff hST]
    exact h.prod_le hw hwz

/-- For densities in `[0, 1)` at the primes of `P`, the dimension is nonnegative: every product is
then at least one, while `K (log z / log 2) ^ κ` would tend to zero for a negative `κ`. -/
theorem HasProductSieveDimension.dim_nonneg (h : HasProductSieveDimension P g κ K)
    (hg : ∀ p ∈ P, p.Prime → 0 ≤ g p ∧ g p < 1) : 0 ≤ κ := by
  classical
  by_contra hκ
  rw [not_le] at hκ
  have hK := h.one_le
  -- Choose `z = 2 ^ t` with `t ^ κ = 1 / (2 K)`.
  set t : ℝ := (2 * K) ^ (-κ⁻¹)
  have ht : 1 ≤ t := Real.one_le_rpow (by linarith) (by simpa using hκ.le)
  have htκ : t ^ κ = (2 * K)⁻¹ := by
    rw [← Real.rpow_mul (by linarith), neg_mul, inv_mul_cancel₀ hκ.ne, Real.rpow_neg_one]
  have hz : 2 ≤ (2 : ℝ) ^ t := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two ht
  have hratio : Real.log ((2 : ℝ) ^ t) / Real.log 2 = t := by
    rw [Real.log_rpow two_pos, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  have hprod : 1 ≤ ∏ p ∈ (Nat.primesBelow ⌈(2 : ℝ) ^ t⌉₊).filter
      (fun p : ℕ ↦ p ∈ P ∧ (2 : ℝ) ≤ p),
      (1 - g p)⁻¹ := one_le_prod₀ fun p hp ↦ by
    obtain ⟨hp, hpP, -⟩ := mem_filter.1 hp
    obtain ⟨hg0, hg1⟩ := hg p hpP (Nat.prime_of_mem_primesBelow hp)
    exact one_le_inv_one_sub hg0 hg1
  have := hprod.trans (h.prod_le le_rfl hz)
  have hhalf : K * (2 * K)⁻¹ = 1 / 2 := by field_simp
  rw [hratio, htκ, hhalf] at this
  linarith

/-- The zero density has Euler-product sieve dimension `κ` with constant `K` exactly when `0 ≤ κ`
and `1 ≤ K`: every product is then one. -/
@[simp]
theorem hasProductSieveDimension_zero_iff (P : Set ℕ) :
    HasProductSieveDimension P 0 κ K ↔ 0 ≤ κ ∧ 1 ≤ K := by
  refine ⟨fun h ↦ ⟨h.dim_nonneg fun _ _ _ ↦ ⟨le_rfl, zero_lt_one⟩, h.one_le⟩,
    fun ⟨hκ, hK⟩ w z hw hwz ↦ ?_⟩
  simpa using hK.trans (le_mul_of_one_le_right (zero_le_one.trans hK)
    (Real.one_le_rpow (one_le_log_div_log hw hwz) hκ))

/-! ### The density `1 / p` -/

open Classical in
/-- An upper bound for the reciprocal sum on every prime interval gives Euler-product
dimension with the same exponent. The additive loss `mertensPrimeTail 1` sums the corrections
over all primes, independently of the set and both endpoints. -/
theorem hasProductSieveDimension_inv_of_sum_le {C : ℝ}
    (h : ∀ w z : ℝ, 2 ≤ w → w ≤ z →
      ∑ p ∈ (Nat.primesBelow ⌈z⌉₊).filter (fun p ↦ p ∈ P ∧ w ≤ p), (p : ℝ)⁻¹ ≤
        κ * Real.log (Real.log z / Real.log w) + C) :
    HasProductSieveDimension P (fun p ↦ (p : ℝ)⁻¹) κ (Real.exp (C + mertensPrimeTail 1)) := by
  intro w z hw hwz
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  refine (prod_one_sub_inv_inv_mem_Icc (x := 1) (S := (Nat.primesBelow ⌈z⌉₊).filter
    (fun p ↦ p ∈ P ∧ w ≤ p)) ?_).2.trans ?_
  · intro p hp
    obtain ⟨hpz, _, hwp⟩ := mem_filter.mp hp
    exact ⟨(Nat.mem_primesBelow.mp hpz).2, one_lt_two.trans_le (hw.trans hwp)⟩
  rw [Real.rpow_def_of_pos (div_pos hlz hlw), ← Real.exp_add, Real.exp_le_exp]
  linarith [h w z hw hwz]

/-- **The density `1 / p` has Euler-product sieve dimension one.** There is a constant `K` such
that `∏_{p ∈ P prime, w ≤ p < z} (1 - 1 / p)⁻¹ ≤ K log z / log w` for every set `P` and all reals
`2 ≤ w ≤ z`. This is the dimension condition for sifting an interval of integers, and it follows
from the two-sided Mertens estimate `∏_{p ≤ y} (1 - 1 / p) ≍ 1 / log y`. -/
theorem exists_hasProductSieveDimension_inv :
    ∃ K : ℝ, ∀ P : Set ℕ, HasProductSieveDimension P (fun p ↦ (p : ℝ)⁻¹) 1 K := by
  classical
  obtain ⟨c₁, c₂, hc₁, hc₂, hM⟩ := exists_pos_prod_primesBelow_ceil_one_sub_inv_bounds
  refine ⟨c₂ / c₁, fun P ↦ HasProductSieveDimension.subset (P := Set.univ) ?_
    (Set.subset_univ P) fun p _ hp _ ↦ ⟨by positivity,
      inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)⟩⟩
  intro w z hw hwz
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  simp only [Set.mem_univ, true_and, Real.rpow_one, prod_inv_distrib]
  -- The primes of `[2, z)` below `w` are the primes below `⌈w⌉₊`.
  have hsplit : (Nat.primesBelow ⌈z⌉₊).filter (fun p : ℕ ↦ ¬w ≤ (p : ℝ)) =
      Nat.primesBelow ⌈w⌉₊ := by
    ext p
    simp only [mem_filter, Nat.mem_primesBelow, not_le, Nat.lt_ceil]
    exact ⟨fun ⟨⟨_, hp⟩, hpw⟩ ↦ ⟨hpw, hp⟩, fun ⟨hpw, hp⟩ ↦ ⟨⟨hpw.trans_le hwz, hp⟩, hpw⟩⟩
  have hprod := prod_filter_mul_prod_filter_not (Nat.primesBelow ⌈z⌉₊)
    (fun p : ℕ ↦ w ≤ (p : ℝ)) (fun p ↦ 1 - (p : ℝ)⁻¹)
  have hw0 := prod_primesBelow_one_sub_inv_pos ⌈w⌉₊
  have hz0 := prod_primesBelow_one_sub_inv_pos ⌈z⌉₊
  rw [hsplit, ← eq_div_iff hw0.ne'] at hprod
  rw [hprod, inv_div, div_le_iff₀ hz0]
  calc ∏ p ∈ Nat.primesBelow ⌈w⌉₊, (1 - (p : ℝ)⁻¹)
      ≤ c₂ / Real.log w := (hM w hw).2
    _ = c₂ / c₁ * (Real.log z / Real.log w) * (c₁ / Real.log z) := by
      field_simp
    _ ≤ c₂ / c₁ * (Real.log z / Real.log w) * ∏ p ∈ Nat.primesBelow ⌈z⌉₊,
        (1 - (p : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (hM z (hw.trans hwz)).1 (by positivity)

/-! ### Examples -/

/-- The set `{2}` with `g(2) = 1 / 2` has dimension `0` with constant `2`: the product over
`[w, z)` is `2` when `w = 2 < z` and `1` otherwise. -/
example : HasProductSieveDimension {2} (fun _ ↦ 1 / 2) 0 2 := by
  intro w z _ _
  rw [Real.rpow_zero, mul_one]
  refine (prod_le_prod_of_subset_of_one_le₀ (t := {2}) (fun p hp ↦ ?_) (by norm_num)
    (by norm_num)).trans (by norm_num)
  simp only [mem_filter, Set.mem_singleton_iff] at hp
  simp [hp.2.1]

end TauCeti
