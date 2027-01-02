/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.Harmonic.Defs
public import TauCeti.Algebra.BigOperators.GroupWithZero.Finset

import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Data.ZMod.Basic
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Data.ZMod.LocalRing
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.Data.ZMod.Two
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom

/-!
# Counting residues by a condition on their reduction

A condition on `x : ZMod n` that only reads the reduction of `x` modulo a divisor of `n` can be
counted after reducing. This file records the two counting laws that result.

The counts and the sums over `ZMod n` below are for `n > 0`, where `ZMod n` is finite, except that
`ZMod.natCard_aeval_eq_zero_eq_zero_of_dvd` also allows `n = 0`.

Reducing along a single divisor `m ∣ n`, `n > 0`, multiplies the count: the reduction
`ZMod n → ZMod m`, written here as `fun x ↦ (x.val : ZMod m)`, is a surjective additive
homomorphism, so all of its fibres have the same size and a condition pulled back along it holds
proportionally often. The identity is stated as
`m * (count over ZMod n) = n * (count over ZMod m)`, which carries the same information as a
division by `m` without a quotient appearing.

Splitting a modulus into pairwise coprime positive factors multiplies the counts: conditions
imposed on the separate factors are independent, so the number of residues satisfying all of them
is the product of the individual counts. This is the Chinese remainder theorem `ZMod.prodEquivPi`
in counting form. In particular the number of roots modulo `n > 0` of an integer polynomial is the
product of its numbers of roots modulo the prime powers exactly dividing `n`, by `ZMod.equivPi`.

For `n > 0`, sums over the residues modulo `n` of a function of the least nonnegative
representative are sums over `range n` (`ZMod.sum_val_eq_sum_range`, in
`TauCeti.Data.ZMod.FinEquiv`). For `n, m > 0` with `m ∣ n`, a function evaluated at the
representative divided by `n / m`, summed over the representatives that are multiples of `n / m`,
is the sum of that function over the representatives modulo `m` (`ZMod.sum_ite_dvd_val`). As a
special case of the first identity, the reciprocals of the representatives sum to the harmonic
number `H_{n-1}`; the residue `0` contributes `0⁻¹ = 0`.

## Main results

* `ZMod.mul_card_filter_natCast_val`: counting a condition on the reduction modulo `m ∣ n`.
* `ZMod.sum_comp_natCast_val`: summing a function of the reduction modulo `m ∣ n`.
* `ZMod.sum_val_filter_castHom_eq_sum_range`: summing a function of the representatives over a
  fibre of the reduction `ZMod (k * m) → ZMod m`.
* `ZMod.sum_filter_castHom_comp_eq_sum_range_sum_range`: summing a function of a pair of residues
  over a fibre of the reduction modulo `m` in both coordinates.
* `ZMod.sum_val_sub_filter_cast_eq_sum_range`: the same for a shift `y - c`, with `n = k * m`.
* `ZMod.sum_inv_val_eq_harmonic`: the reciprocals of the representatives sum to `H_{n-1}`, the
  residue `0` contributing `0⁻¹ = 0`.
* `ZMod.sum_inv_val_le_one_add_log`: a logarithmic bound for reciprocal representatives.
* `ZMod.sum_Ico_mul`: splitting an integer interval into complete residue blocks.
* `ZMod.sum_ite_dvd_val`: summing over the representatives that are multiples of `n / m`.
* `ZMod.prodEquivPi_natCast`, `ZMod.natCast_eq_prodEquivPi_symm_iff`: the Chinese remainder
  equivalence sends the residue of `n` to its tuple of residues.
* `ZMod.card_filter_forall_natCast_val`: counting independent conditions on coprime factors.
* `ZMod.card_filter_range_forall_mem_primeFactors`: counting residue conditions at the primes of
  a squarefree modulus.
* `ZMod.natCard_aeval_eq_zero_eq_prod_primeFactors`: the number of roots of an integer polynomial
  modulo `n ≠ 0` is multiplicative over the prime-power factorization of `n`.
* `ZMod.natCard_aeval_eq_zero_eq_zero_of_dvd`: an integer polynomial with no roots modulo `m` has
  none modulo any multiple of `m`.
* `ZMod.card_filter_not_self_dvd_val`: the residues whose representative the modulus does not
  divide, the base case of such a count.
* `ZMod.card_filter_dvd_val_and_ne_zero`: the nonzero residues whose representative `k` divides.
* `ZMod.card_filter_not_isUnit_prime_pow`: modulo a positive prime power `p ^ k`, exactly
  `p ^ (k - 1)` residues are not units, namely those reducing to zero modulo `p`.
* `ZMod.card_filter_castHom_eq`: for `m ∣ n`, each fibre of the reduction `ZMod n → ZMod m` has
  `n / m` elements.
* `ZMod.card_filter_natCast_mul_eq`: the linear congruence `m x = a` has `gcd(m, n)` solutions
  modulo `n > 0` if `m` divides `a` in `ZMod n`, and none otherwise.
* `ZMod.card_filter_two_mul_eq_of_odd`, `ZMod.card_filter_two_mul_eq_of_even`: the equation
  `2x = a` has one solution modulo an odd `n`, and modulo a positive even `n` it has two solutions
  or none, according to the parity of `a`.
* `ZMod.card_filter_even`: half of the residues modulo a positive even `n` are even.
* `ZMod.card_filter_mul_eq_of_isUnit`: a unit modulo `n` has as many factorisations `a c` as there
  are units modulo `n`.
* `ZMod.card_filter_mul_eq_zero_prime_sq`: zero has `3p² - 2p` factorisations `a c` modulo `p ^ 2`.
* `ZMod.card_filter_range_natCast_add_one_eq`: the number of `k < n` with `k + 1 ≡ a (mod d)`.
* `ZMod.card_filter_val_sub_one_lt`, `ZMod.card_filter_not_val_sub_one_lt`: for `r ≤ d`, exactly
  `r` residues `a` modulo `d` have `(a - 1).val < r`, and `d - r` do not.
* `ZMod.card_filter_piFinset_range_mul`: a condition on the reduction modulo `n` of the points of
  the box `∏ j, [0, m j * n)` holds at `∏ j, m j` times as many points as residues.
* `TauCeti.prod_sub_le_mul_card_filter_sum_mul_modEq`: a solvable linear congruence modulo `G` has
  at least `G⁻¹ ∏ j, (L j + 1 - G)` solutions in the box `∏ j, [0, L j]`.
-/

public section

open Finset

open scoped Function -- for the `on` notation in `Pairwise (Nat.Coprime on a)`

namespace ZMod

variable {m n : ℕ}

/-- There are `φ(n)` unit residues modulo a nonzero natural number `n`. -/
@[simp]
theorem card_filter_isUnit (n : ℕ) [NeZero n] : #{b : ZMod n | IsUnit b} = n.totient := by
  classical
  simpa only [Fintype.card_subtype, IsUnit.mem_submonoid_iff] using (Fintype.card_congr
    (Submonoid.unitsTypeEquivIsUnitSubmonoid (M := ZMod n)).toEquiv).symm.trans
      (card_units_eq_totient n)

/-- **Summing a function of the reduction modulo a divisor.** For `m ∣ n` with `n > 0`, a function
of the reduction modulo `m` summed over the residues modulo `n` is `n / m` times its sum over the
residues modulo `m`: every fibre of the reduction has `n / m` elements. -/
theorem sum_comp_natCast_val {M : Type*} [AddCommMonoid M] [NeZero m] [NeZero n] (hmn : m ∣ n)
    (f : ZMod m → M) : ∑ x : ZMod n, f (x.val : ZMod m) = (n / m) • ∑ y : ZMod m, f y := by
  have hφ : Function.Surjective (castHom hmn (ZMod m) : ZMod n →+ ZMod m) :=
    castHom_surjective hmn
  -- summing `1` along the reduction shows that its kernel has `n / m` elements
  have hker := AddMonoidHom.sum_comp_of_surjective _ hφ fun _ ↦ (1 : ℕ)
  simp only [sum_const, card_univ, ZMod.card, smul_eq_mul, mul_one] at hker
  simpa only [AddMonoidHom.coe_ofClass, castHom_apply, natCast_val,
    Nat.eq_div_of_mul_eq_left (NeZero.ne m) hker.symm] using
    AddMonoidHom.sum_comp_of_surjective _ hφ f

/-- **Counting a condition on the reduction modulo a divisor.** For `m ∣ n` with `n > 0`, the
residues modulo `n` whose reduction modulo `m` satisfies `Q` are `n / m` times as many as the
residues modulo `m` satisfying `Q`, stated without the quotient. -/
theorem mul_card_filter_natCast_val [NeZero m] [NeZero n] (hmn : m ∣ n)
    (Q : ZMod m → Prop) [DecidablePred Q] :
    m * #{x : ZMod n | Q (x.val : ZMod m)} = n * #{y : ZMod m | Q y} := by
  rw [card_filter, card_filter, sum_comp_natCast_val hmn fun y ↦ if Q y then 1 else 0,
    smul_eq_mul, ← mul_assoc, Nat.mul_div_cancel' hmn]

/-- **Summing over a fibre of the reduction.** For `k, m > 0`, the residues modulo `k * m` that
reduce to `x : ZMod m` have the representatives `x.val + m * j` for `j < k`, so a function of the
representative summed over them is its sum over these. -/
theorem sum_val_filter_castHom_eq_sum_range {M : Type*} [AddCommMonoid M] {k : ℕ} [NeZero k]
    [NeZero m] (x : ZMod m) (f : ℕ → M) :
    ∑ y : ZMod (k * m) with castHom (dvd_mul_left m k) (ZMod m) y = x, f y.val =
      ∑ j ∈ range k, f (x.val + m * j) := by
  have hm : 0 < m := NeZero.pos m
  have hcast (y : ZMod (k * m)) :
      castHom (dvd_mul_left m k) (ZMod m) y = x ↔ y.val % m = x.val := by
    rw [castHom_apply, cast_eq_val, ← (val_injective m).eq_iff, val_natCast]
  simp_rw [hcast]
  rw [sum_filter, sum_val_eq_sum_range (fun i ↦ if i % m = x.val then f i else 0), ← sum_filter]
  -- `i ↦ i / m` is a bijection from the representatives `i ≡ x.val` below `k m` onto `range k`.
  refine sum_nbij' (· / m) (x.val + m * ·) (fun i hi ↦ ?_) (fun j hj ↦ ?_) (fun i hi ↦ ?_)
    (fun j _ ↦ ?_) (fun i hi ↦ ?_)
  · simp only [mem_filter, mem_range] at hi
    simpa only [mem_range] using Nat.div_lt_of_lt_mul (by linarith [hi.1])
  · simp only [mem_range] at hj
    simp only [mem_filter, mem_range, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.val_lt,
      and_true]
    nlinarith [x.val_lt]
  · rw [← (mem_filter.1 hi).2, Nat.mod_add_div]
  · rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt x.val_lt, zero_add]
  · rw [← (mem_filter.1 hi).2, Nat.mod_add_div]

/-- **Summing over a fibre of the reduction on pairs.** For `k, m > 0`, the pairs of residues modulo
`k * m` that reduce to `x : Fin 2 → ZMod m` are the classes of `(x₀ + m i, x₁ + m j)` for
`i, j < k`. -/
theorem sum_filter_castHom_comp_eq_sum_range_sum_range {M : Type*} [AddCommMonoid M] {k : ℕ}
    [NeZero k] [NeZero m] (x : Fin 2 → ZMod m) (f : (Fin 2 → ZMod (k * m)) → M) :
    ∑ y ∈ {y : Fin 2 → ZMod (k * m) | castHom (dvd_mul_left m k) (ZMod m) ∘ y = x}, f y =
      ∑ i ∈ range k, ∑ j ∈ range k,
        f ![(((x 0).val + m * i : ℕ) : ZMod (k * m)),
          (((x 1).val + m * j : ℕ) : ZMod (k * m))] := by
  have h (c : ZMod (k * m)) :
      ∑ j ∈ range k, f ![c, (((x 1).val + m * j : ℕ) : ZMod (k * m))] =
        ∑ z : ZMod (k * m) with castHom (dvd_mul_left m k) (ZMod m) z = x 1, f ![c, z] := by
    rw [← sum_val_filter_castHom_eq_sum_range (x 1) fun b ↦ f ![c, (b : ZMod (k * m))]]
    simp only [natCast_zmod_val]
  simp_rw [h]
  rw [← sum_val_filter_castHom_eq_sum_range (x 0) fun a ↦
    ∑ z : ZMod (k * m) with castHom (dvd_mul_left m k) (ZMod m) z = x 1,
      f ![(a : ZMod (k * m)), z]]
  simp only [natCast_zmod_val]
  rw [← sum_product']
  exact sum_equiv (finTwoArrowEquiv _) (fun y ↦ by
    simp only [mem_product, mem_filter, mem_univ, true_and, funext_iff, Fin.forall_fin_two,
      Function.comp_apply]
    exact Iff.rfl) fun y _ ↦ congrArg f ((finTwoArrowEquiv _).symm_apply_apply y).symm

/-- **Summing shifted representatives over a fibre of the reduction.** Let `n = k * m` with
`n > 0`. As `y` runs through the residues modulo `n` that reduce to `x : ZMod m`, the
representatives of `y - c` are `r + m * j` for `j < k`, where `r` is the representative of `x - c`
modulo `m`. So a function of that representative summed over the fibre is its sum over these. -/
theorem sum_val_sub_filter_cast_eq_sum_range {M : Type*} [AddCommMonoid M] {k : ℕ} [NeZero n]
    (h : n = k * m) (c : ZMod n) (x : ZMod m) (f : ℕ → M) :
    ∑ y : ZMod n with (cast y : ZMod m) = x, f (y - c).val =
      ∑ j ∈ range k, f ((x - cast c).val + m * j) := by
  subst h
  have : NeZero k := ⟨left_ne_zero_of_mul (NeZero.ne (k * m))⟩
  have : NeZero m := ⟨right_ne_zero_of_mul (NeZero.ne (k * m))⟩
  rw [← sum_val_filter_castHom_eq_sum_range]
  refine sum_equiv (Equiv.subRight c) (fun y ↦ ?_) fun y _ ↦ by rw [Equiv.subRight_apply]
  simp only [mem_filter, mem_univ, true_and, Equiv.subRight_apply]
  rw [map_sub, castHom_apply, castHom_apply, sub_left_inj]

/-- **Summing the reciprocals of the representatives.** In a division ring of characteristic zero,
the reciprocals of the least nonnegative representatives of the residues modulo `n > 0` sum to the
harmonic number `H_{n-1}`; the residue `0` contributes `0⁻¹ = 0`. -/
theorem sum_inv_val_eq_harmonic {K : Type*} [DivisionRing K] [CharZero K] [NeZero n] :
    ∑ x : ZMod n, ((x.val : ℕ) : K)⁻¹ = harmonic (n - 1) := by
  rw [sum_val_eq_sum_range (fun i ↦ ((i : ℕ) : K)⁻¹)]
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [sum_range_succ', harmonic]
  push_cast
  simp

/-- The sum of reciprocal least nonnegative representatives of the nonzero residues modulo a
positive number is bounded by one plus the logarithm of the modulus. -/
theorem sum_inv_val_le_one_add_log {N : ℕ} [NeZero N] :
    ∑ k ∈ univ.erase (0 : ZMod N), (k.val : ℝ)⁻¹ ≤ 1 + Real.log N := by
  have hh : ∑ j ∈ range N, (j : ℝ)⁻¹ ≤ (harmonic N : ℝ) := by
    rw [sum_range_eq_add_Ico _ (NeZero.pos N), harmonic_eq_sum_Icc]
    simp only [Nat.cast_zero, _root_.inv_zero, zero_add, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast]
    exact sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self fun j _ _ ↦ by positivity
  have he : ∑ k ∈ univ.erase (0 : ZMod N), (k.val : ℝ)⁻¹ =
      ∑ k : ZMod N, (k.val : ℝ)⁻¹ := by
    rw [← sum_erase_add _ _ (mem_univ (0 : ZMod N))]
    simp
  rw [he, ZMod.sum_val_eq_sum_range (fun j ↦ (j : ℝ)⁻¹)]
  exact hh.trans (harmonic_le_one_add_log N)

/-- Split a sum over an integer interval with endpoints divisible by the positive modulus `n`
into complete residue blocks. The summand need not be periodic. -/
theorem sum_Ico_mul {A : Type*} [AddCommMonoid A] [NeZero n] (l u : ℤ) (f : ℤ → A) :
    ∑ z ∈ Ico l u, ∑ a : ZMod n, f ((a.val : ℤ) + n * z) =
      ∑ k ∈ Ico (n * l) (n * u), f k := by
  classical
  rw [← sum_product' (Ico l u) univ (fun z (a : ZMod n) ↦ f ((a.val : ℤ) + n * z))]
  refine sum_bij (fun p _ ↦ (p.2.val : ℤ) + n * p.1) ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨z, a⟩ hp
    have hz := mem_Ico.mp (mem_product.mp hp).1
    have ha := a.val_lt
    simp only [mem_Ico]
    constructor <;> nlinarith
  · rintro ⟨z, a⟩ _ ⟨w, b⟩ hq hab
    have hab' := congrArg (fun k : ℤ ↦ (k : ZMod n)) hab
    simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul,
      ZMod.natCast_self, zero_mul, add_zero] at hab'
    subst b
    have hn : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have : z = w := mul_left_cancel₀ hn (add_left_cancel hab)
    simp [this]
  · intro k hk
    obtain ⟨z, hz⟩ := (ZMod.intCast_eq_iff n k (k : ZMod n)).mp rfl
    refine ⟨(z, k), mem_product.mpr ⟨?_, mem_univ _⟩, hz.symm⟩
    have ha := (k : ZMod n).val_lt
    have hk := mem_Ico.mp hk
    simp only [mem_Ico]
    constructor <;> nlinarith

/-- **Summing over the multiples of `n / m`.** For `m ∣ n` with `n > 0`, the representatives modulo
`n` that are multiples of `n / m` are the `(n / m) y` with `y < m`, so a function of the quotient
summed over them is its sum over the residues modulo `m`. -/
theorem sum_ite_dvd_val {M : Type*} [AddCommMonoid M] [NeZero m] [NeZero n] (hmn : m ∣ n)
    (f : ℕ → M) :
    ∑ x : ZMod n, (if n / m ∣ x.val then f (x.val / (n / m)) else 0) = ∑ y : ZMod m, f y.val := by
  obtain ⟨L, rfl⟩ := hmn
  have hL : 0 < L := Nat.pos_of_mul_pos_left (NeZero.pos (m * L))
  rw [Nat.mul_div_cancel_left _ (NeZero.pos m),
    sum_val_eq_sum_range (fun i ↦ if L ∣ i then f (i / L) else 0), sum_val_eq_sum_range f,
    ← sum_filter, eq_comm]
  -- the multiples of `L` below `m * L` are the `q * L` with `q < m`
  refine sum_nbij' (· * L) (· / L) (fun q hq ↦ ?_) (fun i hi ↦ ?_)
    (fun q _ ↦ Nat.mul_div_cancel q hL) (fun i hi ↦ Nat.div_mul_cancel (mem_filter.mp hi).2)
    fun q _ ↦ congrArg f (Nat.mul_div_cancel q hL).symm
  · exact mem_filter.mpr
      ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_right (mem_range.mp hq) hL), dvd_mul_left L q⟩
  · exact mem_range.mpr (Nat.div_lt_of_lt_mul (mul_comm m L ▸ mem_range.mp (mem_filter.mp hi).1))

/-- **All residues but zero have a representative the modulus does not divide.** Modulo `m > 0`, a
representative is smaller than `m`, so `m` divides it exactly when it vanishes. -/
@[simp]
theorem card_filter_not_self_dvd_val [NeZero m] : #{z : ZMod m | ¬m ∣ z.val} = m - 1 := by
  -- the modulus divides a representative exactly when the residue vanishes
  simp only [← natCast_eq_zero_iff, natCast_zmod_val]
  rw [filter_ne', card_erase_of_mem (mem_univ 0), card_univ, ZMod.card]

/-- **Counting the nonzero residues with representative divisible by `k`.** Modulo `m > 0` there are
`(m - 1) / k` of them. For `k > 0` they are the residues of the multiples `k, 2k, …` below `m`; for
`k = 0` there are none, and the quotient `(m - 1) / 0` is `0`. -/
theorem card_filter_dvd_val_and_ne_zero [NeZero m] (k : ℕ) :
    #{z : ZMod m | k ∣ z.val ∧ z ≠ 0} = (m - 1) / k := by
  rw [← Nat.card_multiples', Nat.succ_eq_add_one, Nat.sub_add_cancel NeZero.one_le]
  refine card_nbij' val (↑) (fun z hz ↦ ?_) (fun i hi ↦ ?_) (fun z _ ↦ natCast_zmod_val z)
    fun i hi ↦ val_natCast_of_lt ?_ <;>
    simp_all [val_lt, Nat.mod_eq_of_lt, ← val_eq_zero]

/-- **Counting the nonunits modulo a prime power.** Modulo a positive power `p ^ k` of a prime,
the nonunits are the residues reducing to zero modulo `p`, so there are `p ^ (k - 1)` of them. -/
theorem card_filter_not_isUnit_prime_pow (p k : ℕ) [Fact p.Prime] (hk : k ≠ 0) :
    #{x : ZMod (p ^ k) | ¬IsUnit x} = p ^ (k - 1) := by
  have hp := (Fact.out : p.Prime).pos
  have h := mul_card_filter_natCast_val (m := p) (n := p ^ k) (dvd_pow_self p hk) (· = 0)
  simp only [filter_eq', mem_univ, ↓reduceIte, card_singleton, mul_one] at h
  have hfilter : #{x : ZMod (p ^ k) | ¬IsUnit x} = #{x : ZMod (p ^ k) | (x.val : ZMod p) = 0} := by
    congr 1
    ext x
    rw [mem_filter, mem_filter, isUnit_prime_pow_iff_castHom_ne_zero p k hk, castHom_apply,
      cast_eq_val, not_not]
  rw [hfilter]
  refine Nat.eq_of_mul_eq_mul_left hp ?_
  rw [h, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)]

/-- **The fibres of the reduction modulo a divisor.** For `m ∣ n` with `n > 0`, each fibre of the
reduction `ZMod n → ZMod m` has `n / m` elements. This is the `Finset` form of
`ZMod.ncard_setOf_castHom_eq`. -/
theorem card_filter_castHom_eq [NeZero m] [NeZero n] (hmn : m ∣ n) (y : ZMod m) :
    #{x : ZMod n | castHom hmn (ZMod m) x = y} = n / m := by
  rw [← Set.ncard_coe_finset, coe_filter_univ]
  exact ncard_setOf_castHom_eq m (Nat.div_mul_cancel hmn) (NeZero.ne m) y

/-- **Counting the solutions of a linear congruence.** For `n > 0` and a natural number `m`, the
equation `m x = a` has `gcd(m, n)` solutions modulo `n` if `m` divides `a` in `ZMod n`, and none
otherwise. -/
theorem card_filter_natCast_mul_eq [NeZero n] (m : ℕ) (a : ZMod n) [Decidable ((m : ZMod n) ∣ a)] :
    #{x : ZMod n | (m : ZMod n) * x = a} = if (m : ZMod n) ∣ a then m.gcd n else 0 := by
  have h := IsAddCyclic.natCard_nsmul_eq m a
  simp only [nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype, ZMod.card] at h
  rw [h, Nat.gcd_comm m]
  refine if_congr ?_ rfl rfl
  have hr := IsAddCyclic.mem_range_nsmulAddMonoidHom_iff m a
  rw [Nat.card_zmod, nsmul_eq_mul] at hr
  rw [← hr, AddMonoidHom.mem_range]
  simp only [nsmulAddMonoidHom_apply, nsmul_eq_mul, dvd_def, eq_comm]

/-- **Halving modulo an odd number.** For odd `n`, the equation `2x = a` has exactly one solution
modulo `n`. -/
theorem card_filter_two_mul_eq_of_odd [NeZero n] (hn : Odd n) (a : ZMod n) :
    #{x : ZMod n | 2 * x = a} = 1 := by
  classical
  have h := card_filter_natCast_mul_eq 2 a
  rwa [Nat.cast_ofNat, ite_eq_left (isUnit_two_iff.2 hn).dvd, Nat.coprime_two_left.2 hn] at h

/-- **Halving modulo an even number.** For even `n > 0`, the equation `2x = a` has two solutions
modulo `n` when `a` is even, and none otherwise. -/
theorem card_filter_two_mul_eq_of_even [NeZero n] (hn : Even n) (a : ZMod n) [Decidable (Even a)] :
    #{x : ZMod n | 2 * x = a} = if Even a then 2 else 0 := by
  classical
  have h := card_filter_natCast_mul_eq 2 a
  simpa only [Nat.cast_ofNat, ← even_iff_two_dvd, Nat.gcd_eq_left hn.two_dvd] using h

/-- **Half of the residues modulo a positive even number are even.** -/
theorem card_filter_even [NeZero n] [DecidablePred fun a : ZMod n ↦ Even a] (hn : Even n) :
    #{a : ZMod n | Even a} = n / 2 := by
  have h (a : ZMod n) : Even a ↔ castHom hn.two_dvd (ZMod 2) a = 0 := by
    obtain ⟨m, hm⟩ := hn.two_dvd
    rw [even_iff_two_dvd, castHom_eq_zero_iff_natCast_dvd 2 (hm.trans (mul_comm 2 m)).symm,
      Nat.cast_ofNat]
  simp only [h, card_filter_castHom_eq hn.two_dvd]

/-- **Factorisations of a unit.** A unit `u` modulo `n > 0` is a product `a c` in as many ways as
there are units modulo `n`: the factor `a` is any unit, and it determines `c = a⁻¹ u`. -/
theorem card_filter_mul_eq_of_isUnit [NeZero n] {u : ZMod n} (hu : IsUnit u) :
    #{x : ZMod n × ZMod n | x.1 * x.2 = u} = #{x : ZMod n | IsUnit x} := by
  refine card_bij' (fun x _ ↦ x.1) (fun a _ ↦ (a, a⁻¹ * u)) (fun x hx ↦ ?_) (fun a ha ↦ ?_)
    (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact isUnit_of_mul_isUnit_left (hx ▸ hu)
  · simp only [mem_filter, mem_univ, true_and] at ha ⊢
    rw [← mul_assoc, mul_inv_of_unit a ha, one_mul]
  · simp only [mem_filter, mem_univ, true_and] at hx
    refine Prod.ext_iff.2 ⟨rfl, ?_⟩
    rw [← hx, ← mul_assoc, inv_mul_of_unit _ (isUnit_of_mul_isUnit_left (hx ▸ hu)), one_mul]

/-- **Factorisations of zero modulo `p ^ 2`.** Zero is a product `a c` modulo `p ^ 2` in `3p² - 2p`
ways: both factors reduce to zero modulo `p`, or one of them is zero and the other a unit. -/
theorem card_filter_mul_eq_zero_prime_sq (p : ℕ) [Fact p.Prime] :
    #{x : ZMod (p ^ 2) × ZMod (p ^ 2) | x.1 * x.2 = 0} + 2 * p = 3 * p ^ 2 := by
  have hunit := isUnit_prime_pow_iff_castHom_ne_zero p 2 two_ne_zero
  let red := castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  have hiff (x : ZMod (p ^ 2) × ZMod (p ^ 2)) : x.1 * x.2 = 0 ↔
      (red x.1 = 0 ∧ red x.2 = 0) ∨ (IsUnit x.1 ∧ x.2 = 0) ∨ (x.1 = 0 ∧ IsUnit x.2) := by
    refine ⟨fun h ↦ ?_, ?_⟩
    · by_cases h1 : red x.1 = 0
      · by_cases h2 : red x.2 = 0
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inr ⟨((hunit _).2 h2).mul_left_eq_zero.1 h, (hunit _).2 h2⟩)
      · exact Or.inr (Or.inl ⟨(hunit _).2 h1, ((hunit _).2 h1).mul_right_eq_zero.1 h⟩)
    · rintro (⟨h1, h2⟩ | ⟨-, h⟩ | ⟨h, -⟩)
      · exact mul_eq_zero_of_castHom_eq_zero p (sq p).symm dvd_rfl h1 h2
      · simp [h]
      · simp [h]
  -- the multiples of `p`, the units and zero
  let M : Finset (ZMod (p ^ 2)) := {a | red a = 0}
  let U : Finset (ZMod (p ^ 2)) := {a | IsUnit a}
  let Z : Finset (ZMod (p ^ 2)) := {0}
  have hS : ({x | x.1 * x.2 = 0} : Finset (ZMod (p ^ 2) × ZMod (p ^ 2))) =
      M ×ˢ M ∪ (U ×ˢ Z ∪ Z ×ˢ U) := by
    ext x
    simp only [M, U, Z, mem_filter, mem_univ, true_and, mem_union, mem_product, mem_singleton,
      hiff]
  have hd₁ : Disjoint (M ×ˢ M) (U ×ˢ Z ∪ Z ×ˢ U) := by
    rw [disjoint_left]
    rintro x h h'
    simp only [M, U, Z, mem_filter, mem_univ, true_and, mem_union, mem_product,
      mem_singleton] at h h'
    rcases h' with ⟨h', -⟩ | ⟨-, h'⟩
    exacts [(hunit _).1 h' h.1, (hunit _).1 h' h.2]
  have hd₂ : Disjoint (U ×ˢ Z) (Z ×ˢ U) := by
    rw [disjoint_left]
    rintro x h h'
    simp only [U, Z, mem_filter, mem_univ, true_and, mem_product, mem_singleton] at h h'
    exact not_isUnit_zero (h'.1 ▸ h.1)
  -- there are `p` multiples of `p` and `φ(p²) = p (p - 1)` units
  have hM : #M = p := by
    rw [card_filter_castHom_eq, sq, Nat.mul_div_cancel _ (Fact.out : p.Prime).pos]
  have hU : #U = p * (p - 1) := by
    rw [card_filter_isUnit, Nat.totient_prime_pow Fact.out two_pos]
    norm_num
  have hp := (Fact.out : p.Prime).one_le
  rw [hS, card_union_of_disjoint hd₁, card_union_of_disjoint hd₂, card_product, card_product,
    card_product, card_singleton, hM, hU]
  zify [hp]
  ring

/-- The Chinese remainder equivalence sends the residue of `n` modulo `∏ i, a i` to the tuple of its
residues modulo the `a i`. -/
theorem prodEquivPi_natCast {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (hcop : Pairwise (Nat.Coprime on a)) (n : ℕ) :
    prodEquivPi a hcop n = fun i => (n : ZMod (a i)) := by
  rw [map_natCast, Pi.natCast_def]

/-- The residue of `n` modulo `∏ i, a i` is the residue with residue tuple `b` exactly when the
residue of `n` modulo each `a i` is `b i`. -/
theorem natCast_eq_prodEquivPi_symm_iff {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (hcop : Pairwise (Nat.Coprime on a)) (n : ℕ) (b : ∀ i, ZMod (a i)) :
    (n : ZMod (∏ i, a i)) = (prodEquivPi a hcop).symm b ↔ ∀ i, (n : ZMod (a i)) = b i := by
  rw [RingEquiv.eq_symm_apply, prodEquivPi_natCast, funext_iff]

/-- **Counting independent conditions on coprime factors.** If the moduli `a i` are positive and
pairwise coprime, the residues modulo `∏ i, a i` whose reduction modulo each `a i` satisfies `Q i`
are counted by the product over `i` of the numbers of residues modulo `a i` satisfying `Q i`. -/
theorem card_filter_forall_natCast_val {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (hcop : Pairwise (Nat.Coprime on a)) [∀ i, NeZero (a i)]
    (Q : ∀ i, ZMod (a i) → Prop) [∀ i, DecidablePred (Q i)] :
    #{x : ZMod (∏ i, a i) | ∀ i, Q i (x.val : ZMod (a i))}
      = ∏ i, #{y : ZMod (a i) | Q i y} := by
  classical
  have hval : ∀ (x : ZMod (∏ i, a i)) (i : ι),
      ((x.val : ZMod (a i))) = prodEquivPi a hcop x i := fun x i => by
    rw [prodEquivPi_apply, castHom_apply, natCast_val]
  have e : {x : ZMod (∏ i, a i) // ∀ i, Q i (x.val : ZMod (a i))} ≃
      ∀ i, {y : ZMod (a i) // Q i y} :=
    ((prodEquivPi a hcop).toEquiv.subtypeEquiv fun x => by simp only [hval]; rfl).trans
      Equiv.subtypePiEquivPi
  simpa only [Fintype.card_subtype, Fintype.card_pi] using Fintype.card_congr e

/-- **Counting local conditions modulo a squarefree number.** For squarefree `d`, the
representatives `n < d` whose residue modulo every prime `p ∣ d` lies in a prescribed set `Ω p`
are counted by `∏_{p ∣ d} #(Ω p)`. -/
theorem card_filter_range_forall_mem_primeFactors {d : ℕ} (hd : Squarefree d)
    (Ω : (p : ℕ) → Finset (ZMod p)) :
    #{k ∈ range d | ∀ p ∈ d.primeFactors, (k : ZMod p) ∈ Ω p} = ∏ p ∈ d.primeFactors, #(Ω p) := by
  classical
  -- Apply the Chinese remainder count to the primes of `d`, indexed by the subtype.
  have key : ∀ m, m = ∏ i : d.primeFactors, (i : ℕ) →
      #{k ∈ range m | ∀ i : d.primeFactors, (k : ZMod i) ∈ Ω i} =
        ∏ i : d.primeFactors, #(Ω i) := by
    rintro m rfl
    have : ∀ i : d.primeFactors, NeZero (i : ℕ) :=
      fun i ↦ ⟨(Nat.prime_of_mem_primeFactors i.property).ne_zero⟩
    have hcop : Pairwise (Nat.Coprime on fun i : d.primeFactors ↦ (i : ℕ)) := fun i j hij ↦
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactors i.property)
        (Nat.prime_of_mem_primeFactors j.property)).2 fun h ↦ hij (Subtype.ext h)
    have h := card_filter_forall_natCast_val (fun i : d.primeFactors ↦ (i : ℕ)) hcop
      fun i y ↦ y ∈ Ω i
    simp only [filter_mem_eq_inter, univ_inter] at h
    rw [← h, card_filter, card_filter]
    exact (sum_val_eq_sum_range fun k ↦
      if ∀ i : d.primeFactors, (k : ZMod i) ∈ Ω i then 1 else 0).symm
  have h := key d ((Nat.prod_primeFactors_of_squarefree hd).symm.trans
    (prod_coe_sort d.primeFactors fun p ↦ p).symm)
  rw [prod_coe_sort d.primeFactors fun p ↦ #(Ω p)] at h
  rw [← h]
  simp only [Subtype.forall]

/-- **Counting roots prime power by prime power.** For `n ≠ 0`, the number of roots modulo `n` of
an integer polynomial `P` is the product, over the primes `p ∣ n`, of its numbers of roots modulo
the exact prime powers `p ^ vₚ(n)`. -/
theorem natCard_aeval_eq_zero_eq_prod_primeFactors (hn : n ≠ 0) (P : Polynomial ℤ) :
    Nat.card {x : ZMod n // Polynomial.aeval x P = 0} =
      ∏ p ∈ n.primeFactors,
        Nat.card {x : ZMod (p ^ n.factorization p) // Polynomial.aeval x P = 0} := by
  let e := equivPi n hn
  have he (x : ZMod n) (p : n.primeFactors) :
      Polynomial.aeval (e x p) P = e (Polynomial.aeval x P) p :=
    Polynomial.aeval_algHom_apply ((Pi.evalRingHom _ p).comp e.toRingHom).toIntAlgHom x P
  have e' : {x : ZMod n // Polynomial.aeval x P = 0} ≃
      ∀ p : n.primeFactors, {y : ZMod (p ^ n.factorization p) // Polynomial.aeval y P = 0} :=
    (e.toEquiv.subtypeEquiv fun x ↦ by
      rw [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ← map_eq_zero_iff e e.injective,
        funext_iff]
      simp only [he, Pi.zero_apply]).trans Equiv.subtypePiEquivPi
  rw [Nat.card_congr e', Nat.card_pi, Finset.prod_coe_sort n.primeFactors
    (fun p ↦ Nat.card {y : ZMod (p ^ n.factorization p) // Polynomial.aeval y P = 0})]

/-- **No roots modulo a divisor.** If an integer polynomial `P` has no roots modulo `m`, then it
has none modulo any multiple `n` of `m`, since a root modulo `n` reduces to one modulo `m`. -/
theorem natCard_aeval_eq_zero_eq_zero_of_dvd (hmn : m ∣ n) {P : Polynomial ℤ}
    (hP : ∀ y : ZMod m, Polynomial.aeval y P ≠ 0) :
    Nat.card {x : ZMod n // Polynomial.aeval x P = 0} = 0 := by
  refine Nat.card_eq_zero.mpr (.inl ⟨fun ⟨x, hx⟩ ↦ hP (castHom hmn (ZMod m) x) ?_⟩)
  have h := Polynomial.aeval_algHom_apply (castHom hmn (ZMod m)).toIntAlgHom x P
  rwa [hx, map_zero] at h

section ShiftedRepresentative

variable {d : ℕ} [NeZero d]

/-- For `d > 0`, the number of `k` among `0, …, n - 1` with `k + 1 ≡ a (mod d)` is `⌊n / d⌋`, plus
one when the shifted representative `(a - 1).val` is below `n % d`. -/
theorem card_filter_range_natCast_add_one_eq (n : ℕ) (a : ZMod d) :
    #{k ∈ range n | ((k + 1 : ℕ) : ZMod d) = a} =
      n / d + if (a - 1).val < n % d then 1 else 0 := by
  have h : {k ∈ range n | ((k + 1 : ℕ) : ZMod d) = a} =
      {k ∈ range n | k ≡ (a - 1).val [MOD d]} := by
    refine filter_congr fun k _ => ?_
    rw [← natCast_eq_natCast_iff, natCast_zmod_val, Nat.cast_succ, eq_sub_iff_add_eq]
  rw [h, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card n (NeZero.pos d),
    Nat.mod_eq_of_lt (val_lt _)]

/-- For `r ≤ d` and `d > 0`, exactly `r` residues `a` modulo `d` have `(a - 1).val < r`: this is
the translate by `1` of `ZMod.ncard_setOf_val_lt`. -/
theorem card_filter_val_sub_one_lt {r : ℕ} (hr : r ≤ d) :
    #{a : ZMod d | (a - 1).val < r} = r := by
  -- `a ↦ a - 1` permutes the residues and carries these onto those with representative below `r`.
  have h := Set.ncard_preimage_of_injective_subset_range (Equiv.subRight (1 : ZMod d)).injective
    (s := {x : ZMod d | x.val < r}) (by simp)
  rw [ncard_setOf_val_lt hr] at h
  rw [← Set.ncard_coe_finset]
  simpa using h

/-- For `r ≤ d` and `d > 0`, exactly `d - r` residues `a` modulo `d` have `r ≤ (a - 1).val`. -/
theorem card_filter_not_val_sub_one_lt {r : ℕ} (hr : r ≤ d) :
    #{a : ZMod d | ¬(a - 1).val < r} = d - r := by
  have h := card_filter_add_card_filter_not (s := univ) fun a : ZMod d => (a - 1).val < r
  rw [card_filter_val_sub_one_lt hr, card_univ, ZMod.card] at h
  omega

end ShiftedRepresentative

section Box

/-- For `n > 0`, each vector of residues `ι → ZMod n` has `∏ j, m j` preimages in the box
`∏ j, [0, m j * n)` under reduction modulo `n`, which is onto when all `m j` are positive; so a
condition on the reduction holds at `∏ j, m j` times as many points of the box as residues. -/
theorem card_filter_piFinset_range_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]
    (m : ι → ℕ) (P : (ι → ZMod n) → Prop) [DecidablePred P] :
    #{x ∈ Fintype.piFinset fun j ↦ range (m j * n) | P fun j ↦ (x j : ZMod n)} =
      (∏ j, m j) * #{y : ι → ZMod n | P y} := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun x j ↦ (x j : ZMod n)) (t := {y | P y})
    fun x hx ↦ by simpa using (mem_filter.1 hx).2, mul_comm, card_eq_sum_ones, sum_mul, one_mul]
  refine sum_congr rfl fun y hy ↦ ?_
  have hfib : {x ∈ {x ∈ Fintype.piFinset fun j ↦ range (m j * n) | P fun j ↦ (x j : ZMod n)} |
      (fun j ↦ (x j : ZMod n)) = y} =
      Fintype.piFinset fun j ↦ {a ∈ range (m j * n) | ((a : ℕ) : ZMod n) = y j} := by
    ext x
    simp only [mem_filter, Fintype.mem_piFinset, funext_iff]
    constructor
    · rintro ⟨⟨hx, -⟩, hy⟩ j
      exact ⟨hx j, hy j⟩
    · intro h
      refine ⟨⟨fun j ↦ (h j).1, ?_⟩, fun j ↦ (h j).2⟩
      convert (mem_filter.1 hy).2 using 1
      exact funext fun j ↦ (h j).2
  rw [hfib, Fintype.card_piFinset]
  refine prod_congr rfl fun j _ ↦ ?_
  have h : {a ∈ range (m j * n) | ((a : ℕ) : ZMod n) = y j} =
      {a ∈ range (m j * n) | a ≡ (y j).val [MOD n]} := by
    refine filter_congr fun a _ ↦ ?_
    rw [← natCast_eq_natCast_iff, natCast_zmod_val]
  rw [h, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ (NeZero.pos n),
    Nat.mul_mod_left, Nat.mul_div_cancel _ (NeZero.pos n)]
  simp

end Box

end ZMod

namespace TauCeti

/-- **Lattice points of a box on a linear congruence.** If `G > 0` and the congruence
`∑ j, r j * x j ≡ c (mod G)` has an integer solution, then at least `G⁻¹ ∏ j, (L j + 1 - G)` points
`x` of the box `∏ j, [0, L j]` satisfy it, the differences being truncated at zero. -/
theorem prod_sub_le_mul_card_filter_sum_mul_modEq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : ℕ} (hG : 0 < G) (r : ι → ℤ) {c : ℤ} (hc : ∃ μ : ι → ℤ, ∑ j, r j * μ j ≡ c [ZMOD G])
    (L : ι → ℕ) :
    ∏ j, (L j + 1 - G) ≤
      G * #{x ∈ Fintype.piFinset fun j ↦ range (L j + 1) | ∑ j, r j * x j ≡ c [ZMOD G]} := by
  classical
  have : NeZero G := ⟨hG.ne'⟩
  obtain ⟨μ, hμ⟩ := hc
  -- Modulo `G` the solutions form a coset of the kernel of `x ↦ ∑ j, r j * x j` on `(ℤ / G)ⁿ`,
  -- which has at least `Gⁿ⁻¹` elements, and the box contains `∏ j, ⌊(L j + 1) / G⌋` complete
  -- residue systems.
  let φ : (ι → ZMod G) →+ ZMod G :=
    AddMonoidHom.mk' (fun x ↦ ∑ j, (r j : ZMod G) * x j) fun x y ↦ by
      simp [mul_add, sum_add_distrib]
  have hφμ : φ (fun j ↦ (μ j : ZMod G)) = c := by
    simpa [φ] using ((ZMod.intCast_eq_intCast_iff _ _ _).2 hμ)
  have hfiber : #{y : ι → ZMod G | φ y = c} = Nat.card φ.ker := by
    rw [← φ.card_fiber_eq_card_ker hφμ, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hker : G ^ Fintype.card ι ≤ G * Nat.card φ.ker := by
    have h := AddSubgroup.card_ker_mul_card_range φ
    rw [Nat.card_eq_fintype_card (α := ι → ZMod G), Fintype.card_fun, ZMod.card] at h
    rw [← h, mul_comm G]
    refine Nat.mul_le_mul_left _ ?_
    calc Nat.card φ.range ≤ Nat.card (ZMod G) := Finite.card_subtype_le _
      _ = G := by rw [Nat.card_eq_fintype_card, ZMod.card]
  -- The box contains `∏ j, ⌊(L j + 1) / G⌋` complete residue systems.
  set m : ι → ℕ := fun j ↦ (L j + 1) / G
  have hsub : {x ∈ Fintype.piFinset fun j ↦ range (m j * G) | φ (fun j ↦ (x j : ZMod G)) = c} ⊆
      {x ∈ Fintype.piFinset fun j ↦ range (L j + 1) | ∑ j, r j * x j ≡ c [ZMOD G]} := by
    intro x hx
    simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hx ⊢
    refine ⟨fun j ↦ (hx.1 j).trans_le (Nat.div_mul_le_self _ _), ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff _ _ G, ← hx.2]
    simp [φ]
  have hcount := ZMod.card_filter_piFinset_range_mul m fun y ↦ φ y = c
  calc ∏ j, (L j + 1 - G) ≤ ∏ j, m j * G := prod_le_prod fun j _ ↦ by
        have := Nat.lt_div_mul_add (a := L j + 1) hG
        simp only [m]
        omega
    _ = (∏ j, m j) * G ^ Fintype.card ι := by rw [prod_mul_distrib, prod_const, card_univ]
    _ ≤ (∏ j, m j) * (G * #{y : ι → ZMod G | φ y = c}) := by
        rw [hfiber]
        exact Nat.mul_le_mul_left _ hker
    _ = G * #{x ∈ Fintype.piFinset fun j ↦ range (m j * G) |
          φ (fun j ↦ (x j : ZMod G)) = c} := by rw [hcount]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card hsub)

end TauCeti
