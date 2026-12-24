/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.NumberTheory.ArithmeticFunction.JordanTotient

import TauCeti.Data.ZMod.GCD
import TauCeti.Data.ZMod.MulCastHom

/-!
# Generating tuples of `ZMod N`

A family `y : ι → ZMod N` generates `ZMod N` as an additive group exactly when no divisor `d > 1`
of `N` divides every representative `(y i).val`. Counting, by Möbius inversion over the divisors
of `N`, the families all of whose representatives a given divisor divides shows that, for a finite
index type of cardinality `k`, exactly `J_k(N)` families generate, where `J_k` is Jordan's totient
function. Together with `ArithmeticFunction.pow_le_two_mul_jordanTotient`, at least half of all
`k`-tuples generate `ZMod N` once `k ≥ 2`.

The count is the number of surjections from a free abelian group of rank `k` onto `ZMod N`; for
`k = 2g` these are the surjections from the fundamental group of a closed surface of genus `g`
onto `ZMod N`, which is how Lawrence and Venkatesh use it.

## Main results

* `ZMod.closure_range_eq_top_iff`: `y` generates `ZMod N` iff `1` is the only divisor of `N`
  dividing every `(y i).val`.
* `ZMod.natCard_closure_range_eq_top_eq_jordanTotient`: there are `J_k(N)` generating families
  indexed by a finite type of cardinality `k`.
* `ZMod.addOrderOf_eq_iff_closure_range_eq_top` and
  `ZMod.natCard_addOrderOf_eq_eq_jordanTotient`: the generating families are the elements of order
  `N` of the group of all families, so there are `J_k(N)` elements of order `N` in `(ZMod N)ᵏ`.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and `p`-adic period mappings*,
  Invent. Math. 221 (2020), proof of Theorem 5.4.
-/

public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ZMod

variable {N : ℕ}

/-- A family of residues generates `ZMod N` as an additive group exactly when `1` is the only
divisor of `N` that divides the representative of every member. -/
theorem closure_range_eq_top_iff [NeZero N] {ι : Type*} (y : ι → ZMod N) :
    AddSubgroup.closure (Set.range y) = ⊤ ↔ ∀ d, d ∣ N → (∀ i, d ∣ (y i).val) → d = 1 := by
  constructor
  · intro h d hdN hd
    -- every `y i`, hence `1`, lies in the kernel of the reduction modulo `d`
    have hle : AddSubgroup.closure (Set.range y) ≤ (castHom hdN (ZMod d)).toAddMonoidHom.ker := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact AddMonoidHom.mem_ker.2 ((castHom_eq_zero_iff_dvd_val _ hdN).2 (hd i))
    have h1 := (castHom_eq_zero_iff_dvd_val 1 hdN).1
      (AddMonoidHom.mem_ker.1 (hle (h ▸ AddSubgroup.mem_top 1)))
    rw [val_one_eq_one_mod] at h1
    exact Nat.dvd_one.mp ((Nat.dvd_mod_iff hdN).mp h1)
  · intro h
    by_contra hne
    set H := AddSubgroup.closure (Set.range y)
    have hN : Nat.card H * H.index = N := by rw [H.card_mul_index, Nat.card_zmod]
    -- the index of `H` divides the representative of each `y i`, since `|H| • y i = 0`
    refine hne (H.index_eq_one.mp (h _ (Dvd.intro_left _ hN) fun i ↦ ?_))
    have hc : ((Nat.card H * (y i).val : ℕ) : ZMod N) = 0 := by
      have hx : Nat.card H • (⟨y i, AddSubgroup.subset_closure ⟨i, rfl⟩⟩ : H) = 0 :=
        card_nsmul_eq_zero'
      rw [Nat.cast_mul, natCast_zmod_val, ← nsmul_eq_mul]
      -- push the equation `|H| • y i = 0` in `H` down to `ZMod N` along the coercion
      have hv := congrArg Subtype.val hx
      rwa [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero] at hv
    rw [natCast_eq_zero_iff] at hc
    exact Nat.dvd_of_mul_dvd_mul_left Nat.card_pos ((dvd_of_eq hN).trans hc)

/-- A family of residues has order `N` in the group of all families exactly when it generates
`ZMod N`. -/
theorem addOrderOf_eq_iff_closure_range_eq_top [NeZero N] {ι : Type*} (y : ι → ZMod N) :
    addOrderOf y = N ↔ AddSubgroup.closure (Set.range y) = ⊤ := by
  have hy : N • y = 0 := by ext; simp
  rw [closure_range_eq_top_iff]
  refine ⟨fun h d hdN hd ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hdN
    have hmy : m • y = 0 := by
      ext i
      obtain ⟨c, hc⟩ := hd i
      rw [Pi.smul_apply, ← natCast_zmod_val (y i), hc, nsmul_eq_mul, ← Nat.cast_mul,
        Pi.zero_apply, natCast_eq_zero_iff, hm]
      exact ⟨c, by ring⟩
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne N (by rw [hm, h0, mul_zero])
    refine Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_right hm0 ?_)
    rw [← hm, one_mul, ← h]
    exact addOrderOf_dvd_of_nsmul_eq_zero hmy
  · obtain ⟨d, hd⟩ := addOrderOf_dvd_of_nsmul_eq_zero hy
    have h1 := h d (hd ▸ dvd_mul_left _ _) fun i ↦ ?_
    · rw [h1, mul_one] at hd; exact hd.symm
    have : ((addOrderOf y * (y i).val : ℕ) : ZMod N) = 0 := by
      simpa using congrFun (addOrderOf_nsmul_eq_zero y) i
    rw [natCast_eq_zero_iff] at this
    refine Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne N ?_)
      ((dvd_of_eq hd.symm).trans this)
    rw [hd, h0, zero_mul]

/-- **Counting generating tuples of `ZMod N`.** The families of residues modulo `N` indexed by a
finite type of cardinality `k` that generate `ZMod N` as an additive group are counted by
Jordan's totient function `J_k(N) = N ^ k ∏_{p ∣ N} (1 - p⁻ᵏ)`. -/
theorem natCard_closure_range_eq_top_eq_jordanTotient (ι : Type*) [Finite ι] (N : ℕ) [NeZero N] :
    (Nat.card {y : ι → ZMod N // AddSubgroup.closure (Set.range y) = ⊤} : ℤ) =
      jordanTotient (Nat.card ι) N := by
  classical
  have := Fintype.ofFinite ι
  -- the divisors of `g y` are the common divisors of `N` and the representatives of `y`
  let g : (ι → ZMod N) → ℕ := fun y ↦ N.gcd (univ.gcd fun i ↦ (y i).val)
  have hdvd (y : ι → ZMod N) (d : ℕ) : d ∣ g y ↔ d ∣ N ∧ ∀ i, d ∣ (y i).val := by
    simp [g, Nat.dvd_gcd_iff, Finset.dvd_gcd_iff]
  have hgN (y : ι → ZMod N) : g y ∣ N := Nat.gcd_dvd_left _ _
  have hgen (y : ι → ZMod N) : AddSubgroup.closure (Set.range y) = ⊤ ↔ g y = 1 := by
    rw [closure_range_eq_top_iff]
    exact ⟨fun h ↦ h _ (hgN y) ((hdvd y _).mp dvd_rfl).2,
      fun h d hdN hd ↦ Nat.dvd_one.mp (h ▸ (hdvd y d).mpr ⟨hdN, hd⟩)⟩
  -- for `d ∣ N`, the families divisible by `d` form the kernel of the coordinatewise reduction
  -- modulo `d`, of order `(N / d) ^ k`
  have hcount (d : ℕ) (hd : d ∈ N.divisors) :
      (#{y : ι → ZMod N | d ∣ g y} : ℤ) = ((N / d : ℕ) : ℤ) ^ Nat.card ι := by
    have hdN := Nat.dvd_of_mem_divisors hd
    have h : N / d * d = N := Nat.div_mul_cancel hdN
    have e : {y : ι → ZMod N // d ∣ g y} ≃
        ((castHom (Dvd.intro_left _ h) (ZMod d)).toAddMonoidHom.compLeft ι).ker :=
      Equiv.subtypeEquivRight fun y ↦ by
        simp [AddMonoidHom.mem_ker, funext_iff, hdvd, hdN, ← castHom_eq_zero_iff_dvd_val _ hdN]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e,
      natCard_ker_compLeft_castHom d h ι (Nat.pos_of_mem_divisors hd).ne',
      Nat.card_eq_fintype_card, Nat.cast_pow]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, jordanTotient_apply, card_filter]
  push_cast
  calc ∑ y : ι → ZMod N, (if AddSubgroup.closure (Set.range y) = ⊤ then 1 else 0 : ℤ)
      = ∑ y : ι → ZMod N, ∑ d ∈ N.divisors, if d ∣ g y then μ d else 0 := by
        refine sum_congr rfl fun y _ ↦ ?_
        rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd (NeZero.ne N) (hgN y),
          ← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
        simp only [hgen]
    _ = ∑ d ∈ N.divisors, μ d * #{y : ι → ZMod N | d ∣ g y} := by
        rw [sum_comm]
        refine sum_congr rfl fun d _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ d ∈ N.divisors, μ d * ((N / d : ℕ) : ℤ) ^ Nat.card ι :=
        sum_congr rfl fun d hd ↦ by rw [hcount d hd]

/-- **Counting elements of order `N` in `(ZMod N)ᵏ`.** For a finite index type of cardinality `k`,
Jordan's totient function `J_k(N) = N ^ k ∏_{p ∣ N} (1 - p⁻ᵏ)` counts the elements of order `N` of
the group of families of residues modulo `N`. For `k = 1` this is Euler's totient function. -/
theorem natCard_addOrderOf_eq_eq_jordanTotient (ι : Type*) [Finite ι] (N : ℕ) [NeZero N] :
    (Nat.card {y : ι → ZMod N // addOrderOf y = N} : ℤ) = jordanTotient (Nat.card ι) N := by
  simp only [addOrderOf_eq_iff_closure_range_eq_top, natCard_closure_range_eq_top_eq_jordanTotient]

end ZMod
