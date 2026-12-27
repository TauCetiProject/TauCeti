/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import TauCeti.GroupTheory.Commutator.Product
public import TauCeti.NumberTheory.ArithmeticFunction.JordanTotient

import Mathlib.Basic.Finite.Sum
import TauCeti.Algebra.Group.Subgroup.Closure
import TauCeti.Data.ZMod.GCD
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.Data.ZMod.Torsion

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
* `IsCyclic.natCard_closure_range_eq_top_eq_jordanTotient`: the same count for an arbitrary
  finite cyclic group, in multiplicative notation.
* `ZMod.addOrderOf_eq_iff_closure_range_eq_top` and
  `ZMod.natCard_addOrderOf_eq_eq_jordanTotient`: the generating families are the elements of order
  `N` of the group of all families, so there are `J_k(N)` elements of order `N` in `(ZMod N)ᵏ`.
* `ZMod.addOrderOf_prod_eq_iff_isCoprime`: a pair of residues has order `N` in `(ZMod N)²` iff its
  entries generate the unit ideal.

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
    have hx : Nat.card H • (⟨y i, AddSubgroup.subset_closure ⟨i, rfl⟩⟩ : H) = 0 :=
      card_nsmul_eq_zero'
    rw [dvd_val_iff_natCast_mul_eq_zero hN, ← nsmul_eq_mul]
    -- push the equation `|H| • y i = 0` in `H` down to `ZMod N` along the coercion
    have hv := congrArg Subtype.val hx
    rwa [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero] at hv

/-- A family of residues has order `N` in the group of all families exactly when it generates
`ZMod N`. -/
theorem addOrderOf_eq_iff_closure_range_eq_top [NeZero N] {ι : Type*} (y : ι → ZMod N) :
    addOrderOf y = N ↔ AddSubgroup.closure (Set.range y) = ⊤ := by
  have key {m d : ℕ} (h : m * d = N) : (∀ i, d ∣ (y i).val) ↔ m • y = 0 := by
    simp only [dvd_val_iff_natCast_mul_eq_zero h, ← nsmul_eq_mul, funext_iff, Pi.smul_apply,
      Pi.zero_apply]
  rw [closure_range_eq_top_iff]
  refine ⟨fun h d hdN hd ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hdN
    -- `m = N / d` kills `y`, so it is a multiple of the order `N`
    have hNm : N ∣ m :=
      h ▸ addOrderOf_dvd_of_nsmul_eq_zero ((key (by rw [hm, mul_comm])).mp hd)
    have hmN : N = m := hNm.antisymm (Dvd.intro_left d hm.symm)
    exact (mul_eq_right₀ (hmN ▸ NeZero.ne N)).mp (hm.symm.trans hmN)
  · obtain ⟨d, hd⟩ := addOrderOf_dvd_of_nsmul_eq_zero (show N • y = 0 by ext; simp)
    have h1 := h d (Dvd.intro_left _ hd.symm) ((key hd.symm).mpr (addOrderOf_nsmul_eq_zero y))
    exact (hd.trans (by rw [h1, mul_one])).symm

/-- A pair of residues modulo `N` has order `N` in `(ZMod N)²` exactly when it is unimodular, that
is, when its entries generate the unit ideal of `ZMod N`. -/
theorem addOrderOf_prod_eq_iff_isCoprime [NeZero N] (x : ZMod N × ZMod N) :
    addOrderOf x = N ↔ IsCoprime x.1 x.2 := by
  have h : addOrderOf ![x.1, x.2] = addOrderOf x :=
    (LinearEquiv.finTwoArrow (ZMod N) (ZMod N)).symm.toAddEquiv.addOrderOf_eq x
  rw [← h, addOrderOf_eq_iff_closure_range_eq_top, Matrix.range_cons, Matrix.range_cons,
    Matrix.range_empty, Set.union_empty, Set.singleton_union]
  refine ⟨fun h ↦ ?_, fun ⟨a, b, hab⟩ ↦ ?_⟩
  · obtain ⟨m, n, h⟩ := AddSubgroup.mem_closure_pair.mp (h ▸ AddSubgroup.mem_top (1 : ZMod N))
    exact ⟨m, n, by simpa using h⟩
  · refine eq_top_iff.mpr fun z _ ↦ AddSubgroup.mem_closure_pair.mpr
      ⟨(z * a).cast, (z * b).cast, ?_⟩
    rw [zsmul_eq_mul, zsmul_eq_mul, intCast_cast, intCast_cast, cast_id, cast_id, mul_assoc,
      mul_assoc, ← mul_add, hab, mul_one]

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

/-- A finite cyclic group of order `n` has `J_k(n)` generating families indexed by a finite
type of cardinality `k`, where `J_k` is Jordan's totient function. -/
theorem IsCyclic.natCard_closure_range_eq_top_eq_jordanTotient {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (ι : Type*) [Finite ι] :
    (Nat.card {y : ι → G // Subgroup.closure (Set.range y) = ⊤} : ℤ) =
      jordanTotient (Nat.card ι) (Nat.card G) := by
  let e := zmodCyclicMulEquiv (G := G) inferInstance
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  rw [← ZMod.natCard_closure_range_eq_top_eq_jordanTotient]
  congr 1
  symm
  apply Nat.card_congr
  refine ((Equiv.refl ι).arrowCongr (Multiplicative.ofAdd.trans e.toEquiv)).subtypeEquiv fun y ↦ ?_
  have hy : (Equiv.refl ι).arrowCongr (Multiplicative.ofAdd.trans e.toEquiv) y =
      e ∘ Multiplicative.ofAdd ∘ y := by
    funext i
    simp
  rw [hy]
  simp

open TauCeti

/-- A finite cyclic group of order `n` has `J_{2k}(n)` generating families of pairs indexed by
a finite type of cardinality `k`. -/
theorem IsCyclic.natCard_pairedSubgroup_eq_top_eq_jordanTotient {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (ι : Type*) [Finite ι] :
    (Nat.card {u : ι → G × G // pairedSubgroup u = ⊤} : ℤ) =
      jordanTotient (2 * Nat.card ι) (Nat.card G) := by
  have h := IsCyclic.natCard_closure_range_eq_top_eq_jordanTotient (G := G) (ι ⊕ ι)
  rw [Nat.card_sum, ← two_mul] at h
  rw [← h]
  congr 1
  symm
  apply Nat.card_congr
  exact (Equiv.sumArrowEquivArrowProd ι G).subtypeEquiv fun u ↦ by
    rw [pairedSubgroup_sumArrowEquivArrowProd]
