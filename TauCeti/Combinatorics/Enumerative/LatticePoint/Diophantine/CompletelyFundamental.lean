/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Submonoid.NSMulSaturation
public import TauCeti.Combinatorics.Enumerative.LatticePoint.Diophantine.Monoid
public import TauCeti.Combinatorics.GraverBasis
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Set.Card

/-!
# Completely fundamental solutions of a linear homogeneous Diophantine system

An element `β` of a subset `F` of an additive monoid is *completely fundamental* in `F` if it is
nonzero and the only ways to write a positive multiple `n • β` as a sum of two elements of `F` are
the sums `i • β + (n - i) • β`. In Stanley's theory of the monoid `E_Φ` of natural solutions of
`Φ α = 0`, these elements are the primitive generators of the rays of the solution cone, and the
product of the factors `1 - x^β` over them is the least denominator of the generating function of
`E_Φ` (Stanley's denominator theorem); the finiteness proved here is what makes that product
meaningful.

This file characterizes the completely fundamental elements of `E_Φ` without reference to the
cone. They are the nonzero solutions of minimal support among the nonzero solutions that are not a
proper multiple of a solution, and they are exactly the circuits of `Φ` (`Matrix.circuits`) with
nonnegative entries. In particular there are only finitely many of them. Every nonzero solution
`α` dominates, in its support, a completely fundamental solution `β`, and subtracting from a
multiple of `α` the multiple of `β` that kills a coordinate leaves a solution of smaller support.
Hence every solution has a positive multiple that is a sum of completely fundamental solutions:
they generate `E_Φ` up to saturation.

## Main definitions

* `TauCeti.IsCompletelyFundamental F β`: `β` is completely fundamental in `F`.

## Main statements

* `Matrix.isCompletelyFundamental_solutionMonoid_iff`: the completely fundamental elements of
  `E_Φ` are its nonzero elements of minimal support that are not a proper multiple of a solution.
* `Matrix.isCompletelyFundamental_solutionMonoid_iff_natCast_mem_circuits`: they are the circuits
  of `Φ` with nonnegative entries.
* `Matrix.finite_setOf_isCompletelyFundamental_solutionMonoid`: there are finitely many of them.
* `Matrix.exists_isCompletelyFundamental_support_subset`: every nonzero solution dominates, in its
  support, a completely fundamental one.
* `Matrix.nsmulSaturation_closure_setOf_isCompletelyFundamental`: every solution has a positive
  multiple that is a sum of completely fundamental solutions.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd ed., Cambridge University Press, 2012,
  §4.5, the definition before Proposition 4.5.10 and the equivalence of its items (i) and (ii).
* R. P. Stanley, *Linear homogeneous Diophantine equations and magic labelings of graphs*, Duke
  Math. J. 40 (1973), 607–632.
-/

public section

open Function

namespace TauCeti

/-- An element `β` of a subset `F` of an additive monoid is *completely fundamental* in `F` if it
is nonzero and whenever a positive multiple `n • β` is a sum `a + a'` of two elements of `F`, the
summands are the multiples `a = i • β` and `a' = (n - i) • β` for some `i ≤ n`. -/
structure IsCompletelyFundamental {M : Type*} [AddMonoid M] (F : Set M) (β : M) : Prop where
  mem : β ∈ F
  ne_zero : β ≠ 0
  exists_eq_nsmul ⦃n : ℕ⦄ (hn : 0 < n) ⦃a a' : M⦄ (ha : a ∈ F) (ha' : a' ∈ F)
    (h : n • β = a + a') : ∃ i ≤ n, a = i • β ∧ a' = (n - i) • β

/-- A completely fundamental element of a submonoid of `ι → ℕ` is not a proper multiple of an
element of the submonoid. -/
theorem IsCompletelyFundamental.eq_one_of_eq_nsmul {ι : Type*} {S : AddSubmonoid (ι → ℕ)}
    {β β' : ι → ℕ} {m : ℕ} (hβ : IsCompletelyFundamental (S : Set (ι → ℕ)) β) (hβ' : β' ∈ S)
    (h : β = m • β') : m = 1 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hβ.ne_zero
  have hm : m ≠ 0 := by rintro rfl; exact hk (by simp [h])
  -- Split `β = m • β'` as `β' + (m - 1) • β'`: then `β'` is a multiple `i • β` of `β`.
  obtain ⟨i, -, hi, -⟩ := hβ.exists_eq_nsmul one_pos hβ' (S.nsmul_mem hβ' (m - 1)) (by
    rw [one_nsmul, h, ← succ_nsmul', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm)])
  have hk' : m * i * β k = 1 * β k := by
    simpa [hi, mul_assoc] using (congrFun h k).symm
  exact Nat.eq_one_of_mul_eq_one_right (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hk) hk')

end TauCeti

open TauCeti

namespace Matrix

variable {κ ι : Type*} [Fintype ι] {Φ : Matrix κ ι ℤ}

/-- A circuit of `Φ` with natural entries is a nonzero vector. -/
private theorem ne_zero_of_natCast_mem_circuits {β : ι → ℕ}
    (hβ : (fun i => (β i : ℤ)) ∈ Φ.circuits) : β ≠ 0 :=
  fun h => ne_zero_of_mem_circuits hβ (funext fun i => by simp [h])

/-- A solution supported in the support of a circuit `β` of `Φ` with natural entries is a natural
multiple of `β`. -/
private theorem exists_eq_nsmul_of_natCast_mem_circuits {β a : ι → ℕ}
    (hβ : (fun i => (β i : ℤ)) ∈ Φ.circuits) (ha : a ∈ Φ.solutionMonoid)
    (hsupp : support a ⊆ support β) : ∃ i : ℕ, a = i • β := by
  obtain ⟨t, ht⟩ := exists_eq_smul_of_mem_circuits hβ (mem_solutionMonoid.1 ha)
    ((support_comp_eq _ Nat.cast_eq_zero a).trans_subset
      (hsupp.trans_eq (support_comp_eq _ Nat.cast_eq_zero β).symm))
  obtain ⟨k, hk⟩ := Function.ne_iff.1 (ne_zero_of_natCast_mem_circuits hβ)
  -- The multiplier is nonnegative, as `a k ≥ 0` and `β k > 0`.
  have ht0 : 0 ≤ t := by
    have h := congrFun ht k
    simp only [Pi.smul_apply, smul_eq_mul] at h
    exact nonneg_of_mul_nonneg_left (h ▸ Int.natCast_nonneg _)
      (by simpa using Nat.pos_of_ne_zero hk)
  refine ⟨t.toNat, funext fun i => ?_⟩
  have h := congrFun ht i
  simp only [Pi.smul_apply, smul_eq_mul] at h ⊢
  rw [← Int.toNat_of_nonneg ht0] at h
  exact_mod_cast h

/-- Every nonzero solution `α` has in its support the support of a circuit of `Φ` with natural
entries. -/
private theorem exists_natCast_mem_circuits_support_subset {α : ι → ℕ}
    (hα : α ∈ Φ.solutionMonoid) (hα0 : α ≠ 0) :
    ∃ γ : ι → ℕ, (fun i => (γ i : ℤ)) ∈ Φ.circuits ∧ support γ ⊆ support α := by
  obtain ⟨c, hc, hcsupp, hsgn⟩ := exists_mem_circuits_support_subset
    (fun h => hα0 (funext fun i => by simpa using congrFun h i)) (mem_solutionMonoid.1 hα)
  rw [show support (fun i => (α i : ℤ)) = support α from support_comp_eq _ Nat.cast_eq_zero α]
    at hcsupp
  -- The circuit has the signs of `α`, so its entries are nonnegative.
  have hc0 (i : ι) : 0 ≤ c i := by
    by_cases hci : c i = 0
    · exact hci.ge
    · exact nonneg_of_mul_nonneg_left (hsgn i)
        (by simpa using Nat.pos_of_ne_zero (hcsupp (mem_support.2 hci)))
  obtain ⟨γ, rfl⟩ : ∃ γ : ι → ℕ, (fun i => (γ i : ℤ)) = c :=
    ⟨fun i => (c i).toNat, funext fun i => Int.toNat_of_nonneg (hc0 i)⟩
  exact ⟨γ, hc, (support_comp_eq _ Nat.cast_eq_zero γ).symm.trans_subset hcsupp⟩

/-- A circuit of `Φ` with natural entries is completely fundamental in the solution monoid. -/
private theorem isCompletelyFundamental_of_natCast_mem_circuits {β : ι → ℕ}
    (hβ : (fun i => (β i : ℤ)) ∈ Φ.circuits) :
    IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) β := by
  refine ⟨mem_solutionMonoid.2 (mulVec_eq_zero_of_mem_circuits hβ),
    ne_zero_of_natCast_mem_circuits hβ,
    fun n _ a _ ha _ h => ?_⟩
  obtain ⟨k, hk⟩ := Function.ne_iff.1 (ne_zero_of_natCast_mem_circuits hβ)
  -- The summand `a` is supported in the support of `β`, so it is a multiple of `β`.
  have hsupp : support a ⊆ support β := fun i hi => by
    have hi' := congrFun h i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi'
    simp only [mem_support] at hi ⊢
    rintro h0
    exact hi (by simp [h0] at hi'; omega)
  obtain ⟨i, rfl⟩ := exists_eq_nsmul_of_natCast_mem_circuits hβ ha hsupp
  have hin : i ≤ n := by
    have hk' := congrFun h k
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hk'
    exact Nat.le_of_mul_le_mul_right (by omega) (Nat.pos_of_ne_zero hk)
  refine ⟨i, hin, rfl, add_left_cancel (a := i • β) ?_⟩
  rw [← h, ← add_nsmul, Nat.add_sub_cancel' hin]

/-- A completely fundamental solution has minimal support among the nonzero solutions. -/
private theorem support_eq_of_isCompletelyFundamental {β a : ι → ℕ}
    (hβ : IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) β)
    (ha : a ∈ Φ.solutionMonoid) (ha0 : a ≠ 0) (hsupp : support a ⊆ support β) :
    support a = support β := by
  -- Write `n • β = a + (n • β - a)` for `n` the sum of the coordinates of `a`.
  set n := ∑ i, a i
  have hn : 0 < n := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 ha0
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero hk)
      (Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (Finset.mem_univ k))
  have hle : a ≤ n • β := fun i => by
    rcases eq_or_ne (a i) 0 with hi | hi
    · simp [hi]
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact le_trans (Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (Finset.mem_univ i))
        (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero (hsupp hi)))
  obtain ⟨i, -, rfl, -⟩ := hβ.exists_eq_nsmul hn ha
    (tsub_mem_solutionMonoid ha (nsmul_mem hβ.mem n) hle)
    (funext fun i => (Nat.add_sub_cancel' (hle i)).symm)
  have hi : i ≠ 0 := by rintro rfl; exact ha0 (zero_nsmul β)
  exact support_const_smul_of_ne_zero i β hi

/-- A nonzero solution of minimal support among the nonzero solutions that is not a proper multiple
of a solution is a circuit of `Φ`. -/
private theorem natCast_mem_circuits_of_minimal {β : ι → ℕ} (hβ : β ∈ Φ.solutionMonoid)
    (hβ0 : β ≠ 0)
    (hmin : ∀ a ∈ Φ.solutionMonoid, a ≠ 0 → support a ⊆ support β → support a = support β)
    (hprim : ∀ (m : ℕ) (β' : ι → ℕ), β' ∈ Φ.solutionMonoid → β = m • β' → m = 1) :
    (fun i => (β i : ℤ)) ∈ Φ.circuits := by
  -- A circuit `γ` with natural entries supported in the support of `β` has the support of `β`,
  -- so `β` is a multiple of `γ`, hence equal to it.
  obtain ⟨γ, hγ, hγβ⟩ := exists_natCast_mem_circuits_support_subset hβ hβ0
  have hγE : γ ∈ Φ.solutionMonoid := mem_solutionMonoid.2 (mulVec_eq_zero_of_mem_circuits hγ)
  have hγ0 : γ ≠ 0 := ne_zero_of_natCast_mem_circuits hγ
  obtain ⟨i, hi⟩ := exists_eq_nsmul_of_natCast_mem_circuits hγ hβ (hmin γ hγE hγ0 hγβ).ge
  rwa [hi, hprim i γ hγE hi, one_nsmul]

/-- **Completely fundamental solutions** (EC1 Proposition 4.5.10, (i) ⇔ (ii)): a vector is
completely fundamental in the solution monoid if and only if it is a nonzero solution of minimal
support among the nonzero solutions that is not a multiple `m • β'` of a solution `β'` with
`m ≠ 1`. -/
theorem isCompletelyFundamental_solutionMonoid_iff {β : ι → ℕ} :
    IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) β ↔
      β ∈ Φ.solutionMonoid ∧ β ≠ 0 ∧
        (∀ a ∈ Φ.solutionMonoid, a ≠ 0 → support a ⊆ support β → support a = support β) ∧
        ∀ (m : ℕ) (β' : ι → ℕ), β' ∈ Φ.solutionMonoid → β = m • β' → m = 1 :=
  ⟨fun h => ⟨h.mem, h.ne_zero, fun _ ha ha0 hsupp =>
      support_eq_of_isCompletelyFundamental h ha ha0 hsupp,
      fun _ _ hβ' hm => h.eq_one_of_eq_nsmul hβ' hm⟩,
    fun ⟨hβ, hβ0, hmin, hprim⟩ => isCompletelyFundamental_of_natCast_mem_circuits
      (natCast_mem_circuits_of_minimal hβ hβ0 hmin hprim)⟩

/-- The completely fundamental solutions are the circuits of `Φ` with nonnegative entries. -/
theorem isCompletelyFundamental_solutionMonoid_iff_natCast_mem_circuits {β : ι → ℕ} :
    IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) β ↔
      (fun i => (β i : ℤ)) ∈ Φ.circuits := by
  refine ⟨fun h => ?_, isCompletelyFundamental_of_natCast_mem_circuits⟩
  obtain ⟨hβ, hβ0, hmin, hprim⟩ := isCompletelyFundamental_solutionMonoid_iff.1 h
  exact natCast_mem_circuits_of_minimal hβ hβ0 hmin hprim

/-- A solution monoid has only finitely many completely fundamental elements. -/
theorem finite_setOf_isCompletelyFundamental_solutionMonoid (Φ : Matrix κ ι ℤ) :
    {β | IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) β}.Finite :=
  (Φ.circuits_finite.preimage (Nat.cast_injective.comp_left).injOn).subset fun _ h =>
    isCompletelyFundamental_solutionMonoid_iff_natCast_mem_circuits.1 h

/-- Every nonzero solution dominates, in its support, a completely fundamental solution. -/
theorem exists_isCompletelyFundamental_support_subset {α : ι → ℕ} (hα : α ∈ Φ.solutionMonoid)
    (hα0 : α ≠ 0) :
    ∃ β, IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) β ∧ support β ⊆ support α :=
  let ⟨γ, hγ, hγα⟩ := exists_natCast_mem_circuits_support_subset hα hα0
  ⟨γ, isCompletelyFundamental_of_natCast_mem_circuits hγ, hγα⟩

/-- The pivot of the elimination: for `b ≠ 0`, a coordinate `j` in the support of `b` at which the
ratio `a i / b i` is least over the support of `b`, so that `a j • b ≤ b j • a`. -/
private theorem exists_apply_ne_zero_smul_le_smul {ι : Type*} [Finite ι] (a b : ι → ℕ)
    (hb : b ≠ 0) : ∃ j, b j ≠ 0 ∧ a j • b ≤ b j • a := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hb
  obtain ⟨j, hj, hmin⟩ := (Finset.univ.filter fun i => b i ≠ 0).exists_min_image
    (fun i => (a i : ℚ) / b i) ⟨k, by simpa using hk⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmin
  refine ⟨j, hj, fun i => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne (b i) 0 with hi | hi
  · simp [hi]
  · have h := hmin i hi
    rw [div_le_div_iff₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hj))
      (Nat.cast_pos.2 (Nat.pos_of_ne_zero hi))] at h
    rw [mul_comm (b j)]
    exact_mod_cast h

/-- **The completely fundamental solutions generate the solution monoid up to saturation**: every
solution has a positive multiple that is a sum of completely fundamental solutions. -/
theorem nsmulSaturation_closure_setOf_isCompletelyFundamental (Φ : Matrix κ ι ℤ) :
    (AddSubmonoid.closure
        {β | IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) β}).nsmulSaturation =
      Φ.solutionMonoid := by
  refine le_antisymm ((AddSubmonoid.nsmulSaturation_le_iff_le (nsmulSaturated_solutionMonoid Φ)).2
    (AddSubmonoid.closure_le.2 fun _ h => h.mem)) fun α hα => ?_
  induction hn : (support α).ncard using Nat.strong_induction_on generalizing α with
  | _ n ih =>
  rcases eq_or_ne α 0 with rfl | hα0
  · exact zero_mem _
  -- Subtract from a multiple of `α` the multiple of a completely fundamental `β` that kills a
  -- coordinate, and apply the induction hypothesis to the remainder.
  obtain ⟨β, hβ, hsupp⟩ := exists_isCompletelyFundamental_support_subset hα hα0
  obtain ⟨j, hj, hle⟩ := exists_apply_ne_zero_smul_le_smul α β hβ.ne_zero
  have hmem := tsub_mem_solutionMonoid (nsmul_mem hβ.mem (α j)) (nsmul_mem hα (β j)) hle
  have hsub : support (β j • α - α j • β) ⊂ support α := by
    refine (Set.ssubset_iff_of_subset fun i hi => ?_).2 ⟨j, hsupp hj, by simp [mul_comm]⟩
    simp only [mem_support, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    rintro h0
    simp [h0] at hi
  obtain ⟨k, hk, hkmem⟩ := AddSubmonoid.mem_nsmulSaturation.1
    (ih _ (hn ▸ Set.ncard_lt_ncard hsub) _ hmem rfl)
  refine AddSubmonoid.mem_nsmulSaturation.2 ⟨k * β j, Nat.mul_pos hk (Nat.pos_of_ne_zero hj), ?_⟩
  have hsplit : (k * β j) • α = k • (β j • α - α j • β) + (k * α j) • β := by
    rw [mul_nsmul', mul_nsmul', ← nsmul_add,
      show β j • α - α j • β + α j • β = β j • α from funext fun i => Nat.sub_add_cancel (hle i)]
  rw [hsplit]
  exact add_mem hkmem (nsmul_mem (AddSubmonoid.subset_closure hβ) _)

end Matrix
