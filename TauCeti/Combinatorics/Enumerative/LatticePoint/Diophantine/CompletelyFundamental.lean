/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Submonoid.NSMulSaturation
public import TauCeti.Combinatorics.Enumerative.LatticePoint.Diophantine.Monoid
public import TauCeti.Combinatorics.GraverBasis
import Mathlib.Data.Set.Card
import TauCeti.Data.Nat.MinRatio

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
nonnegative entries. In particular there are only finitely many of them. The support of every
nonzero solution `α` contains the support of a completely fundamental solution `β`, and
subtracting from a multiple of `α` the multiple of `β` that kills a coordinate leaves a solution of
smaller support.
Hence every solution has a positive multiple that is a sum of completely fundamental solutions:
they generate `E_Φ` up to saturation.

## Main definitions

* `TauCeti.IsCompletelyFundamental F β`: `β` is completely fundamental in `F`.

## Main statements

* `TauCeti.IsCompletelyFundamental.anti`: a completely fundamental element of a set is completely
  fundamental in every subset that contains it.
* `TauCeti.isCompletelyFundamental_multiples_iff`: `v ≠ 0` is the only completely fundamental
  element of the submonoid of its multiples.
* `TauCeti.isCompletelyFundamental_image_iff`: injective additive homomorphisms preserve and
  reflect completely fundamental elements.
* `TauCeti.isCompletelyFundamental_addEquiv_apply_iff`: so do additive equivalences between
  submonoids, such as `Matrix.slackEquiv`.
* `Matrix.isCompletelyFundamental_solutionMonoid_iff`: the completely fundamental elements of
  `E_Φ` are its nonzero elements of minimal support that are not a proper multiple of a solution.
* `Matrix.isCompletelyFundamental_solutionMonoid_iff_natCast_mem_circuits`: they are the circuits
  of `Φ` with nonnegative entries.
* `Matrix.exists_eq_nsmul_of_isCompletelyFundamental`: a solution supported in the support of a
  completely fundamental solution `β` is a multiple of `β`.
* `Matrix.eq_of_isCompletelyFundamental_of_support_subset`: distinct completely fundamental
  solutions have incomparable supports.
* `Matrix.finite_setOf_isCompletelyFundamental_solutionMonoid`: there are finitely many of them.
* `Matrix.exists_isCompletelyFundamental_support_subset`: every nonzero solution has support
  containing that of a completely fundamental one.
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

/-- A completely fundamental element of a set is completely fundamental in every subset that
contains it. -/
theorem IsCompletelyFundamental.anti {M : Type*} [AddMonoid M] {F G : Set M} {β : M}
    (hβ : IsCompletelyFundamental G β) (hFG : F ⊆ G) (hβF : β ∈ F) :
    IsCompletelyFundamental F β :=
  ⟨hβF, hβ.ne_zero, fun _ hn _ _ ha ha' h => hβ.exists_eq_nsmul hn (hFG ha) (hFG ha') h⟩

/-- In a torsion-free additive monoid, a completely fundamental element of a submonoid is not a
proper multiple of an element of the submonoid. -/
theorem IsCompletelyFundamental.eq_one_of_eq_nsmul {M : Type*} [AddMonoid M]
    [IsAddTorsionFree M] {S : AddSubmonoid M} {β β' : M} {m : ℕ}
    (hβ : IsCompletelyFundamental (S : Set M) β) (hβ' : β' ∈ S) (h : β = m • β') : m = 1 := by
  have hm : m ≠ 0 := by rintro rfl; exact hβ.ne_zero (by simp [h])
  -- Split `β = m • β'` as `β' + (m - 1) • β'`: then `β'` is `0` or `β`.
  obtain ⟨i, hi1, hi, hi'⟩ := hβ.exists_eq_nsmul one_pos hβ' (S.nsmul_mem hβ' (m - 1)) (by
    rw [one_nsmul, h, ← succ_nsmul', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm)])
  obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 hi1
  · exact absurd (by rw [h, hi, zero_nsmul, nsmul_zero]) hβ.ne_zero
  · rw [one_nsmul] at hi
    rw [hi, Nat.sub_self, zero_nsmul, nsmul_eq_zero_iff_left hβ.ne_zero] at hi'
    omega

/-- In a torsion-free cancellative additive monoid, the only completely fundamental element of the
submonoid of the multiples of `v ≠ 0` is `v`. -/
@[simp]
theorem isCompletelyFundamental_multiples_iff {M : Type*} [AddCancelMonoid M]
    [IsAddTorsionFree M] {v β : M} (hv : v ≠ 0) :
    IsCompletelyFundamental (AddSubmonoid.multiples v : Set M) β ↔ β = v := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := (AddSubmonoid.mem_multiples_iff _ _).1 h.mem
    rw [h.eq_one_of_eq_nsmul (AddSubmonoid.mem_multiples v) rfl, one_nsmul]
  · rintro rfl
    refine ⟨AddSubmonoid.mem_multiples β, hv, fun n _ a a' ha ha' h => ?_⟩
    obtain ⟨i, rfl⟩ := (AddSubmonoid.mem_multiples_iff _ _).1 ha
    obtain ⟨j, rfl⟩ := (AddSubmonoid.mem_multiples_iff _ _).1 ha'
    obtain rfl : n = i + j :=
      IsAddTorsionFree.nsmul_left_injective hv (h.trans (add_nsmul β i j).symm)
    exact ⟨i, Nat.le_add_right i j, rfl, by rw [Nat.add_sub_cancel_left]⟩

section Map

variable {M N : Type*} [AddMonoid M] [AddMonoid N]

/-- An injective additive homomorphism preserves and reflects completely fundamental elements. -/
theorem isCompletelyFundamental_image_iff {G : Type*} [FunLike G M N] [AddMonoidHomClass G M N]
    {f : G} (hf : Injective f) {F : Set M} {β : M} :
    IsCompletelyFundamental (f '' F) (f β) ↔ IsCompletelyFundamental F β := by
  refine ⟨fun h => ⟨hf.mem_set_image.1 h.mem, fun h0 => h.ne_zero (by rw [h0, map_zero]),
    fun n hn a a' ha ha' hsum => ?_⟩, fun h => ⟨Set.mem_image_of_mem f h.mem,
    (map_ne_zero_iff f hf).2 h.ne_zero, ?_⟩⟩
  · obtain ⟨i, hi, h₁, h₂⟩ := h.exists_eq_nsmul hn (Set.mem_image_of_mem f ha)
      (Set.mem_image_of_mem f ha') (by rw [← map_nsmul, hsum, map_add])
    exact ⟨i, hi, hf (by rw [h₁, map_nsmul]), hf (by rw [h₂, map_nsmul])⟩
  · rintro n hn _ _ ⟨a, ha, rfl⟩ ⟨a', ha', rfl⟩ hsum
    obtain ⟨i, hi, rfl, rfl⟩ := h.exists_eq_nsmul hn ha ha'
      (hf (by rw [map_nsmul, hsum, map_add]))
    exact ⟨i, hi, map_nsmul f i β, map_nsmul f (n - i) β⟩

/-- An additive equivalence between two submonoids, such as `Matrix.slackEquiv`, preserves and
reflects their completely fundamental elements. -/
@[simp]
theorem isCompletelyFundamental_addEquiv_apply_iff {S : AddSubmonoid M} {T : AddSubmonoid N}
    (e : S ≃+ T) {x : S} :
    IsCompletelyFundamental (T : Set N) (e x : N) ↔
      IsCompletelyFundamental (S : Set M) (x : M) := by
  -- Both sides say that the element is completely fundamental in the whole submonoid.
  have hS := isCompletelyFundamental_image_iff (f := S.subtype) S.subtype_injective
    (F := Set.univ) (β := x)
  have hT := isCompletelyFundamental_image_iff (f := T.subtype) T.subtype_injective
    (F := Set.univ) (β := e x)
  have he := isCompletelyFundamental_image_iff (f := e) e.injective (F := Set.univ) (β := x)
  simp only [Set.image_univ, AddSubmonoid.coe_subtype, Subtype.range_coe_subtype,
    SetLike.setOfPred_mem_eq, EquivLike.range_eq_univ] at hS hT he
  rw [hT, he, hS]

end Map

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

/-- A solution supported in the support of a completely fundamental solution `β` is a natural
multiple of `β`. -/
theorem exists_eq_nsmul_of_isCompletelyFundamental {β a : ι → ℕ}
    (hβ : IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) β)
    (ha : a ∈ Φ.solutionMonoid) (hsupp : support a ⊆ support β) : ∃ i : ℕ, a = i • β :=
  exists_eq_nsmul_of_natCast_mem_circuits
    (isCompletelyFundamental_solutionMonoid_iff_natCast_mem_circuits.1 hβ) ha hsupp

/-- Distinct completely fundamental solutions have incomparable supports. In particular, a
completely fundamental solution is determined by its support. -/
theorem eq_of_isCompletelyFundamental_of_support_subset {β γ : ι → ℕ}
    (hβ : IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) β)
    (hγ : IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) γ)
    (hsupp : support γ ⊆ support β) : γ = β := by
  obtain ⟨n, hn⟩ := exists_eq_nsmul_of_isCompletelyFundamental hβ hγ.mem hsupp
  rwa [hγ.eq_one_of_eq_nsmul hβ.mem hn, one_nsmul] at hn

/-- A solution monoid has only finitely many completely fundamental elements. -/
theorem finite_setOf_isCompletelyFundamental_solutionMonoid (Φ : Matrix κ ι ℤ) :
    {β | IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) β}.Finite :=
  (Φ.circuits_finite.preimage (Nat.cast_injective.comp_left).injOn).subset fun _ h =>
    isCompletelyFundamental_solutionMonoid_iff_natCast_mem_circuits.1 h

/-- The support of every nonzero solution contains the support of a completely fundamental
solution. -/
theorem exists_isCompletelyFundamental_support_subset {α : ι → ℕ} (hα : α ∈ Φ.solutionMonoid)
    (hα0 : α ≠ 0) :
    ∃ β, IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) β ∧ support β ⊆ support α :=
  let ⟨γ, hγ, hγα⟩ := exists_natCast_mem_circuits_support_subset hα hα0
  ⟨γ, isCompletelyFundamental_of_natCast_mem_circuits hγ, hγα⟩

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
