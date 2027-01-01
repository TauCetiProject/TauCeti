/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Saturation
public import TauCeti.Algebra.Group.Submonoid.NSMulSaturation

/-!
# Completely fundamental elements of an additive monoid

An element `β` of a subset `F` of an additive monoid is *completely fundamental* in `F` if it is
nonzero and the only ways to write a positive multiple `n • β` as a sum of two elements of `F` are
the sums `i • β + (n - i) • β`. For the monoid of lattice points of a rational cone without lines,
these are the primitive generators of the rays of the cone. In Stanley's theory of linear
homogeneous Diophantine systems they give the denominators of generating functions.

Completely fundamental elements cannot be avoided by a generating set, even up to saturation: if
every element of a submonoid `S` of a torsion-free commutative monoid has a positive multiple that
is a sum of elements of `T ⊆ S`, then `T` contains a positive multiple of every completely
fundamental element of `S`. So if `T` consists of completely fundamental elements, it contains all
of them.

## Main definitions

* `TauCeti.IsCompletelyFundamental F β`: `β` is completely fundamental in `F`.

## Main statements

* `TauCeti.IsCompletelyFundamental.anti`: a completely fundamental element of a set is completely
  fundamental in every subset that contains it.
* `TauCeti.isCompletelyFundamental_iff_of_addSaturated_comap`: the completely fundamental elements
  of a saturated submonoid, such as a face of a cone, are those of the whole monoid that it
  contains.
* `TauCeti.isCompletelyFundamental_multiples_iff`: `v ≠ 0` is the only completely fundamental
  element of the submonoid of its multiples.
* `TauCeti.IsCompletelyFundamental.exists_nsmul_mem_of_mem_nsmulSaturation_closure`: a set that
  generates a completely fundamental element up to saturation contains a positive multiple of it.
* `TauCeti.isCompletelyFundamental_iff_mem_of_le_nsmulSaturation_closure`: completely fundamental
  elements that generate a submonoid up to saturation are all of its completely fundamental
  elements.
* `TauCeti.isCompletelyFundamental_image_iff`: injective additive homomorphisms preserve and
  reflect completely fundamental elements.
* `TauCeti.isCompletelyFundamental_addEquiv_apply_iff`: so do additive equivalences between
  submonoids.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd ed., Cambridge University Press, 2012,
  §4.5, the definition before Proposition 4.5.10.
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

/-- Let `T ≤ S` be submonoids such that a sum of two elements of `S` lies in `T` only if both
summands do. Then the completely fundamental elements of `T` are the completely fundamental elements
of `S` that lie in `T`. -/
theorem isCompletelyFundamental_iff_of_addSaturated_comap {M : Type*} [AddMonoid M]
    {S T : AddSubmonoid M} {β : M} (hTS : T ≤ S) (hT : (T.comap S.subtype).AddSaturated) :
    IsCompletelyFundamental (T : Set M) β ↔ IsCompletelyFundamental (S : Set M) β ∧ β ∈ T := by
  refine ⟨fun h => ⟨⟨hTS h.mem, h.ne_zero, fun n hn a a' ha ha' hsum => ?_⟩, h.mem⟩,
    fun ⟨h, hβ⟩ => h.anti hTS hβ⟩
  have hmem : a + a' ∈ T := hsum ▸ T.nsmul_mem h.mem n
  obtain ⟨haT, haT'⟩ := hT (x := ⟨a, ha⟩) (y := ⟨a', ha'⟩) hmem
  exact h.exists_eq_nsmul hn haT haT' hsum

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

section Generation

variable {M : Type*} [AddCommMonoid M] [IsAddTorsionFree M] {S : AddSubmonoid M} {T : Set M}
  {β : M}

/-- In a torsion-free additive commutative monoid, let `β` be completely fundamental in a submonoid
`S`. If a positive multiple of `β` is a sum of elements of `T ⊆ S`, then `T` contains a positive
multiple of `β`. -/
theorem IsCompletelyFundamental.exists_nsmul_mem_of_mem_nsmulSaturation_closure
    (hβ : IsCompletelyFundamental (S : Set M) β) (hT : T ⊆ S)
    (h : β ∈ (AddSubmonoid.closure T).nsmulSaturation) : ∃ n, 0 < n ∧ n • β ∈ T := by
  obtain ⟨n, hn, hnT⟩ := AddSubmonoid.mem_nsmulSaturation.1 h
  obtain ⟨l, hl, hsum⟩ := AddSubmonoid.exists_multiset_of_mem_closure hnT
  have hnβ : n • β ≠ 0 := by simpa [hβ.ne_zero] using hn.ne'
  -- Some term `t` of the sum is nonzero; split `n • β` into `t` and the sum of the other terms.
  obtain ⟨t, htl, ht0⟩ : ∃ t ∈ l, t ≠ 0 := by
    by_contra! h0
    exact hnβ (hsum ▸ Multiset.sum_eq_zero h0)
  obtain ⟨l, rfl⟩ := Multiset.exists_cons_of_mem htl
  rw [Multiset.sum_cons] at hsum
  obtain ⟨i, -, rfl, -⟩ := hβ.exists_eq_nsmul hn (hT (hl t htl))
    (S.multiset_sum_mem l fun s hs => hT (hl s (Multiset.mem_cons_of_mem hs))) hsum.symm
  exact ⟨i, Nat.pos_of_ne_zero fun hi => ht0 (by rw [hi, zero_nsmul]), hl _ htl⟩

/-- In a torsion-free additive commutative monoid, if completely fundamental elements of a
submonoid `S` generate `S` up to saturation, then they are all the completely fundamental elements
of `S`. -/
theorem isCompletelyFundamental_iff_mem_of_le_nsmulSaturation_closure
    (hT : ∀ t ∈ T, IsCompletelyFundamental (S : Set M) t)
    (hS : S ≤ (AddSubmonoid.closure T).nsmulSaturation) :
    IsCompletelyFundamental (S : Set M) β ↔ β ∈ T := by
  refine ⟨fun hβ => ?_, hT β⟩
  obtain ⟨n, -, hn⟩ := hβ.exists_nsmul_mem_of_mem_nsmulSaturation_closure
    (fun t ht => (hT t ht).mem) (hS hβ.mem)
  rwa [(hT _ hn).eq_one_of_eq_nsmul hβ.mem rfl, one_nsmul] at hn

end Generation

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

/-- An additive equivalence between two submonoids preserves and reflects their completely
fundamental elements. -/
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
