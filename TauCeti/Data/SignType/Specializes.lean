/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Sign.Defs
public import Mathlib.Algebra.Notation.Support
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Order.Preorder.Chain
public import TauCeti.Data.Finset.Chain

/-!
# Specialization of sign vectors

A sign vector `τ : ι → SignType` specializes `σ` when it is obtained from `σ` by replacing some
of its signs with zero. This is a partial order on sign vectors: the face order of sign cells of
an arrangement, and, read upwards, the order of the critical points of the Euclidean quartic.

## Main definitions

* `TauCeti.SignSpecializes τ σ`: each coordinate of `τ` is zero or equal to that of `σ`.
* `TauCeti.signSupport σ`: the finite set of coordinates where `σ` is nonzero.

## Main results

* `TauCeti.SignSpecializes.refl`, `TauCeti.SignSpecializes.trans`,
  `TauCeti.SignSpecializes.antisymm`: specialization is a partial order (an `IsPartialOrder`
  instance).
* `TauCeti.SignSpecializes.neg`: specialization is preserved by negation.
* `TauCeti.SignSpecializes.eq_piecewise`: a specialization of `σ` is the restriction of `σ` to
  its support, and `TauCeti.signSpecializes_iff_signSupport_subset`: two specializations of `σ`
  are comparable exactly as their supports are.
* `TauCeti.exists_forall_signSpecializes_of_isChain`: a chain of sign vectors has an upper bound
  supported on the union of the supports of its members.
* `TauCeti.card_le_card_of_isChain_of_signSupport_subset`: a chain of nonzero sign vectors
  supported in `T` has at most `#T` elements.

`SignSpecializes`, `signSpecializes_iff`, `SignSpecializes.refl` and `SignSpecializes.trans` are
adapted from `Mei/Geometry/Convex/Polyhedron/SignCell.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`a79c57178cc83666fc244ca6e6eeaa722e9b8bc7` (Apache 2.0).
-/

public section

namespace TauCeti

variable {ι : Type*}

/-- A sign assignment specializes another by replacing some of its signs with zero. -/
def SignSpecializes (τ σ : ι → SignType) : Prop := ∀ j, τ j = 0 ∨ τ j = σ j

/-- A specialization replaces each sign with zero or retains it. -/
theorem signSpecializes_iff {τ σ : ι → SignType} :
    SignSpecializes τ σ ↔ ∀ j, τ j = 0 ∨ τ j = σ j := (Iff.rfl)

instance [Fintype ι] (τ σ : ι → SignType) : Decidable (SignSpecializes τ σ) :=
  decidable_of_iff' _ signSpecializes_iff

/-- Each sign assignment specializes itself. -/
@[refl] theorem SignSpecializes.refl {σ : ι → SignType} : SignSpecializes σ σ :=
  fun _ => Or.inr rfl

/-- Specializing twice is again a specialization. -/
@[trans] theorem SignSpecializes.trans {ρ τ σ : ι → SignType}
    (hρτ : SignSpecializes ρ τ) (hτσ : SignSpecializes τ σ) : SignSpecializes ρ σ := by
  intro j
  rcases hρτ j with hz | ht
  · exact Or.inl hz
  · rcases hτσ j with hz | hs
    · exact Or.inl (ht.trans hz)
    · exact Or.inr (ht.trans hs)

/-- A specialization agrees with the original assignment at its nonzero coordinates. -/
theorem SignSpecializes.apply_eq {τ σ : ι → SignType} (h : SignSpecializes τ σ) {j : ι}
    (hj : τ j ≠ 0) : σ j = τ j :=
  ((h j).resolve_left hj).symm

/-- Two sign assignments that specialize each other are equal. -/
theorem SignSpecializes.antisymm {τ σ : ι → SignType} (hτσ : SignSpecializes τ σ)
    (hστ : SignSpecializes σ τ) : τ = σ := by
  funext j
  rcases hτσ j with hτ | hτ
  · rcases hστ j with hσ | hσ
    · exact hτ.trans hσ.symm
    · exact hσ.symm
  · exact hτ

/-- Negating both sign assignments preserves specialization. -/
theorem SignSpecializes.neg {τ σ : ι → SignType} (h : SignSpecializes τ σ) :
    SignSpecializes (-τ) (-σ) := fun j =>
  (h j).imp SignType.neg_eq_zero_iff.2 (congrArg Neg.neg)

/-- Specialization is a partial order on sign assignments. -/
instance : IsPartialOrder (ι → SignType) SignSpecializes where
  refl _ := SignSpecializes.refl
  trans _ _ _ := SignSpecializes.trans
  antisymm _ _ := SignSpecializes.antisymm

/-! ### The support of a sign vector -/

/-- The restriction `T.piecewise σ 0` of `σ` to a set `T` of coordinates specializes `σ`. -/
theorem signSpecializes_piecewise [DecidableEq ι] (σ : ι → SignType) (T : Finset ι) :
    SignSpecializes (T.piecewise σ 0) σ := signSpecializes_iff.2 fun j => by
  by_cases h : j ∈ T
  · exact .inr (Finset.piecewise_eq_of_mem _ _ _ h)
  · exact .inl (Finset.piecewise_eq_of_notMem _ _ _ h)

section Support

variable [Fintype ι]

/-- The support of a sign vector: the coordinates where it is nonzero. -/
def signSupport (σ : ι → SignType) : Finset ι := {j | σ j ≠ 0}

@[simp] theorem mem_signSupport {σ : ι → SignType} {j : ι} : j ∈ signSupport σ ↔ σ j ≠ 0 := by
  simp [signSupport]

/-- The support as a finite set is Mathlib's `Function.support`. -/
@[simp, norm_cast] theorem coe_signSupport (σ : ι → SignType) :
    (signSupport σ : Set ι) = Function.support σ := by
  ext
  simp

@[simp] theorem signSupport_neg (σ : ι → SignType) : signSupport (-σ) = signSupport σ := by
  ext
  simp [SignType.neg_eq_zero_iff]

@[simp] theorem signSupport_eq_empty {σ : ι → SignType} : signSupport σ = ∅ ↔ σ = 0 := by
  simp [Finset.eq_empty_iff_forall_notMem, funext_iff]

theorem signSupport_nonempty {σ : ι → SignType} : (signSupport σ).Nonempty ↔ σ ≠ 0 := by
  rw [← Finset.ne_empty_iff_nonempty, Ne, signSupport_eq_empty]

/-- The support of a specialization is contained in the original support. -/
theorem SignSpecializes.signSupport_subset {τ σ : ι → SignType} (h : SignSpecializes τ σ) :
    signSupport τ ⊆ signSupport σ := fun j hj => by
  rw [mem_signSupport] at hj ⊢
  rwa [h.apply_eq hj]

/-- A specialization with the same support is the original sign vector. -/
theorem SignSpecializes.eq_of_signSupport_subset {τ σ : ι → SignType} (h : SignSpecializes τ σ)
    (h' : signSupport σ ⊆ signSupport τ) : τ = σ := by
  funext j
  by_cases hj : τ j = 0
  · by_contra hne
    exact mem_signSupport.1 (h' (mem_signSupport.2 fun hσ => hne (hj.trans hσ.symm))) hj
  · exact (h.apply_eq hj).symm

/-- Two specializations of a common `σ` are comparable exactly as their supports are. -/
theorem signSpecializes_iff_signSupport_subset {τ τ' σ : ι → SignType}
    (hτ : SignSpecializes τ σ) (hτ' : SignSpecializes τ' σ) :
    SignSpecializes τ τ' ↔ signSupport τ ⊆ signSupport τ' := by
  refine ⟨SignSpecializes.signSupport_subset, fun h => signSpecializes_iff.2 fun j =>
    or_iff_not_imp_left.2 fun hj => ?_⟩
  rw [← hτ'.apply_eq (mem_signSupport.1 (h (mem_signSupport.2 hj))), hτ.apply_eq hj]

variable [DecidableEq ι]

/-- The restriction of `σ` to a part `T` of its support has support `T`. -/
theorem signSupport_piecewise {σ : ι → SignType} {T : Finset ι} (hT : T ⊆ signSupport σ) :
    signSupport (T.piecewise σ 0) = T := by
  ext j
  rw [mem_signSupport]
  by_cases h : j ∈ T
  · rw [Finset.piecewise_eq_of_mem _ _ _ h]
    exact iff_of_true (mem_signSupport.1 (hT h)) h
  · rw [Finset.piecewise_eq_of_notMem _ _ _ h]
    exact iff_of_false (not_not.2 rfl) h

/-- A specialization of `σ` is the restriction of `σ` to its support. -/
theorem SignSpecializes.eq_piecewise {τ σ : ι → SignType} (h : SignSpecializes τ σ) :
    τ = (signSupport τ).piecewise σ 0 := by
  funext j
  by_cases hj : j ∈ signSupport τ
  · rw [Finset.piecewise_eq_of_mem _ _ _ hj]
    exact (h.apply_eq (mem_signSupport.1 hj)).symm
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hj]
    exact not_not.1 (mt mem_signSupport.2 hj)

end Support

/-! ### Finite chains of sign vectors -/

section Chain

/-- **A chain of sign vectors has an upper bound** for specialization whose support is the union of
the supports of the members of the chain. -/
theorem exists_forall_signSpecializes_of_isChain {s : Set (ι → SignType)}
    (hs : IsChain SignSpecializes s) :
    ∃ σ : ι → SignType, (∀ r ∈ s, SignSpecializes r σ) ∧ ∀ i, σ i ≠ 0 ↔ ∃ r ∈ s, r i ≠ 0 := by
  classical
  let σ : ι → SignType := fun i ↦ if h : ∃ r ∈ s, r i ≠ 0 then h.choose i else 0
  have hσ {r : ι → SignType} (hr : r ∈ s) {i : ι} (hi : r i ≠ 0) : σ i = r i := by
    have h : ∃ r ∈ s, r i ≠ 0 := ⟨r, hr, hi⟩
    have hi' : σ i = h.choose i := dite_eq_left h
    rw [hi']
    rcases eq_or_ne h.choose r with heq | hne
    · rw [heq]
    rcases hs h.choose_spec.1 hr hne with h' | h'
    · exact (h'.apply_eq h.choose_spec.2).symm
    · exact h'.apply_eq hi
  refine ⟨σ, fun r hr ↦ signSpecializes_iff.2 fun i ↦ ?_, fun i ↦ ⟨fun hi ↦ ?_, ?_⟩⟩
  · exact or_iff_not_imp_left.2 fun hi ↦ (hσ hr hi).symm
  · by_contra h
    exact hi (dite_eq_right h)
  · rintro ⟨r, hr, hi⟩
    rwa [hσ hr hi]

variable [Fintype ι]

/-- In a chain of sign vectors, the support determines the element. -/
theorem injOn_signSupport_of_isChain {s : Set (ι → SignType)} (hs : IsChain SignSpecializes s) :
    Set.InjOn signSupport s := fun τ hτ σ hσ h => by
  rcases hs.total hτ hσ with h' | h'
  · exact h'.eq_of_signSupport_subset h.ge
  · exact (h'.eq_of_signSupport_subset h.le).symm

/-- The supports of a chain of sign vectors form a chain of finite sets. -/
theorem isChain_image_signSupport {s : Set (ι → SignType)} (hs : IsChain SignSpecializes s) :
    IsChain (· ⊆ ·) (signSupport '' s) :=
  hs.image_of_map_rel SignSpecializes (· ⊆ ·) signSupport fun _ _ =>
    SignSpecializes.signSupport_subset

/-- A chain of nonzero sign vectors supported in `T` has at most `#T` elements. -/
theorem card_le_card_of_isChain_of_signSupport_subset {s : Finset (ι → SignType)}
    (hs : IsChain SignSpecializes (s : Set (ι → SignType))) {T : Finset ι}
    (hT : ∀ σ ∈ s, σ ≠ 0 ∧ signSupport σ ⊆ T) : s.card ≤ T.card := by
  classical
  rw [← Finset.card_image_of_injOn (injOn_signSupport_of_isChain hs)]
  refine Finset.card_le_of_isChain (by simpa using isChain_image_signSupport hs) fun S hS => ?_
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hS
  exact ⟨signSupport_nonempty.2 (hT σ hσ).1, (hT σ hσ).2⟩

end Chain

end TauCeti
