/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.CharZero
import TauCeti.Algebra.BigOperators.Finset.Involution

/-!
# Sign-reversing involutions

Let `X` be a finite set whose elements carry signs `ε x = ±1`. A sign-reversing involution of `X`
is an involution of `X` that reverses the sign of every point it moves and whose fixed points are
all positive. The moved points then cancel in pairs, so the number of fixed points is the sum of
the signs over `X`. This turns an identity between signed counts into a statement about the fixed
points of one map, and it is the input of the Garsia–Milne involution principle.

An involution of `X` is recorded as a function on the ambient type that is the identity outside
`X`. Two sign-reversing involutions of `X` are therefore equal as soon as they agree on `X`.

## Main definitions

* `TauCeti.SignReversingInvolution X ε`: the sign-reversing involutions of `X` with signs `ε`.
* `TauCeti.SignReversingInvolution.fixedSumNegEquivPos`: the bijection from the fixed points and the
  negative points, taken together, onto the positive points.

## Main results

* `TauCeti.SignReversingInvolution.bijOn_neg`: the negative points are mapped bijectively onto the
  positive points that are moved.
* `TauCeti.SignReversingInvolution.card_fixed`: the number of fixed points is `∑ x ∈ X, ε x`.
* `TauCeti.SignReversingInvolution.sum_fixed_add_sum_neg`: for an invariant weight, the fixed points
  and the negative points together have the same total weight as the positive points.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §2.6, equation (2.31) and the discussion before it.
* C. Defant, *EnumerativeCombinatorics* (AxiomMath, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`:
  `EnumerativeCombinatorics.IsSignReversingInvolution` in
  `EnumerativeCombinatorics/Definitions.lean` and
  `EnumerativeCombinatorics.IsSignReversingInvolution.card_fixed_eq_sum` in
  `EnumerativeCombinatorics/InclusionExclusion/SignReversingInvolution.lean`.
-/

public section

open Finset

namespace TauCeti

variable {ι : Type*} {X : Finset ι} {ε : ι → ℤˣ}

/-- A sign-reversing involution of a finite set `X` with signs `ε`: an involution of `X` that
reverses the sign of each point it moves and whose fixed points in `X` are positive. The underlying
function is defined on the whole ambient type and is the identity outside `X`. -/
structure SignReversingInvolution (X : Finset ι) (ε : ι → ℤˣ) where
  /-- The underlying function. Use the coercion to functions instead. -/
  toFun : ι → ι
  map_mem' : ∀ x ∈ X, toFun x ∈ X
  map_of_notMem' : ∀ x ∉ X, toFun x = x
  map_map' : ∀ x ∈ X, toFun (toFun x) = x
  sign_map' : ∀ x ∈ X, toFun x ≠ x → ε (toFun x) = -ε x
  sign_eq_one' : ∀ x ∈ X, toFun x = x → ε x = 1

namespace SignReversingInvolution

instance : FunLike (SignReversingInvolution X ε) ι ι where
  coe := toFun
  coe_injective τ σ h := by cases τ; cases σ; congr

@[simp] theorem coe_mk (f : ι → ι) (h₁ h₂ h₃ h₄ h₅) :
    ⇑(⟨f, h₁, h₂, h₃, h₄, h₅⟩ : SignReversingInvolution X ε) = f := (rfl)

@[simp] theorem toFun_eq_coe (τ : SignReversingInvolution X ε) : τ.toFun = τ := (rfl)

variable (τ : SignReversingInvolution X ε) {x : ι}

@[simp] theorem map_of_notMem (hx : x ∉ X) : τ x = x := τ.map_of_notMem' x hx

/-- Sign-reversing involutions of `X` that agree on `X` are equal. -/
@[ext] theorem ext {τ σ : SignReversingInvolution X ε} (h : ∀ x ∈ X, τ x = σ x) : τ = σ :=
  DFunLike.ext _ _ fun x ↦ by
    by_cases hx : x ∈ X
    · exact h x hx
    · rw [τ.map_of_notMem hx, σ.map_of_notMem hx]

@[simp] theorem map_map (x : ι) : τ (τ x) = x := by
  by_cases hx : x ∈ X
  · exact τ.map_map' x hx
  · rw [τ.map_of_notMem hx, τ.map_of_notMem hx]

theorem involutive : Function.Involutive τ := τ.map_map

@[simp] theorem map_mem_iff : τ x ∈ X ↔ x ∈ X :=
  ⟨fun h ↦ τ.map_map x ▸ τ.map_mem' _ h, τ.map_mem' x⟩

/-- A sign-reversing involution reverses the sign of each point it moves. -/
theorem sign_map (h : τ x ≠ x) : ε (τ x) = -ε x :=
  τ.sign_map' x (by_contra fun hx ↦ h (τ.map_of_notMem hx)) h

/-- The fixed points in `X` of a sign-reversing involution of `X` are positive. -/
theorem sign_eq_one (hx : x ∈ X) (h : τ x = x) : ε x = 1 := τ.sign_eq_one' x hx h

/-- A sign-reversing involution of `X` moves every negative point of `X`. -/
theorem map_ne_self (hx : x ∈ X) (h : ε x = -1) : τ x ≠ x := fun hfix ↦
  units_ne_neg_self 1 ((τ.sign_eq_one hx hfix).symm.trans h)

/-- A sign-reversing involution of `X` sends negative points of `X` to positive points. -/
theorem sign_map_of_neg (hx : x ∈ X) (h : ε x = -1) : ε (τ x) = 1 := by
  rw [τ.sign_map (τ.map_ne_self hx h), h, neg_neg]

/-- A sign-reversing involution of `X` maps the negative points of `X` bijectively onto the positive
points of `X` that it moves. -/
theorem bijOn_neg :
    Set.BijOn τ {x | x ∈ X ∧ ε x = -1} {x | x ∈ X ∧ ε x = 1 ∧ τ x ≠ x} := by
  refine Set.InvOn.bijOn (f' := τ) ⟨fun x _ ↦ τ.map_map x, fun x _ ↦ τ.map_map x⟩ ?_ ?_
  · exact fun x ⟨hx, h⟩ ↦ ⟨τ.map_mem_iff.2 hx, τ.sign_map_of_neg hx h,
      by simpa using (τ.map_ne_self hx h).symm⟩
  · exact fun x ⟨hx, h, hne⟩ ↦ ⟨τ.map_mem_iff.2 hx, by rw [τ.sign_map hne, h]⟩

variable [DecidableEq ι]

/-- The bijection defined by a sign-reversing involution `τ` of `X` from the fixed points and the
negative points of `X`, taken together, onto the positive points of `X`: fixed points are
sent to themselves, and negative points to their images under `τ`. -/
def fixedSumNegEquivPos :
    {x // x ∈ X ∧ τ x = x} ⊕ {x // x ∈ X ∧ ε x = -1} ≃ {x // x ∈ X ∧ ε x = 1} where
  toFun := Sum.elim (fun x ↦ ⟨x, x.property.1, τ.sign_eq_one x.property.1 x.property.2⟩)
    fun x ↦ ⟨τ x, τ.map_mem_iff.2 x.property.1, τ.sign_map_of_neg x.property.1 x.property.2⟩
  invFun x := if h : τ x = x then .inl ⟨x, x.property.1, h⟩ else
    .inr ⟨τ x, τ.map_mem_iff.2 x.property.1, by rw [τ.sign_map h, x.property.2]⟩
  left_inv := by
    rintro (x | x)
    · simp [x.property.2]
    · simp [(τ.map_ne_self x.property.1 x.property.2).symm]
  right_inv x := by by_cases h : τ x = x <;> simp [h]

@[simp] theorem coe_fixedSumNegEquivPos_inl (x : {x // x ∈ X ∧ τ x = x}) :
    (τ.fixedSumNegEquivPos (.inl x) : ι) = x := (rfl)

@[simp] theorem coe_fixedSumNegEquivPos_inr (x : {x // x ∈ X ∧ ε x = -1}) :
    (τ.fixedSumNegEquivPos (.inr x) : ι) = τ x := (rfl)

/-- For a weight on `X` invariant under a sign-reversing involution of `X`, the fixed points and the
negative points of `X` together have the same total weight as the positive points of `X`. -/
theorem sum_fixed_add_sum_neg {M : Type*} [AddCommMonoid M] {f : ι → M}
    (hf : ∀ x ∈ X, f (τ x) = f x) :
    ∑ x ∈ X with τ x = x, f x + ∑ x ∈ X with ε x = -1, f x = ∑ x ∈ X with ε x = 1, f x := by
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_eq_sum_of_involution X τ (fun x ↦ τ.map_mem_iff.2) (fun x _ ↦ τ.map_map x)
    (fun x hx h ↦ by simp [h, τ.sign_eq_one hx h, units_ne_neg_self]) fun x hx h ↦ ?_
  obtain hx' | hx' := Int.units_eq_one_or (ε x) <;>
    simp [h, h.symm, hf x hx, τ.sign_map h, hx', units_ne_neg_self, neg_eq_iff_eq_neg]

/-- **Counting by a sign-reversing involution** (Stanley, (2.31)): the number of fixed points in `X`
is the sum of the signs over `X`. By `Finset.sum_units_eq_card_filter_sub_card_filter` this is the
number of positive points minus the number of negative points. -/
theorem card_fixed : (#{x ∈ X | τ x = x} : ℤ) = ∑ x ∈ X, (ε x : ℤ) := by
  rw [sum_eq_sum_filter_of_involution X τ (fun x ↦ τ.map_mem_iff.2) (fun x _ ↦ τ.map_map x)
    fun x _ h ↦ by simp [τ.sign_map h], card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  obtain ⟨hx, h⟩ := mem_filter.1 hx
  simp [τ.sign_eq_one hx h]

end SignReversingInvolution

end TauCeti
