/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Injectivity, surjectivity and fibres of `Finsupp.mapRange`

For a zero-preserving map `f` and sets `S i` containing zero, a family `y` lifts through
`mapRange f` with each coefficient in `S i` if and only if each `y i` lies in the image of
`S i` under `f` (`Finsupp.exists_mapRange_eq_iff`).

For a nonempty index type `α`, `Finsupp.mapRange f hf : (α →₀ M) → (α →₀ N)` is injective
(respectively surjective) if and only if `f` is (`Finsupp.mapRange_injective_iff`,
`Finsupp.mapRange_surjective_iff`).

If `f` vanishes only at `0`, a finitely supported function `c` with `mapRange f c = d` is a choice,
for each `a` in the support of `d`, of an element of the fibre of `f` over `d a`, so the fibre of
`Finsupp.mapRange f` over `d` has `∏ a ∈ d.support, #(f ⁻¹ (d a))` elements
(`Finsupp.mapRangeFiberEquiv`, `Finsupp.natCard_mapRange_eq`). It is finite when these fibres of `f`
are (`Finsupp.finite_mapRange_eq`).

For the coordinatewise absolute value `mapRange Int.natAbs` of an integral exponent, a step away
from zero in one coordinate is a step of the absolute value
(`Finsupp.mapRange_natAbs_add_single`, `Finsupp.mapRange_natAbs_sub_single`).
-/

public section

namespace Finsupp

variable {α M N : Type*} [Zero M] [Zero N]

variable {ι A B : Type*}

/-- A finitely supported family lifts through a zero-preserving map subject to local
constraints exactly when each coefficient lifts. -/
theorem exists_mapRange_eq_iff [Zero A] [Zero B] (y : ι →₀ B) (f : A → B) (hf : f 0 = 0)
    (S : ι → Set A) (hS : ∀ i, 0 ∈ S i) :
    (∃ x : ι →₀ A, (∀ i, x i ∈ S i) ∧ mapRange f hf x = y) ↔
      ∀ i, y i ∈ f '' S i := by
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    exact ⟨x i, hx i, rfl⟩
  · intro h
    have lifts (i : ι) : ∃ a : A, a ∈ S i ∧ f a = y i ∧ (a ≠ 0 → i ∈ y.support) := by
      by_cases hi : y i = 0
      · exact ⟨0, hS i, hf.trans hi.symm, fun h₀ ↦ (h₀ rfl).elim⟩
      obtain ⟨a, ha, e⟩ := h i
      exact ⟨a, ha, e, fun _ ↦ mem_support_iff.mpr hi⟩
    choose g hg he hs using lifts
    exact ⟨onFinset y.support g hs, hg, Finsupp.ext he⟩

section Nonempty

variable [Nonempty α]

/-- Over a nonempty index type, `Finsupp.mapRange f hf` is injective iff `f` is injective. -/
theorem mapRange_injective_iff {f : M → N} (hf : f 0 = 0) :
    Function.Injective (mapRange (α := α) f hf) ↔ Function.Injective f := by
  refine ⟨fun h x y hxy ↦ ?_, mapRange_injective f hf⟩
  obtain ⟨a⟩ := ‹Nonempty α›
  exact single_injective a (h (by simp [mapRange_single, hxy]))

/-- Over a nonempty index type, `Finsupp.mapRange f hf` is surjective iff `f` is surjective. -/
theorem mapRange_surjective_iff {f : M → N} (hf : f 0 = 0) :
    Function.Surjective (mapRange (α := α) f hf) ↔ Function.Surjective f := by
  refine ⟨fun h y ↦ ?_, mapRange_surjective f hf⟩
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨x, hx⟩ := h (single a y)
  exact ⟨x a, by simpa using congrArg (fun g ↦ g a) hx⟩

end Nonempty

/-- If `f` vanishes only at `0`, a finitely supported function `c` with `mapRange f c = d` is a
choice of a preimage of `d a` under `f` for each `a` in the support of `d`. -/
noncomputable def mapRangeFiberEquiv {f : M → N} (hf : ∀ x, f x = 0 ↔ x = 0) (d : α →₀ N) :
    {c : α →₀ M // c.mapRange f ((hf 0).2 rfl) = d} ≃ ((a : d.support) → {x // f x = d a}) where
  toFun c a := ⟨c.val a, DFunLike.congr_fun c.property a.val⟩
  invFun x := ⟨indicator d.support fun a h ↦ (x ⟨a, h⟩).val, by
    ext a
    by_cases h : a ∈ d.support
    · rw [mapRange_apply, indicator_of_mem h, (x ⟨a, h⟩).property]
    · rw [mapRange_apply, indicator_of_notMem h, (hf 0).2 rfl, notMem_support_iff.1 h]⟩
  left_inv c := by
    have h : c.val.support = d.support :=
      (support_mapRange_eq _ c.val fun x ↦ (hf x).1).symm.trans (congrArg support c.property)
    exact Subtype.ext ((eq_indicator_self_iff _).2 h.subset).symm
  right_inv x := by
    ext a
    exact indicator_of_mem a.property _

/-- The preimage chosen by `Finsupp.mapRangeFiberEquiv` at `a` is the value at `a`. -/
@[simp]
theorem coe_mapRangeFiberEquiv_apply {f : M → N} (hf : ∀ x, f x = 0 ↔ x = 0) (d : α →₀ N)
    (c : {c : α →₀ M // c.mapRange f ((hf 0).2 rfl) = d}) (a : d.support) :
    (mapRangeFiberEquiv hf d c a).val = c.val a := by
  simp [mapRangeFiberEquiv]

/-- The function with given preimages `x` takes the value `x a` at `a`. -/
@[simp]
theorem coe_mapRangeFiberEquiv_symm_apply {f : M → N} (hf : ∀ x, f x = 0 ↔ x = 0) (d : α →₀ N)
    (x : (a : d.support) → {x // f x = d a}) (a : d.support) :
    ((mapRangeFiberEquiv hf d).symm x).val a = (x a).val := by
  rw [← coe_mapRangeFiberEquiv_apply hf, Equiv.apply_symm_apply]

/-- If `f` vanishes only at `0`, and has finite fibres over the nonzero values of `d`, there are
finitely many finitely supported functions `c` with `mapRange f c = d`. -/
theorem finite_mapRange_eq {f : M → N} (hf : ∀ x, f x = 0 ↔ x = 0) (d : α →₀ N)
    (hfin : ∀ a ∈ d.support, Finite {x // f x = d a}) :
    Finite {c : α →₀ M // c.mapRange f ((hf 0).2 rfl) = d} :=
  have (a : d.support) : Finite {x // f x = d a} := hfin a a.property
  Finite.of_equiv _ (mapRangeFiberEquiv hf d).symm

/-- If `f` vanishes only at `0`, the number of finitely supported functions `c` with
`mapRange f c = d` is the product, over the support of `d`, of the numbers of preimages of the
values of `d`. As usual for `Nat.card`, infinite sets count as having `0` elements. -/
theorem natCard_mapRange_eq {f : M → N} (hf : ∀ x, f x = 0 ↔ x = 0) (d : α →₀ N) :
    Nat.card {c : α →₀ M // c.mapRange f ((hf 0).2 rfl) = d} =
      d.prod fun _ y ↦ Nat.card {x // f x = y} := by
  rw [Nat.card_congr (mapRangeFiberEquiv hf d), Nat.card_pi, Finsupp.prod,
    Finset.prod_coe_sort d.support fun a ↦ Nat.card {x // f x = d a}]

/-- The coordinatewise absolute value of a natural exponent, read as an integral one, is the
exponent. -/
theorem mapRange_natAbs_mapRange_natCast (b : α →₀ ℕ) :
    (b.mapRange Nat.cast Nat.cast_zero : α →₀ ℤ).mapRange Int.natAbs Int.natAbs_zero = b := by
  ext
  simp

/-- Adding `n` to a nonnegative coordinate adds `n` to its absolute value. -/
theorem mapRange_natAbs_add_single {a : α →₀ ℤ} {i : α} (h : 0 ≤ a i) (n : ℕ) :
    (a + single i (n : ℤ)).mapRange Int.natAbs Int.natAbs_zero =
      a.mapRange Int.natAbs Int.natAbs_zero + single i n := by
  classical
  ext j
  obtain rfl | hj := eq_or_ne j i
  · simpa using Int.natAbs_add_of_nonneg h (Int.natCast_nonneg n)
  · simp [hj]

/-- Subtracting `n` from a nonpositive coordinate adds `n` to its absolute value. -/
theorem mapRange_natAbs_sub_single {a : α →₀ ℤ} {i : α} (h : a i ≤ 0) (n : ℕ) :
    (a - single i (n : ℤ)).mapRange Int.natAbs Int.natAbs_zero =
      a.mapRange Int.natAbs Int.natAbs_zero + single i n := by
  classical
  ext j
  obtain rfl | hj := eq_or_ne j i
  · simp only [mapRange_apply, sub_apply, add_apply, single_eq_same]
    omega
  · simp [hj]

end Finsupp
