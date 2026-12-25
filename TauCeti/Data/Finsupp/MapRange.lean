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

For a nonempty index type `α`, `Finsupp.mapRange f hf : (α →₀ M) → (α →₀ N)` is injective
(respectively surjective) if and only if `f` is (`Finsupp.mapRange_injective_iff`,
`Finsupp.mapRange_surjective_iff`).

If `f` vanishes only at `0`, a finitely supported function `c` with `mapRange f c = d` is a choice,
for each `a` in the support of `d`, of an element of the fibre of `f` over `d a`, so the fibre of
`Finsupp.mapRange f` over `d` has `∏ a ∈ d.support, #(f ⁻¹ (d a))` elements
(`Finsupp.mapRangeFiberEquiv`, `Finsupp.natCard_mapRange_eq`).
-/

public section

namespace Finsupp

variable {α M N : Type*} [Zero M] [Zero N]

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

private theorem apply_coe_mapRange_fiber {f : M → N} {hf : f 0 = 0} {d : α →₀ N}
    (c : {c : α →₀ M // c.mapRange f hf = d}) (a : α) : f (c.val a) = d a := by
  simpa using DFunLike.congr_fun c.property a

open Classical in
/-- If `f` vanishes only at `0`, a finitely supported function `c` with `mapRange f c = d` is a
choice of a preimage of `d a` under `f` for each `a` in the support of `d`. -/
noncomputable def mapRangeFiberEquiv {f : M → N} (hf : ∀ x, f x = 0 ↔ x = 0) (d : α →₀ N) :
    {c : α →₀ M // c.mapRange f ((hf 0).2 rfl) = d} ≃ ((a : d.support) → {x // f x = d a}) where
  toFun c a := ⟨c.val a, apply_coe_mapRange_fiber c a⟩
  invFun x := ⟨onFinset d.support (fun a ↦ if h : a ∈ d.support then (x ⟨a, h⟩).val else 0)
      fun a ha ↦ by by_contra h; simp [h] at ha, by
    ext a
    by_cases h : a ∈ d.support
    · simpa [mem_support_iff.1 h] using (x ⟨a, h⟩).property
    · simpa [notMem_support_iff.1 h] using (hf 0).2 rfl⟩
  left_inv c := by
    ext a
    by_cases h : a ∈ d.support
    · simp [mem_support_iff.1 h]
    · simpa [notMem_support_iff.1 h] using
        ((hf _).1 ((apply_coe_mapRange_fiber c a).trans (notMem_support_iff.1 h))).symm
  right_inv x := by
    ext a
    simp [mem_support_iff.1 a.property]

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

/-- If `f` vanishes only at `0`, the number of finitely supported functions `c` with
`mapRange f c = d` is the product, over the support of `d`, of the numbers of preimages of the
values of `d`. As usual for `Nat.card`, infinite sets count as having `0` elements. -/
theorem natCard_mapRange_eq {f : M → N} (hf : ∀ x, f x = 0 ↔ x = 0) (d : α →₀ N) :
    Nat.card {c : α →₀ M // c.mapRange f ((hf 0).2 rfl) = d} =
      d.prod fun _ y ↦ Nat.card {x // f x = y} := by
  rw [Nat.card_congr (mapRangeFiberEquiv hf d), Nat.card_pi, Finsupp.prod,
    Finset.prod_coe_sort d.support fun a ↦ Nat.card {x // f x = d a}]

end Finsupp
