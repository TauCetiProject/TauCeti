/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.MilnorBoundary
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Relative

/-!
# Relative and Milnor boundaries for a self-pullback

For a surjection `f : R →+* S`, the ratios of two elements of the image of `K₁(f)`
form that same image. Thus the two boundary maps out of `K₁(S)` have the same kernel.

* `TauCeti.KZero.Relative.boundary_eq_zero_iff_milnorBoundary_eq_zero` compares the kernels.
* `TauCeti.KZero.Relative.exists_injective_of_surjective_boundary` embeds the relative group
  into K₀ of the self-pullback when the relative boundary is surjective.
-/

public section

namespace TauCeti.KZero.Relative

universe u

variable {R S : Type u} [Ring R] [Ring S] {f : R →+* S} (hf : Function.Surjective f)

/-- A class has zero relative boundary exactly when its Milnor boundary for the
self-pullback of `f` vanishes. -/
theorem boundary_eq_zero_iff_milnorBoundary_eq_zero (y : Additive (AlgebraicK1 S)) :
    boundary f y = 0 ↔ RingHom.milnorBoundary f f (Or.inl hf) y = 0 := by
  obtain ⟨u, rfl⟩ := Additive.ofMul.surjective y
  rw [exact_algebraicK1Map_boundary _ _, RingHom.milnorBoundary_ofMul_eq_zero_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(x.toMul, 1), by simpa using congrArg Additive.toMul hx⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨Additive.ofMul (a / b), by simp⟩

/-- When the relative boundary is surjective, the Milnor boundary embeds the relative
group into the projective K₀ of the self-pullback. -/
theorem exists_injective_of_surjective_boundary (hs : Function.Surjective (boundary f)) :
    ∃ i : Relative f →+ KZero (RingHom.pullback f f), Function.Injective i ∧
      ∀ y, i (boundary f y) = RingHom.milnorBoundary f f (Or.inl hf) y := by
  let δ := RingHom.milnorBoundary f f (Or.inl hf)
  have h := boundary_eq_zero_iff_milnorBoundary_eq_zero hf
  let i := (boundary f).liftOfSurjective hs
    ⟨δ, fun y hy ↦ (h y).mp hy⟩
  have hi (y) : i (boundary f y) = δ y := by simp [i]
  refine ⟨i, (injective_iff_map_eq_zero i).mpr ?_, hi⟩
  intro x hx
  obtain ⟨y, rfl⟩ := hs x
  exact (h y).mpr ((hi y).symm.trans hx)

end TauCeti.KZero.Relative
