/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.GroupTheory.CrossedCocycle.Basic

/-!
# Crossed cocycles with values in a semidirect product

Let `Γ` be a monoid and let `G` act on a group `N` by `φ : G →* MulAut N`. Let `Γ` act on `N` by
`αN` and on `G` by `αG`, so that `αN γ (φ g n) = φ (αG γ g) (αN γ n)`. Then `Γ` acts on
`N ⋊[φ] G` coordinatewise. For a crossed cocycle `c` for `αG`, the crossed cocycles `C` for this
action with `(C γ).right = c γ` are the maps `n : Γ → N` with
`n (γ * δ) = n γ * φ (c γ) (αN γ (n δ))`, namely the first coordinates of `C`. Gauge by `inl k`
changes `n γ` into `k * n γ * φ (c γ) (αN γ k)⁻¹` and does not change `c`.

For an abelian group `N`, written additively, the identity is the cocycle identity for the action
`γ ↦ φ (c γ) ∘ αN γ` of `Γ` on `N`.

## Main definitions

* `TauCeti.CrossedCocycle.semidirectAction`: the coordinatewise action of `Γ` on `N ⋊[φ] G`.
* `TauCeti.CrossedCocycle.ofSemidirectLeft`: the crossed cocycle `γ ↦ (n γ, c γ)`.
* `TauCeti.CrossedCocycle.semidirectLeftEquiv`: crossed cocycles with right coordinate `c` are
  the maps `n` that satisfy the identity above.

## Main results

* `TauCeti.CrossedCocycle.left_inl_smul_apply`: the first coordinate of gauge by `inl k`.
* `TauCeti.CrossedCocycle.right_inl_smul_apply`: gauge by `inl k` keeps the second coordinate.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section VIII.2.
-/

public section

namespace TauCeti.CrossedCocycle

open SemidirectProduct

variable {Γ N G : Type*} [Monoid Γ] [Group N] [Group G] {φ : G →* MulAut N}
  {αN : Γ →* MulAut N} {αG : Γ →* MulAut G}
  (hφ : ∀ (γ : Γ) (g : G) (n : N), αN γ (φ g n) = φ (αG γ g) (αN γ n))

variable (φ αN αG) in
include hφ in
/-- The action of `Γ` on `N ⋊[φ] G` by `γ • ⟨n, g⟩ = ⟨αN γ n, αG γ g⟩`, for actions `αN` and `αG`
that are compatible with `φ`. -/
def semidirectAction : Γ →* MulAut (N ⋊[φ] G) where
  toFun γ := SemidirectProduct.congr (αN γ) (αG γ) fun g ↦ by
    ext n
    exact hφ γ g n
  map_one' := by ext x <;> simp
  map_mul' γ δ := by ext x <;> simp

@[simp]
theorem semidirectAction_apply (γ : Γ) (x : N ⋊[φ] G) :
    semidirectAction φ αN αG hφ γ x = ⟨αN γ x.left, αG γ x.right⟩ :=
  (rfl)

/-- The map `γ ↦ (n γ, c γ)` is a crossed cocycle for `semidirectAction` when `n` satisfies
`n (γ * δ) = n γ * φ (c γ) (αN γ (n δ))`. -/
def ofSemidirectLeft (c : CrossedCocycle αG) (n : Γ → N)
    (hn : ∀ γ δ, n (γ * δ) = n γ * φ (c γ) (αN γ (n δ))) :
    CrossedCocycle (semidirectAction φ αN αG hφ) where
  toFun γ := ⟨n γ, c γ⟩
  map_mul' γ δ := by ext <;> simp [hn, c.apply_mul]

@[simp]
theorem ofSemidirectLeft_apply (c : CrossedCocycle αG) (n : Γ → N)
    (hn : ∀ γ δ, n (γ * δ) = n γ * φ (c γ) (αN γ (n δ))) (γ : Γ) :
    ofSemidirectLeft hφ c n hn γ = ⟨n γ, c γ⟩ :=
  (rfl)

/-- Crossed cocycles for `semidirectAction` with right coordinate `c` are equivalent to the maps
`n : Γ → N` with `n (γ * δ) = n γ * φ (c γ) (αN γ (n δ))`, by taking the first coordinate. -/
def semidirectLeftEquiv (c : CrossedCocycle αG) :
    {C : CrossedCocycle (semidirectAction φ αN αG hφ) // ∀ γ, (C γ).right = c γ} ≃
      {n : Γ → N // ∀ γ δ, n (γ * δ) = n γ * φ (c γ) (αN γ (n δ))} where
  toFun C := ⟨fun γ ↦ (C.val γ).left, fun γ δ ↦ by
    simpa [C.property] using congrArg SemidirectProduct.left (C.val.apply_mul γ δ)⟩
  invFun n := ⟨ofSemidirectLeft hφ c n.val n.property, fun _ ↦ rfl⟩
  left_inv C := Subtype.ext <| ext fun γ ↦ by ext <;> simp [C.property]
  right_inv n := Subtype.ext <| funext fun γ ↦ by simp

/-- The first coordinate of gauge by `inl k`: it is `k * (C γ).left * φ (C γ).right (αN γ k)⁻¹`. -/
theorem left_inl_smul_apply (k : N) (C : CrossedCocycle (semidirectAction φ αN αG hφ)) (γ : Γ) :
    (((inl k : N ⋊[φ] G) • C) γ).left = k * (C γ).left * φ (C γ).right (αN γ k)⁻¹ := by
  simp [mul_assoc]

/-- Gauge by `inl k` does not change the second coordinate. -/
theorem right_inl_smul_apply (k : N) (C : CrossedCocycle (semidirectAction φ αN αG hφ)) (γ : Γ) :
    (((inl k : N ⋊[φ] G) • C) γ).right = (C γ).right := by
  simp

end TauCeti.CrossedCocycle
