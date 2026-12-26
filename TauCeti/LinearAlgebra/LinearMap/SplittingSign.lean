/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Basic

/-!
# Splitting sign identity for linear maps

Let `i : G →ₗ[A] H` be an `A`-linear map and `D : G →ₗ[A] N`, `D₁, D₂ : H →ₗ[A] N` be `A`-linear
maps into an arbitrary `A`-module `N` (taking `N = A` recovers the `Module.Dual` case).
If `x₁, x₂ : H` satisfy `D₁ x₁ = 0`, `D₂ x₂ = 0`, and `i g = x₁ - x₂` for some `g : G`, then:

* `D₂ ∘ i = D` implies `D g = -(D₁ - D₂) x₁` (`LinearMap.apply_eq_neg_sub_apply_left`);
* `D₁ ∘ i = D` implies `D g = -(D₁ - D₂) x₂` (`LinearMap.apply_eq_neg_sub_apply_right`).

In geometric terms, in a short exact sequence `0 → G —i→ H —q→ F → 0` with two splittings
`φ₁, φ₂ : F →ₗ[A] H` of `q`, if `D₁, D₂ : H →ₗ[A] N` extend `D : G →ₗ[A] N` (meaning
`D₁ ∘ i = D` and `D₂ ∘ i = D`) and satisfy `D₁ ∘ φ₁ = 0` and `D₂ ∘ φ₂ = 0`, then `D₁ - D₂`
vanishes on `i(G)` and therefore descends to `F`; for `η : F` and `g : G` with
`i g = φ₁ η - φ₂ η`, setting `x₁ = φ₁ η` and `x₂ = φ₂ η` gives
`D g = -(D₁ - D₂) (φ₁ η) = -(D₁ - D₂) (φ₂ η)`. This is the elementwise computation behind the `-1`
sign relating the class of an extension to that of its dual in [Kat72, Proposition 1.2.1.12].

## Main results

* `LinearMap.apply_eq_neg_sub_apply_left`:
  `D g = -(D₁ - D₂) x₁` when `D₂ ∘ i = D`, `D₁ x₁ = 0`, `D₂ x₂ = 0`, and `i g = x₁ - x₂`.
* `LinearMap.apply_eq_neg_sub_apply_right`:
  `D g = -(D₁ - D₂) x₂` when `D₁ ∘ i = D`, `D₁ x₁ = 0`, `D₂ x₂ = 0`, and `i g = x₁ - x₂`.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), Proposition 1.2.1.12.
-/

public section

namespace LinearMap

variable {A G H N : Type*} [Semiring A]
  [AddCommMonoid G] [Module A G] [AddCommGroup H] [Module A H] [AddCommGroup N] [Module A N]

/-- **Splitting sign identity (evaluated at `x₁`)**, used in [Kat72, Proposition 1.2.1.12]:
if `D₂ ∘ i = D`, `D₁ x₁ = 0`, `D₂ x₂ = 0`, and `i g = x₁ - x₂`, then
`D g = -(D₁ - D₂) x₁`. -/
theorem apply_eq_neg_sub_apply_left {i : G →ₗ[A] H} {D : G →ₗ[A] N} {D₁ D₂ : H →ₗ[A] N}
    (hD₂ : D₂.comp i = D) {x₁ x₂ : H} (h₁ : D₁ x₁ = 0) (h₂ : D₂ x₂ = 0)
    {g : G} (hg : i g = x₁ - x₂) :
    D g = -(D₁ - D₂) x₁ := by
  calc D g = D₂ (i g) := (LinearMap.congr_fun hD₂ g).symm
    _ = D₂ x₁ - D₂ x₂ := by rw [hg, map_sub]
    _ = -(D₁ - D₂) x₁ := by simp [h₁, h₂]

/-- **Splitting sign identity (evaluated at `x₂`)**, used in [Kat72, Proposition 1.2.1.12]:
if `D₁ ∘ i = D`, `D₁ x₁ = 0`, `D₂ x₂ = 0`, and `i g = x₁ - x₂`, then
`D g = -(D₁ - D₂) x₂`. -/
theorem apply_eq_neg_sub_apply_right {i : G →ₗ[A] H} {D : G →ₗ[A] N} {D₁ D₂ : H →ₗ[A] N}
    (hD₁ : D₁.comp i = D) {x₁ x₂ : H} (h₁ : D₁ x₁ = 0) (h₂ : D₂ x₂ = 0)
    {g : G} (hg : i g = x₁ - x₂) :
    D g = -(D₁ - D₂) x₂ := by
  calc D g = D₁ (i g) := (LinearMap.congr_fun hD₁ g).symm
    _ = D₁ x₁ - D₁ x₂ := by rw [hg, map_sub]
    _ = -(D₁ - D₂) x₂ := by simp [h₁, h₂]

end LinearMap
