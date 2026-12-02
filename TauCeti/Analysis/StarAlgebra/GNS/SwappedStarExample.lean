/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Prod
public import Mathlib.Analysis.Complex.Order
import TauCeti.Analysis.StarAlgebra.GNS.Basic

/-!
# The swapped involution on `ℂ × ℂ`

`swappedStar` exchanges the coordinates and conjugates them. Positivity on its
star-squares forces a complex-linear functional to vanish, by the algebraic
Cauchy–Schwarz consequence in `StarPositiveFunctional.apply_star_mul_self_eq_zero_iff`.
-/

open scoped ComplexOrder

public section

namespace TauCeti.SwappedStarExample

/-- Conjugate and exchange the coordinates of `ℂ × ℂ`, leaving the native `star` unchanged. -/
def swappedStar (a : ℂ × ℂ) : ℂ × ℂ := star a.swap

/-- The coordinates of `swappedStar a` are the conjugates of the exchanged coordinates. -/
@[simp]
theorem swappedStar_apply (a : ℂ × ℂ) : swappedStar a = (star a.2, star a.1) := Prod.star_def a.swap

/-- Applying `swappedStar` twice recovers the original pair. -/
theorem swappedStar_involutive : Function.Involutive swappedStar := by
  intro a
  simp only [swappedStar_apply, star_star]

/-- A complex-linear functional nonnegative on every `swappedStar` square is zero.
The square of `(1, -1)` forces the value at `1` to vanish; see M. A. Rieffel,
*Induced representations of C*-algebras*, §1.4. -/
theorem positiveFunctional_eq_zero (φ : (ℂ × ℂ) →ₗ[ℂ] ℂ)
    (hφ : ∀ a, 0 ≤ φ (swappedStar a * a)) : φ = 0 := by
  have hunit : swappedStar 1 * 1 = 1 := by
    simp only [swappedStar_apply, Prod.fst_one, Prod.snd_one, star_one, Prod.mk_one_one, mul_one]
  have hneg : swappedStar (1, -1) * (1, -1) = -1 := by
    apply Prod.ext <;> simp
  have hnonneg : 0 ≤ φ 1 := hunit ▸ hφ 1
  have hnonpos : φ 1 ≤ 0 := by
    have hn : 0 ≤ φ (-1) := hneg ▸ hφ (1, -1)
    exact neg_nonneg.mp (by simpa only [map_neg] using hn)
  have hzero : φ 1 = 0 := le_antisymm hnonpos hnonneg
  -- Use the swapped star only for the algebraic Cauchy–Schwarz argument.
  let : StarRing (ℂ × ℂ) :=
    { star := swappedStar
      star_involutive := swappedStar_involutive
      star_mul := fun a b => Prod.ext (star_mul a.2 b.2) (star_mul a.1 b.1)
      star_add := fun a b => Prod.ext (star_add a.2 b.2) (star_add a.1 b.1) }
  let : Star (ℂ × ℂ) := ⟨swappedStar⟩
  let : StarModule ℂ (ℂ × ℂ) :=
    ⟨fun c a => Prod.ext (star_smul c a.2) (star_smul c a.1)⟩
  let ψ : StarPositiveFunctional (ℂ × ℂ) := ⟨φ, hφ⟩
  have hone : ψ (swappedStar 1 * 1) = 0 := hunit.symm ▸ hzero
  apply LinearMap.ext
  intro a
  have ha : ψ (swappedStar (swappedStar a) * 1) = 0 :=
    (ψ.apply_star_mul_self_eq_zero_iff 1).mp hone (swappedStar a)
  rw [swappedStar_involutive a, mul_one] at ha
  rw [LinearMap.zero_apply]
  exact ha

end TauCeti.SwappedStarExample
