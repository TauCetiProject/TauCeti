/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The two-dimensional algebra of a quadratic channel operator

The fundamental raw channel is modeled by a quadratic algebra. Its presentation
records the product algebra over a field when
`c ≠ 0` and the dual numbers when `c = 0`. In the fundamental tensor channel,
`c = q ^ 2 + 1`; thus this presentation retains the root-of-unity boundary.

This is a prerequisite for the normalized fundamental tensor channel in QuantumGroups §8.5,
with its Casimir spectral splitting from §8.3.
The native channel operator and its source-bound comparison are separate prerequisites.
-/

public section

namespace TauCeti.UqSl2

section
variable {R : Type*} [CommRing R]

open scoped QuadraticAlgebra

/-- The spectral coordinates of the quadratic channel algebra at distinct roots. -/
@[expose] noncomputable def channelCoordinates (c : R) : QuadraticAlgebra R 0 c →ₐ[R] R × R where
  toFun z := (z.re, z.re + c * z.im)
  map_zero' := by simp
  map_one' := by simp
  map_add' z w := by
    apply Prod.ext
    · simp
    · simp
      ring
  map_mul' z w := by
    apply Prod.ext
    · simp
    · simp
      ring
  commutes' r := by simp

/-- The abstract generator has spectral values zero and `c`. -/
@[simp] theorem channelCoordinates_omega (c : R) :
    channelCoordinates c QuadraticAlgebra.omega = (0, c) := by
  change (0, 0 + c * 1) = (0, c)
  simp

end

section
variable {K : Type*} [Field K]

/-- Distinct channel eigenvalues split the generated algebra as a product. -/
@[expose] noncomputable def channelCoordinatesEquiv (c : K) (hc : c ≠ 0) :
    QuadraticAlgebra K 0 c ≃ₐ[K] K × K :=
  AlgEquiv.ofBijective (channelCoordinates c) (by
    constructor
    · intro z w h
      have h₀ : z.re = w.re := congrArg Prod.fst h
      have h₁ : z.re + c * z.im = w.re + c * w.im := congrArg Prod.snd h
      apply QuadraticAlgebra.ext h₀
      rw [h₀] at h₁
      exact (mul_left_cancel₀ hc) (add_left_cancel h₁)
    · rintro ⟨x, y⟩
      refine ⟨⟨x, (y - x) / c⟩, ?_⟩
      apply Prod.ext
      · rfl
      · change x + c * ((y - x) / c) = y
        field_simp [hc]
        ring)

@[simp] theorem channelCoordinatesEquiv_apply (c : K) (hc : c ≠ 0)
    (z : QuadraticAlgebra K 0 c) :
    channelCoordinatesEquiv c hc z = (z.re, z.re + c * z.im) := rfl

/-- Recover quadratic coordinates from the two spectral values. -/
@[simp] theorem channelCoordinatesEquiv_symm_apply (c : K) (hc : c ≠ 0)
    (x y : K) :
    (channelCoordinatesEquiv c hc).symm (x, y) = ⟨x, (y - x) / c⟩ := by
  apply (channelCoordinatesEquiv c hc).injective
  rw [AlgEquiv.apply_symm_apply]
  change (x, y) = (x, x + c * ((y - x) / c))
  apply Prod.ext
  · rfl
  · change y = x + c * ((y - x) / c)
    field_simp [hc]
    ring


end

end TauCeti.UqSl2
