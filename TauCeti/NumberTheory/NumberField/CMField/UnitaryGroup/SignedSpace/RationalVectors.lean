/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SignedSpace

/-!
# Rational vectors of a signed space

Let `E` be a CM field, `ν` a finite adele with `conj ν * ν = -1`, and `s` a sign vector on `n`. The
space `TauCeti.FramedHermitianSpace.signed E ν hν s` has Gram matrix `diag(s)` and diagonal frame
`(1, diag(ν_i))`, so its rational vectors are computed one coordinate at a time. Consequently they
split along any bijection `e : n₁ ⊕ n₂ ≃ n` with `s ∘ e = Sum.elim s₁ s₂`.

## Main results

* `TauCeti.FramedHermitianSpace.rationalVectors_signed_apply`: the rational vector of `γ` is
  `(γ, (conj ν_i * s_i * γ_i)_i)`.
* `TauCeti.FramedHermitianSpace.rationalVectors_signed_split`: the rational vectors of a signed
  space split coordinatewise.
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] {ν : 𝔸ᶠ[E]} (hν : star ν * ν = -1)

/-- The rational vector of `γ` in the signed space of signs `s` is `γ` at the infinite places and
`(conj ν_i * s_i * γ_i)_i` at the finite places, where `ν_i = 1` if `s_i = 1` and `ν_i = ν` if
`s_i = -1`: the finite frame is `diag(ν_i)`, with inverse `diag(conj ν_i * s_i)`. -/
@[simp]
theorem rationalVectors_signed_apply (s : n → ℤˣ) (γ : n → E) :
    (signed E ν hν s).rationalVectors γ =
      (algebraMap E (InfiniteAdeleRing E) ∘ γ,
        fun i ↦ star (if s i = 1 then (1 : 𝔸ᶠ[E]) else ν) * ((s i : ℤ) : 𝔸ᶠ[E]) *
          algebraMap E 𝔸ᶠ[E] (γ i)) := by
  -- The frame equation gives `x_f⁻¹ = (J x_f)*`, a product of diagonal matrices.
  have hinv : (↑(signed E ν hν s).frame.2⁻¹ : Matrix n n 𝔸ᶠ[E]) =
      diagonal fun i ↦ star (if s i = 1 then (1 : 𝔸ᶠ[E]) else ν) * ((s i : ℤ) : 𝔸ᶠ[E]) := by
    rw [← star_star (↑(signed E ν hν s).frame.2⁻¹ : Matrix n n 𝔸ᶠ[E]), star_inv_frame_snd,
      star_mul]
    simp [diagonal_map, star_eq_conjTranspose, diagonal_conjTranspose, Pi.star_def]
  rw [rationalVectors_apply, hinv]
  ext i <;> simp [mulVec_diagonal]

/-- **The rational vectors of a signed space split coordinatewise** along any bijection
`e : n₁ ⊕ n₂ ≃ n` with `s ∘ e = Sum.elim s₁ s₂`. -/
theorem rationalVectors_signed_split {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂]
    [DecidableEq n₂] {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} (e : n₁ ⊕ n₂ ≃ n)
    (hs : s ∘ e = Sum.elim s₁ s₂) (p : (n₁ → E) × (n₂ → E)) :
    (signed E ν hν s).rationalVectors
        (((Equiv.sumArrowEquivProdArrow n₁ n₂ E).symm.trans (Equiv.arrowCongr e (Equiv.refl E)))
          p) =
      adelicSplitEquiv E e
        ((signed E ν hν s₁).rationalVectors p.1, (signed E ν hν s₂).rationalVectors p.2) := by
  have hs' (j : n₁ ⊕ n₂) : s (e j) = Sum.elim s₁ s₂ j := congrFun hs j
  rw [adelicSplitEquiv_apply]
  ext i <;>
    · obtain ⟨j, rfl⟩ := e.surjective i
      cases j <;> simp [hs', Equiv.sumArrowEquivProdArrow]

end TauCeti.FramedHermitianSpace
