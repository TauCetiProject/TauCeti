/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Hyperbolic
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Orthogonal.Basis

/-!
# Regression examples: an orthogonal basis over `𝔽₄/𝔽₂`

A Check of HermitianFormsAndLattices §1.1 in characteristic two. On `𝔽₄ = GaloisField 2 2` the
conjugation of `𝔽₄/𝔽₂` is the Frobenius `x ↦ x ^ 2`, an involution since `x ^ 4 = x`, and it is
not the identity, as `𝔽₄` has more than the two roots `0, 1` of `x ^ 2 = x`. For the standard form
`h(x, y) = σ x₁ * y₁ + σ x₂ * y₂` on `𝔽₄²`:

* the standard basis `e₁, e₂` is orthogonal, with `h(eᵢ, eᵢ) = 1`;
* the vector `(1, 1)` is isotropic, `h = 1 + 1 = 0`, so it is part of no orthogonal basis whose
  diagonal values are nonzero;
* main's `TauCeti.SignedHermitianSpace.exists_isOrthoᵢ_basis` applies over `𝔽₄/𝔽₂`: every
  hermitian space over `𝔽₄` for the Frobenius has an orthogonal basis with nonzero diagonal
  values, with no hypothesis on the characteristic.
-/

public section

open TauCeti SignedHermitianSpace Module

namespace TauCeti.Examples.FourElementField

/-- The field `𝔽₄` with four elements. -/
abbrev F4 : Type := GaloisField 2 2

/-- The conjugation `x ↦ x ^ 2` of `𝔽₄/𝔽₂`. -/
noncomputable abbrev frob : F4 →+* F4 := frobenius F4 2

/-- The Frobenius of `𝔽₄` is an involution: `x ^ 4 = x`. -/
theorem frob_frob (x : F4) : frob (frob x) = x := by
  have : Fintype F4 := Fintype.ofFinite F4
  have hcard : Fintype.card F4 = 2 ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 two_ne_zero]
  simp only [frob, frobenius_def, ← pow_mul]
  simpa [hcard] using FiniteField.pow_card x

/-- The Frobenius of `𝔽₄` is its own inverse. -/
local instance instRingHomInvPairFrob : RingHomInvPair frob frob :=
  ⟨RingHom.ext frob_frob, RingHom.ext frob_frob⟩

/-- The Frobenius of `𝔽₄` is not the identity: otherwise every element would be `0` or `1`. -/
theorem exists_frob_ne : ∃ z : F4, frob z ≠ z := by
  by_contra! h
  have h01 (z : F4) : z = 0 ∨ z = 1 := by
    have hz : z * (z - 1) = 0 := by
      have := h z
      simp only [frob, frobenius_def] at this
      linear_combination this
    rcases mul_eq_zero.1 hz with hz | hz
    · exact Or.inl hz
    · exact Or.inr (sub_eq_zero.1 hz)
  have hsurj : Function.Surjective fun b : Bool ↦ if b then (1 : F4) else 0 := fun z ↦ by
    rcases h01 z with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  have := Nat.card_le_card_of_surjective _ hsurj
  rw [GaloisField.card 2 2 two_ne_zero, Nat.card_eq_fintype_card, Fintype.card_bool] at this
  norm_num at this

/-- The standard hermitian plane `h(x, y) = σ x₁ * y₁ + σ x₂ * y₂` over `𝔽₄/𝔽₂`. -/
noncomputable abbrev plane : SignedHermitianSpace F4 (Fin 2 → F4) frob 1 := standard frob (Fin 2)

-- The standard basis is orthogonal, with diagonal values `1`.
example : plane.form.IsOrthoᵢ (Pi.basisFun F4 (Fin 2)) ∧
    ∀ i, plane.form (Pi.basisFun F4 (Fin 2) i) (Pi.basisFun F4 (Fin 2) i) = 1 := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> (try fin_cases j) <;>
    simp_all [Function.onFun]

/-- In characteristic two the vector `(1, 1)` is isotropic: `h = 1 + 1 = 0`. -/
theorem isIsotropic_one : plane.IsIsotropic 1 := by
  refine isIsotropic_iff.2 ⟨?_, one_ne_zero⟩
  simp only [standard_form_apply, Pi.one_apply, map_one, mul_one, Fin.sum_univ_two]
  exact CharTwo.add_self_eq_zero 1

-- `(1, 1)` is part of no basis whose diagonal values are nonzero.
example (b : Basis (Fin 2) F4 (Fin 2 → F4)) (hb : ∀ i, plane.form (b i) (b i) ≠ 0) (i : Fin 2) :
    b i ≠ 1 := fun h ↦ hb i (h ▸ (isIsotropic_iff.1 isIsotropic_one).1)

-- Every hermitian space over `𝔽₄/𝔽₂` has an orthogonal basis with nonzero diagonal values.
example {V : Type*} [AddCommGroup V] [Module F4 V] [FiniteDimensional F4 V]
    (H : SignedHermitianSpace F4 V frob 1) :
    ∃ b : Basis (Fin (finrank F4 V)) F4 V, H.form.IsOrthoᵢ b ∧ ∀ i, H.form (b i) (b i) ≠ 0 :=
  H.exists_isOrthoᵢ_basis exists_frob_ne

end TauCeti.Examples.FourElementField

end
