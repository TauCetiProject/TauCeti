/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Nonvanishing of products from left inverses of mapped matrices

Let `K` be a semifield, `A` a `K`-algebra and `ψ : A → R` a ring homomorphism to a nonzero
semiring. For `X ∈ GL_n(A)` and a nonzero `d ∈ Kⁿ`, the vector `ψ(X d)` is nonzero. Hence a
product `D* U (X c)` with `D` invertible, `c ≠ 0` and `ψ(U)` left invertible is nonzero, and, for
`A` and `R` commutative, so is a product `(X d)* U C` with `d ≠ 0`, `C` invertible and `ψ(U)ᵀ`
left invertible.

## Main results

* `RingHom.comp_mulVec_algebraMap_ne_zero`: `ψ ∘ (X *ᵥ d) ≠ 0` for `X` invertible and `d ≠ 0`.
* `RingHom.conjTranspose_mul_mul_ne_zero`: `D* U (X c) ≠ 0` for `D` invertible and `c ≠ 0`
  when `ψ(U)` has a left inverse.
* `RingHom.conjTranspose_mul_mul_ne_zero_of_transpose`: `(X d)* U C ≠ 0` for `d ≠ 0` and `C`
  invertible when `ψ(U)ᵀ` has a left inverse.

## Attribution

Ported from `New.Space.coordMatrix_mul_ne_zero` and `New.Space.mul_coordMatrix_ne_zero` in
`src/Lib/Weil/DualPair/ShortIsotropicVectors.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There they are stated for coordinates of
rational vectors in finite adelic frames; here for any algebra over a semifield.
-/

public section

open Matrix

namespace RingHom

variable {K A R : Type*} [Semifield K] {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n']

section Semiring

variable [Semiring A] [Algebra K A] [Semiring R] [Nontrivial R]

/-- For `X` invertible over a `K`-algebra `A` and a nonzero `d ∈ Kⁿ`, the vector `X d` stays
nonzero after any ring homomorphism `ψ` from `A` to a nonzero semiring. -/
theorem comp_mulVec_algebraMap_ne_zero (ψ : A →+* R) (X : GL n A) {d : n → K} (hd : d ≠ 0) :
    ψ ∘ ((X : Matrix n n A) *ᵥ (algebraMap K A ∘ d)) ≠ 0 := by
  -- `ψ(X d) = ψ(X) ψ(d)` with `ψ(X)` invertible, and an entry of `ψ(d)` is a unit.
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hd
  have h_unit : IsUnit (ψ (algebraMap K A (d k))) :=
    ((isUnit_iff_ne_zero.2 hk).map (algebraMap K A)).map ψ
  intro h
  rw [show ψ ∘ ((X : Matrix n n A) *ᵥ (algebraMap K A ∘ d)) = _ from funext (ψ.map_mulVec _ _),
    ← mulVec_zero ((X : Matrix n n A).map ψ)] at h
  exact h_unit.ne_zero (congrFun (mulVec_injective_of_isUnit (X.isUnit.map ψ.mapMatrix) h) k)

variable [StarRing A]

/-- **Products with a column on the right.** Let `D` be invertible over a `K`-algebra `A`, `X`
invertible, `c ∈ Kⁿ` nonzero and `U` an `n′ × n` matrix over `A` such that `ψ(U)` has a left
inverse for a ring homomorphism `ψ` from `A` to a nonzero semiring. Then `D* U (X c) ≠ 0`. -/
theorem conjTranspose_mul_mul_ne_zero (ψ : A →+* R) (D : GL n' A) (X : GL n A) {c : n → K}
    (hc : c ≠ 0) {U : Matrix n' n A} (hU : ∃ L : Matrix n n' R, L * U.map ψ = 1) :
    (D : Matrix n' n' A)ᴴ * U *
      of (fun l (_ : Unit) ↦ ((X : Matrix n n A) *ᵥ (algebraMap K A ∘ c)) l) ≠ 0 := by
  -- Cancelling the unit `D*` and applying `ψ` gives `ψ(U) ψ(X c) = 0`, and `ψ(U)` has a left
  -- inverse.
  intro h
  obtain ⟨L, hL⟩ := hU
  set C := of fun l (_ : Unit) ↦ ((X : Matrix n n A) *ᵥ (algebraMap K A ∘ c)) l
  obtain ⟨D', hD'⟩ := D.isUnit.star
  have h₁ : U * C = 0 := by
    have := congrArg (((D'⁻¹ : (Matrix n' n' A)ˣ) : Matrix n' n' A) * ·) h
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← star_eq_conjTranspose, ← hD', Units.inv_mul,
      Matrix.one_mul, Matrix.mul_zero] at this
  have h₂ : C.map ψ = 0 := by
    rw [← Matrix.one_mul (C.map ψ), ← hL, Matrix.mul_assoc, ← Matrix.map_mul, h₁,
      Matrix.map_zero _ (map_zero ψ), Matrix.mul_zero]
  exact ψ.comp_mulVec_algebraMap_ne_zero X hc (funext fun k ↦ by
    simpa [C] using congrFun (congrFun h₂ k) ())

end Semiring

variable [CommSemiring A] [StarRing A] [Algebra K A] [CommSemiring R] [Nontrivial R]

/-- **Products with a column on the left.** Let `X` be invertible over a commutative `K`-algebra
`A`, `d ∈ Kⁿ′` nonzero, `C` invertible and `U` an `n′ × n` matrix over `A` such that `ψ(U)ᵀ` has
a left inverse for a ring homomorphism `ψ` from `A` to a nonzero commutative semiring. Then
`(X d)* U C ≠ 0`. -/
theorem conjTranspose_mul_mul_ne_zero_of_transpose (ψ : A →+* R) (X : GL n' A) {d : n' → K}
    (hd : d ≠ 0) {U : Matrix n' n A} (C : GL n A) (hU : ∃ L : Matrix n' n R, L * (U.map ψ)ᵀ = 1) :
    (of fun k (_ : Unit) ↦ ((X : Matrix n' n' A) *ᵥ (algebraMap K A ∘ d)) k)ᴴ * U *
      (C : Matrix n n A) ≠ 0 := by
  -- The conjugate transpose `C* U* (X d)` is nonzero, as `(ψ ∘ star)(U*) = ψ(U)ᵀ`.
  obtain ⟨L, hL⟩ := hU
  have h_map : Uᴴ.map (ψ.comp (starRingEnd A)) = (U.map ψ)ᵀ := by
    ext i j
    simp [starRingEnd_apply]
  have h := (ψ.comp (starRingEnd A)).conjTranspose_mul_mul_ne_zero C X hd ⟨L, by rwa [h_map]⟩
  intro h₀
  refine h ?_
  simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using congrArg conjTranspose h₀

end RingHom
