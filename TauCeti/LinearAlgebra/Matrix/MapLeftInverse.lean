/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.RowCol
import TauCeti.Data.Matrix.Mul

/-!
# Nonvanishing of products from left inverses of mapped matrices

Let `K` be a semifield, `A` a `K`-algebra and `ψ : A → R` a ring homomorphism to a nonzero
semiring. For `X ∈ GL_n(A)` and a nonzero `d ∈ Kⁿ`, the vector `ψ(X d)` is nonzero. Hence a
product `D* U (X c)` with `D` invertible, `c ≠ 0` and `ψ(U)` left invertible is nonzero, and, for
`A` commutative, so is a product `(X d)* U C` with `d ≠ 0`, `C` invertible and `ψ(U)ᵀ` left
invertible. Columns are written `Matrix.replicateCol Unit`.

## Main results

* `RingHom.comp_mulVec_algebraMap_ne_zero`: `ψ ∘ (X *ᵥ d) ≠ 0` for `X` invertible and `d ≠ 0`.
* `RingHom.conjTranspose_mul_mul_map_ne_zero`: the corresponding nonvanishing result for a
  rectangular matrix of coefficients.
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

variable {K A R : Type*} [Semifield K] [Semiring R] [Nontrivial R] {n n' : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n']

section Semiring

variable [Semiring A] [Algebra K A]

/-- For `X` invertible over a `K`-algebra `A` and a nonzero `d ∈ Kⁿ`, the vector `X d` stays
nonzero after any ring homomorphism `ψ` from `A` to a nonzero semiring. -/
theorem comp_mulVec_algebraMap_ne_zero (ψ : A →+* R) (X : GL n A) {d : n → K} (hd : d ≠ 0) :
    ψ ∘ ((X : Matrix n n A) *ᵥ (algebraMap K A ∘ d)) ≠ 0 := by
  -- `ψ(X d) = ψ(X) ψ(d)` with `ψ(X)` invertible, and an entry of `ψ(d)` is a unit.
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hd
  have h_unit : IsUnit (ψ (algebraMap K A (d k))) :=
    ((isUnit_iff_ne_zero.2 hk).map (algebraMap K A)).map ψ
  have h_map : ψ ∘ ((X : Matrix n n A) *ᵥ (algebraMap K A ∘ d)) =
      (X : Matrix n n A).map ψ *ᵥ (ψ ∘ algebraMap K A ∘ d) :=
    funext (ψ.map_mulVec _ _)
  intro h
  rw [h_map, ← mulVec_zero ((X : Matrix n n A).map ψ)] at h
  exact h_unit.ne_zero (congrFun (mulVec_injective_of_isUnit (X.isUnit.map ψ.mapMatrix) h) k)

private theorem map_mul_algebraMap_ne_zero {q : Type*} (ψ : A →+* R) (X : GL n A) {c : Matrix n q K}
    (hc : c ≠ 0) : (((X : Matrix n n A) * c.map (algebraMap K A)).map ψ) ≠ 0 := by
  intro h
  have hX := X.isUnit.map ψ.mapMatrix
  have h_c : c.map (ψ.comp (algebraMap K A)) = 0 := by
    apply Matrix.mul_right_injective_of_mul_eq_one hX.val_inv_mul
    simpa [Matrix.map_mul, Matrix.map_map, RingHom.comp_apply] using h
  apply hc
  ext i j
  by_contra hij
  have hu : IsUnit (ψ (algebraMap K A (c i j))) :=
    ((isUnit_iff_ne_zero.2 (by simpa using hij)).map (algebraMap K A)).map ψ
  exact hu.ne_zero (congrFun (congrFun h_c i) j)

variable [StarRing A]

/-- Multiplication by `Dᴴ * U * X` preserves nonzero matrices over the coefficient semifield
when `D` and `X` are invertible and the image of `U` under `ψ` has a left inverse. -/
theorem conjTranspose_mul_mul_map_ne_zero {q : Type*}
    (ψ : A →+* R) (D : GL n' A) (X : GL n A) {c : Matrix n q K} (hc : c ≠ 0)
    {U : Matrix n' n A} (hU : ∃ L : Matrix n n' R, L * U.map ψ = 1) :
    (D : Matrix n' n' A)ᴴ * U * ((X : Matrix n n A) * c.map (algebraMap K A)) ≠ 0 := by
  intro h
  obtain ⟨L, hL⟩ := hU
  have hD := D.isUnit.star.val_inv_mul
  have h₁ : U * ((X : Matrix n n A) * c.map (algebraMap K A)) = 0 :=
    mul_right_injective_of_mul_eq_one hD <| by
      simpa only [star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.mul_zero] using h
  apply ψ.map_mul_algebraMap_ne_zero X hc
  apply mul_right_injective_of_mul_eq_one hL
  simp only [← Matrix.map_mul, h₁, Matrix.mul_zero, Matrix.map_zero _ (map_zero ψ)]

/-- **Products with a column on the right.** Let `D` be invertible over a `K`-algebra `A`, `X`
invertible, `c ∈ Kⁿ` nonzero and `U` an `n′ × n` matrix over `A` such that `ψ(U)` has a left
inverse for a ring homomorphism `ψ` from `A` to a nonzero semiring. Then `D* U (X c) ≠ 0`. -/
theorem conjTranspose_mul_mul_ne_zero (ψ : A →+* R) (D : GL n' A) (X : GL n A) {c : n → K}
    (hc : c ≠ 0) {U : Matrix n' n A} (hU : ∃ L : Matrix n n' R, L * U.map ψ = 1) :
    (D : Matrix n' n' A)ᴴ * U * replicateCol Unit ((X : Matrix n n A) *ᵥ (algebraMap K A ∘ c)) ≠
      0 := by
  have hc' : replicateCol Unit c ≠ 0 := fun h ↦ hc ((replicateCol_eq_zero _).mp h)
  have hcol : (replicateCol Unit c).map (algebraMap K A) =
      replicateCol Unit (algebraMap K A ∘ c) := rfl
  simpa only [hcol, ← replicateCol_mulVec] using ψ.conjTranspose_mul_mul_map_ne_zero D X hc' hU

end Semiring

variable [CommSemiring A] [StarRing A] [Algebra K A]

/-- **Products with a column on the left.** Let `X` be invertible over a commutative `K`-algebra
`A`, `d ∈ Kⁿ′` nonzero, `C` invertible and `U` an `n′ × n` matrix over `A` such that `ψ(U)ᵀ` has
a left inverse for a ring homomorphism `ψ` from `A` to a nonzero semiring. Then
`(X d)* U C ≠ 0`. -/
theorem conjTranspose_mul_mul_ne_zero_of_transpose (ψ : A →+* R) (X : GL n' A) {d : n' → K}
    (hd : d ≠ 0) {U : Matrix n' n A} (C : GL n A) (hU : ∃ L : Matrix n' n R, L * (U.map ψ)ᵀ = 1) :
    (replicateCol Unit ((X : Matrix n' n' A) *ᵥ (algebraMap K A ∘ d)))ᴴ * U *
      (C : Matrix n n A) ≠ 0 := by
  -- The conjugate transpose `C* U* (X d)` is nonzero, as `(ψ ∘ star)(U*) = ψ(U)ᵀ`.
  obtain ⟨L, hL⟩ := hU
  have h_map : Uᴴ.map (ψ.comp (starRingEnd A)) = (U.map ψ)ᵀ := by
    ext i j
    simp [starRingEnd_apply]
  have h := (ψ.comp (starRingEnd A)).conjTranspose_mul_mul_ne_zero C X hd ⟨L, by rwa [h_map]⟩
  intro h₀
  refine h ?_
  simpa only [Matrix.conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    conjTranspose_zero] using congrArg conjTranspose h₀

end RingHom
