/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Products that stay nonzero after a ring homomorphism with a left inverse

Let `K` be a field, `A` a commutative `K`-algebra and `ψ : A → R` a ring homomorphism to a nonzero
commutative ring. For `X ∈ GL_n(A)` and a nonzero `d ∈ Kⁿ`, the vector `ψ(X d)` is nonzero. Hence
products `D* U C` with `D = X d` a column, `C` invertible and `ψ(U)ᵀ` left invertible, or with `D`
invertible, `C = X c` a column and `ψ(U)` left invertible, are nonzero.

## Main results

* `Matrix.comp_mulVec_algebraMap_ne_zero`: `ψ ∘ (X *ᵥ d) ≠ 0` for `X` invertible and `d ≠ 0`.
* `Matrix.conjTranspose_mul_mul_ne_zero_of_transpose`: `(X d)* U C ≠ 0` when `ψ(U)ᵀ` has a left
  inverse.
* `Matrix.conjTranspose_mul_mul_ne_zero`: `D* U (X c) ≠ 0` when `ψ(U)` has a left inverse.
* `Matrix.exists_mul_eq_one_of_map`: left inverses lift along surjective local homomorphisms.

## Attribution

Ported from `New.Space.coordMatrix_mul_ne_zero` and `New.Space.mul_coordMatrix_ne_zero` in
`src/Lib/Weil/DualPair/ShortIsotropicVectors.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There they are stated for coordinates of
rational vectors in finite adelic frames; here for any commutative algebra over a field.
-/

public section

namespace Matrix

variable {K A R : Type*} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Nontrivial R]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

/-- For `X` invertible over a `K`-algebra `A` and a nonzero `d ∈ Kⁿ`, the vector `X d` stays
nonzero after any ring homomorphism `ψ` from `A` to a nonzero ring. -/
theorem comp_mulVec_algebraMap_ne_zero (ψ : A →+* R) (X : GL n A) {d : n → K} (hd : d ≠ 0) :
    ψ ∘ ((X : Matrix n n A) *ᵥ (algebraMap K A ∘ d)) ≠ 0 := by
  -- Applying `ψ(X⁻¹)` would give `ψ(d) = 0`, but the entries of `d ≠ 0` include a unit of `K`.
  intro h
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hd
  have h_unit : IsUnit (ψ (algebraMap K A (d k))) :=
    ((isUnit_iff_ne_zero.2 hk).map (algebraMap K A)).map ψ
  have h_zero : ψ (algebraMap K A (d k)) = 0 := by
    have := congrFun (congrArg (((X⁻¹ : GL n A) : Matrix n n A).map ψ *ᵥ ·) h) k
    rwa [mulVec_zero, Pi.zero_apply, ← RingHom.map_mulVec, mulVec_mulVec, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_mulVec] at this
  exact h_unit.ne_zero h_zero

variable [StarRing A]

/-- **Products with a column on the left.** Let `X` be invertible over a `K`-algebra `A`,
`d ∈ Kⁿ′` nonzero, `C` invertible and `U` an `n′ × n` matrix over `A` such that `ψ(U)ᵀ` has a
left inverse for a ring homomorphism `ψ` from `A` to a nonzero ring. Then `(X d)* U C ≠ 0`. -/
theorem conjTranspose_mul_mul_ne_zero_of_transpose (ψ : A →+* R) (X : GL n' A) {d : n' → K}
    (hd : d ≠ 0) {U : Matrix n' n A} (C : GL n A) (hU : ∃ L : Matrix n' n R, L * (U.map ψ)ᵀ = 1) :
    (of fun k (_ : Unit) ↦ ((X : Matrix n' n' A) *ᵥ (algebraMap K A ∘ d)) k)ᴴ * U *
      (C : Matrix n n A) ≠ 0 := by
  -- Cancelling `C` and applying `ψ` gives `ψ((X d)*) ψ(U) = 0`, and `ψ(U)` has a right inverse.
  intro h
  obtain ⟨L, hL⟩ := hU
  set D := of fun k (_ : Unit) ↦ ((X : Matrix n' n' A) *ᵥ (algebraMap K A ∘ d)) k
  have h₁ : Dᴴ * U = 0 := by
    simpa [Matrix.mul_assoc] using congrArg (· * ((C⁻¹ : GL n A) : Matrix n n A)) h
  have hR : U.map ψ * Lᵀ = 1 := by
    rw [← transpose_transpose (U.map ψ), ← transpose_mul, hL, transpose_one]
  have h₂ : Dᴴ.map ψ = 0 := by
    rw [← Matrix.mul_one (Dᴴ.map ψ), ← hR, ← Matrix.mul_assoc, ← Matrix.map_mul, h₁,
      Matrix.map_zero _ (map_zero ψ), Matrix.zero_mul]
  refine comp_mulVec_algebraMap_ne_zero (ψ.comp (starRingEnd A)) X hd (funext fun k ↦ ?_)
  simpa [D, starRingEnd_apply] using congrFun (congrFun h₂ ()) k

/-- **Products with a column on the right.** Let `D` be invertible over a `K`-algebra `A`, `X`
invertible, `c ∈ Kⁿ` nonzero and `U` an `n′ × n` matrix over `A` such that `ψ(U)` has a left
inverse for a ring homomorphism `ψ` from `A` to a nonzero ring. Then `D* U (X c) ≠ 0`. -/
theorem conjTranspose_mul_mul_ne_zero (ψ : A →+* R) (D : GL n' A) (X : GL n A) {c : n → K}
    (hc : c ≠ 0) {U : Matrix n' n A} (hU : ∃ L : Matrix n n' R, L * U.map ψ = 1) :
    (D : Matrix n' n' A)ᴴ * U *
      of (fun l (_ : Unit) ↦ ((X : Matrix n n A) *ᵥ (algebraMap K A ∘ c)) l) ≠ 0 := by
  -- Cancelling `D*` and applying `ψ` gives `ψ(U) ψ(X c) = 0`, and `ψ(U)` has a left inverse.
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
  exact comp_mulVec_algebraMap_ne_zero ψ X hc (funext fun k ↦ by
    simpa [C] using congrFun (congrFun h₂ k) ())

omit [Fintype n] in
/-- **Lifting left inverses along a local homomorphism.** Let `f : R₁ → R₂` be a surjective
local ring homomorphism of commutative rings, for instance the residue map of a local ring. If
`f(Y)` has a left inverse, then so does `Y`. -/
theorem exists_mul_eq_one_of_map [Finite n] {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    {m : Type*} [Fintype m] (f : R₁ →+* R₂) [IsLocalHom f] (hf : Function.Surjective f)
    {Y : Matrix m n R₁} (hY : ∃ L : Matrix n m R₂, L * Y.map f = 1) :
    ∃ L : Matrix n m R₁, L * Y = 1 := by
  -- For a lift `L` of the left inverse, `f(det (L Y)) = det 1 = 1`, so `L Y` is invertible.
  have := Fintype.ofFinite n
  obtain ⟨L, hL⟩ := hY
  set L' := L.map (Function.surjInv hf)
  have hL' : L'.map f = L := by
    ext i j
    exact Function.surjInv_eq hf _
  have h_det : IsUnit (L' * Y).det := by
    refine isUnit_of_map_unit f _ ?_
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, hL', hL, det_one]
    exact isUnit_one
  exact ⟨(L' * Y)⁻¹ * L', by rw [Matrix.mul_assoc, nonsing_inv_mul _ h_det]⟩

end Matrix
