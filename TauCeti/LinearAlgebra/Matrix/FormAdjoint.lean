/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# The adjoint of a matrix between two sesquilinear forms

Let `R` be a commutative ring with an involution `star`. A square matrix `J` over `R` is the Gram
matrix of the sesquilinear form `⟨x, y⟩_J = star x ⬝ᵥ J *ᵥ y`, conjugate-linear in the first
slot, the convention of `Matrix.unitaryGroupOf`. For Gram matrices `J` on `n` and `J'` on `m`, the
**form adjoint** of a matrix `T : Matrix m n R`, read as a map `(n → R) → (m → R)`, is

  `Matrix.formAdjoint J J' T = J⁻¹ * Tᴴ * J'`.

When `J` is invertible it is the unique matrix `T†` with `⟨x, T† y⟩_J = ⟨T x, y⟩_J'` for all
vectors `x` and `y` (`Matrix.formAdjoint_eq_iff_forall_dotProduct`). For `J = J' = 1` it is the
conjugate transpose (`Matrix.formAdjoint_one_one`), and for invertible `J` the inverse of an
element `g` of `Matrix.unitaryGroupOf J` is `formAdjoint J J g` (`Matrix.val_inv_eq_formAdjoint`).

## Main definitions

* `Matrix.formAdjoint J J' T`: the adjoint `J⁻¹ * Tᴴ * J'` of `T` for the forms of `J` and `J'`.

## Main results

* `Matrix.mul_formAdjoint`: `J * formAdjoint J J' T = Tᴴ * J'` for invertible `J`.
* `Matrix.formAdjoint_eq_iff`: the form adjoint is the unique solution `S` of `J * S = Tᴴ * J'`.
* `Matrix.dotProduct_mulVec_formAdjoint`: the adjunction `⟨x, T† y⟩_J = ⟨T x, y⟩_J'`.
* `Matrix.formAdjoint_eq_iff_forall_dotProduct`: the adjunction characterises the form adjoint.
* `Matrix.formAdjoint_mul`: `(S * T)† = T† * S†` when the middle Gram matrix is invertible.
* `Matrix.formAdjoint_add`, `Matrix.formAdjoint_sub`: the form adjoint is additive.
* `Matrix.formAdjoint_formAdjoint`: `(T†)† = T` for invertible Hermitian Gram matrices.
* `Matrix.formAdjoint_map`: the form adjoint commutes with a star-preserving ring homomorphism when
  the source Gram matrix is invertible.
* `Matrix.formAdjoint_submatrix_equiv`: the form adjoint commutes with renaming the indices.
* `Matrix.trace_formAdjoint`: `trace T† = star (trace T)` for an invertible Gram matrix.
* `Matrix.formAdjoint_one_one`: for `J = J' = 1` the form adjoint is the conjugate transpose.
* `Matrix.val_inv_eq_formAdjoint`: for invertible `J`, the inverse of `g ∈ unitaryGroupOf J` is
  its form adjoint `formAdjoint J J g`.
* `Matrix.formAdjoint_val_sub_one`: for invertible `J` and `g ∈ unitaryGroupOf J`, the form
  adjoint of `g - 1` is `g⁻¹ - 1`.
* `Matrix.star_mul_mul_eq_of_formAdjoint_mul_self`: a matrix `T` with
  `formAdjoint J J T * T = 1` satisfies `star T * J * T = J`.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): `Matrix.formAdjoint_sub`, `Matrix.formAdjoint_one`,
  `Matrix.trace_formAdjoint`, and `Matrix.formAdjoint_formAdjoint` follow the lemmas of the same
  names about `New.DiscreteSeries.formAdjoint` in `src/New/Appendix/DiscreteSeries/Positions.lean`,
  stated there for diagonal matrices of signs; `Matrix.star_mul_mul_eq_of_formAdjoint_mul_self` is
  adapted from `New.DiscreteSeries.IsPosition.isometry_formAdjoint_conj` in
  `src/New/Appendix/DiscreteSeries/PositionGroup.lean`.
-/

public section

namespace Matrix

variable {l m n R : Type*} [Fintype m] [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]

/-- The **form adjoint** `J⁻¹ * Tᴴ * J'` of `T : Matrix m n R` for the sesquilinear forms
`⟨x, y⟩_J = star x ⬝ᵥ J *ᵥ y` on `n → R` and `⟨x, y⟩_J' = star x ⬝ᵥ J' *ᵥ y` on `m → R`. When `J`
is invertible it is the unique matrix `T†` with `⟨x, T† y⟩_J = ⟨T x, y⟩_J'`. -/
noncomputable def formAdjoint (J : Matrix n n R) (J' : Matrix m m R) (T : Matrix m n R) :
    Matrix n m R :=
  J⁻¹ * Tᴴ * J'

variable {J : Matrix n n R} {J' : Matrix m m R} {T : Matrix m n R}

theorem formAdjoint_def (J : Matrix n n R) (J' : Matrix m m R) (T : Matrix m n R) :
    formAdjoint J J' T = J⁻¹ * Tᴴ * J' :=
  (rfl)

/-- For the standard forms `J = J' = 1`, the form adjoint is the conjugate transpose. -/
@[simp]
theorem formAdjoint_one_one [DecidableEq m] (T : Matrix m n R) : formAdjoint 1 1 T = Tᴴ := by
  simp [formAdjoint_def]

/-- The defining equation of the form adjoint: `J * T† = Tᴴ * J'` when `J` is invertible. -/
theorem mul_formAdjoint (hJ : IsUnit J.det) : J * formAdjoint J J' T = Tᴴ * J' := by
  rw [formAdjoint_def, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hJ]

/-- For invertible `J`, the form adjoint of `T` is the unique matrix `S` with
`J * S = Tᴴ * J'`. -/
theorem formAdjoint_eq_iff (hJ : IsUnit J.det) {S : Matrix n m R} :
    formAdjoint J J' T = S ↔ J * S = Tᴴ * J' := by
  refine ⟨fun h ↦ h ▸ mul_formAdjoint hJ, fun h ↦ ?_⟩
  rw [formAdjoint_def, Matrix.mul_assoc, ← h, nonsing_inv_mul_cancel_left _ _ hJ]

/-- **The adjunction**: `⟨x, T† y⟩_J = ⟨T x, y⟩_J'` when `J` is invertible. -/
theorem dotProduct_mulVec_formAdjoint (hJ : IsUnit J.det) (x : n → R) (y : m → R) :
    star x ⬝ᵥ J *ᵥ (formAdjoint J J' T *ᵥ y) = star (T *ᵥ x) ⬝ᵥ J' *ᵥ y := by
  rw [mulVec_mulVec, mul_formAdjoint hJ, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

/-- For invertible `J`, the form adjoint of `T` is the unique matrix `S` with
`⟨x, S y⟩_J = ⟨T x, y⟩_J'` for all `x` and `y`. -/
theorem formAdjoint_eq_iff_forall_dotProduct (hJ : IsUnit J.det) {S : Matrix n m R} :
    formAdjoint J J' T = S ↔
      ∀ x y, star x ⬝ᵥ J *ᵥ (S *ᵥ y) = star (T *ᵥ x) ⬝ᵥ J' *ᵥ y := by
  refine ⟨fun h ↦ h ▸ dotProduct_mulVec_formAdjoint hJ, fun h ↦ (formAdjoint_eq_iff hJ).2 ?_⟩
  classical
  ext i j
  have hij := h (Pi.single i 1) (Pi.single j 1)
  rw [mulVec_mulVec, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec] at hij
  simpa [mulVec_single_one, Pi.star_single, single_one_dotProduct] using hij

/-- The form adjoint of `0` is `0`. -/
@[simp]
theorem formAdjoint_zero (J : Matrix n n R) (J' : Matrix m m R) :
    formAdjoint J J' (0 : Matrix m n R) = 0 := by
  simp only [formAdjoint_def, conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- The form adjoint is additive: `(S + T)† = S† + T†`. -/
@[simp]
theorem formAdjoint_add (J : Matrix n n R) (J' : Matrix m m R) (S T : Matrix m n R) :
    formAdjoint J J' (S + T) = formAdjoint J J' S + formAdjoint J J' T := by
  simp only [formAdjoint_def, conjTranspose_add, Matrix.mul_add, Matrix.add_mul]

/-- The form adjoint commutes with negation: `(-T)† = -T†`. -/
@[simp]
theorem formAdjoint_neg (J : Matrix n n R) (J' : Matrix m m R) (T : Matrix m n R) :
    formAdjoint J J' (-T) = -formAdjoint J J' T := by
  simp only [formAdjoint_def, conjTranspose_neg, Matrix.mul_neg, Matrix.neg_mul]

/-- The form adjoint commutes with subtraction: `(S - T)† = S† - T†`. -/
@[simp]
theorem formAdjoint_sub (J : Matrix n n R) (J' : Matrix m m R) (S T : Matrix m n R) :
    formAdjoint J J' (S - T) = formAdjoint J J' S - formAdjoint J J' T := by
  simp only [formAdjoint_def, conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul]

/-- For an invertible Gram matrix `J`, the identity is its own form adjoint. -/
@[simp]
theorem formAdjoint_one (hJ : IsUnit J.det) : formAdjoint J J (1 : Matrix n n R) = 1 := by
  rw [formAdjoint_def, conjTranspose_one, Matrix.mul_one, nonsing_inv_mul _ hJ]

/-- For an invertible Gram matrix `J`, the trace of the form adjoint of an endomorphism `T` is
`star (trace T)`. -/
theorem trace_formAdjoint (hJ : IsUnit J.det) (T : Matrix n n R) :
    (formAdjoint J J T).trace = star T.trace := by
  rw [formAdjoint_def, trace_mul_cycle, mul_nonsing_inv _ hJ, Matrix.one_mul, trace_conjTranspose]

/-- **The form adjoint is an involution** for invertible Hermitian Gram matrices:
`(T†)† = T`. -/
theorem formAdjoint_formAdjoint [DecidableEq m] (hJ : J.IsHermitian) (hJ' : J'.IsHermitian)
    (hJu : IsUnit J.det) (hJ'u : IsUnit J'.det) (T : Matrix m n R) :
    formAdjoint J' J (formAdjoint J J' T) = T := by
  simp [formAdjoint_def, conjTranspose_nonsing_inv, hJ.eq, hJ'.eq, Matrix.mul_assoc,
    nonsing_inv_mul_cancel_left _ _ hJ'u, nonsing_inv_mul _ hJu]

/-- **The form adjoint of a product** is the product of the form adjoints in reverse order, when
the Gram matrix `J'` of the middle space is invertible. -/
theorem formAdjoint_mul [Fintype l] [DecidableEq m] {J'' : Matrix l l R} (hJ' : IsUnit J'.det)
    (S : Matrix l m R) (T : Matrix m n R) :
    formAdjoint J J'' (S * T) = formAdjoint J J' T * formAdjoint J' J'' S := by
  simp only [formAdjoint_def, conjTranspose_mul, Matrix.mul_assoc,
    mul_nonsing_inv_cancel_left _ _ hJ']

/-- **The form adjoint under base change**: a ring homomorphism commuting with `star` carries the
form adjoint of `T` to that of the image of `T`, when `J` is invertible. -/
theorem formAdjoint_map {S : Type*} [CommRing S] [StarRing S] {f : R →+* S}
    (hf : ∀ x, f (star x) = star (f x)) (hJ : IsUnit J.det) (J' : Matrix m m R)
    (T : Matrix m n R) :
    formAdjoint (J.map f) (J'.map f) (T.map f) = (formAdjoint J J' T).map f := by
  have hJ_inv : (J.map f)⁻¹ = J⁻¹.map f :=
    inv_eq_right_inv
      (GeneralLinearGroup.coe_map_mul_map_inv f ((isUnit_iff_isUnit_det J).2 hJ).unit)
  rw [formAdjoint_def, formAdjoint_def, Matrix.map_mul, Matrix.map_mul, hJ_inv,
    conjTranspose_map f hf]

/-- **The form adjoint in other coordinates**: if the indices of both spaces are renamed along
bijections, the form adjoint is renamed along them. -/
theorem formAdjoint_submatrix_equiv {o p : Type*} [Fintype o] [DecidableEq o] [Fintype p]
    (J : Matrix n n R) (J' : Matrix m m R) (T : Matrix m n R) (e : o ≃ n) (e' : p ≃ m) :
    formAdjoint (J.submatrix e e) (J'.submatrix e' e') (T.submatrix e' e) =
      (formAdjoint J J' T).submatrix e e' := by
  simp only [formAdjoint_def, inv_submatrix_equiv, conjTranspose_submatrix, submatrix_mul_equiv]

/-- **The inverse of an isometry is its form adjoint**: for invertible `J`, the inverse of an
element `g` of `unitaryGroupOf J` is `formAdjoint J J g = J⁻¹ * gᴴ * J`. -/
theorem val_inv_eq_formAdjoint (hJ : IsUnit J.det) {g : GL n R} (hg : g ∈ unitaryGroupOf J) :
    (↑g⁻¹ : Matrix n n R) = formAdjoint J J (g : Matrix n n R) := by
  rw [val_inv_of_mem_unitaryGroupOf ((isUnit_iff_isUnit_det J).2 hJ) hg, formAdjoint_def,
    star_eq_conjTranspose]

/-- For invertible `J` and `g ∈ unitaryGroupOf J`, the form adjoint of `g - 1` is `g⁻¹ - 1`. -/
theorem formAdjoint_val_sub_one (hJ : IsUnit J.det) {g : GL n R} (hg : g ∈ unitaryGroupOf J) :
    formAdjoint J J ((g : Matrix n n R) - 1) = (↑g⁻¹ : Matrix n n R) - 1 := by
  rw [formAdjoint_sub, formAdjoint_one hJ, val_inv_eq_formAdjoint hJ hg]

/-- **A matrix whose form adjoint is a left inverse is an isometry**: if
`formAdjoint J J T * T = 1` then `star T * J * T = J`, i.e. `T` preserves the form of `J`. This is
the converse of `Matrix.val_inv_eq_formAdjoint`. -/
theorem star_mul_mul_eq_of_formAdjoint_mul_self {T : Matrix n n R}
    (hT : formAdjoint J J T * T = 1) : star T * J * T = J := by
  by_cases hJ : IsUnit J.det
  · rw [star_eq_conjTranspose, ← mul_formAdjoint hJ, Matrix.mul_assoc, hT, Matrix.mul_one]
  · -- Otherwise `J⁻¹ = 0`, so `hT` reads `0 = 1` and every matrix over `n` is equal.
    simp only [formAdjoint_def, nonsing_inv_apply_not_isUnit J hJ, Matrix.zero_mul] at hT
    ext i j
    have h01 : (0 : R) = 1 := by simpa using congr_fun (congr_fun hT i) i
    have := subsingleton_of_zero_eq_one h01
    exact Subsingleton.elim _ _

end Matrix
