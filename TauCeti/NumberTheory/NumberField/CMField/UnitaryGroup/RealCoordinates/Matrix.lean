/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates
import TauCeti.Analysis.HeisenbergModel.Transport
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# The real matrix of a matrix over the infinite adeles

Let `E` be a CM field with a CM type `Φ`. A matrix `M` over `E_∞` acts on the real coordinates
`ℂ^{Φ × m}` through its **real matrix**, the block diagonal complex matrix whose block at the
infinite place `w` is `Φ_w(M_w)`. The real coordinates `κ` of Weil data carry the real matrix to
`M`, and a real matrix with orthonormal columns keeps the Gaussian of the Fock model; when it is
square it preserves the Fock measure. These are the changes of variables that move integrals over
the real coordinates to the coordinates of a unitary frame.

## Main definitions

* `TauCeti.CMType.realMatrix`: the real matrix `Φ(M)` of a matrix `M` over `E_∞`.

## Main results

* `TauCeti.CMType.conjTranspose_realMatrix_mul_realMatrix`: `Φ(M)ᴴ Φ(N) = Φ(Mᴴ N)`.
* `TauCeti.CMType.gaussian_realMatrix_mulVec`, `TauCeti.CMType.measurePreserving_realMatrix_mulVec`:
  for `Mᴴ M = 1` the real matrix keeps the Gaussian and, for square `M`, the Fock measure.
* `TauCeti.WeilData.realCoord_realMatrix_mulVec`, `TauCeti.WeilData.realVec_realMatrix_mulVec`:
  `κ(Φ(M) y) = M κ(y)`, and the same for real vectors.

## References

Ported from `New.Space.Splitting.realMatrix`, `New.Space.Splitting.realMatrix_mulVec_apply` and
`New.Space.Splitting.realVec_realMatrix_mulVec` in `src/Lib/Weil/MixedModel/RealTheta.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The source builds the real matrix from
Mathlib's `Matrix.blockDiagonal`; here it is defined entrywise.
-/

public section
noncomputable section

open Matrix NumberField MeasureTheory
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti

namespace CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] (Φ : CMType E)
  [DecidableEq (InfinitePlace E)] {n m : Type*} [Fintype m]

/-- The **real matrix** of an adelic matrix `M` over `E_∞`: the block diagonal complex matrix on
`ℂ^{Φ × m} → ℂ^{Φ × n}` whose block at the infinite place `w` is `Φ_w(M_w)`. -/
def realMatrix (M : Matrix n m (InfiniteAdeleRing E)) :
    Matrix (InfinitePlace E × n) (InfinitePlace E × m) ℂ :=
  fun x y ↦ if x.1 = y.1 then Φ.infiniteAdeleToComplex x.1 (M x.2 y.2) else 0

omit [NumberField E] [IsCMField E] [Fintype m] in
theorem realMatrix_apply (M : Matrix n m (InfiniteAdeleRing E)) (x : InfinitePlace E × n)
    (y : InfinitePlace E × m) :
    Φ.realMatrix M x y = if x.1 = y.1 then Φ.infiniteAdeleToComplex x.1 (M x.2 y.2) else 0 :=
  (rfl)

omit [IsCMField E] in
/-- The real matrix of `M` acts at the place `w` as `Φ_w(M_w)`. -/
theorem realMatrix_mulVec_apply (M : Matrix n m (InfiniteAdeleRing E))
    (y : InfinitePlace E × m → ℂ) (w : InfinitePlace E) (i : n) :
    (Φ.realMatrix M *ᵥ y) (w, i) = ∑ j, Φ.infiniteAdeleToComplex w (M i j) * y (w, j) := by
  simp only [mulVec, dotProduct, realMatrix_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single w (fun v _ hv ↦ by simp [Ne.symm hv]) (by simp)]
  simp

omit [Fintype m] in
/-- The real matrix of `Mᴴ N` is `realMatrix(M)ᴴ realMatrix(N)`. -/
theorem conjTranspose_realMatrix_mul_realMatrix [Fintype n] {k : Type*}
    (M : Matrix n m (InfiniteAdeleRing E)) (N : Matrix n k (InfiniteAdeleRing E)) :
    (Φ.realMatrix M)ᴴ * Φ.realMatrix N = Φ.realMatrix (Mᴴ * N) := by
  ext ⟨w, i⟩ ⟨w', j⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, realMatrix_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single w (fun v _ hv ↦ by simp [hv]) (by simp)]
  by_cases hw : w = w'
  · subst hw
    simp [map_sum, CMType.infiniteAdeleToComplex_star, -CMType.infiniteAdeleToComplex_apply]
  · simp [hw]

omit [NumberField E] [IsCMField E] [Fintype m] in
/-- The real matrix of the identity is the identity. -/
@[simp]
theorem realMatrix_one [DecidableEq n] :
    Φ.realMatrix (1 : Matrix n n (InfiniteAdeleRing E)) = 1 := by
  ext ⟨w, i⟩ ⟨w', j⟩
  rw [realMatrix_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hw : w = w' <;> by_cases hij : i = j <;>
    simp [hw, hij, -CMType.infiniteAdeleToComplex_apply]

variable [Fintype n] [DecidableEq m]

/-- For a matrix `M` over `E_∞` with `Mᴴ M = 1`, the real matrix of `M` keeps the Gaussian of the
Fock model. -/
theorem gaussian_realMatrix_mulVec {M : Matrix n m (InfiniteAdeleRing E)} (hM : Mᴴ * M = 1)
    (y : InfinitePlace E × m → ℂ) :
    Fock.gaussian (InfinitePlace E × n) (Φ.realMatrix M *ᵥ y) =
      Fock.gaussian (InfinitePlace E × m) y := by
  have h_sq (x : InfinitePlace E × n → ℂ) : ∑ i, (‖x i‖ : ℂ) ^ 2 = star x ⬝ᵥ x := by
    simp [dotProduct, RCLike.conj_mul]
  have h_sq' (x : InfinitePlace E × m → ℂ) : ∑ i, (‖x i‖ : ℂ) ^ 2 = star x ⬝ᵥ x := by
    simp [dotProduct, RCLike.conj_mul]
  rw [Fock.gaussian_apply, Fock.gaussian_apply, h_sq, h_sq',
    ← star_dotProduct_conjTranspose_mul_mulVec, conjTranspose_realMatrix_mul_realMatrix, hM,
    realMatrix_one, one_mulVec]

/-- For a matrix `M` over `E_∞` with `Mᴴ M = 1` between index sets of the same size, the real
matrix of `M` carries the Fock measure to the Fock measure. -/
theorem measurePreserving_realMatrix_mulVec {M : Matrix n m (InfiniteAdeleRing E)}
    (hM : Mᴴ * M = 1) (h_card : Fintype.card n = Fintype.card m) :
    MeasurePreserving (Φ.realMatrix M *ᵥ ·) (Fock.measure (InfinitePlace E × m))
      (Fock.measure (InfinitePlace E × n)) := by
  classical
  have h_left : (Φ.realMatrix M)ᴴ * Φ.realMatrix M = 1 := by
    rw [conjTranspose_realMatrix_mul_realMatrix, hM, realMatrix_one]
  have h_right : Φ.realMatrix M * (Φ.realMatrix M)ᴴ = 1 :=
    (mul_eq_one_comm_of_card_eq _ _ _ (by simp [h_card])).1 h_left
  let φ : (InfinitePlace E × m → ℂ) ≃ₜ+ (InfinitePlace E × n → ℂ) :=
    { toFun := (Φ.realMatrix M *ᵥ ·)
      invFun := ((Φ.realMatrix M)ᴴ *ᵥ ·)
      left_inv y := by simp only [mulVec_mulVec, h_left, one_mulVec]
      right_inv y := by simp only [mulVec_mulVec, h_right, one_mulVec]
      map_add' := mulVec_add _
      continuous_toFun := continuous_const.matrix_mulVec continuous_id
      continuous_invFun := continuous_const.matrix_mulVec continuous_id }
  exact ReproducingModel.measurePreserving_of_vacuum (φ := φ)
    (β := Fock.heisenbergDatum (1 : InfinitePlace E × n → ℤˣ))
    (β' := Fock.heisenbergDatum (1 : InfinitePlace E × m → ℤˣ)) _ _
    (gaussian_realMatrix_mulVec Φ hM)

end CMType

namespace WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  [DecidableEq (InfinitePlace E)] {n m : Type*} [Fintype m]

/-- The real coordinates carry the real matrix of `M` to `M`:
`κ(realMatrix(M) y) = M κ(y)`. -/
theorem realCoord_realMatrix_mulVec (M : Matrix n m (InfiniteAdeleRing E))
    (y : InfinitePlace E × m → ℂ) :
    W.realCoord (Φ.realMatrix M *ᵥ y) = M *ᵥ W.realCoord y := by
  ext i : 1
  refine funext fun w ↦ (Φ.completionRingEquiv w).injective ?_
  rw [CMType.completionRingEquiv_apply, CMType.completionRingEquiv_apply,
    completionEmbedding_realCoord_apply, CMType.realMatrix_mulVec_apply,
    ← CMType.infiniteAdeleToComplex_apply, mulVec, dotProduct, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, CMType.infiniteAdeleToComplex_apply (a := W.realCoord y j),
    completionEmbedding_realCoord_apply]
  ring

/-- The real vector of `realMatrix(M) y` is the adelic matrix pair `(M, M_f)` applied to the
real vector of `y`, for any finite part `M_f`. -/
theorem realVec_realMatrix_mulVec
    (M : Matrix n m (InfiniteAdeleRing E) × Matrix n m 𝔸ᶠ[E]) (y : InfinitePlace E × m → ℂ) :
    W.realVec (Φ.realMatrix M.1 *ᵥ y) = M.adelicMulVec (W.realVec y) := by
  rw [realVec_apply, realVec_apply, realCoord_realMatrix_mulVec, Prod.adelicMulVec_apply,
    mulVec_zero]

end WeilData

end TauCeti
