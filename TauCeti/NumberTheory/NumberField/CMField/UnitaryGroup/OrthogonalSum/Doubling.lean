/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Doubling
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum

/-!
# The negative of a hermitian space and the doubled space

Let `E` be a CM field and `V = (J, x)` a hermitian space with an adelic frame of signs `s`. For a
finite adele `c` with `conj c · c = −1` (which exists in a CM field containing a primitive fourth
and a primitive seventh root of unity, `IsCMField.exists_star_mul_self_eq_neg_one`), the
**negative** `V⁻ = (−J, (x_∞, x_f c))` is a hermitian space with an adelic frame of signs `−s`.
The doubled space `V ⊕ V⁻` has Gram matrix `diag(J, −J)`, which is split over the empty core by
the diagonal `k = (1; 1)` and the antidiagonal `l = ½ (J⁻¹; −J⁻¹)`.

## Main definitions

* `TauCeti.FramedHermitianSpace.neg`: the negative `V⁻` of `V`.
* `TauCeti.FramedHermitianSpace.doublingSplitting`: the diagonal splitting of `V ⊕ V⁻` over the
  standard space on the empty index type.

## Provenance

Ported from `New.Space.neg` and `New.Space.diagonalSplitting` in the files
`src/Lib/Weil/MixedModel/IsotropicSplitting.lean` and
`src/Lib/Weil/MixedModel/ThetaInvariance.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {c : 𝔸ᶠ[E]}
  (hc : star c * c = -1)

/-- The **negative** `V⁻ = (−J, (x_∞, x_f c))` of a hermitian space `V = (J, x)` with an adelic
frame of signs `s`, for a finite adele `c` with `conj c · c = −1`: a hermitian space with an
adelic frame of signs `−s`. -/
noncomputable def neg : FramedHermitianSpace E (-s) where
  gram := -V.gram
  frame := (V.frame.1, V.frame.2 * GeneralLinearGroup.scalar ι
    (Units.mkOfMulEqOne c (-star c) (by rw [mul_neg, mul_comm, hc, neg_neg])))
  star_mul_gram_mul_fst := by
    rw [Matrix.map_neg _ (map_neg _), Matrix.mul_neg, Matrix.neg_mul, V.star_mul_gram_mul_fst,
      diagonal_neg]
    simp
  star_mul_gram_mul_snd := by
    simp only [Units.val_mul, GeneralLinearGroup.coe_scalar, Units.val_mkOfMulEqOne,
      Matrix.scalar_apply, ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, star_smul,
      Matrix.smul_mul, smul_smul]
    rw [Matrix.map_neg _ (map_neg _), Matrix.mul_neg, Matrix.neg_mul, V.star_mul_gram_mul_snd,
      mul_comm, hc, neg_one_smul, neg_neg]

/-- The Gram matrix of `V⁻` is `−J`. -/
@[simp]
theorem gram_neg : (V.neg hc).gram = -V.gram :=
  (rfl)

/-- The archimedean frame of `V⁻` is that of `V`. -/
@[simp]
theorem frame_fst_neg : (V.neg hc).frame.1 = V.frame.1 :=
  (rfl)

/-- The finite frame of `V⁻` is `x_f c`. -/
@[simp]
theorem val_frame_snd_neg :
    ((V.neg hc).frame.2 : Matrix ι ι 𝔸ᶠ[E]) = c • (V.frame.2 : Matrix ι ι 𝔸ᶠ[E]) := by
  simp only [neg, Units.val_mul, GeneralLinearGroup.coe_scalar, Units.val_mkOfMulEqOne,
    Matrix.scalar_apply, ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one]

/-- The **diagonal splitting** of the doubled space `V ⊕ V⁻` over the standard space on the empty
index type, with isotropic frames the diagonal `k = (1; 1)` and the antidiagonal
`l = ½ (J⁻¹; −J⁻¹)`. -/
noncomputable def doublingSplitting :
    IsotropicSplitting (V.sum (V.neg hc)).gram (standard E Empty).gram ι :=
  (IsotropicSplitting.doubling V.isHermitian_gram V.isUnit_gram _).copy
    (A' := (V.sum (V.neg hc)).gram) (A₀' := (standard E Empty).gram) (by rw [gram_sum, gram_neg])
    rfl

/-- The frame `k` of the diagonal splitting of `V ⊕ V⁻` is the diagonal `(1; 1)`. -/
@[simp]
theorem doublingSplitting_k : (V.doublingSplitting hc).k = fromRows 1 1 := by
  simp [doublingSplitting]

/-- The frame `l` of the diagonal splitting of `V ⊕ V⁻` is the antidiagonal `½ (J⁻¹; −J⁻¹)`. -/
@[simp]
theorem doublingSplitting_l :
    (V.doublingSplitting hc).l = fromRows ((⅟2 : E) • V.gram⁻¹) (-((⅟2 : E) • V.gram⁻¹)) := by
  simp [doublingSplitting]

end FramedHermitianSpace

end TauCeti
