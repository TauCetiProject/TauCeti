/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar

/-!
# The negative of a hermitian space with an adelic frame

Let `E` be a CM field and `V = (J, x)` a hermitian space with an adelic frame of signs `s`. For a
finite adele `c` with `conj c · c = −1` (which exists in a CM field containing a primitive fourth
and a primitive seventh root of unity, `IsCMField.exists_star_mul_self_eq_neg_one`), the
**negative** `V⁻ = (−J, (x_∞, x_f c))` is a hermitian space with an adelic frame of signs `−s`:
at the infinite places `x_∞* (−J) x_∞ = −diag(s)`, and at the finite places
`(x_f c)* (−J) (x_f c) = −(conj c · c) = 1`.

## Main definitions

* `TauCeti.FramedHermitianSpace.neg`: the negative `V⁻` of `V`.

## Provenance

Ported from `New.Space.neg` in `src/Lib/Weil/MixedModel/IsotropicSplitting.lean` of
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
    rw [GeneralLinearGroup.coe_mul_scalar, Units.val_mkOfMulEqOne, Matrix.map_neg _ (map_neg _)]
    simp [V.star_mul_gram_mul_snd, smul_smul, mul_comm c, hc]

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
    ((V.neg hc).frame.2 : Matrix ι ι 𝔸ᶠ[E]) = c • (V.frame.2 : Matrix ι ι 𝔸ᶠ[E]) :=
  GeneralLinearGroup.coe_mul_scalar _ _

end FramedHermitianSpace

end TauCeti
