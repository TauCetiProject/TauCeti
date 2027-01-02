/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport.Flip.Move
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SignedSpace
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar

/-!
# The flip of a line

Let `E` be a CM field with Weil data `(j, α, υ)`, `ν` a unit of `Ô` with `conj ν · ν = -1`, and
`L_r` the line of sign `r` attached to `ν` (`TauCeti.FramedHermitianSpace.signed`). The flip of the
pair `(L_r, S)` for the unit `c = conj ν` (if `r = 1`) or `c = -ν` (if `r = -1`)
(`TauCeti.WeilData.lineFlipUnit`) has the line `L_{-r}`, moved by the scalar `conj α / α`
(`TauCeti.WeilData.flipMove` in rank one), as flipped space. The scalar does not depend on `r`.

## Main definitions

* `TauCeti.WeilData.lineFlipUnit`: the unit `c` used to flip the line of sign `r`.

## Main results

* `TauCeti.WeilData.op_flipMove_smul_signed`: the line `L_{-r}` moved by `conj α / α` is the
  flipped space of `L_r`.

## Attribution

Adapted from the flip of a line in `New.exists_modKernel_flip_line` of
`src/Lib/Weil/DualPair/Flip.lean` of https://github.com/leanprover-community/riemann-hypothesis
(commit `bc0e48a9c6`, Apache 2.0; it descends from https://github.com/lsernau/grh-lean).
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField Matrix
open Matrix.GeneralLinearGroup
open MulOpposite (op)
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

variable {ν : (integralAdeles (𝓞 E) E)ˣ} (hν : star ν * ν = -1)

/-- The unit `c` used to flip the line of sign `r`: `conj ν` if `r = 1` and `-ν` if `r = -1`, so
that the line of sign `-r`, moved by the scalar `conj α / α`, is the flipped line. -/
def lineFlipUnit (ν : (integralAdeles (𝓞 E) E)ˣ) (r : Unit → ℤˣ) : (integralAdeles (𝓞 E) E)ˣ :=
  if r () = 1 then star ν else -ν

/-- The unit flipping the line of sign `r = 1` is `conj ν`. -/
theorem lineFlipUnit_of_eq_one (ν : (integralAdeles (𝓞 E) E)ˣ) {r : Unit → ℤˣ} (h : r () = 1) :
    lineFlipUnit ν r = star ν := by
  rw [lineFlipUnit, ite_eq_left h]

/-- The unit flipping the line of sign `r = -1` is `-ν`. -/
theorem lineFlipUnit_of_eq_neg_one (ν : (integralAdeles (𝓞 E) E)ˣ) {r : Unit → ℤˣ}
    (h : r () = -1) : lineFlipUnit ν r = -ν := by
  rw [lineFlipUnit, ite_eq_right (by rw [h]; decide)]

include hν in
/-- `conj c · c = -1` for the unit `c` flipping a line. -/
theorem star_lineFlipUnit_mul_self (r : Unit → ℤˣ) :
    star (lineFlipUnit ν r) * lineFlipUnit ν r = -1 := by
  rcases Int.units_eq_one_or (r ()) with h | h
  · rw [lineFlipUnit_of_eq_one ν h, star_star, mul_comm, hν]
  · rw [lineFlipUnit_of_eq_neg_one ν h, Units.star_neg_mul_neg, hν]

include hν in
/-- **The flipped line, moved.** For `c = lineFlipUnit ν r`, the line of sign `-r` moved by the
scalar `conj α / α` is the flipped space of the line of sign `r`. -/
theorem op_flipMove_smul_signed (r : Unit → ℤˣ) :
    op (adelicUnitaryGroup.ofFinite E (-r) (W.flipMove Unit)) •
        FramedHermitianSpace.signed E ((ν : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E])
          (coe_star_mul_self_eq_neg_one hν) (-r) =
      W.pairFlipSpace (star_lineFlipUnit_mul_self hν r)
        (FramedHermitianSpace.signed E ((ν : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E])
          (coe_star_mul_self_eq_neg_one hν) r) := by
  refine FramedHermitianSpace.ext ?_ (Prod.ext ?_ (Units.ext ?_))
  · rw [FramedHermitianSpace.gram_smul, FramedHermitianSpace.gram_signed, gram_pairFlipSpace,
      FramedHermitianSpace.gram_signed, diagonal_neg]
    congr 1
    funext i
    rw [Pi.neg_apply, Units.val_neg, Int.cast_neg]
  · rw [FramedHermitianSpace.frame_smul_ofFinite_fst, FramedHermitianSpace.frame_fst_signed,
      frame_fst_pairFlipSpace, FramedHermitianSpace.frame_fst_signed]
  · rw [FramedHermitianSpace.frame_smul_ofFinite_snd, coe_flipMove,
      GeneralLinearGroup.coe_mul_scalar, FramedHermitianSpace.val_frame_snd_signed,
      val_frame_snd_pairFlipSpace, FramedHermitianSpace.val_frame_snd_signed,
      ← diagonal_smul, ← diagonal_smul]
    congr 1
    funext i
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Pi.neg_apply,
      Subsingleton.elim i ()]
    rcases Int.units_eq_one_or (r ()) with h | h
    · rw [h, ite_eq_right (by decide : ¬(-1 : ℤˣ) = 1), ite_eq_left rfl,
        lineFlipUnit_of_eq_one ν h, mul_one, pairFlipScalar_def]
      simp only [Units.val_mul, Units.coe_star, star_mul', star_star, coe_star_integralAdeles]
      ring
    · rw [h, neg_neg, ite_eq_left rfl, ite_eq_right (by decide : ¬(-1 : ℤˣ) = 1),
        lineFlipUnit_of_eq_neg_one ν h, mul_one, W.star_pairFlipScalar_neg_mul hν]

end TauCeti.WeilData
