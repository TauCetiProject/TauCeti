/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport.Flip.ThetaFunctional
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SignedSpace
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Scalar

/-!
# The flip of a line

Let `E` be a CM field with Weil data `(j, α, υ)`, `ν` a unit of `Ô` with `conj ν · ν = -1`, and
`L_r` the line of sign `r` attached to `ν` (`TauCeti.FramedHermitianSpace.signed`). The flip of the
pair `(L_r, S)` for the unit `c = conj ν` (if `r = 1`) or `c = -ν` (if `r = -1`)
(`TauCeti.WeilData.lineFlipUnit`) has the line `L_{-r}`, moved by the scalar `conj α / α`
(`TauCeti.WeilData.lineFlipMove`), as flipped space. The scalar does not depend on `r`.

## Main definitions

* `TauCeti.WeilData.lineFlipUnit`: the unit `c` used to flip the line of sign `r`.
* `TauCeti.WeilData.lineFlipMove`: the scalar `conj α / α` of `G_f` of rank one.

## Main results

* `TauCeti.WeilData.op_lineFlipMove_smul_signed`: the line `L_{-r}` moved by `conj α / α` is the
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

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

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
  · rw [lineFlipUnit_of_eq_neg_one ν h]
    refine Units.ext ?_
    have h := congrArg Units.val hν
    simp only [Units.val_mul, Units.coe_star, Units.val_neg, Units.val_one, star_neg, neg_mul,
      mul_neg, neg_neg] at h ⊢
    exact h

/-- The scalar `conj α / α` moving the line of sign `-r` to the flipped space of the line of sign
`r`. -/
def lineFlipMove : finiteAdelicUnitaryGroup E Unit :=
  haveI : IsStarNormal (star W.α) := ⟨Commute.all _ _⟩
  finiteAdelicUnitaryGroup.scalar E Unit
    (unitarySubgroupUnitsEquiv ⟨star W.α * W.α⁻¹, by
      have h := Unitary.mul_star_inv_mem (star W.α)
      rwa [star_star] at h⟩)

/-- The scalar matrix of the move of a line is `conj α / α`. -/
@[simp]
theorem coe_lineFlipMove :
    (W.lineFlipMove : GL Unit 𝔸ᶠ[E]) = GeneralLinearGroup.scalar Unit (star W.α * W.α⁻¹) := by
  rw [lineFlipMove, finiteAdelicUnitaryGroup.coe_scalar]
  -- the unitary `conj α / α`, viewed as a unit, is the unit `conj α / α`
  exact congrArg _ (Units.ext (rfl))

include hν in
/-- **The flipped line, moved.** For `c = lineFlipUnit ν r`, the line of sign `-r` moved by the
scalar `conj α / α` is the flipped space of the line of sign `r`. -/
theorem op_lineFlipMove_smul_signed (r : Unit → ℤˣ) :
    op (adelicUnitaryGroup.ofFinite E (-r) W.lineFlipMove) •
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
  · rw [FramedHermitianSpace.frame_smul_ofFinite_snd, Units.val_mul,
      FramedHermitianSpace.val_frame_snd_signed, coe_lineFlipMove, GeneralLinearGroup.coe_scalar,
      scalar_apply, val_frame_snd_pairFlipSpace, FramedHermitianSpace.val_frame_snd_signed,
      diagonal_mul_diagonal, ← diagonal_smul]
    congr 1
    funext i
    have hν' := coe_star_mul_self_eq_neg_one hν
    rw [Pi.smul_apply, smul_eq_mul, pairFlipScalar_def, Pi.neg_apply]
    rcases Int.units_eq_one_or (r ()) with h | h
    · rw [Subsingleton.elim i (), h, ite_eq_right (by decide : ¬(-1 : ℤˣ) = 1), ite_eq_left rfl,
        lineFlipUnit_of_eq_one ν h]
      simp only [Units.val_mul, Units.coe_star, star_mul', star_star, coe_star_integralAdeles]
      ring
    · rw [Subsingleton.elim i (), h, neg_neg, ite_eq_left rfl,
        ite_eq_right (by decide : ¬(-1 : ℤˣ) = 1), lineFlipUnit_of_eq_neg_one ν h]
      simp only [Units.val_mul, Units.coe_star, Units.val_neg, star_mul', star_star, star_neg,
        NegMemClass.coe_neg]
      linear_combination (star (W.α : 𝔸ᶠ[E]) * ((W.α⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E])) * hν'

/-- The move `conj α / α` commutes with `G_f` of rank one. -/
theorem lineFlipMove_mul_comm (k : finiteAdelicUnitaryGroup E Unit) :
    W.lineFlipMove * k = k * W.lineFlipMove :=
  (finiteAdelicUnitaryGroup.commute_scalar _ k).eq

end TauCeti.WeilData
