/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.Idempotent.Pair
public import TauCeti.Analysis.Normed.Algebra.SquareRoot
import Mathlib.Algebra.Ring.Semiconj
import TauCeti.Algebra.Ring.Invertible
import TauCeti.Algebra.Star.Projection.Pair

/-!
# Normalizing the intertwiner of idempotents

Kato's intertwiner of two idempotents still intertwines them after right multiplication by the
inverse square root of `1 - (p - q) ^ 2`. If the idempotents are close and self-adjoint relative
to `J`, the resulting element preserves `J`, with no nonsingularity assumption on `J`.
-/

public section

open TauCeti

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {p q J : A}

/-- The intertwiner carries `p` to `q` even after normalizing on the right by the inverse square
root of `1 - (p - q) ^ 2`. This identity holds without a smallness assumption. -/
theorem IsIdempotentElem.intertwiner_mul_inverse_sqrtNearOne_mul (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) :
    (intertwiner p q * Ring.inverse (sqrtNearOne A (1 - (p - q) ^ 2))) * p =
      q * (intertwiner p q * Ring.inverse (sqrtNearOne A (1 - (p - q) ^ 2))) := by
  have hc := (Commute.one_right p).sub_right (hp.commute_sub_sq_left hq)
  have hinv := hc.sqrtNearOne_right.ringInverse_right
  calc
    _ = (intertwiner p q * p) * Ring.inverse (sqrtNearOne A (1 - (p - q) ^ 2)) := by
      simp only [mul_assoc, hinv.eq.symm]
    _ = _ := by rw [hp.intertwiner_mul hq, mul_assoc]

/-- The normalized intertwiner of nearby idempotents self-adjoint relative to `J` preserves `J`,
which need not be invertible. -/
theorem IsIdempotentElem.star_intertwiner_mul_inverse_sqrtNearOne_mul_mul
    [CompleteSpace A] [StarRing A] [ContinuousStar A]
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpJ : Star.star p * J = J * p) (hqJ : Star.star q * J = J * q) (hD : ‖(p - q) ^ 2‖ < 1) :
    Star.star (intertwiner p q * Ring.inverse (sqrtNearOne A (1 - (p - q) ^ 2))) * J *
      (intertwiner p q * Ring.inverse (sqrtNearOne A (1 - (p - q) ^ 2))) = J := by
  let r := sqrtNearOne A (1 - (p - q) ^ 2)
  have hsq : r * r = 1 - (p - q) ^ 2 :=
    mul_self_sqrtNearOne (by simpa only [sub_sub_cancel_left, norm_neg] using hD)
  have hr : IsUnit r := isUnit_mul_self_iff.mp (hsq ▸ isUnit_one_sub_of_norm_lt_one hD)
  have hsym : Star.star (1 - (p - q) ^ 2) * J = J * (1 - (p - q) ^ 2) := by
    have hps : SemiconjBy J p (Star.star p) := hpJ.symm
    have hqs : SemiconjBy J q (Star.star q) := hqJ.symm
    have hdiff := (SemiconjBy.sub_right hps hqs).pow_right 2
    simpa only [star_sub, star_one, star_pow] using
      (SemiconjBy.sub_right (SemiconjBy.one_right J) hdiff).eq.symm
  have hroot : Star.star r * J = J * r := star_sqrtNearOne_mul hsym
  have hgram := hp.star_intertwiner_mul_mul_intertwiner hq hpJ hqJ
  calc
    _ = Star.star (Ring.inverse r) * (J * (r * r)) * Ring.inverse r := by
      simpa only [star_mul, mul_assoc] using
        congrArg (fun x ↦ Star.star (Ring.inverse r) * x * Ring.inverse r)
          (hgram.trans (congrArg (J * ·) hsq.symm))
    _ = Star.star (r * Ring.inverse r) * J * (r * Ring.inverse r) := by
      simp only [star_mul, mul_assoc, hroot]
    _ = J := by simp [Ring.mul_inverse_cancel _ hr]
