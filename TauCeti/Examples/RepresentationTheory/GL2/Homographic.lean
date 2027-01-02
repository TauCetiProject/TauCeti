/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.FieldTheory.RatFunc.Mobius.Derivation
public import TauCeti.RepresentationTheory.GL2.Homographic.WeightTwist
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Algebra.Bilinear

/-!
# The coordinate of the rational function field transforms by homographies

`GL₂(K)` acts on `K(X)` by `(g f)(X) = f(g⁻¹ X)` (`TauCeti.RatFunc.mobiusAutHom`). For this action
multiplication by `X` transforms by homographies, and `-d/dX` is a homographic derivative for it, in
every characteristic. So the hypotheses of the general theory are satisfied by a coordinate and its
derivative, with the sign and the conventions of the action of `gl₂` on functions.

Polynomials do not suffice: `X` must have empty spectrum, and `X` is not invertible on `K[X]`.
-/

public section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti.HomographicChecks

open _root_.RatFunc TauCeti.RatFunc

variable (K : Type*) [Field K]

/-- The action `(g f)(X) = f(g⁻¹ X)` of `GL₂(K)` on `K(X)`, as a representation. -/
noncomputable def ratFuncRep : Representation K (GL (Fin 2) K) (RatFunc K) :=
  (AlgEquiv.toLinearMapHom K (RatFunc K)).comp mobiusAutHom

variable {K}

theorem _root_.Matrix.GeneralLinearGroup.ratFuncRep_apply (g : GL (Fin 2) K) (f : RatFunc K) :
    ratFuncRep K g f = mobiusAutHom g f :=
  (rfl)

/-- The denominator of the operator `X` is multiplication by `a - c X`. -/
private theorem homographicDenom_mulLeft_X (g : GL (Fin 2) K) :
    g.homographicDenom (LinearMap.mulLeft K (X : RatFunc K)) =
      LinearMap.mulLeft K (C (g 0 0) - C (g 1 0) * X) := by
  have h := map_homographicDenom (Algebra.lmul K (RatFunc K)) g X
  rw [homographicDenom_def g X, algebraMap_eq_C, smul_eq_C_mul] at h
  simpa only [TauCeti.Algebra.lmul_eq_mulLeft] using h.symm

/-- **Multiplication by `X` on `K(X)` transforms by homographies.** -/
theorem isHomographic_mulLeft_X :
    (ratFuncRep K).IsHomographic (LinearMap.mulLeft K (X : RatFunc K)) where
  conj_mul_homographicDenom g := by
    -- Apply `g` to `X (a - c m) = d m - b`, where `m = (a X + b) / (c X + d)`.
    have hm := X_mul_sub_mul_mobiusOf (a := g 0 0) (b := g 0 1)
      (by simpa using algebraMap_mul_add_ne_zero (L := RatFunc K) g)
    rw [← mobius_def] at hm
    replace hm := congrArg (mobiusAutHom g) hm
    simp only [map_mul, map_sub, mobiusAutHom_C, mobiusAutHom_mobius, mobiusAutHom_apply_X,
      _root_.mul_inv_cancel, mobius_one] at hm
    rw [homographicDenom_mulLeft_X]
    ext f
    simp [ratFuncRep_apply, smul_eq_C_mul]
    linear_combination f * hm

/-- **The operator `-d/dX` on `K(X)` is a homographic derivative.** -/
theorem isHomographicDeriv_neg_ratFuncD :
    (ratFuncRep K).IsHomographicDeriv (LinearMap.mulLeft K (X : RatFunc K))
      (-(ratFuncD K : RatFunc K →ₗ[K] RatFunc K)) where
  mul_sub_mul_eq_one := by
    ext f
    simp [Derivation.leibniz]
  conj_eq g := by
    rw [homographicDenom_mulLeft_X]
    ext f
    simpa [ratFuncRep_apply, Units.smul_def, smul_eq_C_mul, pow_two, mul_assoc] using
      DFunLike.congr_fun (conjAlgEquiv_mobiusAutHom_ratFuncD g) f

end TauCeti.HomographicChecks
