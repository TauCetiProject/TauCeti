/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.FieldTheory.RatFunc.Mobius
public import TauCeti.RepresentationTheory.GL2.Homographic.WeightTwist
public import TauCeti.RingTheory.Derivation.Localization
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Tactic.LinearCombination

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

open _root_.RatFunc

variable (K : Type*) [Field K]

/-- The action `(g f)(X) = f(g⁻¹ X)` of `GL₂(K)` on `K(X)`, as a representation. -/
noncomputable def ratFuncRep : Representation K (GL (Fin 2) K) (RatFunc K) :=
  (AlgEquiv.toLinearMapHom K (RatFunc K)).comp TauCeti.RatFunc.mobiusAutHom

/-- The derivation `d/dX` of `K(X)`. -/
noncomputable def ratFuncDeriv : Derivation K (RatFunc K) (RatFunc K) :=
  (Polynomial.mkDerivation K (1 : RatFunc K)).extendOfIsLocalization
    (nonZeroDivisors (Polynomial K))

variable {K}

theorem ratFuncRep_apply (g : GL (Fin 2) K) (f : RatFunc K) :
    ratFuncRep K g f = TauCeti.RatFunc.mobiusAutHom g f :=
  (rfl)

@[simp]
theorem ratFuncDeriv_X : ratFuncDeriv K X = 1 := by
  rw [ratFuncDeriv, ← algebraMap_X, Derivation.extendOfIsLocalization_algebraMap,
    Polynomial.mkDerivation_X]

/-- A derivation of `K(X)` over `K` is determined by its value at `X`. -/
private theorem derivation_ext {D₁ D₂ : Derivation K (RatFunc K) (RatFunc K)}
    (h : D₁ X = D₂ X) : D₁ = D₂ := by
  refine Derivation.ext fun f ↦ congrFun (IsLocalization.eq_of_leibniz
    (nonZeroDivisors (Polynomial K)) D₁.leibniz D₂.leibniz fun p ↦ ?_) f
  have hp : D₁.compAlgebraMap (Polynomial K) = D₂.compAlgebraMap (Polynomial K) :=
    Polynomial.derivation_ext (by simpa using h)
  simpa using congrArg (· p) hp

private theorem mobiusAutHom_mobiusAutHom_inv (g : GL (Fin 2) K) (f : RatFunc K) :
    TauCeti.RatFunc.mobiusAutHom g (TauCeti.RatFunc.mobiusAutHom g⁻¹ f) = f := by
  rw [← AlgEquiv.mul_apply, ← map_mul, _root_.mul_inv_cancel, map_one, AlgEquiv.one_apply]

/-- The action of `g` carries `g X` back to `X`. -/
private theorem mobiusAutHom_mobius (g : GL (Fin 2) K) :
    TauCeti.RatFunc.mobiusAutHom g (mobius g) = X := by
  have h := mobiusAutHom_mobiusAutHom_inv g X
  rwa [mobiusAutHom_apply_X, inv_inv] at h

private theorem mobiusAutHom_C (g : GL (Fin 2) K) (a : K) :
    TauCeti.RatFunc.mobiusAutHom g (C a) = C a := by
  rw [← algebraMap_eq_C, AlgEquiv.commutes]

private theorem denom_ne_zero (g : GL (Fin 2) K) : C (g 1 0) * X + C (g 1 1) ≠ 0 :=
  TauCeti.RatFunc.mobiusOf_den_ne_zero (a := g 0 0) (b := g 0 1)
    (by simpa only [Matrix.det_fin_two] using g.det_ne_zero)

/-- The denominator of the operator `X` is multiplication by `a - c X`. -/
private theorem homographicDenom_mulLeft_X (g : GL (Fin 2) K) :
    g.homographicDenom (LinearMap.mulLeft K (X : RatFunc K)) =
      LinearMap.mulLeft K (C (g 0 0) - C (g 1 0) * X) := by
  ext f
  simp [homographicDenom_def, sub_mul, mul_assoc, smul_eq_C_mul]

/-- **Multiplication by `X` on `K(X)` transforms by homographies.** -/
theorem isHomographic_mulLeft_X :
    (ratFuncRep K).IsHomographic (LinearMap.mulLeft K (X : RatFunc K)) where
  conj_mul_homographicDenom g := by
    -- Apply `g` to `X (a - c m) = d m - b`, where `m = g X`.
    have hm := congrArg (TauCeti.RatFunc.mobiusAutHom g)
      (TauCeti.RatFunc.X_mul_sub_mul_mobiusOf (a := g 0 0) (b := g 0 1) (denom_ne_zero g))
    rw [← mobius_def] at hm
    simp only [map_mul, map_sub, mobiusAutHom_C, mobiusAutHom_mobius, mobiusAutHom_apply_X] at hm
    rw [homographicDenom_mulLeft_X]
    ext f
    simp only [mul_apply_eq_comp, ratFuncRep_apply, LinearMap.mulLeft_apply, map_mul,
      mobiusAutHom_mobiusAutHom_inv, mobiusAutHom_apply_X, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.algebraMap_end_apply, smul_eq_C_mul]
    linear_combination f * hm

/-- The conjugate by `g` of `d/dX` is `(det g)⁻¹ (a - c X)² d/dX`. -/
private theorem mobiusAutHom_ratFuncDeriv (g : GL (Fin 2) K) (f : RatFunc K) :
    TauCeti.RatFunc.mobiusAutHom g (ratFuncDeriv K (TauCeti.RatFunc.mobiusAutHom g⁻¹ f)) =
      C (g.det : K)⁻¹ * (C (g 0 0) - C (g 1 0) * X) ^ 2 * ratFuncDeriv K f := by
  set σ := TauCeti.RatFunc.mobiusAutHom g with hσ
  set τ := TauCeti.RatFunc.mobiusAutHom g⁻¹ with hτ
  -- Both sides are derivations of `K(X)`, so it is enough to compare them at `X`.
  let D : Derivation K (RatFunc K) (RatFunc K) :=
    Derivation.mk' (σ.toLinearMap ∘ₗ (ratFuncDeriv K : RatFunc K →ₗ[K] RatFunc K) ∘ₗ
      τ.toLinearMap) fun x y ↦ by
        simp [Derivation.leibniz, hσ, hτ]
  suffices h : D = (C (g.det : K)⁻¹ * (C (g 0 0) - C (g 1 0) * X) ^ 2) • ratFuncDeriv K from
    congrArg (· f) h
  refine derivation_ext ?_
  have hm := TauCeti.RatFunc.mobiusOf_mul_den (a := g 0 0) (b := g 0 1) (denom_ne_zero g)
  have hdet := TauCeti.RatFunc.sub_mul_mobiusOf_mul_den (a := g 0 0) (b := g 0 1) (c := g 1 0)
    (d := g 1 1)
  rw [← mobius_def] at hm hdet
  rw [← Matrix.det_fin_two] at hdet
  have hdm := congrArg (ratFuncDeriv K) hm
  simp only [Derivation.leibniz, map_add, ← algebraMap_eq_C, Derivation.map_algebraMap,
    ratFuncDeriv_X, smul_eq_mul, mul_one, mul_zero, add_zero] at hdm
  simp only [algebraMap_eq_C] at hdm
  -- `det g * m' = (a - c m)²` for `m = g X`; applying `g` replaces `m` by `X`.
  have key : C (g.val.det) * ratFuncDeriv K (mobius g) =
      (C (g 0 0) - C (g 1 0) * mobius g) ^ 2 := by
    linear_combination (-ratFuncDeriv K (mobius g)) * hdet +
      (C (g 0 0) - C (g 1 0) * mobius g) * hdm
  have hσkey := congrArg σ key
  simp only [map_mul, map_pow, map_sub, hσ, mobiusAutHom_C, mobiusAutHom_mobius] at hσkey
  have hne : (C (g.val.det) : RatFunc K) ≠ 0 :=
    (map_ne_zero_iff C C_injective).2 g.det_ne_zero
  change σ (ratFuncDeriv K (τ X)) = _ * ratFuncDeriv K X
  rw [hτ, mobiusAutHom_apply_X, inv_inv, ratFuncDeriv_X, mul_one, map_inv₀, ← hσkey,
    Matrix.GeneralLinearGroup.val_det_apply, inv_mul_cancel_left₀ hne]

/-- **The operator `-d/dX` on `K(X)` is a homographic derivative.** -/
theorem isHomographicDeriv_neg_ratFuncDeriv :
    (ratFuncRep K).IsHomographicDeriv (LinearMap.mulLeft K (X : RatFunc K))
      (-(ratFuncDeriv K : RatFunc K →ₗ[K] RatFunc K)) where
  mul_sub_mul_eq_one := by
    ext f
    simp [Derivation.leibniz]
  conj_eq g := by
    rw [homographicDenom_mulLeft_X]
    ext f
    simp [-map_inv, ratFuncRep_apply, mobiusAutHom_ratFuncDeriv, Units.smul_def, smul_eq_C_mul,
      pow_two, mul_assoc]

end TauCeti.HomographicChecks
