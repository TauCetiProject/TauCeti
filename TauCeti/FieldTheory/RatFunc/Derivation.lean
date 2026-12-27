/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Differential.Kaehler
public import TauCeti.FieldTheory.RatFunc.Mobius
public import TauCeti.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The derivation `d/dX` under linear fractional transformations

The derivation `d/dX` of the rational function field `k(X)` is
`TauCeti.derivativeOfSeparating RatFunc.transcendental_X`. This file computes its conjugates by the
linear fractional automorphisms `TauCeti.RatFunc.mobiusAutHom` of `k(X)`, over any field `k`.

## Main results

* `Matrix.GeneralLinearGroup.C_det_mul_derivativeOfSeparating_mobius`: for `A = !![a, b; c, d]` and
  `m = (a X + b) / (c X + d)`, the derivative `m'` satisfies `det A · m' = (a - c m)²`.
* `Matrix.GeneralLinearGroup.conjAlgEquiv_mobiusAutHom_derivativeOfSeparating`: `A` conjugates
  `d/dX` to `(det A)⁻¹ (a - c X)² d/dX`.
-/

public section

open RatFunc TauCeti TauCeti.RatFunc

namespace Matrix.GeneralLinearGroup

variable {K : Type*} [Field K] (A : GL (Fin 2) K)

/-- The derivative `m'` of the linear fractional transformation `m = (a X + b) / (c X + d)`
satisfies `(a d - b c) m' = (a - c m)²`. -/
theorem C_det_mul_derivativeOfSeparating_mobius :
    C A.val.det * derivativeOfSeparating (transcendental_X (K := K)) (mobius A) =
      (C (A 0 0) - C (A 1 0) * mobius A) ^ 2 := by
  have hm := mul_algebraMap_mobius (L := RatFunc K) A
  have hdet := sub_mul_mobiusOf_mul_den (a := A 0 0) (b := A 0 1) (c := A 1 0) (d := A 1 1)
  rw [← mobius_def, ← Matrix.det_fin_two] at hdet
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hm
  have hdm := congrArg (derivativeOfSeparating (transcendental_X (K := K))) hm
  simp only [Derivation.leibniz, map_add, Derivation.map_algebraMap, derivativeOfSeparating_self,
    smul_eq_mul, mul_one, mul_zero, add_zero] at hdm
  simp only [algebraMap_eq_C] at hdm
  linear_combination (-derivativeOfSeparating (transcendental_X (K := K)) (mobius A)) * hdet -
    (C (A 0 0) - C (A 1 0) * mobius A) * hdm

/-- **The conjugate of `d/dX` by a linear fractional transformation**: `A = !![a, b; c, d]`
conjugates `d/dX` to `(det A)⁻¹ (a - c X)² d/dX`. -/
theorem conjAlgEquiv_mobiusAutHom_derivativeOfSeparating :
    (derivativeOfSeparating (transcendental_X (K := K))).conjAlgEquiv (mobiusAutHom A) =
      (C (A.val.det)⁻¹ * (C (A 0 0) - C (A 1 0) * X) ^ 2) •
        derivativeOfSeparating (transcendental_X (K := K)) := by
  ext f
  have hsymm : (mobiusAutHom A).symm X = mobius A := by
    rw [AlgEquiv.symm_apply_eq, mobiusAutHom_mobius, _root_.mul_inv_cancel, mobius_one]
  have hne : (C A.val.det : RatFunc K) ≠ 0 := (map_ne_zero_iff C C_injective).2 A.det_ne_zero
  have key := congrArg (mobiusAutHom A) (C_det_mul_derivativeOfSeparating_mobius A)
  simp only [map_mul, map_pow, map_sub, mobiusAutHom_C, mobiusAutHom_mobius,
    _root_.mul_inv_cancel, mobius_one] at key
  -- By the chain rule it is enough to evaluate the conjugate at `X`.
  rw [Derivation.apply_eq_derivativeOfSeparating_smul transcendental_X,
    Derivation.conjAlgEquiv_apply, hsymm, smul_apply, ← key, map_inv₀, inv_mul_cancel_left₀ hne,
    smul_eq_mul, smul_eq_mul, mul_comm]

end Matrix.GeneralLinearGroup
