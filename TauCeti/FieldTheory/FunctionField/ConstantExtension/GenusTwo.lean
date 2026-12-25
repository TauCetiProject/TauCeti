/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Two
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.RatFunc

/-!
# Extension of constants for the genus-two field `y² = x⁵ - 1`

For a field extension `K / k`, the field of `y² = x⁵ - 1` over `K` is the constant field
extension by `K` of the field of the same equation over `k`. The embedding extends the
coefficient map `k(x) → K(x)` and sends `y` to `y`.

## Main definitions

* `TauCeti.GenusTwo.baseChangeHom`: the embedding of the field over `k` into the field over `K`.
* `TauCeti.GenusTwo.baseChangeAlgebra`: the corresponding algebra structure, chosen locally.

## Main results

* `TauCeti.GenusTwo.constantCompositum_eq_top`: the field over `K` is the compositum of the
  field over `k` and `K`, since this compositum contains the generators `x` and `y`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section III.6.
-/

public section

noncomputable section

open _root_.Polynomial
open scoped _root_.IntermediateField

namespace TauCeti

namespace GenusTwo

/-! ### Extension of constants for `y² = x⁵ - 1` -/

section BaseChange

variable (k K : Type*) [Field k] [Field K] [Algebra k K]

/-- The embedding of the field of `y² = x⁵ - 1` over `k` into the field of the same equation over
an extension `K / k`: it extends the coefficient map `k(x) → K(x)` and sends `y` to `y`. -/
def baseChangeHom : FunctionField k →+* FunctionField K :=
  AdjoinRoot.map (ratFuncMapRingHom k K) (equationPolynomial k) (equationPolynomial K) <|
    dvd_of_eq <| by
      simp only [equationPolynomial_def, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, Polynomial.map_one, ratFuncMapRingHom_algebraMap, map_one]

/-- The embedding of `TauCeti.GenusTwo.baseChangeHom` restricts to the coefficient map
`k(x) → K(x)`, in the simp-normal form of the inclusion `AdjoinRoot.of`. -/
@[simp]
theorem baseChangeHom_of (r : RatFunc k) :
    baseChangeHom k K (AdjoinRoot.of (equationPolynomial k) r) =
      AdjoinRoot.of (equationPolynomial K) (ratFuncMapRingHom k K r) := by
  rw [baseChangeHom, AdjoinRoot.map_of]

/-- The embedding of `TauCeti.GenusTwo.baseChangeHom` restricts to the coefficient map
`k(x) → K(x)`. -/
theorem baseChangeHom_algebraMap (r : RatFunc k) :
    baseChangeHom k K (algebraMap (RatFunc k) (FunctionField k) r) =
      algebraMap (RatFunc K) (FunctionField K) (ratFuncMapRingHom k K r) := by
  rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.algebraMap_eq, baseChangeHom_of]

/-- The embedding of `TauCeti.GenusTwo.baseChangeHom` sends `y` to `y`. -/
@[simp]
theorem baseChangeHom_genY : baseChangeHom k K (genY k) = genY K := by
  rw [baseChangeHom, genY_def k, AdjoinRoot.map_root, genY_def]

/-- The embedding of `TauCeti.GenusTwo.baseChangeHom` sends `x` to `x`. -/
@[simp]
theorem baseChangeHom_genX : baseChangeHom k K (genX k) = genX K := by
  rw [genX_def, baseChangeHom_algebraMap, ratFuncMapRingHom_X, genX_def]

/-- The algebra structure induced by `TauCeti.GenusTwo.baseChangeHom`. Choose it locally: for
`K = k` it is not the identity algebra structure up to definitional equality. -/
abbrev baseChangeAlgebra : Algebra (FunctionField k) (FunctionField K) :=
  (baseChangeHom k K).toAlgebra

/-- The algebra map of `TauCeti.GenusTwo.baseChangeAlgebra` is `TauCeti.GenusTwo.baseChangeHom`. -/
@[simp]
theorem algebraMap_baseChangeAlgebra :
    letI := baseChangeAlgebra k K
    algebraMap (FunctionField k) (FunctionField K) = baseChangeHom k K :=
  RingHom.algebraMap_toAlgebra _

attribute [local instance] baseChangeAlgebra

/-- The embedding of `TauCeti.GenusTwo.baseChangeHom` is `k`-linear. -/
theorem isScalarTower_baseChangeAlgebra :
    IsScalarTower k (FunctionField k) (FunctionField K) :=
  .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) (FunctionField k),
      algebraMap_baseChangeAlgebra, baseChangeHom_algebraMap, RatFunc.algebraMap_eq_C,
      ratFuncMapRingHom_C, IsScalarTower.algebraMap_apply k K (FunctionField K),
      IsScalarTower.algebraMap_apply K (RatFunc K) (FunctionField K), RatFunc.algebraMap_eq_C]

/-- **`y² = x⁵ - 1` over `K` is the constant field extension by `K` of `y² = x⁵ - 1` over `k`**:
the compositum of the field over `k` with `K` contains `x` and `y`, which generate the field
over `K`. -/
theorem constantCompositum_eq_top :
    constantCompositum (FunctionField k) K (FunctionField K) = ⊤ := by
  refine constantCompositum_eq_top_of_algebraMap_X_mem ?_ ?_ (adjoin_genY_eq_top K)
  · rw [← genX_def, ← baseChangeHom_genX k, ← algebraMap_baseChangeAlgebra]
    exact IntermediateField.algebraMap_mem _ _
  · rw [← baseChangeHom_genY k, ← algebraMap_baseChangeAlgebra]
    exact IntermediateField.algebraMap_mem _ _

end BaseChange

end GenusTwo

end TauCeti
