/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Automorphism.GeometricGenusOne
public import TauCeti.FieldTheory.FunctionField.Automorphism.LargeCharacteristic
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.CharThreeGenusDrop
public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Two
import TauCeti.FieldTheory.FunctionField.ConstantExtension.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.XPowSubCX

/-!
# Finite automorphism groups of two genus-two fields over imperfect constants

Rosenlicht's theorem bounds the automorphisms of a function field `F / k` with exact constants and
genus `g ≥ 2` through the constant field extension `F' = F · K` by an algebraic closure `K` of `k`.
Over an imperfect field `k` the genus of `F' / K` can be smaller than `g`, and the argument splits
according to that genus. This file applies the two branches available in Tau Ceti to two fields
of genus two over the imperfect field `𝔽₃(t)` (`TauCeti.not_perfectField_ratFunc`), to which the
perfect-field form of the theorem does not apply.

* **No genus drop.** For the field `k(x, y)` of `y² = x⁵ - 1` over any field `k`, the field of the
  same equation over an extension `K / k` is the constant field extension `F · K`
  (`TauCeti.GenusTwo.constantCompositum_eq_top`), through the embedding sending `x` to `x` and `y`
  to `y` (`TauCeti.GenusTwo.baseChangeHom`). Away from characteristics two and five both fields
  have genus two, because `x⁵ - 1` is squarefree over `K` as well as over `k`. In every remaining
  characteristic `p` we have `p = 0` or `p ≥ 3 = 2 · 2 - 1`, so the Weierstrass gaps of `F · K`
  are distinct and the large-characteristic branch
  (`TauCeti.finite_algEquiv_of_two_le_genus_constantCompositum_of_ringChar_eq_zero_or_ge`) shows
  that `F` has finitely many `k`-automorphisms (`TauCeti.GenusTwo.finite_algEquiv`), whether or not
  `k` is perfect.
* **A drop to genus one.** For the field of `y² = (x³ - t)(x² - 1)` over `𝔽₃(t)`, the genus drops
  from two to one over `K` (`TauCeti.CharThreeGenusDrop.genus_extField_lt_genus_curveField`), so the
  large-characteristic branch does not apply. The geometric-genus-one branch
  (`TauCeti.finite_algEquiv_of_two_le_genus_of_genus_constantCompositum_eq_one`) still gives a
  finite automorphism group (`TauCeti.CharThreeGenusDrop.finite_algEquiv_curveField`).

## Main definitions

* `TauCeti.GenusTwo.baseChangeHom`: the embedding of the field of `y² = x⁵ - 1` over `k` into the
  field of the same equation over an extension `K / k`.
* `TauCeti.GenusTwo.baseChangeAlgebra`: the corresponding algebra structure, chosen locally.

## Main results

* `TauCeti.GenusTwo.constantCompositum_eq_top`: the field of `y² = x⁵ - 1` over `K` is the
  constant field extension by `K` of the field of `y² = x⁵ - 1` over `k`.
* `TauCeti.GenusTwo.finite_algEquiv`: **`y² = x⁵ - 1` has finitely many automorphisms** over every
  field of characteristic other than two and five.
* `TauCeti.GenusTwo.finite_algEquiv_ratFunc_zmod_three`: the case of the imperfect field `𝔽₃(t)`.
* `TauCeti.CharThreeGenusDrop.finite_algEquiv_curveField`: **`y² = (x³ - t)(x² - 1)` has finitely
  many automorphisms over `𝔽₃(t)`**, although its genus drops to one over an algebraic closure.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §§2–3.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 6.2.3 and Section III.6.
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

/-! ### Finiteness of the automorphism group -/

variable (k : Type*) [Field k]

/-- **`y² = x⁵ - 1` has finitely many automorphisms** over every field `k` of characteristic other
than two and five, perfect or not. In characteristic two or five the field is rational instead,
since `(y + 1)² = x⁵`, respectively `y² = (x - 1)⁵`, there. -/
theorem finite_algEquiv (h2 : (2 : k) ≠ 0) (h5 : (5 : k) ≠ 0) :
    Finite (FunctionField k ≃ₐ[k] FunctionField k) := by
  let K := AlgebraicClosure k
  let := baseChangeAlgebra k K
  have := isScalarTower_baseChangeAlgebra k K
  have hK (n : ℕ) [n.AtLeastTwo] (hn : (OfNat.ofNat n : k) ≠ 0) : (OfNat.ofNat n : K) ≠ 0 := by
    rwa [← map_ofNat (algebraMap k K), _root_.map_ne_zero]
  have hg := genus_eq_two K (hK 2 h2) (hK 5 h5)
  refine finite_algEquiv_of_two_le_genus_constantCompositum_of_ringChar_eq_zero_or_ge
    (isFunctionField k) (isIntegrallyClosedIn k) (constantCompositum_eq_top k K) hg.ge ?_
  rw [hg]
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | hp
  · -- a prime characteristic other than two is at least three
    have hp2 : ringChar k ≠ 2 := fun h ↦ h2 <| by
      simpa only [h, Nat.cast_ofNat] using ringChar.Nat.cast_ringChar (R := k)
    have := hp.two_le
    omega
  · exact .inl hp

/-- `2 ≠ 0` and `5 ≠ 0` in `𝔽₃(t)`, which has characteristic three. -/
private theorem two_ne_zero_and_five_ne_zero_ratFunc_zmod_three :
    (2 : RatFunc (ZMod 3)) ≠ 0 ∧ (5 : RatFunc (ZMod 3)) ≠ 0 := by
  have : CharP (RatFunc (ZMod 3)) 3 := charP_of_injective_algebraMap' (ZMod 3) 3
  constructor <;> intro h
  · have := (CharP.cast_eq_zero_iff (RatFunc (ZMod 3)) 3 2).mp (by exact_mod_cast h)
    omega
  · have := (CharP.cast_eq_zero_iff (RatFunc (ZMod 3)) 3 5).mp (by exact_mod_cast h)
    omega

/-- **`y² = x⁵ - 1` has finitely many automorphisms over the imperfect field `𝔽₃(t)`**, by the
large-characteristic branch of Rosenlicht's theorem. Here `x⁵ - 1` is separable, the genus stays
two over an algebraic closure, and `p = 3` is exactly `2g - 1`; since `𝔽₃(t)` is not perfect
(`TauCeti.not_perfectField_ratFunc`), the perfect-field form of the theorem does not apply. -/
theorem finite_algEquiv_ratFunc_zmod_three :
    Finite (FunctionField (RatFunc (ZMod 3)) ≃ₐ[RatFunc (ZMod 3)]
      FunctionField (RatFunc (ZMod 3))) :=
  finite_algEquiv _ two_ne_zero_and_five_ne_zero_ratFunc_zmod_three.1
    two_ne_zero_and_five_ne_zero_ratFunc_zmod_three.2

end GenusTwo

/-! ### The genus drop `y² = (x³ - t)(x² - 1)` over `𝔽₃(t)` -/

namespace CharThreeGenusDrop

/-- **`y² = (x³ - t)(x² - 1)` has finitely many automorphisms over `𝔽₃(t)`**, although its genus
two drops to one over an algebraic closure of `𝔽₃(t)`
(`TauCeti.CharThreeGenusDrop.genus_extField_lt_genus_curveField`). -/
theorem finite_algEquiv_curveField :
    Finite (CurveField ≃ₐ[RatFunc (ZMod 3)] CurveField) :=
  finite_algEquiv_of_two_le_genus_of_genus_constantCompositum_eq_one
    (K := AlgebraicClosure (RatFunc (ZMod 3))) isFunctionField_curveField
    isIntegrallyClosedIn_curveField (constantCompositum_eq_top _) genus_curveField.ge
    (genus_extField _)

end CharThreeGenusDrop

end TauCeti
