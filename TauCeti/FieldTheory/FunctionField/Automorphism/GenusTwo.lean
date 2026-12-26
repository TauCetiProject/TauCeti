/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Automorphism.GeometricGenusOne
public import TauCeti.FieldTheory.FunctionField.Automorphism.LargeCharacteristic
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.CharThreeGenusDrop
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.GenusTwo

/-!
# Finite automorphism groups of two genus-two fields over imperfect constants

Rosenlicht's theorem bounds the automorphisms of a function field `F / k` with exact constants and
genus `g ≥ 2` through the constant field extension `F' = F · K` by an algebraic closure `K` of `k`.
Over an imperfect field `k` the genus of `F' / K` can be smaller than `g`, and the argument splits
according to that genus. This file applies the large-characteristic branch and the
geometric-genus-one branch to two fields of genus two over the imperfect field `𝔽₃(t)`
(`TauCeti.not_perfectField_ratFunc`), to which the perfect-field form of the theorem does not apply.

* **No genus drop.** For the field `k(x, y)` of `y² = x⁵ - 1` over any field `k`, the field of the
  same equation over an extension `K / k` is the constant field extension `F · K`
  (`TauCeti.GenusTwo.constantCompositum_eq_top`), through the embedding sending `x` to `x` and `y`
  to `y` (`TauCeti.GenusTwo.baseChangeHom`). Away from characteristics two and five both fields
  have genus two, because `x⁵ - 1` is squarefree over `K` as well as over `k`. In every remaining
  characteristic `p` we have `p = 0` or `p ≥ 3 = 2 · 2 - 1`, so the Weierstrass gaps at each
  place of `F · K` stay pairwise distinct in `K` (modulo `p` in positive characteristic), and the
  large-characteristic branch
  (`TauCeti.finite_algEquiv_of_two_le_genus_constantCompositum_of_ringChar_eq_zero_or_ge`) shows
  that `F` has finitely many `k`-automorphisms (`TauCeti.GenusTwo.finite_algEquiv`), whether or not
  `k` is perfect.
* **A drop to genus one.** For the field of `y² = (x³ - t)(x² - 1)` over `𝔽₃(t)`, the genus drops
  from two to one over `K` (`TauCeti.CharThreeGenusDrop.genus_extField_lt_genus_curveField`), so the
  large-characteristic branch does not apply. The geometric-genus-one branch
  (`TauCeti.finite_algEquiv_of_two_le_genus_of_genus_constantCompositum_eq_one`) still gives a
  finite automorphism group (`TauCeti.CharThreeGenusDrop.finite_algEquiv_curveField`).

## Main results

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

namespace TauCeti

namespace GenusTwo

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

/-- **`y² = x⁵ - 1` has finitely many automorphisms over the imperfect field `𝔽₃(t)`**, by the
large-characteristic branch of Rosenlicht's theorem. Here `x⁵ - 1` is separable, the genus stays
two over an algebraic closure, and `p = 3` is exactly `2g - 1`; since `𝔽₃(t)` is not perfect
(`TauCeti.not_perfectField_ratFunc`), the perfect-field form of the theorem does not apply. -/
theorem finite_algEquiv_ratFunc_zmod_three :
    Finite (FunctionField (RatFunc (ZMod 3)) ≃ₐ[RatFunc (ZMod 3)]
      FunctionField (RatFunc (ZMod 3))) := by
  have : CharP (RatFunc (ZMod 3)) 3 := charP_of_injective_algebraMap' (ZMod 3) 3
  exact finite_algEquiv _
    (CharP.cast_ne_zero_of_ne_of_prime _ Nat.prime_two (by decide))
    (CharP.cast_ne_zero_of_ne_of_prime _ Nat.prime_five (by decide))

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
