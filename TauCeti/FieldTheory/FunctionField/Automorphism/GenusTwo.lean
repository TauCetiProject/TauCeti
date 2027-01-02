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

import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Finite
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.XPowSubCX
import TauCeti.FieldTheory.RatFunc.Transcendental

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
  finite automorphism group (`TauCeti.CharThreeGenusDrop.finite_algEquiv_curveField`). Directly,
  without passing to `K`, there are at most twelve automorphisms
  (`TauCeti.CharThreeGenusDrop.card_algEquiv_curveField_le_twelve`): each preserves the rational
  subfield `k(x)` of index two and permutes its three rational branch places `x = 1`, `x = -1` and
  `∞`, and only the identity and the hyperelliptic involution fix all three.

## Main results

* `TauCeti.GenusTwo.finite_algEquiv`: **`y² = x⁵ - 1` has finitely many automorphisms** over every
  field of characteristic other than two and five.
* `TauCeti.GenusTwo.finite_algEquiv_ratFunc_zmod_three`: the case of the imperfect field `𝔽₃(t)`.
* `TauCeti.CharThreeGenusDrop.finite_algEquiv_curveField`: **`y² = (x³ - t)(x² - 1)` has finitely
  many automorphisms over `𝔽₃(t)`**, although its genus drops to one over an algebraic closure.
* `TauCeti.CharThreeGenusDrop.card_algEquiv_curveField_le_twelve`: it has **at most `2 · 3! = 12`
  automorphisms**.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §§2–3.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 6.2.3, Proposition 6.2.4, Exercise 3.17 and Section III.6.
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

/-! ### A direct bound of twelve -/

open scoped _root_.IntermediateField

open _root_.Polynomial in
/-- The roots of `f = (X ^ 3 - t) (X ^ 2 - 1)` in `𝔽₃(t)` are `1` and `-1`: the irreducible cubic
`X ^ 3 - t` has no root. -/
private theorem eq_one_or_eq_neg_one_of_isRoot_quintic {a : RatFunc (ZMod 3)}
    (ha : quintic.IsRoot a) : a = 1 ∨ a = -1 := by
  rw [quintic_def, IsRoot.def, eval_mul, mul_eq_zero] at ha
  rcases ha with ha | ha
  · exact absurd ha ((irreducible_X_pow_sub_C_X (ZMod 3) 3).not_isRoot_of_natDegree_ne_one
      (by rw [natDegree_X_pow_sub_C]; decide))
  · rw [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero, sq] at ha
    exact mul_self_eq_one_iff.mp ha

open _root_.Polynomial in
/-- `1` and `-1` are roots of `f = (X ^ 3 - t) (X ^ 2 - 1)`. -/
private theorem isRoot_quintic_of_sq_eq_one {a : RatFunc (ZMod 3)} (ha : a ^ 2 = 1) :
    quintic.IsRoot a := by
  simp [quintic_def, ha]

private instance : NeZero (2 : RatFunc (ZMod 3)) :=
  NeZero.of_not_dvd _ (by decide : ¬ 3 ∣ 2)

/-- The coordinate `x` of `F`. -/
private abbrev genX : CurveField := algebraMap (RatFunc (RatFunc (ZMod 3))) CurveField RatFunc.X

private theorem transcendental_genX : Transcendental (RatFunc (ZMod 3)) genX :=
  transcendental_algebraMap_X

private theorem finrank_adjoin_genX : Module.finrank (RatFunc (ZMod 3))⟮genX⟯ CurveField = 2 := by
  rw [finrank_adjoin_algebraMap_X, finrank_ratFunc_eq_two_of_sq_eq squarefree_quintic
    (by rw [natDegree_quintic]; decide) adjoin_genY_eq_top genY_sq]

private instance : FiniteDimensional (RatFunc (ZMod 3))⟮genX⟯ CurveField :=
  Module.finite_of_finrank_pos (by rw [finrank_adjoin_genX]; exact Nat.zero_lt_two)

private instance : Algebra.IsSeparable (RatFunc (RatFunc (ZMod 3))) CurveField :=
  (finiteDimensional_and_isSeparable_of_sq_eq two_ne_zero adjoin_genY_eq_top genY_sq).2

private instance : Algebra.IsSeparable (RatFunc (ZMod 3))⟮genX⟯ CurveField :=
  isSeparable_adjoin_algebraMap_X_iff.mpr inferInstance

open _root_.Polynomial in
open scoped Classical in
/-- The roots of `f = (X ^ 3 - t) (X ^ 2 - 1)` in `𝔽₃(t)` are exactly `1` and `-1`. -/
private theorem card_roots_toFinset_quintic : quintic.roots.toFinset.card = 2 := by
  have hroots : quintic.roots.toFinset = {1, -1} := by
    ext a
    rw [Multiset.mem_toFinset, mem_roots squarefree_quintic.ne_zero, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨eq_one_or_eq_neg_one_of_isRoot_quintic, fun h ↦ isRoot_quintic_of_sq_eq_one ?_⟩
    rcases h with rfl | rfl
    exacts [one_pow 2, neg_one_sq]
  rw [hroots, Finset.card_pair (Ring.neg_one_ne_one_of_char_ne_two
    (by rw [ringChar.eq (RatFunc (ZMod 3)) 3]; decide)).symm]

/-- **`y² = (x³ - t)(x² - 1)` has at most twelve automorphisms over `𝔽₃(t)`**. Every automorphism
preserves the rational subfield `k(x)` of index two and permutes its three rational branch places
`x = 1`, `x = -1` and `∞`; an automorphism of `k(x)` fixing three rational places is the identity,
so the automorphism group is an extension of a subgroup of the symmetric group on three letters by
the hyperelliptic involution, of order at most `2 · 3! = 12`. -/
theorem card_algEquiv_curveField_le_twelve :
    Nat.card (CurveField ≃ₐ[RatFunc (ZMod 3)] CurveField) ≤ 12 := by
  classical
  have h3 : (rationalBranchPlaces transcendental_genX).card = 3 := by
    rw [card_rationalBranchPlaces_of_sq_eq squarefree_quintic (by rw [natDegree_quintic]; decide)
      adjoin_genY_eq_top genY_sq, card_roots_toFinset_quintic, natDegree_quintic]
  have h := card_algEquiv_le_of_three_le_card_rationalBranchPlaces genus_curveField.ge
    transcendental_genX finrank_adjoin_genX h3.ge
  rwa [h3] at h

end CharThreeGenusDrop

end TauCeti
