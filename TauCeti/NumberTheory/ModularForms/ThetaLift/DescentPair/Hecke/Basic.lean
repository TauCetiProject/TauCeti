/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.SplitHecke.Level
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Basic
import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Reciprocal
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# The Hecke polynomials on the forms of a descent pair commute

Let `O` be a descent pair (`TauCeti.ThetaLift.DescentPair`) and `w` a place off the level
(`O.liftPlaces`: split, with neither `w` nor `conj w` a level place). Then `K_w` lies in the level
`K_O`, the level character is trivial on `K_w` and `K_O` is integral
(`TauCeti.ThetaLift.DescentPair.sphericalSubgroup_le_levelGroup`,
`TauCeti.ThetaLift.DescentPair.levelChar_eq_one_of_mem_sphericalSubgroup`,
`TauCeti.ThetaLift.DescentPair.levelGroup_le_integralOn`), so the Hecke operators `T_{w,j}` and
the Hecke polynomial `H_w(X) = ∑_{0 ≤ i ≤ n} (-X)^i q^{i(i-1)/2} T_{w,i}`, with `q` the norm of
`w`, act on the forms `O.formsV` of the pair. This is the operator of
`TauCeti.ThetaLift.DescentPair.HasLiftHeckePolynomial`
(`coe_formsHeckePolynomialOperator_apply`). For two places `w`, `u` off the level, equal,
conjugate or neither, `H_w(X) H_u(Y) = H_u(Y) H_w(X)` (`commute_formsHeckePolynomialOperator`).

With `t = n - card r` and `ν_W` the character of the pair
(`TauCeti.ThetaLift.DescentPair.charW`), the **test value** at a finite place `w` of norm `q` is
`X_*(w) = (ν_W(w) q^{t-1})⁻¹`, where `ν_W(w)` is the Frobenius value of `ν_W` in rank `card r`
at a uniformiser of `w`. It is the root of the factor `1 - q^{t-1} ν_W(w) T` of the Hecke
polynomial of a lift, so `H_w(X_*(w))` kills every form with the Hecke polynomials of a lift.

## Main definitions

* `TauCeti.ThetaLift.DescentPair.formsSplitHeckeOperator`: `T_{w,j}` on `O.formsV`.
* `TauCeti.ThetaLift.DescentPair.formsHeckePolynomialOperator`: `H_w(X)` on `O.formsV`.
* `TauCeti.ThetaLift.DescentPair.liftHeckeRoot`: the test value `X_*(w)`.

## Main results

* `TauCeti.ThetaLift.DescentPair.formsHeckePolynomialOperator_def`: `H_w(X)` is the Hecke
  polynomial of the operators `formsSplitHeckeOperator w i`.
* `TauCeti.ThetaLift.DescentPair.commute_formsSplitHeckeOperator`,
  `TauCeti.ThetaLift.DescentPair.commute_formsHeckePolynomialOperator`: the operators, and the
  Hecke polynomials, commute.
* `TauCeti.ThetaLift.DescentPair.frobeniusValue_mul_liftHeckeRoot_mul_pow`:
  `ν_W(w) X_*(w) q^{t-1} = 1`.
* `TauCeti.ThetaLift.DescentPair.formsHeckePolynomialOperator_liftHeckeRoot_eq_zero`: a form with
  the Hecke polynomials of a lift is killed by `H_w(X_*(w))` at every place `w` off the level.
* `TauCeti.ThetaLift.DescentPair.HasLiftHeckePolynomial.reflect_glnHeckePolynomial_eq`: at `w` off
  the level, the reciprocal Hecke polynomial of a nonzero eigenform with the Hecke polynomials of
  a lift is a rescaled reciprocal source polynomial times a `q`-Pochhammer string.
* `TauCeti.ThetaLift.DescentPair.HasLiftHeckePolynomial.neg_coeff_pred_eq`: the negative
  subleading coefficient of the lift Hecke polynomial at `w` off the level.

## Attribution

Adapted from `New.DescentPair.heckePolyOnForms` and `New.DescentPair.liftHeckeRoot` in
`src/New/UpperBound/Objects/AuxiliaryPair.lean`, `New.DescentPair.heckePolyOnForms_comm` in
`src/New/OneLift/TestedForms.lean` and `New.DescentPair.heckePolyOnForms_liftHeckeRoot_eq_zero` in
`src/New/OneLift/HeckeValues/CharacterLift.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
The factorization and the coefficient formula deduced from it are adapted from
`New.Selmer.neg_coeff_eq_of_hasLiftHeckePolynomial` in
`src/New/Congruences/GaloisRepresentations/RowsFromEigensystems.lean` of grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open IsDedekindDomain NumberField Representation
open TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.ThetaLift.DescentPair

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {Φ : CMType E} {r : Type*} [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)

/-- `T_{w,j}` on the forms of the pair, at a place `w` off the level. -/
noncomputable def formsSplitHeckeOperator (w : O.liftPlaces) (j : ℕ) : Module.End ℂ O.formsV :=
  (FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevelSplitHeckeOperator
    O.weightRep (O.conjPlace_ne_of_mem_liftPlaces w.property)
    (O.sphericalSubgroup_le_levelGroup w.property)
    (O.levelChar_eq_one_of_mem_sphericalSubgroup w.property) (O.levelGroup_le_integralOn _) j

/-- `formsSplitHeckeOperator w j` acts as `T_{w,j}`. -/
@[simp]
theorem coe_formsSplitHeckeOperator_apply (w : O.liftPlaces) (j : ℕ) (y : O.formsV) :
    (O.formsSplitHeckeOperator w j y : coindV
        (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
        ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep)) =
      (coind (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
        ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep)).splitHeckeOperator
          w.val (O.conjPlace_ne_of_mem_liftPlaces w.property) j y :=
  FramedHermitianSpace.coe_algebraicModularFormsOfLevelSplitHeckeOperator_apply _ _ _ _ _ _ _ _

/-- The operators `T_{w,i}` and `T_{u,j}` on the forms of the pair commute, for places `w`, `u`
off the level. -/
theorem commute_formsSplitHeckeOperator (w u : O.liftPlaces) (i j : ℕ) :
    Commute (O.formsSplitHeckeOperator w i) (O.formsSplitHeckeOperator u j) :=
  FramedHermitianSpace.commute_algebraicModularFormsOfLevelSplitHeckeOperator _
    O.weightRep _ (O.sphericalSubgroup_le_levelGroup w.property)
    (O.levelChar_eq_one_of_mem_sphericalSubgroup w.property) (O.levelGroup_le_integralOn _) _
    (O.sphericalSubgroup_le_levelGroup u.property)
    (O.levelChar_eq_one_of_mem_sphericalSubgroup u.property) (O.levelGroup_le_integralOn _) i j

/-- The Hecke polynomial `H_w(X) = ∑_{0 ≤ i ≤ n} (-X)^i q^{i(i-1)/2} T_{w,i}` on the forms of the
pair, at a place `w` off the level of norm `q`. -/
noncomputable def formsHeckePolynomialOperator (w : O.liftPlaces) (X : ℂ) :
    Module.End ℂ O.formsV :=
  (FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevelHeckePolynomialOperator
    O.weightRep (O.conjPlace_ne_of_mem_liftPlaces w.property)
    (O.sphericalSubgroup_le_levelGroup w.property)
    (O.levelChar_eq_one_of_mem_sphericalSubgroup w.property) (O.levelGroup_le_integralOn _)
    (Nat.card (𝓞 E ⧸ w.val.asIdeal)) X

/-- `H_w(X)` on the forms of the pair is the Hecke polynomial of the operators `T_{w,i}` on
them. -/
theorem formsHeckePolynomialOperator_def (w : O.liftPlaces) (X : ℂ) :
    O.formsHeckePolynomialOperator w X =
      glnHeckePolynomialOperator (R := ℂ) (V := O.formsV) (Nat.card (𝓞 E ⧸ w.val.asIdeal))
        (fun i : Fin (n + 1) ↦ O.formsSplitHeckeOperator w i) X :=
  FramedHermitianSpace.algebraicModularFormsOfLevelHeckePolynomialOperator_def _ _ _ _ _ _ _ _

/-- `formsHeckePolynomialOperator w X` acts as the operator of `HasLiftHeckePolynomial`. -/
@[simp]
theorem coe_formsHeckePolynomialOperator_apply (w : O.liftPlaces) (X : ℂ) (y : O.formsV) :
    (O.formsHeckePolynomialOperator w X y : coindV
        (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
        ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep)) =
      glnHeckePolynomialOperator (Nat.card (𝓞 E ⧸ w.val.asIdeal) : ℂ) (fun i : Fin (n + 1) ↦
        (coind (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
          ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep)).splitHeckeOperator
            w.val (O.conjPlace_ne_of_mem_liftPlaces w.property) i) X y := by
  simp only [formsHeckePolynomialOperator_def, glnHeckePolynomialOperator_apply,
    Submodule.coe_sum, Submodule.coe_smul, coe_formsSplitHeckeOperator_apply]

/-- **The Hecke polynomials of a descent pair commute**: for places `w`, `u` off the level
(equal, conjugate or neither) and `X, Y ∈ ℂ`, `H_w(X) H_u(Y) = H_u(Y) H_w(X)` on the forms of the
pair. -/
theorem commute_formsHeckePolynomialOperator (w u : O.liftPlaces) (X Y : ℂ) :
    Commute (O.formsHeckePolynomialOperator w X) (O.formsHeckePolynomialOperator u Y) := by
  rw [formsHeckePolynomialOperator_def, formsHeckePolynomialOperator_def]
  exact commute_glnHeckePolynomialOperator _ _ (fun i j ↦ O.commute_formsSplitHeckeOperator w u i j)
    X Y

section LiftHeckeRoot

open scoped WithZero

variable (D : WeilData Φ)
  (ϖ : ∀ w : HeightOneSpectrum (𝓞 E), {π : (w.adicCompletion E)ˣ //
    (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰).IsUniformizer (π : w.adicCompletion E)})

/-- The test value `X_*(w) = (ν_W(w) q^{t-1})⁻¹` at a finite place `w` of norm `q`, where
`t = n - card r` and `ν_W(w)` is the Frobenius value of `ν_W` in rank `card r` at the uniformiser
`ϖ_w`. -/
noncomputable def liftHeckeRoot (w : HeightOneSpectrum (𝓞 E)) : ℂ :=
  (D.frobeniusValue (O.charW D) (Fintype.card r) w (ϖ w) *
    (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) ^ ((n : ℤ) - Fintype.card r - 1))⁻¹

/-- The defining formula of `liftHeckeRoot`. -/
theorem liftHeckeRoot_def (w : HeightOneSpectrum (𝓞 E)) :
    O.liftHeckeRoot D ϖ w = (D.frobeniusValue (O.charW D) (Fintype.card r) w (ϖ w) *
      (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) ^ ((n : ℤ) - Fintype.card r - 1))⁻¹ :=
  (rfl)

/-- The test value is the root of `1 - q^{t-1} ν_W(w) T`: `ν_W(w) X_*(w) q^{t-1} = 1` at every
finite place `w` of norm `q`, with `t = n - card r`. -/
theorem frobeniusValue_mul_liftHeckeRoot_mul_pow (w : HeightOneSpectrum (𝓞 E)) :
    D.frobeniusValue (O.charW D) (Fintype.card r) w (ϖ w) * O.liftHeckeRoot D ϖ w *
      (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) ^ (n - Fintype.card r - 1) = 1 := by
  have hq : (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr w.natCard_quotient_ne_zero
  have hν := D.frobeniusValue_ne_zero (O.charW D) (Fintype.card r) w (ϖ w)
  have hz : ((n : ℤ) - Fintype.card r - 1) = ((n - Fintype.card r - 1 : ℕ) : ℤ) := by
    have := O.card_lt
    omega
  rw [liftHeckeRoot_def, hz, zpow_natCast, mul_inv, ← mul_assoc, mul_inv_cancel₀ hν, one_mul,
    inv_mul_cancel₀ (pow_ne_zero _ hq)]

/-- **The test value is a root of the Hecke polynomial of a lift.** If a form `y` has the lift
Hecke polynomial of some family `z`, then `H_w(X_*(w)) y = 0` at every place `w` off the level:
`H_w(T)` acts on `y` by a multiple of `(ν_W(w) T; q)_t`, whose last factor
`1 - q^{t-1} ν_W(w) T` vanishes at `T = X_*(w)`. -/
theorem formsHeckePolynomialOperator_liftHeckeRoot_eq_zero {y : O.formsV}
    {z : O.liftPlaces → Fin (Fintype.card r + 1) → ℂ} (hy : O.HasLiftHeckePolynomial D ϖ y z)
    (w : O.liftPlaces) :
    O.formsHeckePolynomialOperator w (O.liftHeckeRoot D ϖ w.val) y = 0 := by
  have h0 : qPochhammer (D.frobeniusValue (O.charW D) (Fintype.card r) w.val (ϖ w.val) *
      O.liftHeckeRoot D ϖ w.val) (Nat.card (𝓞 E ⧸ w.val.asIdeal) : ℂ) (n - Fintype.card r) = 0 :=
    qPochhammer_eq_zero_of_mul_pow_eq_one (i := n - Fintype.card r - 1)
      (by have := O.card_lt; omega) (O.frobeniusValue_mul_liftHeckeRoot_mul_pow D ϖ w.val)
  obtain ⟨-, hT⟩ := (O.hasLiftHeckePolynomial_iff D ϖ y z).mp hy w
  apply Subtype.ext
  rw [coe_formsHeckePolynomialOperator_apply, hT, h0, zero_mul, zero_smul, ZeroMemClass.coe_zero]

end LiftHeckeRoot

open scoped WithZero in
open Polynomial in
/-- The reciprocal Hecke polynomial of a nonzero eigenform with lift Hecke polynomials is the
reciprocal source polynomial, with its variable rescaled by `q ^ (n - card r) * ν / ν'`, times the
`q`-Pochhammer string `(ν X; q)_{n - card r}`. Here `q` is the norm of `w`, and `ν`, `ν'` are the
Frobenius values at `w` of `ν_W` in rank `card r` and of `ν_V` in rank `n`. -/
theorem HasLiftHeckePolynomial.reflect_glnHeckePolynomial_eq {O : DescentPair Φ r n}
    {D : WeilData Φ}
    {ϖ : ∀ w : HeightOneSpectrum (𝓞 E), {π : (w.adicCompletion E)ˣ //
      (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰).IsUniformizer (π : w.adicCompletion E)}}
    {y : O.formsV} {z : O.liftPlaces → Fin (Fintype.card r + 1) → ℂ}
    (h : O.HasLiftHeckePolynomial D ϖ y z) (hy : y ≠ 0) (w : O.liftPlaces)
    {U : Fin (n + 1) → ℂ}
    (hU : ∀ i : Fin (n + 1), O.formsSplitHeckeOperator w i y = U i • y) :
    let q : ℂ := Nat.card (𝓞 E ⧸ w.val.asIdeal)
    let ν := D.frobeniusValue (O.charW D) (Fintype.card r) w.val (ϖ w.val)
    let ν' := D.frobeniusValue (O.charV D) n w.val (ϖ w.val)
    let s := n - Fintype.card r;
    (glnHeckePolynomial n q U).reflect n =
      ((glnHeckePolynomial (Fintype.card r) q (z w)).reflect (Fintype.card r)).comp
        (C (q ^ s * ν / ν') * X) * qPochhammer (C ν * X) (C q) s := by
  intro q ν ν' s
  apply Polynomial.funext
  intro t
  simp only [eval_mul, eval_comp, eval_C, eval_X, eval_qPochhammer]
  have hact : O.formsHeckePolynomialOperator w t y =
      ((glnHeckePolynomial n q U).reflect n).eval t • y := by
    rw [formsHeckePolynomialOperator_def]
    exact glnHeckePolynomialOperator_apply_of_forall_apply_eq_smul q _ t hU
  have hactVal := congrArg (fun f : O.formsV ↦ f.val) hact
  simp only [coe_formsHeckePolynomialOperator_apply, Submodule.coe_smul] at hactVal
  refine smul_left_injective ℂ (fun h0 ↦ hy (Subtype.ext h0)) (hactVal.symm.trans ?_)
  simpa only [mul_comm] using ((O.hasLiftHeckePolynomial_iff D ϖ y z).mp h w).2 t

open scoped WithZero in
open Polynomial Finset in
/-- The negative subleading Hecke coefficient of a nonzero eigenform with lift Hecke polynomials
is the rescaled first source eigenvalue plus the contribution from the `q`-Pochhammer string.
For a normalized source system, its coefficient `z w 0` in degree `Fintype.card r` is one. -/
theorem HasLiftHeckePolynomial.neg_coeff_pred_eq {O : DescentPair Φ r n} {D : WeilData Φ}
    {ϖ : ∀ w : HeightOneSpectrum (𝓞 E), {π : (w.adicCompletion E)ˣ //
      (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰).IsUniformizer (π : w.adicCompletion E)}}
    {y : O.formsV} {z : O.liftPlaces → Fin (Fintype.card r + 1) → ℂ}
    (h : O.HasLiftHeckePolynomial D ϖ y z) (hy : y ≠ 0) (hr : 0 < Fintype.card r)
    (w : O.liftPlaces) {U : Fin (n + 1) → ℂ}
    (hU : ∀ i : Fin (n + 1), O.formsSplitHeckeOperator w i y = U i • y) :
    let q : ℂ := Nat.card (𝓞 E ⧸ w.val.asIdeal)
    let ν := D.frobeniusValue (O.charW D) (Fintype.card r) w.val (ϖ w.val)
    let ν' := D.frobeniusValue (O.charV D) n w.val (ϖ w.val)
    let s := n - Fintype.card r;
    -(glnHeckePolynomial n q U).coeff (n - 1) =
      q ^ s * ν / ν' * z w ⟨1, Nat.succ_lt_succ hr⟩ + (ν * ∑ l ∈ range s, q ^ l) * z w 0 := by
  intro q ν ν' s
  exact neg_coeff_pred_glnHeckePolynomial_eq_of_lift_factorization hr (hr.trans O.card_lt)
    (h.reflect_glnHeckePolynomial_eq hy w hU)

end TauCeti.ThetaLift.DescentPair
