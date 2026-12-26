/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Lift
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Polynomial.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.AlgebraicTwist
import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Reciprocal
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Hecke polynomials of theta lifts to larger definite unitary groups

Let `E` be a CM field with Weil data, with splitting character `υ`, and let `μ` be an automorphic
character of `U(1)`. The theta lift along `μ` takes forms on the definite unitary group of rank `n`
to forms on that of rank `n + s`. This file computes how the Hecke polynomials at the split places
change, in the form in which the lift is used for Galois representations.

At a split place `w`, with a uniformiser `ϖ` and residue cardinality `q`, the unramified
correspondence says that the Hecke polynomial operator of the lift acts by
`(ν T; q)_s · H(q^s ν / ν' · T)`, where `H` is the reciprocal Hecke polynomial of the form and
`ν = υ_w(ϖ)^{-n} q^{n/2}`, `ν' = μ(ϖ / conj ϖ) υ_w(ϖ)^{-(n+s)} q^{(n+s)/2}` are the Frobenius values
(`TauCeti.WeilData.frobeniusValue`). In terms of the algebraic Hecke characters `θ_{k,j}(μ)`
(`TauCeti.GlobalNumberFields.HeckeCharacter.normOneTwist`) this becomes a factorisation: if `P` is
the Hecke polynomial of the form and `Q` that of the lift, then `Q` with its roots multiplied by
`θ_{s,s}(μ)(ϖ)` is `P · ∏_{l < s} (X - θ_{n+s,s-l}(μ)(ϖ))`.

## Main results

* `TauCeti.WeilData.pow_mul_frobeniusValue_div_mul_eq_one` and
  `TauCeti.WeilData.frobeniusValue_mul_mul_pow_eq`: the two scalars of the unramified correspondence
  in terms of the characters `θ_{k,j}(μ)`.
* `Representation.exists_hasSplitHeckePolynomialAt_scaleRoots_eq`: the Hecke polynomial of a vector
  on which the Hecke polynomial operator acts as on a theta lift.

## References

* Adapted from `src/Lib/GaloisRep/Main/ThetaLift.lean` (`New.frobValue_div_mul_heckeCoeff_eq_one`,
  `New.exists_hasHeckePolyAt_scaleRoots_eq`) of
  leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis) at `bc0e48a9c6` (Apache 2.0),
  which descends from lsernau/grh-lean (Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField Polynomial
open TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped WithZero

namespace TauCeti

/-! ### The scalars of the unramified correspondence -/

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (D : WeilData Φ)
  (μ : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle)
  (hμ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
    x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → μ x = 1)
  (n s : ℕ) (w : HeightOneSpectrum (𝓞 E)) (ϖ : {u : (w.adicCompletion E)ˣ //
    (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰).IsUniformizer (u : w.adicCompletion E)})

/-- `q^s ν / ν' · θ_{s,s}(μ)(ϖ) = 1`, where `ν` is the Frobenius value of the trivial character in
rank `n` and `ν'` that of `μ` in rank `n + s`. -/
theorem pow_mul_frobeniusValue_div_mul_eq_one :
    (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) ^ s * D.frobeniusValue 1 n w ϖ /
        D.frobeniusValue μ (n + s) w ϖ *
      ((normOneTwist D.υ (circleNormOneAutomorphicCharacter μ hμ) s s).finiteComponent w ϖ.val : ℂ)
      = 1 := by
  rw [coe_finiteComponent_normOneTwist_of_valued_eq_exp_neg_one
      _ _ _ _ _ (isUniformizer_adicCompletion_iff.mp ϖ.prop),
    coe_circleNormOneAutomorphicCharacter_apply, frobeniusValue_one, D.frobeniusValue_def,
    w.natCard_quotient_eq_sqrt_sq, zpow_neg, zpow_natCast,
    show (s : ℤ) - 2 * s = -s by ring, zpow_neg, zpow_natCast]
  have hr := w.sqrt_natCard_quotient_ne_zero
  have hu : (D.υ.finiteComponent w ϖ.val : ℂ) ≠ 0 := Units.ne_zero _
  have hm := Circle.coe_ne_zero (μ (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w ϖ.val)))
  simp only [inv_pow]
  field_simp
  ring

/-- `ν · θ_{s,s}(μ)(ϖ) · q^l = θ_{n+s,s-l}(μ)(ϖ)`, where `ν` is the Frobenius value of the trivial
character in rank `n`. -/
theorem frobeniusValue_mul_mul_pow_eq (l : ℕ) :
    D.frobeniusValue 1 n w ϖ *
        ((normOneTwist D.υ (circleNormOneAutomorphicCharacter μ hμ) s s).finiteComponent w
          ϖ.val : ℂ) * (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) ^ l =
      ((normOneTwist D.υ (circleNormOneAutomorphicCharacter μ hμ) (n + s)
        (s - l)).finiteComponent w ϖ.val : ℂ) := by
  have hϖ := isUniformizer_adicCompletion_iff.mp ϖ.prop
  have hr := w.sqrt_natCard_quotient_ne_zero
  have hu : (D.υ.finiteComponent w ϖ.val : ℂ) ≠ 0 := Units.ne_zero _
  rw [coe_finiteComponent_normOneTwist_of_valued_eq_exp_neg_one _ _ _ _ _ hϖ,
    coe_finiteComponent_normOneTwist_of_valued_eq_exp_neg_one _ _ _ _ _ hϖ,
    coe_circleNormOneAutomorphicCharacter_apply, frobeniusValue_one, w.natCard_quotient_eq_sqrt_sq,
    show (s : ℤ) - 2 * s = -s by ring, show (n + s : ℤ) - 2 * (s - l) = n + -s + (2 * l : ℕ) by
      push_cast; ring, zpow_add₀ hr, zpow_add₀ hr, neg_add, zpow_add₀ hu]
  simp only [zpow_neg, zpow_natCast, pow_mul, inv_pow]
  field_simp

end WeilData

end TauCeti

/-! ### The Hecke polynomial of a lift -/

namespace Representation

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}

/-- **The Hecke polynomial of a theta lift.** Let `v ≠ 0` be a vector, spherical at the split place
`w`, of a complex representation of the finite adelic unitary group of rank `n + s`. Let the Hecke
polynomial operator at every `T` act on `v` by `(ν T; q)_s · H_t(q^s ν / ν' · T)`, as the unramified
correspondence gives for the theta lift along `μ` of a form of rank `n` with Hecke eigenvalues `t`.
Then `v` has a Hecke polynomial `Q` at `w`, and `Q` with its roots multiplied by `θ_{s,s}(μ)(ϖ)` is
the Hecke polynomial of `t` times `∏_{l < s} (X - θ_{n+s,s-l}(μ)(ϖ))`. -/
theorem exists_hasSplitHeckePolynomialAt_scaleRoots_eq (D : WeilData Φ)
    (μ : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle)
    (hμ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → μ x = 1)
    {n s : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (finiteAdelicUnitaryGroup E (Fin (n + s))) W}
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) (ϖ : {u : (w.adicCompletion E)ˣ //
      (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰).IsUniformizer (u : w.adicCompletion E)})
    {t : Fin (n + 1) → ℂ} {v : W} (hv : v ≠ 0) (h_sph : v ∈ ρ.splitSphericalVectors w hw)
    (h : ∀ T : ℂ, glnHeckePolynomialOperator (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ)
        (fun i : Fin (n + s + 1) ↦ ρ.splitHeckeOperator w hw i) T v =
      (qPochhammer (D.frobeniusValue 1 n w ϖ * T) (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) s *
        ((glnHeckePolynomial n (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) t).reflect n).eval
          ((Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) ^ s * D.frobeniusValue 1 n w ϖ /
            D.frobeniusValue μ (n + s) w ϖ * T)) • v) :
    ∃ Q : ℂ[X], ρ.HasSplitHeckePolynomialAt w hw v Q ∧
      Q.scaleRoots ((normOneTwist D.υ (circleNormOneAutomorphicCharacter μ hμ) s s).finiteComponent
          w ϖ.val : ℂ) =
        glnHeckePolynomial n (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) t *
          ∏ l ∈ Finset.range s, (X - C ((normOneTwist D.υ (circleNormOneAutomorphicCharacter μ hμ)
            (n + s) (s - l)).finiteComponent w ϖ.val : ℂ)) := by
  set q : ℂ := (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ)
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr w.natCard_quotient_ne_zero
  have h_inj : Function.Injective (fun a : ℂ ↦ a • v) := smul_left_injective ℂ hv
  -- The operators preserve the line of `v`, so `v` is a simultaneous eigenvector.
  have h_eig (i : Fin (n + s + 1)) : ∃ a : ℂ, ρ.splitHeckeOperator w hw i v = a • v := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
      (apply_mem_of_forall_glnHeckePolynomialOperator_apply_mem hq
        (T := fun i : Fin (n + s + 1) ↦ ρ.splitHeckeOperator w hw i)
        (p := Submodule.span ℂ {v}) (v := v)
        (fun T ↦ h T ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)) i)
    exact ⟨a, ha.symm⟩
  choose t₀ ht₀ using h_eig
  obtain ⟨t', ht'0, -, ht'⟩ :=
    (hasSplitHeckePolynomialAt_glnHeckePolynomial h_sph ht₀).exists_eigenvalues_zero_eq_one h_inj
  refine ⟨_, hasSplitHeckePolynomialAt_glnHeckePolynomial h_sph ht', ?_⟩
  -- Two expressions for the eigenvalue of the Hecke polynomial operator on `v ≠ 0`.
  have h_eval (T : ℂ) : ((glnHeckePolynomial (n + s) q t').reflect (n + s)).eval T =
      ((glnHeckePolynomial n q t).reflect n).eval
          (q ^ s * D.frobeniusValue 1 n w ϖ / D.frobeniusValue μ (n + s) w ϖ * T) *
        qPochhammer (D.frobeniusValue 1 n w ϖ * T) q s :=
    h_inj (((glnHeckePolynomialOperator_apply_of_forall_apply_eq_smul q
      (fun i : Fin (n + s + 1) ↦ ρ.splitHeckeOperator w hw i) T ht').symm.trans (h T)).trans
        (by rw [mul_comm]))
  refine (scaleRoots_glnHeckePolynomial_eq_mul_prod_X_sub_C_of_eval (ht'0 ▸ one_ne_zero) h_eval
    (D.pow_mul_frobeniusValue_div_mul_eq_one μ hμ n s w ϖ)).trans ?_
  exact congrArg _ (Finset.prod_congr rfl fun l _ ↦ by
    rw [← D.frobeniusValue_mul_mul_pow_eq μ hμ n s w ϖ l])

end Representation
