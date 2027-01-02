/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.InducedHeckePolynomial.Basic
import TauCeti.Algebra.Polynomial.LinearFactor.Basic
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.NumberTheory.EulerProduct.SymPower
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.FinitePlace

/-!
# The Hecke polynomial of a character induced from a quadratic extension

Let `E/K` be a quadratic extension of number fields with nontrivial automorphism `σ`, let `θ` be a
character of the idele class group of `E`, and let `v` be a finite place of `K` that is unramified
in `E`. The Hecke polynomial of `θ` at `v` (`TauCeti.ClassFieldTheory.inducedHeckePolynomial`) is
`X ^ 2 - θ(ϖ_u)` if there is one place `u` above `v`, and `(X - θ(ϖ_u)) (X - θ(ϖ_{σ u}))` if there
are two.

If `a` and `b` are its roots, then the polynomial with the roots `a ^ k, a ^ (k - 1) b, …, b ^ k`
is, for `θ` unramified above `v`, a product of Hecke polynomials of the characters
`θ ^ (k - j) (θ ∘ σ) ^ j` with `2 j < k` and, for even `k`, of a linear factor that belongs to the
restriction of `θ ^ (k / 2)` to the idele class group of `K`. This is the decomposition of the
symmetric powers of the two-dimensional representation induced from `θ`, read at `v`.

## Main results

* `TauCeti.ClassFieldTheory.inducedHeckePolynomial_eq_ite`: the Hecke polynomial of `θ` at an
  inert and at a split place.
* `TauCeti.ClassFieldTheory.prod_X_sub_C_pow_mul_pow_eq_prod_inducedHeckePolynomial`: the
  symmetric powers.
* `TauCeti.ClassFieldTheory.mul_mul_eq_inducedHeckePolynomial_sq_mul`: the symmetric square.

## References

* S. Gelbart, H. Jacquet, *A relation between automorphic representations of GL(2) and GL(3)*,
  Ann. Sci. École Norm. Sup. 11 (1978), for the symmetric square of an induced representation.
-/

public section

noncomputable section

open Finset IsDedekindDomain NumberField Polynomial TauCeti.GlobalNumberFields
open scoped AdeleGaloisAction AdicCompletionExtension Pointwise

namespace TauCeti.ClassFieldTheory

variable {K E : Type} [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E]
  [Algebra.IsQuadraticExtension K E]

omit [NumberField K] in
/-- **The Hecke polynomial of a character induced from a quadratic extension.** Let `u` be a place
of the quadratic extension `E` with nontrivial automorphism `σ`, and suppose that `u` is unramified
over the place `v` of `K` below it. The Hecke polynomial of `θ` at `v` is `X ^ 2 - θ(ϖ_u)` if
`σ u = u`, that is if `v` is inert, and `(X - θ(ϖ_u)) (X - θ(ϖ_{σ u}))` if `v` splits. -/
theorem inducedHeckePolynomial_eq_ite {v : HeightOneSpectrum (𝓞 K)} {σ : Gal(E/K)} (hσ : σ ≠ 1)
    (u : HeightOneSpectrum (𝓞 E)) [u.asIdeal.LiesOver v.asIdeal]
    [Algebra.IsUnramifiedAt (𝓞 K) u.asIdeal] [Decidable (σ • u = u)]
    {A : Type*} [CommRing A] [TopologicalSpace A] (θ : IdeleClassGroup (𝓞 E) E →ₜ* Aˣ) :
    inducedHeckePolynomial K θ v = if σ • u = u then X ^ 2 - C (θ (primeIdeleClass E u) : A) else
      (X - C (θ (primeIdeleClass E u) : A)) * (X - C (θ (primeIdeleClass E (σ • u)) : A)) := by
  have : CharZero K := RingHom.charZero (algebraMap K E)
  have : NumberField K := .of_tower ℚ E K
  have := Algebra.IsQuadraticExtension.isGalois_of_algEquiv_ne_one K E hσ
  have h := u.ramificationIdx_mul_inertiaDeg_eq_ite (𝓞 K) hσ
  rw [Ideal.ramificationIdx_eq_one_of_isUnramifiedAt, one_mul] at h
  refine (inducedHeckePolynomial_def θ v).trans <| (u.finprod_liesOver_eq_ite hσ v.asIdeal fun u' ↦
    X ^ u'.asIdeal.inertiaDeg (𝓞 K) - C (θ (primeIdeleClass E u') : A)).trans ?_
  rw [HeightOneSpectrum.asIdeal_smul, Ideal.inertiaDeg_smul]
  split_ifs at h ⊢ <;> rw [h]
  simp only [pow_one]

/-- **The eigenvalues of the symmetric powers of an induced character.** Let `E/K` be a quadratic
extension with nontrivial automorphism `σ`, let `θ` be a character of `C_E` and `θ' = θ ∘ σ` its
conjugate (`TauCeti.GlobalNumberFields.conjCharacter`), and let `v` be a place of `K` such that `θ`
is unramified above `v`. If the Hecke polynomial of `θ` at `v` has degree two, so that `v` is
unramified in `E`, and has the roots `a` and `b`, then the polynomial with the roots
`a ^ k, a ^ (k - 1) * b, …, b ^ k` is the product of

* the Hecke polynomials at `v` of the characters `θ ^ (k - j) * θ' ^ j` for `2 * j < k`, and
* if `k` is even, the factor `X - θ(ϖ_v) ^ (k / 2)`, where the prime idele class at `v` is regarded
  as an idele class of `E`.

This is the decomposition of `Sym ^ k (Ind θ)` into the representations `Ind (θ ^ (k - j) * θ' ^ j)`
and the character `θ ^ (k / 2)` of `C_K`. -/
theorem prod_X_sub_C_pow_mul_pow_eq_prod_inducedHeckePolynomial {A : Type*} [CommRing A]
    [TopologicalSpace A] [ContinuousMul A] {v : HeightOneSpectrum (𝓞 K)}
    {σ : Gal(E/K)} (hσ : σ ≠ 1) {θ : IdeleClassGroup (𝓞 E) E →ₜ* Aˣ}
    (hθ : ∀ u : HeightOneSpectrum (𝓞 E), u.asIdeal.LiesOver v.asIdeal →
      ∀ x : (u.adicCompletion E)ˣ, IsUniformizer (u.adicCompletion E) x →
        θ (IdeleClassGroup.ofAdicCompletion (𝓞 E) E u x) = θ (primeIdeleClass E u))
    {a b : A} (hab : inducedHeckePolynomial K θ v = (X - C a) * (X - C b)) (k : ℕ) :
    ∏ j ∈ range (k + 1), (X - C (a ^ (k - j) * b ^ j)) =
      (∏ j ∈ range ((k + 1) / 2),
        inducedHeckePolynomial K (θ ^ (k - j) * conjCharacter σ θ ^ j) v) *
        if Even k then X - C ((θ (ideleClassExtension K E (primeIdeleClass K v)) : A) ^ (k / 2))
        else 1 := by
  classical
  nontriviality A
  -- The polynomial of degree two in `hab` shows that `v` is unramified in `E`.
  have hv := (natDegree_inducedHeckePolynomial_eq_finrank_iff θ).1 <| by
    rw [hab, (monic_X_sub_C a).natDegree_mul (monic_X_sub_C b), natDegree_X_sub_C,
      natDegree_X_sub_C, Algebra.IsQuadraticExtension.finrank_eq_two]
  obtain ⟨u, huv⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 E) v
  have : u.asIdeal.LiesOver v.asIdeal := huv ▸ inferInstance
  have := hv u inferInstance
  have := Algebra.IsQuadraticExtension.isGalois_of_algEquiv_ne_one K E hσ
  have hext := (apply_ideleClassExtension_primeIdeleClass hv hθ).trans
    (u.finprod_liesOver_eq_ite hσ v.asIdeal fun w ↦ θ (primeIdeleClass E w))
  -- `θ ∘ σ` takes the values of `θ` at `u` and `σ u` in the opposite order.
  have hσu : σ • σ • u = u := by
    rw [smul_smul, Algebra.IsQuadraticExtension.algEquiv_mul_self, one_smul]
  have hover (w : HeightOneSpectrum (𝓞 E)) [w.asIdeal.LiesOver v.asIdeal] :
      (σ • w).asIdeal.LiesOver v.asIdeal := by
    rw [HeightOneSpectrum.asIdeal_smul]
    infer_instance
  have hconj (w : HeightOneSpectrum (𝓞 E)) [w.asIdeal.LiesOver v.asIdeal] :
      conjCharacter σ θ (primeIdeleClass E w) = θ (primeIdeleClass E (σ • w)) :=
    conjCharacter_apply_primeIdeleClass σ w (hθ _ (hover w))
  have h₁ := hconj u
  have h₂ := hσu ▸ hconj (σ • u)
  simp only [inducedHeckePolynomial_eq_ite hσ u, hext, mul_apply, pow_apply, h₁, h₂,
    Units.val_mul, Units.val_pow_eq_pow_val] at hab ⊢
  by_cases h : σ • u = u
  · -- `v` is inert, and all the factors `inducedHeckePolynomial` are equal.
    simp only [h, ite_true] at hab ⊢
    -- As `b` is a root, the polynomial is `X ^ 2 - b ^ 2`, and the other root is `-b`.
    have hc : (θ (primeIdeleClass E u) : A) = b ^ 2 :=
      (sub_eq_zero.1 (by simpa using congrArg (eval b) hab)).symm
    have hb : (X ^ 2 - C (b ^ 2) : A[X]) = (X - C (-b)) * (X - C b) := by
      rw [C_neg, C_pow]
      ring
    obtain rfl : -b = a :=
      add_right_cancel (X_sub_C_mul_X_sub_C_eq_iff.1 (hb.symm.trans (hc ▸ hab))).1
    simp only [mul_comm (_ ^ (k - _)) (b ^ _)]
    rw [prod_X_sub_C_pow_mul_neg_pow, hc]
    refine congrArg (· * _) ((prod_eq_pow_card fun j hj ↦ ?_).trans (by rw [card_range])).symm
    rw [mul_comm, pow_mul_pow_sub _ (by have := mem_range.1 hj; lia)]
  · -- `v` splits.
    simp only [h, ite_false, Units.val_mul] at hab ⊢
    have h := X_sub_C_mul_X_sub_C_eq_iff.1 hab
    rw [← prod_X_sub_C_pow_mul_pow_eq_prod_mul_ite,
      prod_X_sub_C_pow_mul_pow_eq_of_add_eq_of_mul_eq h.1 h.2,
      prod_X_sub_C_pow_mul_pow_eq_of_add_eq_of_mul_eq (add_comm a b) (mul_comm a b)]
    exact prod_congr rfl fun j _ ↦ by rw [mul_comm]

/-- **The symmetric square of an induced character**: in the situation of
`TauCeti.ClassFieldTheory.prod_X_sub_C_pow_mul_pow_eq_prod_inducedHeckePolynomial`, the polynomial
with the roots `a ^ 2`, `a * b` and `b ^ 2` is the product of the Hecke polynomial of `θ ^ 2` at `v`
and the factor `X - θ(ϖ_v)`, for the restriction of `θ` to `C_K`. -/
theorem mul_mul_eq_inducedHeckePolynomial_sq_mul {A : Type*} [CommRing A]
    [TopologicalSpace A] [ContinuousMul A] {v : HeightOneSpectrum (𝓞 K)}
    {θ : IdeleClassGroup (𝓞 E) E →ₜ* Aˣ}
    (hθ : ∀ u : HeightOneSpectrum (𝓞 E), u.asIdeal.LiesOver v.asIdeal →
      ∀ x : (u.adicCompletion E)ˣ, IsUniformizer (u.adicCompletion E) x →
        θ (IdeleClassGroup.ofAdicCompletion (𝓞 E) E u x) = θ (primeIdeleClass E u))
    {a b : A} (hab : inducedHeckePolynomial K θ v = (X - C a) * (X - C b)) :
    (X - C (a ^ 2)) * (X - C (a * b)) * (X - C (b ^ 2)) =
      inducedHeckePolynomial K (θ ^ 2) v *
        (X - C (θ (ideleClassExtension K E (primeIdeleClass K v)) : A)) := by
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one K E
  simpa [prod_range_succ] using
    prod_X_sub_C_pow_mul_pow_eq_prod_inducedHeckePolynomial hσ hθ hab 2

end TauCeti.ClassFieldTheory
