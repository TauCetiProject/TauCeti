/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.InducedHeckePolynomial.Basic
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.NumberTheory.NumberField.PlacesOver.Galois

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
* `TauCeti.ClassFieldTheory.exists_forall_apply_eq_apply_smul`: the conjugate character `θ ∘ σ`.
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

/-! ### Products over the monomials of degree `k` in two roots -/

/-- The polynomial with the roots `a ^ (k - j) * b ^ j` only depends on `(X - a) (X - b)`. We state
this with the indices `j` and `k - j` paired on one side. -/
private theorem prod_range_eq_of_mul_eq_mul {R : Type*} [CommRing R] {a b s t : R}
    (h : (X - C s) * (X - C t) = (X - C a) * (X - C b)) (k : ℕ) :
    ∏ j ∈ range (k + 1), (X - C (a ^ (k - j) * b ^ j)) =
      (∏ j ∈ range ((k + 1) / 2),
        ((X - C (s ^ (k - j) * t ^ j)) * (X - C (t ^ (k - j) * s ^ j)))) *
          if Even k then X - C ((s * t) ^ (k / 2)) else 1 := by
  have hmul : a * b = s * t := by simpa using (congrArg (eval 0) h).symm
  have hadd : a + b = s + t := by
    have h₁ := congrArg (eval 1) h
    simp only [eval_sub, eval_mul, eval_X, eval_C] at h₁
    linear_combination h₁ + hmul
  have hpow (n : ℕ) : a ^ n + b ^ n = s ^ n + t ^ n := by
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simpa
    | more n ih₀ ih₁ =>
      linear_combination (a + b) * ih₁ - a * b * ih₀ + (s ^ (n + 1) + t ^ (n + 1)) * hadd -
        (s ^ n + t ^ n) * hmul
  rw [prod_range_succ_eq_prod_mul_mul_ite]
  congr 1
  · refine prod_congr rfl fun j hj ↦ ?_
    obtain ⟨n, rfl⟩ : ∃ n, k = 2 * j + n := ⟨k - 2 * j, by have := mem_range.1 hj; lia⟩
    rw [show 2 * j + n - j = j + n by lia, show 2 * j + n - (j + n) = j by lia]
    have hn := congrArg C (hpow n)
    have hmul' := congrArg C hmul
    simp only [map_mul, map_pow, map_add] at hn hmul' ⊢
    have hj := congrArg (· ^ j) hmul'
    have hn' := congrArg (· ^ n) hmul'
    simp only [mul_pow] at hj hn'
    linear_combination -X * (C a ^ j * C b ^ j) * hn +
      (-X * (C s ^ n + C t ^ n) + (C a ^ j * C b ^ j + C s ^ j * C t ^ j) * (C a ^ n * C b ^ n)) *
        hj + (C s ^ j * C t ^ j) ^ 2 * hn'
  · split_ifs with hk
    · rw [← hmul, mul_pow, show k - k / 2 = k / 2 by have := Nat.div_two_mul_two_of_even hk; lia]
    · rfl

/-- The polynomial with the roots `a ^ (k - j) * b ^ j`, when `a` and `b` are the roots of
`X ^ 2 - c`: then `b = -a`, and we pair the index `2 * i` with `2 * i + 1`. -/
private theorem prod_range_eq_of_sub_eq_mul {R : Type*} [CommRing R] {a b c : R}
    (h : X ^ 2 - C c = (X - C a) * (X - C b)) (k : ℕ) :
    ∏ j ∈ range (k + 1), (X - C (a ^ (k - j) * b ^ j)) =
      (X ^ 2 - C (c ^ k)) ^ ((k + 1) / 2) * if Even k then X - C (c ^ (k / 2)) else 1 := by
  have h₀ : -c = a * b := by simpa using congrArg (eval 0) h
  have h₁ : b = -a := by
    have h₁ := congrArg (eval 1) h
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C] at h₁
    linear_combination h₁ - h₀
  obtain rfl : c = a ^ 2 := by linear_combination -h₀ - a * h₁
  have hj {j : ℕ} (hj : j ∈ range (k + 1)) : a ^ (k - j) * b ^ j = (-1) ^ j * a ^ k := by
    rw [h₁, neg_pow, mul_left_comm, pow_sub_mul_pow _ (mem_range_succ_iff.1 hj)]
  rw [prod_congr rfl fun j h ↦ by rw [hj h], ← pow_mul, mul_comm 2 k, pow_mul a k 2]
  have h : X ^ 2 - C ((a ^ k) ^ 2) = (X - C (a ^ k)) * (X + C (a ^ k)) := by
    rw [map_pow]
    ring
  rw [h, mul_pow]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [prod_range_two_mul_add_one, show (2 * m + 1) / 2 = m by lia,
      ite_eq_left (even_two_mul m), Nat.mul_div_cancel_left _ two_pos, ← pow_mul a 2 m]
    simp [pow_succ, pow_mul]
    ring
  · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, prod_range_two_mul,
      Nat.mul_div_cancel_left _ two_pos, ite_eq_right (by simp)]
    simp [pow_succ, pow_mul]

/-! ### The places above a place in a quadratic extension -/

variable {K E : Type} [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E]
  [Algebra.IsQuadraticExtension K E]

omit [NumberField K] [NumberField E] [Algebra.IsQuadraticExtension K E] in
/-- A product over the places above `v`, if these are `u` and `σ u`. -/
private theorem finprod_liesOver_eq_ite {M : Type*} [CommMonoid M] {σ : Gal(E/K)}
    {v : HeightOneSpectrum (𝓞 K)} {u : HeightOneSpectrum (𝓞 E)}
    (hu : ∀ u' : HeightOneSpectrum (𝓞 E), u'.asIdeal.LiesOver v.asIdeal ↔ u' = u ∨ u' = σ • u)
    (g : HeightOneSpectrum (𝓞 E) → M) [Decidable (σ • u = u)] :
    ∏ᶠ u' : {u' : HeightOneSpectrum (𝓞 E) // u'.asIdeal.LiesOver v.asIdeal}, g u'.val =
      if σ • u = u then g u else g u * g (σ • u) := by
  rw [finprod_subtype_eq_finprod_cond
    fun u' : HeightOneSpectrum (𝓞 E) ↦ u'.asIdeal.LiesOver v.asIdeal]
  simp only [hu]
  split_ifs with h
  · simp only [h, or_self, finprod_cond_eq_left]
  · exact finprod_mem_pair (Ne.symm h)

omit [NumberField K] [Algebra.IsQuadraticExtension K E] in
/-- The Hecke polynomial of `θ` at `v`, if the places above `v` are `u` and `σ u`. -/
private theorem inducedHeckePolynomial_eq_ite_pow {v : HeightOneSpectrum (𝓞 K)} {σ : Gal(E/K)}
    {u : HeightOneSpectrum (𝓞 E)} [Decidable (σ • u = u)]
    (hu : ∀ u' : HeightOneSpectrum (𝓞 E), u'.asIdeal.LiesOver v.asIdeal ↔ u' = u ∨ u' = σ • u)
    {A : Type*} [CommRing A] [TopologicalSpace A] (θ : IdeleClassGroup (𝓞 E) E →ₜ* Aˣ) :
    inducedHeckePolynomial K θ v =
      if σ • u = u then X ^ u.asIdeal.inertiaDeg (𝓞 K) - C (θ (primeIdeleClass E u) : A) else
      (X ^ u.asIdeal.inertiaDeg (𝓞 K) - C (θ (primeIdeleClass E u) : A)) *
        (X ^ (σ • u).asIdeal.inertiaDeg (𝓞 K) - C (θ (primeIdeleClass E (σ • u)) : A)) :=
  (inducedHeckePolynomial_def θ v).trans <| finprod_liesOver_eq_ite hu fun u' ↦
    X ^ u'.asIdeal.inertiaDeg (𝓞 K) - C (θ (primeIdeleClass E u') : A)

omit [NumberField K] in
/-- **The Hecke polynomial of a character induced from a quadratic extension.** Let `v` be a place
of `K` that is unramified in the quadratic extension `E` with nontrivial automorphism `σ`, and let
`u` be a place of `E` above `v`. The Hecke polynomial of `θ` at `v` is `X ^ 2 - θ(ϖ_u)` if
`σ u = u`, that is if `v` is inert, and `(X - θ(ϖ_u)) (X - θ(ϖ_{σ u}))` if `v` splits. -/
theorem inducedHeckePolynomial_eq_ite {v : HeightOneSpectrum (𝓞 K)}
    (hv : ∀ u : HeightOneSpectrum (𝓞 E), u.asIdeal.LiesOver v.asIdeal →
      Algebra.IsUnramifiedAt (𝓞 K) u.asIdeal) {σ : Gal(E/K)} (hσ : σ ≠ 1)
    (u : HeightOneSpectrum (𝓞 E)) [u.asIdeal.LiesOver v.asIdeal] [Decidable (σ • u = u)]
    {A : Type*} [CommRing A] [TopologicalSpace A] (θ : IdeleClassGroup (𝓞 E) E →ₜ* Aˣ) :
    inducedHeckePolynomial K θ v = if σ • u = u then X ^ 2 - C (θ (primeIdeleClass E u) : A) else
      (X - C (θ (primeIdeleClass E u) : A)) * (X - C (θ (primeIdeleClass E (σ • u)) : A)) := by
  have : CharZero K := RingHom.charZero (algebraMap K E)
  have : NumberField K := .of_tower ℚ E K
  have hu (u') := HeightOneSpectrum.liesOver_iff_eq_or_eq_smul hσ (v := v) u (w' := u')
  -- The degree is `2`, which gives the residue degrees.
  have h := (natDegree_inducedHeckePolynomial_eq_finrank_iff
    (1 : IdeleClassGroup (𝓞 E) E →ₜ* ℤˣ)).2 hv
  have hpos (u' : HeightOneSpectrum (𝓞 E)) := Ideal.inertiaDeg_pos u'.asIdeal (𝓞 K)
  rw [inducedHeckePolynomial_eq_ite_pow hu, Algebra.IsQuadraticExtension.finrank_eq_two] at h
  rw [inducedHeckePolynomial_eq_ite_pow hu]
  split_ifs at h ⊢ with hσu
  · rw [natDegree_X_pow_sub_C] at h
    rw [h]
  · rw [(monic_X_pow_sub_C _ (hpos _).ne').natDegree_mul (monic_X_pow_sub_C _ (hpos _).ne'),
      natDegree_X_pow_sub_C, natDegree_X_pow_sub_C] at h
    have h₁ := hpos u
    have h₂ := hpos (σ • u)
    rw [show u.asIdeal.inertiaDeg (𝓞 K) = 1 by lia,
      show (σ • u).asIdeal.inertiaDeg (𝓞 K) = 1 by lia, pow_one]

omit [NumberField K] [Algebra.IsQuadraticExtension K E] in
/-- **Conjugate characters.** For a character `θ` of `C_E` and `σ ∈ Gal(E/K)` there is the character
`θ ∘ σ`. -/
theorem exists_forall_apply_eq_apply_smul {M : Type*} [Monoid M] [TopologicalSpace M]
    (θ : IdeleClassGroup (𝓞 E) E →ₜ* M) (σ : Gal(E/K)) :
    ∃ θ' : IdeleClassGroup (𝓞 E) E →ₜ* M, ∀ c, θ' c = θ (σ • c) :=
  ⟨θ.comp ⟨MulDistribMulAction.toMonoidHom _ σ, continuous_const_smul σ⟩, fun _ ↦ rfl⟩

/-- **The eigenvalues of the symmetric powers of an induced character.** Let `E/K` be a quadratic
extension with nontrivial automorphism `σ`, let `θ` be a character of `C_E` and `θ' = θ ∘ σ`, and
let `v` be a place of `K` such that `θ` is unramified above `v`. If the Hecke polynomial of `θ` at
`v` has degree two, so that `v` is unramified in `E`, and has the roots `a` and `b`, then the
polynomial with the roots `a ^ k, a ^ (k - 1) * b, …, b ^ k` is the product of

* the Hecke polynomials at `v` of the characters `θ ^ (k - j) * θ' ^ j` for `2 * j < k`, and
* if `k` is even, the factor `X - θ(ϖ_v) ^ (k / 2)`, where the prime idele class at `v` is regarded
  as an idele class of `E`.

This is the decomposition of `Sym ^ k (Ind θ)` into the representations `Ind (θ ^ (k - j) * θ' ^ j)`
and the character `θ ^ (k / 2)` of `C_K`. -/
theorem prod_X_sub_C_pow_mul_pow_eq_prod_inducedHeckePolynomial {A : Type*} [CommRing A]
    [TopologicalSpace A] [ContinuousMul A] {v : HeightOneSpectrum (𝓞 K)}
    {σ : Gal(E/K)} (hσ : σ ≠ 1)
    {θ θ' : IdeleClassGroup (𝓞 E) E →ₜ* Aˣ} (hθ' : ∀ c, θ' c = θ (σ • c))
    (hθ : ∀ u : HeightOneSpectrum (𝓞 E), u.asIdeal.LiesOver v.asIdeal →
      ∀ x : (u.adicCompletion E)ˣ, IsUniformizer (u.adicCompletion E) x →
        θ (IdeleClassGroup.ofAdicCompletion (𝓞 E) E u x) = θ (primeIdeleClass E u))
    {a b : A} (hab : inducedHeckePolynomial K θ v = (X - C a) * (X - C b)) (k : ℕ) :
    ∏ j ∈ range (k + 1), (X - C (a ^ (k - j) * b ^ j)) =
      (∏ j ∈ range ((k + 1) / 2), inducedHeckePolynomial K (θ ^ (k - j) * θ' ^ j) v) *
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
  have hu (u') := HeightOneSpectrum.liesOver_iff_eq_or_eq_smul hσ (v := v) u (w' := u')
  have hext : θ (ideleClassExtension K E (primeIdeleClass K v)) = if σ • u = u then
      θ (primeIdeleClass E u) else θ (primeIdeleClass E u) * θ (primeIdeleClass E (σ • u)) := by
    obtain ⟨x, hx, h⟩ := exists_isUniformizer_ideleClassExtension_primeIdeleClass_eq hv
    have := Fintype.ofFinite {u : HeightOneSpectrum (𝓞 E) // u.asIdeal.LiesOver v.asIdeal}
    rw [h, ← finprod_liesOver_eq_ite hu fun u' ↦ θ (primeIdeleClass E u'),
      finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, map_prod]
    exact Fintype.prod_congr _ _ fun w ↦ hθ _ w.property _ (hx w)
  -- `θ'` takes the values of `θ` at `u` and `σ u` in the opposite order.
  have hσu : σ • σ • u = u := by
    rw [smul_smul, Algebra.IsQuadraticExtension.algEquiv_mul_self, one_smul]
  have h₁ : θ' (primeIdeleClass E u) = θ (primeIdeleClass E (σ • u)) := by
    obtain ⟨x, hx, h⟩ := exists_isUniformizer_smul_primeIdeleClass_eq σ u
    rw [hθ', h, hθ _ ((hu _).2 (.inr rfl)) _ hx]
  have h₂ : θ' (primeIdeleClass E (σ • u)) = θ (primeIdeleClass E u) := by
    obtain ⟨x, hx, h⟩ := exists_isUniformizer_smul_primeIdeleClass_eq σ (σ • u)
    rw [hθ', h, hθ _ ((hu _).2 (.inl hσu)) _ hx, hσu]
  simp only [inducedHeckePolynomial_eq_ite hv hσ u, hext, mul_apply, pow_apply, h₁, h₂,
    Units.val_mul, Units.val_pow_eq_pow_val] at hab ⊢
  by_cases h : σ • u = u
  · -- `v` is inert, and all the factors `inducedHeckePolynomial` are equal.
    simp only [h, ite_true] at hab ⊢
    rw [prod_range_eq_of_sub_eq_mul hab, ← card_range ((k + 1) / 2), ← prod_const, card_range]
    refine congrArg (· * _) (prod_congr rfl fun j hj ↦ ?_)
    rw [pow_sub_mul_pow _ (by have := mem_range.1 hj; lia)]
  · -- `v` splits.
    simp only [h, ite_false] at hab ⊢
    exact prod_range_eq_of_mul_eq_mul hab k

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
  obtain ⟨θ', hθ'⟩ := exists_forall_apply_eq_apply_smul θ σ
  simpa [prod_range_succ] using
    prod_X_sub_C_pow_mul_pow_eq_prod_inducedHeckePolynomial hσ hθ' hθ hab 2

end TauCeti.ClassFieldTheory
