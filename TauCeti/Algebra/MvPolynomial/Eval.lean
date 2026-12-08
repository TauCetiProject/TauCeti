/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Ideal.Defs

import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

/-!
# Denominators and congruences in the values of multivariate polynomials

Mathlib's `MvPolynomial.eval_mem` says that a polynomial with coefficients in a subsemiring takes
values in it at points with coordinates in it. If instead only the multiples `c xᵢ` of the
coordinates by a common denominator `c` lie in the subsemiring, then a polynomial of total degree
at most `T` has its value at `x` there after multiplication by `c ^ T`. This is the form in which
the denominators of algebraic numbers enter Liouville-type estimates: for a polynomial with
algebraic-integer coefficients evaluated at algebraic numbers with denominator `c`, the value has
denominator dividing `c ^ T`.

Over a commutative ring, evaluation also respects congruences modulo an element or an ideal: if
`xᵢ - tᵢ` lies in an ideal `I` for every variable `Xᵢ` occurring in `p`, then `p(x) - p(t) ∈ I`;
in particular, coordinatewise divisibility by `d` implies `d ∣ p(x) - p(t)`. The same holds for
the values at points of an algebra of a polynomial over the base ring.

Over an ordered field, evaluating a polynomial at a coordinatewise rational map
`x ↦ (a ↦ N_a(x) / D_a(x))` on a domain where the denominators appearing in `p` do not vanish can
be cleared to a single polynomial `A` up to multiplication by a polynomial `B` that is strictly
positive on the domain (`MvPolynomial.exists_pos_eval_eq_mul_eval_div`).

When the coordinates of an evaluation lie in the base semiring of an algebra, applying a
base-linear functional to the resulting value is again polynomial in those coordinates.

Evaluating an integer polynomial does not depend on the `ℤ`-algebra structure of the target, such
as the `MvPolynomial` one on a polynomial ring over `ℤ` next to `algebraInt`, and it commutes with
every ring homomorphism between the targets.

For a predicate on variables, `MvPolynomial.specializeExcept` keeps the variables satisfying it
as polynomial variables and specializes the other variables and coefficients along a ring
homomorphism.

Evaluation at a family `x` is surjective exactly when `x` generates the algebra, and its
bijectivity, which says that the `x i` are polynomial generators, is preserved by algebra
isomorphisms and by reindexing.

## Main results

* `MvPolynomial.exists_eval_eq_linearMap`: a base-linear image of an evaluation at base points.
* `MvPolynomial.aeval_eq_eval₂_intCastRingHom`: evaluating an integer polynomial along any
  `ℤ`-algebra structure is evaluation along `Int.castRingHom`, and
  `MvPolynomial.eval_eval₂_intCastRingHom` evaluates an integer polynomial in univariate
  polynomials at a point where they take integer values.
* `MvPolynomial.aeval_ringHom_comp`: a ring homomorphism commutes with evaluating an integer
  polynomial.
* `MvPolynomial.specializeExcept` keeps selected variables and specializes the rest;
  `MvPolynomial.specializeExcept_injective` gives an injectivity criterion.
* `MvPolynomial.pow_mul_eval_mem`: `c ^ T p(x)` lies in a subsemiring containing `c`, the
  coefficients of `p` and the `c xᵢ`, when `p` has total degree at most `T`.
* `MvPolynomial.comp_aeval_apply_int`: a ring homomorphism commutes with evaluating an integer
  polynomial.
* `MvPolynomial.eval_sub_eval_mem`, `MvPolynomial.eval_sub_eval_mem_of_vars`: values at points
  whose coordinates everywhere (or on the variables of `p`) are congruent modulo an ideal `I` are
  congruent modulo `I`.
* `MvPolynomial.dvd_eval_sub_eval`: values at points congruent modulo `d` are congruent modulo `d`.
* `MvPolynomial.aeval_surjective_iff_adjoin_range_eq_top`: `aeval x` is surjective exactly when
  the `x i` generate the algebra.
* `MvPolynomial.adjoin_range_eq_of_aeval_comp_eq`: a surjective algebra homomorphism factoring
  `aeval c` through `aeval b` preserves the generated subalgebra.
* `MvPolynomial.bijective_aeval_algEquiv_comp_iff`: an algebra isomorphism carries polynomial
  generators to polynomial generators.
* `MvPolynomial.bijective_aeval_comp_equiv_iff`: reindexing a family of polynomial generators
  along an equivalence gives polynomial generators.
* `MvPolynomial.exists_pos_eval_eq_mul_eval_div`: clears nonzero polynomial denominators in the
  value of a polynomial at a coordinatewise rational map by a strictly positive polynomial factor.
* `MvPolynomial.exists_eval_comp`: closure of polynomial-witnessed maps under composition.
-/

public section

namespace MvPolynomial

variable {σ : Type*}

/-- A base-linear image of a polynomial evaluation at base points is again polynomial. -/
theorem exists_eval_eq_linearMap {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (f : S →ₗ[R] R) (p : MvPolynomial σ S) :
    ∃ q : MvPolynomial σ R, ∀ x : σ → R, eval x q = f (eval (algebraMap R S ∘ x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C (f a), fun _ ↦ by simp⟩
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    exact ⟨p' + q', fun x ↦ by simp [hp' x, hq' x]⟩
  | mul_X p i hp =>
    obtain ⟨p', hp'⟩ := hp
    refine ⟨p' * X i, fun x ↦ ?_⟩
    simp only [map_mul, eval_X, Function.comp_apply, hp']
    rw [mul_comm (eval _ p), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- Evaluating an integer polynomial does not depend on the `ℤ`-algebra structure of the target:
it is evaluation along `Int.castRingHom`. -/
theorem aeval_eq_eval₂_intCastRingHom {A : Type*} [CommRing A] [Algebra ℤ A] (f : σ → A)
    (p : MvPolynomial σ ℤ) : aeval f p = eval₂ (Int.castRingHom A) f p := by
  rw [aeval_def, RingHom.ext_int (algebraMap ℤ A) (Int.castRingHom A)]

/-- A ring homomorphism `f` commutes with evaluating an integer polynomial:
`p(f ∘ x) = f (p(x))`. -/
theorem aeval_ringHom_comp {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (x : σ → A)
    (p : MvPolynomial σ ℤ) : aeval (f ∘ x) p = f (aeval x p) :=
  (comp_aeval_apply x f.toIntAlgHom p).symm

/-- Evaluating at `x` an integer polynomial in univariate polynomials `G i` gives the integer
polynomial evaluated at the values of the `G i` at `x`, when these are integers `g i`. -/
theorem eval_eval₂_intCastRingHom {K : Type*} [CommRing K] (p : MvPolynomial σ ℤ)
    (G : σ → Polynomial K) (g : σ → ℤ) (x : K) (hG : ∀ i, (G i).eval x = g i) :
    (eval₂ (Int.castRingHom (Polynomial K)) G p).eval x = (aeval g p : ℤ) := by
  rw [← Polynomial.coe_evalRingHom, eval₂_comp_left, aeval_eq_eval₂_intCastRingHom]
  conv_rhs => rw [← eq_intCast (Int.castRingHom K), eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · ext i
    simp [hG]

variable {S subS : Type*} [CommSemiring S] [SetLike subS S] [SubsemiringClass subS S]

/-- **Clearing denominators in a polynomial value.** If the coefficients of `p` lie in a
subsemiring `s`, `p` has total degree at most `T`, and `c ∈ s` is a common denominator of the
coordinates of `x`, that is `c xᵢ ∈ s` for all `i`, then `c ^ T p(x) ∈ s`. -/
theorem pow_mul_eval_mem {s : subS} {p : MvPolynomial σ S} (hp : ∀ m, p.coeff m ∈ s) {T : ℕ}
    (hT : p.totalDegree ≤ T) {c : S} (hc : c ∈ s) {x : σ → S} (hx : ∀ i, c * x i ∈ s) :
    c ^ T * eval x p ∈ s := by
  rw [eval_eq, Finset.mul_sum]
  refine sum_mem fun m hm ↦ ?_
  have hm' : ∑ i ∈ m.support, m i ≤ T := (le_totalDegree hm).trans hT
  -- Split `c ^ T` as `c ^ (T - |m|) c ^ |m|` and distribute `c ^ |m|` over the monomial.
  have h : c ^ T * (p.coeff m * ∏ i ∈ m.support, x i ^ m i) =
      c ^ (T - ∑ i ∈ m.support, m i) * p.coeff m * ∏ i ∈ m.support, (c * x i) ^ m i := by
    conv_lhs => rw [← Nat.sub_add_cancel hm', pow_add, ← Finset.prod_pow_eq_pow_sum]
    rw [Finset.prod_congr rfl fun i _ ↦ mul_pow c (x i) (m i), Finset.prod_mul_distrib]
    ring
  rw [h]
  exact mul_mem (mul_mem (pow_mem hc _) (hp m)) (prod_mem fun i _ ↦ pow_mem (hx i) _)

/-- A ring homomorphism commutes with evaluating an integer polynomial: the version of Mathlib's
`MvPolynomial.comp_aeval_apply` for ring homomorphisms, which are automatically `ℤ`-linear. -/
theorem comp_aeval_apply_int {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (y : σ → A)
    (P : MvPolynomial σ ℤ) : φ (aeval y P) = aeval (φ ∘ y) P := by
  simpa only [RingHom.toIntAlgHom_apply, Function.comp_def] using
    comp_aeval_apply y φ.toIntAlgHom P

/-- The values of a polynomial at points that agree modulo an ideal `I` agree modulo `I`. -/
theorem eval_sub_eval_mem {R : Type*} [CommRing R] (p : MvPolynomial σ R) {I : Ideal R}
    {x t : σ → R} (h : ∀ i, x i - t i ∈ I) : eval x p - eval t p ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa only [map_add, add_sub_add_comm] using I.add_mem hp hq
  | mul_X p i hp =>
    have hlin : eval x (p * X i) - eval t (p * X i) =
        (eval x p - eval t p) * x i + eval t p * (x i - t i) := by
      simp only [map_mul, eval_X]
      ring
    rw [hlin]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (h i))

/-- The values of a polynomial over `R` at points of an `R`-algebra `S` that agree modulo an
ideal `I` of `S` agree modulo `I`. -/
theorem aeval_sub_aeval_mem {R S : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
    (p : MvPolynomial σ R) {I : Ideal S} {x t : σ → S} (h : ∀ i, x i - t i ∈ I) :
    aeval x p - aeval t p ∈ I := by
  simpa only [aeval_def, eval₂_eq_eval_map] using eval_sub_eval_mem (map (algebraMap R S) p) h

/-- The values of a polynomial at points whose coordinates on `p.vars` agree modulo an ideal `I`
agree modulo `I`. -/
theorem eval_sub_eval_mem_of_vars {R : Type*} [CommRing R] (p : MvPolynomial σ R) {I : Ideal R}
    {x t : σ → R} (h : ∀ i ∈ p.vars, x i - t i ∈ I) : eval x p - eval t p ∈ I := by
  obtain ⟨q, hq⟩ := exists_rename_coe_vars_eq p
  rw [← hq, eval_rename, eval_rename]
  exact eval_sub_eval_mem q fun i ↦ h i i.property

/-- The values of a polynomial at points that agree modulo `d` agree modulo `d`. -/
theorem dvd_eval_sub_eval {R : Type*} [CommRing R] (p : MvPolynomial σ R) {d : R} {x t : σ → R}
    (h : ∀ i, d ∣ x i - t i) : d ∣ eval x p - eval t p := by
  rw [← Ideal.mem_span_singleton]
  exact eval_sub_eval_mem p fun i ↦ Ideal.mem_span_singleton.mpr (h i)

/-- Evaluation at a family `x` is surjective exactly when the `x i` generate the algebra. -/
theorem aeval_surjective_iff_adjoin_range_eq_top {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] {x : σ → A} :
    Function.Surjective (aeval (R := R) x) ↔ Algebra.adjoin R (Set.range x) = ⊤ := by
  rw [← AlgHom.range_eq_top, Algebra.adjoin_range_eq_range_aeval]

/-- If `φ : MvPolynomial B R →ₐ[R] MvPolynomial A R` is surjective and `(aeval b).comp φ = aeval c`,
then `c` and `b` generate the same `R`-subalgebra. -/
theorem adjoin_range_eq_of_aeval_comp_eq {R A B C : Type*} [CommSemiring R]
    [CommSemiring C] [Algebra R C] {b : A → C} {c : B → C}
    {φ : MvPolynomial B R →ₐ[R] MvPolynomial A R}
    (hcomp : (aeval b).comp φ = aeval c) (hφ : Function.Surjective φ) :
    Algebra.adjoin R (Set.range c) = Algebra.adjoin R (Set.range b) := by
  rw [Algebra.adjoin_range_eq_range_aeval, Algebra.adjoin_range_eq_range_aeval, ← hcomp,
    AlgHom.range_comp, (AlgHom.range_eq_top φ).2 hφ, Algebra.map_top]

/-- Composing a family with an algebra isomorphism `e` does not change whether evaluation at it is
bijective, since `aeval (e ∘ x) = e ∘ aeval x`. In particular `e` carries a family of polynomial
generators, algebraically independent and generating, to one. -/
theorem bijective_aeval_algEquiv_comp_iff {R A B : Type*} [CommSemiring R] [CommSemiring A]
    [CommSemiring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) {x : σ → A} :
    Function.Bijective (aeval (R := R) (e ∘ x)) ↔ Function.Bijective (aeval (R := R) x) := by
  have h : (aeval (R := R) (e ∘ x) : MvPolynomial σ R → B) = e ∘ aeval x :=
    funext fun p ↦ (comp_aeval_apply x (e : A →ₐ[R] B) p).symm
  rw [h, e.bijective.of_comp_iff']

/-- Reindexing a family along an equivalence `e` of index types does not change whether evaluation
at it is bijective, since `aeval (x ∘ e) = aeval x ∘ rename e`. In particular a reindexed family
of polynomial generators is again one. -/
theorem bijective_aeval_comp_equiv_iff {R A τ : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (e : τ ≃ σ) {x : σ → A} :
    Function.Bijective (aeval (R := R) (x ∘ e)) ↔ Function.Bijective (aeval (R := R) x) := by
  have h : (aeval (R := R) (x ∘ e) : MvPolynomial τ R → A) = aeval x ∘ renameEquiv R e :=
    funext fun p ↦ (aeval_rename _ _ p).symm
  rw [h, Function.Bijective.of_comp_iff _ (renameEquiv R e).bijective]

private theorem exists_pos_eval_eq_mul_eval_div_of_forall {α β K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {u : Set (β → K)} {N D : α → MvPolynomial β K}
    (hD : ∀ x ∈ u, ∀ a, eval x (D a) ≠ 0) (p : MvPolynomial α K) :
    ∃ A B : MvPolynomial β K, ∀ x ∈ u,
      0 < eval x B ∧ eval x A = eval x B * eval (fun a ↦ eval x (N a) / eval x (D a)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 1, fun _ _ ↦ ⟨by simp, by simp⟩⟩
  | add p q ihp ihq =>
    obtain ⟨A₁, B₁, h₁⟩ := ihp; obtain ⟨A₂, B₂, h₂⟩ := ihq
    refine ⟨A₁ * B₂ + A₂ * B₁, B₁ * B₂, fun x hx ↦ ?_⟩
    obtain ⟨hB₁, hA₁⟩ := h₁ x hx; obtain ⟨hB₂, hA₂⟩ := h₂ x hx
    exact ⟨by simp [mul_pos hB₁ hB₂], by simp only [map_add, map_mul, hA₁, hA₂]; ring⟩
  | mul_X p a ihp =>
    obtain ⟨A₁, B₁, h₁⟩ := ihp
    refine ⟨A₁ * (N a * D a), B₁ * (D a * D a), fun x hx ↦ ?_⟩
    obtain ⟨hB₁, hA₁⟩ := h₁ x hx
    have hDa : eval x (D a) ≠ 0 := hD x hx a
    have hmul : eval x (N a) * eval x (D a) =
        eval x (D a) * eval x (D a) * (eval x (N a) / eval x (D a)) := by
      rw [mul_assoc, mul_div_cancel₀ _ hDa, mul_comm]
    refine ⟨by simp [mul_pos hB₁ (mul_self_pos.2 hDa)], ?_⟩
    simp only [map_mul, eval_X, hA₁]
    rw [hmul]
    ring

/-- **Clearing polynomial denominators by a strictly positive polynomial factor.** Over an ordered
field, if the denominators `D a` for variables `a ∈ p.vars` do not vanish on `u`, then there exist
polynomials `A` and `B` with `0 < B(x)` and `A(x) = B(x) * p(N(x) / D(x))` for all `x ∈ u`. -/
theorem exists_pos_eval_eq_mul_eval_div {α β K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {u : Set (β → K)} {N D : α → MvPolynomial β K}
    (p : MvPolynomial α K) (hD : ∀ x ∈ u, ∀ a ∈ p.vars, eval x (D a) ≠ 0) :
    ∃ A B : MvPolynomial β K, ∀ x ∈ u,
      0 < eval x B ∧ eval x A = eval x B * eval (fun a ↦ eval x (N a) / eval x (D a)) p := by
  classical
  let N' (a : α) : MvPolynomial β K := if a ∈ p.vars then N a else 0
  let D' (a : α) : MvPolynomial β K := if a ∈ p.vars then D a else 1
  have hD' : ∀ x ∈ u, ∀ a, eval x (D' a) ≠ 0 := fun x hx a ↦ by
    by_cases ha : a ∈ p.vars
    · simpa [D', ha] using hD x hx a ha
    · simp [D', ha]
  obtain ⟨A, B, hAB⟩ := exists_pos_eval_eq_mul_eval_div_of_forall hD' p
  refine ⟨A, B, fun x hx ↦ ?_⟩
  have heval : eval (fun a ↦ eval x (N' a) / eval x (D' a)) p =
      eval (fun a ↦ eval x (N a) / eval x (D a)) p :=
    eval₂Hom_congr' rfl (fun a ha _ ↦ by simp [N', D', ha]) rfl
  obtain ⟨hB, hEq⟩ := hAB x hx; exact ⟨hB, heval ▸ hEq⟩

/-- **Composition of polynomial-witnessed maps.** If `Φ : (τ → R) → R` is given by a multivariate
polynomial and every coordinate of `Ψ : (σ → R) → τ → R` is given by a multivariate polynomial,
then `fun w ↦ Φ (Ψ w)` is given by a multivariate polynomial. -/
theorem exists_eval_comp {σ τ R : Type*} [CommSemiring R] {Φ : (τ → R) → R}
    {Ψ : (σ → R) → τ → R}
    (hΦ : ∃ P : MvPolynomial τ R, ∀ y, Φ y = eval y P)
    (hΨ : ∀ k, ∃ Q : MvPolynomial σ R, ∀ w, Ψ w k = eval w Q) :
    ∃ P : MvPolynomial σ R, ∀ w, Φ (Ψ w) = eval w P := by
  choose Q hQ using hΨ
  obtain ⟨P, hP⟩ := hΦ
  refine ⟨aeval Q P, fun w ↦ ?_⟩
  rw [hP (Ψ w), ← aeval_eq_eval, ← aeval_eq_eval, comp_aeval_apply, aeval_eq_eval, aeval_eq_eval]
  exact congrArg (fun x ↦ eval x P) (funext fun k ↦ hQ k w)

section SpecializeExcept

variable {R S : Type*} [CommSemiring R] [CommSemiring S] (p : σ → Prop) [DecidablePred p]

/-- Keep the variables satisfying `p` and send the other variables and the coefficients into
`S` via `x`. -/
noncomputable def specializeExcept (x : MvPolynomial σ R →+* S) :
    MvPolynomial σ R →+* MvPolynomial σ S :=
  eval₂Hom (C.comp (x.comp C)) fun v ↦ if p v then X v else C (x (X v))

/-- Specialization sends a coefficient to its image under `x`. -/
@[simp]
theorem specializeExcept_C (x : MvPolynomial σ R →+* S) (c : R) :
    specializeExcept p x (C c) = C (x (C c)) := by
  simp [specializeExcept]

/-- Specialization keeps a variable satisfying `p` and evaluates the other variables. -/
@[simp]
theorem specializeExcept_X (x : MvPolynomial σ R →+* S) (v : σ) :
    specializeExcept p x (X v) = if p v then X v else C (x (X v)) := by
  simp [specializeExcept]

/-- Specializing a monomial retains its exponents at the variables satisfying `p`. The remaining
factor is evaluated by `x` and becomes the coefficient. -/
theorem specializeExcept_monomial (x : MvPolynomial σ R →+* S) (β : σ →₀ ℕ) (c : R) :
    specializeExcept p x (monomial β c) =
      monomial (β.filter p) (x (monomial (β.filter fun v ↦ ¬p v) c)) := by
  let f : σ → ℕ → MvPolynomial σ S := fun v d ↦ (if p v then X v else C (x (X v))) ^ d
  rw [specializeExcept, eval₂Hom_monomial]
  simp only [RingHom.comp_apply]
  rw [← Finsupp.prod_filter_mul_prod_filter_not p β f]
  have h_keep : (β.filter p).prod f = (β.filter p).prod fun v d ↦ (X v) ^ d := by
    apply Finset.prod_congr rfl
    intro v hv
    simp [f, (Finset.mem_filter.mp (Finsupp.support_filter p β ▸ hv)).2]
  have h_eval : (β.filter fun v ↦ ¬p v).prod f =
      C (x ((β.filter fun v ↦ ¬p v).prod fun v d ↦ (X v) ^ d)) := by
    simp only [Finsupp.prod, map_prod]
    apply Finset.prod_congr rfl
    intro v hv
    simp [f, (Finset.mem_filter.mp (Finsupp.support_filter (fun v ↦ ¬p v) β ▸ hv)).2]
  rw [h_keep, h_eval]
  simp only [monomial_eq, map_mul]
  ring

/-- Each exponent in the support of the specialization comes from a supported exponent of the
original polynomial by filtering its variables. -/
theorem exists_of_mem_support_specializeExcept
    {x : MvPolynomial σ R →+* S} {φ : MvPolynomial σ R} {α : σ →₀ ℕ}
    (hα : α ∈ (specializeExcept p x φ).support) :
    ∃ β ∈ φ.support, β.filter p = α := by
  classical
  rw [φ.as_sum, map_sum] at hα
  obtain ⟨β, hβ, hαβ⟩ := Finset.mem_biUnion.mp (support_sum hα)
  rw [specializeExcept_monomial] at hαβ
  exact ⟨β, hβ, (Finset.mem_singleton.mp (support_monomial_subset hαβ)).symm⟩

/-- Specialization along an injective map is injective. Evaluating the retained variables at
their images under `x` recovers `x` on the original polynomial. -/
theorem specializeExcept_injective {x : MvPolynomial σ R →+* S} (hx : Function.Injective x) :
    Function.Injective (specializeExcept p x) := by
  have h : (eval fun v ↦ x (X v)).comp (specializeExcept p x) = x := by
    rw [specializeExcept, comp_eval₂Hom]
    ext v
    · simp
    · by_cases hv : p v <;> simp [hv]
  intro f g hfg
  apply hx
  rw [← h, RingHom.comp_apply, RingHom.comp_apply, hfg]

end SpecializeExcept

end MvPolynomial
