/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Algebra.Polynomial.Degree.PrimeQuotient
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta

/-!
# Right cancellation and compositional inverses

Over a domain, the degree of a composition is the product of the degrees
(`Polynomial.natDegree_comp`), so two polynomials with `p.comp q = X` both have degree one. Over
a reduced commutative ring the same conclusion holds for the degree bound: modulo every prime
ideal the composition identity persists in a polynomial domain, so every coefficient of degree
at least two of `p` or `q` lies in every prime ideal, hence is nilpotent
(`Polynomial.isNilpotent_coeff_of_forall_natDegree_map_mk_le`) and thus zero.

Reducedness cannot be dropped: over `ℤ[ε]/(ε²)` the polynomials `X + ε X²` and `X - ε X²` are
inverse to each other under composition.

Conversely, over a field every polynomial of degree one has a two-sided compositional inverse.
Over a domain, composition on the right with a nonconstant polynomial is injective; both facts
are used to move linear changes of variable across decompositions `f = g.comp h`.

An `R`-algebra endomorphism `φ` of `R[X]` is substitution of `φ X` (Mathlib's
`Polynomial.eval_unique`), so composition of endomorphisms is composition of their values at `X`.
Hence over a domain the degree of the value at `X` is multiplicative, and over a reduced ring every
automorphism of `R[X]` sends `X` to `a X + b` with `a` a unit, since its value at `X` has a
compositional inverse.

## Main results

* `Polynomial.natDegree_map_mk_eq_one_of_comp_eq_X`: over any commutative ring, `p.comp q = X`
  forces both `p` and `q` to have degree one modulo every prime ideal.
* `Polynomial.isNilpotent_coeff_of_comp_eq_X`: over any commutative ring, the coefficients of
  degree at least two of `p` and `q` are nilpotent.
* `Polynomial.natDegree_le_one_of_comp_eq_X_left`: over a reduced ring, `p.comp q = X` forces
  `p.natDegree ≤ 1`.
* `Polynomial.natDegree_le_one_of_comp_eq_X_right`: under the same hypothesis, `q.natDegree ≤ 1`.
* `AlgHom.natDegree_comp_apply_X`: over a domain, the values at `X` of endomorphisms of `R[X]`
  multiply degrees under composition.
* `AlgEquiv.exists_apply_X_eq_C_mul_X_add_C`: over a reduced ring every `R`-algebra automorphism
  of `R[X]` is `X ↦ a X + b` with `a` a unit.
* `Polynomial.natDegree_map_ringEquivClass`: a ring isomorphism between polynomial rings over fields
  preserves degrees, even when it is not linear over the coefficients.
* `Polynomial.exists_comp_eq_X_of_natDegree_eq_one`: over a field, a polynomial of degree one has
  a two-sided compositional inverse of degree one.
* `Polynomial.exists_eq_C_mul_X_add_C_of_natDegree_eq_one`: over a field, a polynomial of degree
  one is a translation followed by a scaling, `k (X + b)`.
* `Polynomial.comp_right_cancel`: over a domain, `p.comp h = q.comp h` with `h` nonconstant
  implies `p = q`.
* `Polynomial.natDegree_dvd_natDegree_comp`: over a semiring without zero divisors, the degree of
  `p.comp q` is a multiple of the degree of `q`.
* `Polynomial.exists_natDegree_comp_eq_leadingCoeff_comp_eq`: conversely, over a division ring every
  multiple of the degree of a nonconstant `q`, with every nonzero leading coefficient, occurs for
  some `p.comp q`.
* `Polynomial.Monic.natDegree_comp`, `Polynomial.Monic.leadingCoeff_comp`,
  `Polynomial.Monic.comp_eq_zero_iff`: over any semiring, composition on the right with a monic
  polynomial multiplies degrees and, in positive degree, keeps the leading coefficient, so
  `P(q) = 0` only for `P = 0`.
* `Polynomial.exists_natDegree_eq_one_monic_comp`: over a field, a nonconstant polynomial becomes
  monic with value `0` at `0` after composition on the left with a polynomial of degree one;
  `Polynomial.Monic.comp_eq_self_of_natDegree_le_one` is the uniqueness of the result.
* `Polynomial.exists_comp_eq_X_sq_add_C_comp`: a linear polynomial `l` with
  `l ∘ s = (X ^ 2 + c) ∘ l`, for a quadratic polynomial `s` whose linear coefficient is divisible
  by `2`.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- Modulo a prime ideal, both factors of a compositional identity `p.comp q = X` have degree
one. This holds over any commutative ring, reduced or not. -/
theorem natDegree_map_mk_eq_one_of_comp_eq_X {p q : R[X]} (h : p.comp q = X)
    (P : Ideal R) [P.IsPrime] :
    (p.map (Ideal.Quotient.mk P)).natDegree = 1 ∧ (q.map (Ideal.Quotient.mk P)).natDegree = 1 := by
  have hmap : (p.map (Ideal.Quotient.mk P)).comp (q.map (Ideal.Quotient.mk P)) = X := by
    rw [← map_comp, h, map_X]
  have hdeg := congrArg natDegree hmap
  rw [natDegree_comp, natDegree_X] at hdeg
  exact ⟨Nat.eq_one_of_mul_eq_one_right hdeg, Nat.eq_one_of_mul_eq_one_left hdeg⟩

/-- Over any commutative ring, if `p.comp q = X` then the coefficients of degree at least two of
both `p` and `q` are nilpotent. In particular a nonnilpotent coefficient of degree at least two
rules out a compositional inverse on either side. -/
theorem isNilpotent_coeff_of_comp_eq_X {p q : R[X]} (h : p.comp q = X) {n : ℕ} (hn : 1 < n) :
    IsNilpotent (p.coeff n) ∧ IsNilpotent (q.coeff n) :=
  ⟨isNilpotent_coeff_of_forall_natDegree_map_mk_le
      (fun P _ => (natDegree_map_mk_eq_one_of_comp_eq_X h P).1.le) hn,
    isNilpotent_coeff_of_forall_natDegree_map_mk_le
      (fun P _ => (natDegree_map_mk_eq_one_of_comp_eq_X h P).2.le) hn⟩

/-- Over a reduced commutative ring, a polynomial `p` with a right compositional inverse, that
is `p.comp q = X`, has degree at most one. Without reducedness this fails: over `ℤ[ε]/(ε²)`,
`(X + ε X²).comp (X - ε X²) = X`. -/
theorem natDegree_le_one_of_comp_eq_X_left [IsReduced R] {p q : R[X]} (h : p.comp q = X) :
    p.natDegree ≤ 1 :=
  natDegree_le_iff_coeff_eq_zero.2 fun _ hn =>
    IsReduced.eq_zero _ (isNilpotent_coeff_of_comp_eq_X h (by exact_mod_cast hn)).1

/-- Over a reduced commutative ring, a polynomial `q` with a left compositional inverse, that is
`p.comp q = X`, has degree at most one. -/
theorem natDegree_le_one_of_comp_eq_X_right [IsReduced R] {p q : R[X]} (h : p.comp q = X) :
    q.natDegree ≤ 1 :=
  natDegree_le_iff_coeff_eq_zero.2 fun _ hn =>
    IsReduced.eq_zero _ (isNilpotent_coeff_of_comp_eq_X h (by exact_mod_cast hn)).2

/-- Over a domain, composition on the right with a nonconstant polynomial is injective. The
hypotheses are needed: over `ZMod 4`, `(2 * X).comp (2 * X) = 0 = (0 : (ZMod 4)[X]).comp (2 * X)`,
and `X.comp 3 = 3 = (3 : ℚ[X]).comp 3`. -/
theorem comp_left_injective [NoZeroDivisors R] {h : R[X]} (hh : 0 < h.natDegree) :
    Function.Injective fun p : R[X] ↦ p.comp h := by
  intro p q hpq
  have key : (p - q).comp h = 0 := by rw [sub_comp]; exact sub_eq_zero.mpr hpq
  rcases comp_eq_zero_iff.mp key with h0 | h0
  · exact sub_eq_zero.mp h0
  · rw [h0.2, natDegree_C] at hh
    exact absurd hh (lt_irrefl 0)

/-- **Right cancellation**: over a domain, `p.comp h = q.comp h` with `h` nonconstant implies
`p = q`. -/
theorem comp_right_cancel [NoZeroDivisors R] {p q h : R[X]} (hpq : p.comp h = q.comp h)
    (hh : 0 < h.natDegree) : p = q :=
  comp_left_injective hh hpq

/-- Over a semiring without zero divisors, the degree of a composite is a multiple of the degree of
its inner factor. -/
theorem natDegree_dvd_natDegree_comp {S : Type*} [Semiring S] [NoZeroDivisors S] (p q : S[X]) :
    q.natDegree ∣ (p.comp q).natDegree := by
  simp [natDegree_comp]

/-- Over a division ring, every multiple `k` of the degree of a nonconstant polynomial `q` and every
nonzero `a` are the degree and the leading coefficient of a composite `p.comp q`. Conversely, the
degree of a composite is such a multiple, by `Polynomial.natDegree_dvd_natDegree_comp`. -/
theorem exists_natDegree_comp_eq_leadingCoeff_comp_eq {K : Type*} [DivisionRing K] {q : K[X]}
    (hq : q.natDegree ≠ 0) {k : ℕ} (hk : q.natDegree ∣ k) {a : K} (ha : a ≠ 0) :
    ∃ p : K[X], (p.comp q).natDegree = k ∧ (p.comp q).leadingCoeff = a := by
  obtain ⟨j, rfl⟩ := hk
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun h ↦ hq (by simp [h])
  have hc : a / q.leadingCoeff ^ j ≠ 0 := div_ne_zero ha (pow_ne_zero _ hlc)
  refine ⟨C (a / q.leadingCoeff ^ j) * X ^ j, ?_, ?_⟩
  · rw [natDegree_comp, natDegree_C_mul_X_pow _ _ hc, mul_comm]
  · rw [leadingCoeff_comp hq, leadingCoeff_C_mul_X_pow, natDegree_C_mul_X_pow _ _ hc,
      div_mul_cancel₀ _ (pow_ne_zero _ hlc)]

/-- Composition with a monic polynomial multiplies degrees. Unlike `Polynomial.natDegree_comp`,
no assumption on zero divisors of `S` is needed. -/
theorem Monic.natDegree_comp {S : Type*} [Semiring S] {q : S[X]} (hq : q.Monic) (P : S[X]) :
    (P.comp q).natDegree = P.natDegree * q.natDegree := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  exact natDegree_comp_eq_of_mul_ne_zero (by simpa [hq.leadingCoeff] using hP)

/-- Composition with a monic polynomial of positive degree keeps the leading coefficient. -/
theorem Monic.leadingCoeff_comp {S : Type*} [Semiring S] {q : S[X]} (hq : q.Monic)
    (hdeg : q.natDegree ≠ 0) (P : S[X]) : (P.comp q).leadingCoeff = P.leadingCoeff := by
  rw [Polynomial.leadingCoeff, hq.natDegree_comp, coeff_comp_degree_mul_degree hdeg,
    hq.leadingCoeff, one_pow, mul_one]

/-- For a monic polynomial `q` of positive degree, `P(q) = 0` only for `P = 0`. -/
theorem Monic.comp_eq_zero_iff {S : Type*} [Semiring S] {q : S[X]} (hq : q.Monic)
    (hdeg : q.natDegree ≠ 0) {P : S[X]} : P.comp q = 0 ↔ P = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hP
  have := hq.leadingCoeff_comp hdeg P
  rw [h, leadingCoeff_zero, eq_comm, leadingCoeff_eq_zero] at this
  exact hP this

/-- Over a field, a polynomial of degree one has a two-sided inverse under composition, itself
of degree one. -/
theorem exists_comp_eq_X_of_natDegree_eq_one {K : Type*} [Field K] {l : K[X]}
    (hl : l.natDegree = 1) : ∃ l' : K[X], l'.natDegree = 1 ∧ l.comp l' = X ∧ l'.comp l = X := by
  obtain ⟨a, ha, b, rfl⟩ := natDegree_eq_one.mp hl
  have h₁ : (C a * X + C b).comp (C a⁻¹ * (X - C b)) = X := by
    simp [← mul_assoc, ← C_mul, ha]
  have h₂ : (C a⁻¹ * (X - C b)).comp (C a * X + C b) = X := by
    simp [← mul_assoc, ← C_mul, ha]
  refine ⟨_, ?_, h₁, h₂⟩
  have hdeg := congrArg natDegree h₂
  rwa [natDegree_comp, hl, mul_one, natDegree_X] at hdeg

/-- Over a field, a polynomial of degree one is `k (X + b)` with `k ≠ 0`, a translation followed by
a scaling. -/
theorem exists_eq_C_mul_X_add_C_of_natDegree_eq_one {K : Type*} [Field K] {l : K[X]}
    (hl : l.natDegree = 1) : ∃ k ≠ 0, ∃ b, l = C k * (X + C b) := by
  obtain ⟨k, hk, c, rfl⟩ := natDegree_eq_one.mp hl
  exact ⟨k, hk, c / k, by rw [mul_add, ← C_mul, ← mul_div_assoc, mul_div_cancel_left₀ _ hk]⟩

/-- Over a domain, the degree of the value at `X` is multiplicative under composition of
`R`-algebra endomorphisms of `R[X]`. -/
theorem _root_.AlgHom.natDegree_comp_apply_X {S : Type*} [CommSemiring S] [NoZeroDivisors S]
    (φ ψ : S[X] →ₐ[S] S[X]) :
    ((φ.comp ψ) X).natDegree = (φ X).natDegree * (ψ X).natDegree := by
  rw [AlgHom.comp_apply, eval_unique φ, ← aeval_def, ← comp_eq_aeval, natDegree_comp, mul_comm]

/-- **Automorphisms of the polynomial ring in one variable.** Over a reduced commutative ring,
every `R`-algebra automorphism of `R[X]` sends `X` to `a X + b` with `a` a unit. Reducedness is
needed: over `ℤ[ε]/(ε²)` the substitution `X ↦ X + ε X²` is an automorphism, with inverse
`X ↦ X - ε X²`. -/
theorem _root_.AlgEquiv.exists_apply_X_eq_C_mul_X_add_C [IsReduced R] (e : R[X] ≃ₐ[R] R[X]) :
    ∃ (a : Rˣ) (b : R), e X = C (a : R) * X + C b := by
  have h₁ : (e.symm X).comp (e X) = X := by
    simpa [comp_eq_aeval, aeval_def] using (eval_unique (e : R[X] →ₐ[R] R[X]) (e.symm X)).symm
  have he := eq_X_add_C_of_natDegree_le_one (natDegree_le_one_of_comp_eq_X_right h₁)
  rw [eq_X_add_C_of_natDegree_le_one (natDegree_le_one_of_comp_eq_X_left h₁), he] at h₁
  have hunit : (e.symm X).coeff 1 * (e X).coeff 1 = 1 := by
    simpa [mul_add, coeff_C] using congrArg (fun q ↦ q.coeff 1) h₁
  exact ⟨(IsUnit.of_mul_eq_one_right _ hunit).unit, (e X).coeff 0, he⟩

/-- A ring isomorphism between polynomial rings over fields preserves degrees. It need not be linear
over the coefficients. Over a domain this fails: exchanging the two variables of `ℚ[Y][X]` does not
preserve the degree in `X`. -/
@[simp]
theorem natDegree_map_ringEquivClass {K L F : Type*} [Field K] [Field L] [EquivLike F K[X] L[X]]
    [RingEquivClass F K[X] L[X]] (φ : F) (p : K[X]) : (φ p).natDegree = p.natDegree := by
  -- The constants are the units together with `0`, so `φ` carries them to constants.
  let σ : K →+* L := constantCoeff.comp ((φ : K[X] →+* L[X]).comp C)
  have hσ (c : K) : φ (C c) = C (σ c) := by
    refine eq_C_of_natDegree_eq_zero ?_
    obtain rfl | hc := eq_or_ne c 0
    · simp
    · exact natDegree_eq_zero_of_isUnit ((isUnit_C.2 hc.isUnit).map φ)
  have key (p : K[X]) : (φ p).natDegree = p.natDegree * (φ X).natDegree := by
    have h : φ p = (p.map σ).comp (φ X) := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp [hp, hq]
      | monomial n a => simp [← C_mul_X_pow_eq_monomial, hσ]
    rw [h, natDegree_comp, natDegree_map]
  -- The factor `(φ X).natDegree` divides the degree of `φ (φ⁻¹ X) = X`, so it is one.
  have h := key (EquivLike.inv φ X)
  rw [EquivLike.apply_inv_apply, natDegree_X] at h
  rw [key, Nat.eq_one_of_mul_eq_one_left h.symm, mul_one]

/-- Every nonconstant polynomial over a field becomes monic with value `0` at `0` after
composition on the left with a suitable polynomial of degree one. -/
theorem exists_natDegree_eq_one_monic_comp {F : Type*} [Field F] {h : F[X]}
    (hh : h.natDegree ≠ 0) :
    ∃ l : F[X], l.natDegree = 1 ∧ (l.comp h).Monic ∧ (l.comp h).coeff 0 = 0 := by
  have hlc : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun h0 ↦ hh (by simp [h0])
  have hl : (C h.leadingCoeff⁻¹ * (X - C (h.coeff 0))).natDegree = 1 := by
    rw [natDegree_C_mul (inv_ne_zero hlc), natDegree_X_sub_C]
  refine ⟨_, hl, ?_, by simp [coeff_zero_eq_eval_zero]⟩
  rw [Monic, leadingCoeff_comp hh, hl]
  simp [hlc]

/-- If a monic polynomial `h` with `h(0) = 0` and its composite `l.comp h` with a polynomial `l` of
degree at most one are both monic and vanish at `0`, then `l.comp h = h`. -/
theorem Monic.comp_eq_self_of_natDegree_le_one {S : Type*} [Semiring S] {h l : S[X]}
    (hh : h.Monic) (hlh : (l.comp h).Monic) (h0 : h.coeff 0 = 0) (hlh0 : (l.comp h).coeff 0 = 0)
    (hl : l.natDegree ≤ 1) : l.comp h = h := by
  obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hl
  have hb : b = 0 := by simpa [h0] using hlh0
  have hlh' : C a * h = (C a * X + C b).comp h := by simp [hb]
  rw [← hlh'] at hlh ⊢
  rw [Monic, leadingCoeff_mul_monic hh, leadingCoeff_C] at hlh
  rw [hlh, C_1, one_mul]

/-- **The normal form `X ^ 2 + c` of a quadratic polynomial.** Over a commutative ring, let `s` be a
quadratic polynomial whose linear coefficient is divisible by `2`; this holds for every `s` if `2`
is a unit. Then a polynomial `l` of degree one satisfies `l ∘ s = (X ^ 2 + c) ∘ l` for some `c`.
Over a field `l` has a compositional inverse, so `s` is conjugate to `X ^ 2 + c`. -/
theorem exists_comp_eq_X_sq_add_C_comp {s : R[X]} (hs : s.natDegree = 2) (h2 : 2 ∣ s.coeff 1) :
    ∃ (l : R[X]) (c : R), l.natDegree = 1 ∧ l.comp s = (X ^ 2 + C c).comp l := by
  have ha : s.coeff 2 ≠ 0 := by
    rw [← hs, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr fun h0 ↦ by simp [h0] at hs
  obtain ⟨b, hb⟩ := h2
  have hexp : s = C (s.coeff 2) * X ^ 2 + C (2 * b) * X + C (s.coeff 0) := by
    rw [← hb]
    exact eq_quadratic_of_degree_le_two (natDegree_le_iff_degree_le.mp hs.le)
  refine ⟨C (s.coeff 2) * X + C b, s.coeff 2 * s.coeff 0 + b - b ^ 2,
    natDegree_linear ha, ?_⟩
  generalize s.coeff 2 = a, s.coeff 0 = e at hexp
  subst hexp
  simp only [add_comp, sub_comp, pow_comp, mul_comp, C_comp, X_comp, map_add, map_sub, map_mul,
    map_pow, map_ofNat]
  ring

end Polynomial
