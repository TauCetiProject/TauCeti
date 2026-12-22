/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Algebra.Polynomial.Degree.PrimeQuotient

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

If `m.comp l = X`, then `f ↦ (l.comp f).comp m` is the conjugation by `l`. It respects composition
and is injective, and over a domain it preserves the degree when `l.comp m = X`.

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
* `Polynomial.exists_comp_eq_X_of_natDegree_eq_one`: over a field, a polynomial of degree one has
  a two-sided compositional inverse of degree one.
* `Polynomial.comp_right_cancel`: over a domain, `p.comp h = q.comp h` with `h` nonconstant
  implies `p = q`.
* `Polynomial.natDegree_eq_of_comp_mul_eq`: if `ψ.comp T * B = ψ * B.comp T` with `T` of degree
  at least two and both `ψ` and `B` nonzero, then `ψ` and `B` have equal degrees.
* `Polynomial.conj_comp_conj`, `Polynomial.conj_comp_self`, `Polynomial.conj_injective`,
  `Polynomial.natDegree_conj`: conjugation by a polynomial with a compositional inverse.
* `Polynomial.exists_natDegree_eq_one_monic_comp`: over a field, a nonconstant polynomial becomes
  monic with value `0` at `0` after composition on the left with a polynomial of degree one;
  `Polynomial.Monic.comp_eq_self_of_natDegree_le_one` is the uniqueness of the result.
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

/-- **Degree comparison.** If `ψ(T) B = ψ B(T)` with `deg T ≥ 2`, `B ≠ 0` and `ψ ≠ 0`, then
`deg ψ = deg B`: the two sides have degrees `deg ψ · deg T + deg B` and `deg ψ + deg B · deg T`. -/
theorem natDegree_eq_of_comp_mul_eq {S : Type*} [Semiring S] [NoZeroDivisors S]
    {T B ψ : S[X]} (hT : 2 ≤ T.natDegree) (hB : B ≠ 0)
    (hψ : ψ ≠ 0) (h : ψ.comp T * B = ψ * B.comp T) : ψ.natDegree = B.natDegree := by
  have e := congrArg natDegree h
  have hc {p : S[X]} (hp : p ≠ 0) : p.comp T ≠ 0 := by
    intro h0
    have he := ((comp_eq_zero_iff.mp h0).resolve_left hp).2
    have := congrArg natDegree he
    rw [natDegree_C] at this
    omega
  rw [natDegree_mul (hc hψ) hB, natDegree_mul hψ (hc hB),
    natDegree_comp, natDegree_comp] at e
  rcases lt_trichotomy ψ.natDegree B.natDegree with hl | hl | hl
  · nlinarith
  · exact hl
  · nlinarith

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

section Conj

variable {S : Type*} [CommSemiring S] {l m : S[X]}

/-- Conjugation `f ↦ (l.comp f).comp m` by a polynomial `l` with `m.comp l = X` respects
composition. -/
theorem conj_comp_conj (hml : m.comp l = X) (f g : S[X]) :
    ((l.comp f).comp m).comp ((l.comp g).comp m) = (l.comp (f.comp g)).comp m := by
  simp only [comp_assoc]
  rw [← comp_assoc m l, hml, X_comp]

/-- If `m.comp l = X`, then the conjugate `(l.comp f).comp m` satisfies
`((l.comp f).comp m).comp l = l.comp f`. -/
theorem conj_comp_self (hml : m.comp l = X) (f : S[X]) :
    ((l.comp f).comp m).comp l = l.comp f := by
  rw [comp_assoc, hml, comp_X]

/-- Conjugation `f ↦ (l.comp f).comp m` by a polynomial `l` with `m.comp l = X` is injective. -/
theorem conj_injective (hml : m.comp l = X) :
    Function.Injective fun f : S[X] ↦ (l.comp f).comp m := fun f g h ↦ by
  have h' := congrArg (fun p ↦ m.comp (p.comp l)) h
  simpa only [conj_comp_self hml, ← comp_assoc, hml, X_comp] using h'

end Conj

/-- Over a domain, conjugation `f ↦ (l.comp f).comp m` by a polynomial `l` with `l.comp m = X`
preserves the degree. -/
theorem natDegree_conj {S : Type*} [Semiring S] [NoZeroDivisors S] {l m : S[X]}
    (hlm : l.comp m = X) (f : S[X]) :
    ((l.comp f).comp m).natDegree = f.natDegree := by
  nontriviality S
  have h := congrArg natDegree hlm
  rw [natDegree_comp, natDegree_X] at h
  rw [natDegree_comp, natDegree_comp, Nat.eq_one_of_mul_eq_one_right h,
    Nat.eq_one_of_mul_eq_one_left h, one_mul, mul_one]

end Polynomial
