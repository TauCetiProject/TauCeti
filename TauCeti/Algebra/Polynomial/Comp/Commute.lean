/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Algebra.Polynomial.Decomposition.Basic
import TauCeti.Algebra.Polynomial.Degree.Comp
import TauCeti.Algebra.Polynomial.Taylor

/-!
# Polynomials commuting under composition

Two polynomials `f` and `g` commute under composition if `g ∘ f = f ∘ g`. Over a domain, if `f` has
degree `n ≥ 2` and `n` is nonzero in the domain, a nonconstant polynomial `g` commuting with `f` is
determined by its degree and its leading coefficient (`Polynomial.eq_of_comp_comm`), and the leading
coefficients satisfy `lc(g) ^ (n - 1) = lc(f) ^ (deg g - 1)`
(`Polynomial.leadingCoeff_pow_eq_of_comp_comm`). So at most `n - 1` polynomials of each positive
degree commute with `f`, and at most one if `n = 2`. The powers `ε X ^ k` with `ε ^ (n - 1) = 1` are
the nonconstant polynomials commuting with `X ^ n`.

The uniqueness compares degrees. If `g` and `g'` commute with `f` and have the same degree `k ≥ 1`
and the same leading coefficient, then `(g' - g) ∘ f = f ∘ g' - f ∘ g`. For `g ≠ g'` and
`d = deg (g' - g)`, the left side has degree `d n` and the right side has degree `(n - 1) k + d`, so
`d = k`, although the leading terms of `g` and `g'` cancel. The same comparison applies when `g`
intertwines `f` with a polynomial `h`, that is `g ∘ f = h ∘ g`, and `g'` intertwines `f` with a
polynomial `h'` that agrees with `h` in its two highest coefficients, and then it also shows
`h' = h` (`Polynomial.eq_and_eq_of_comp_eq_comp`).

The hypothesis on `n` is needed: over a field with `p` elements every polynomial commutes with
`X ^ p`.

## Main results

* `Polynomial.natDegree_eq_of_comp_eq_comp`, `Polynomial.leadingCoeff_mul_pow_eq_of_comp_eq_comp`:
  if `g ∘ f = h ∘ g` with `g` nonconstant, then `deg f = deg h`, and if `f` is also nonconstant,
  then `lc(h) * lc(g) ^ (deg f - 1) = lc(f) ^ deg g`.
* `Polynomial.eq_and_eq_of_comp_eq_comp`: the uniqueness of solutions `(g, h)` of
  `g ∘ f = h ∘ g` with given positive degree and given leading coefficient of `g` and given two
  highest coefficients of `h`.
* `Polynomial.eq_of_comp_comm`: a nonconstant polynomial commuting with `f` is determined by its
  degree and leading coefficient.
* `Polynomial.eq_of_comp_eq_comp_of_natDegree_eq_two`: for a quadratic polynomial `s`, at most one
  polynomial `p` of each positive degree satisfies `p ∘ s = t ∘ p`.
* `Polynomial.eq_of_comp_comm_of_natDegree_eq_two`: at most one polynomial of each positive degree
  commutes with a given quadratic polynomial.
* `Polynomial.comp_X_pow_eq_iff`: the nonconstant polynomials commuting with `X ^ n`.
* `Polynomial.natDegree_eq_one_of_comp_X_add_C_eq`: a polynomial that commutes with a nontrivial
  translation, of degree nonzero in the ring, has degree one.

* `Polynomial.exists_eval_eq_self_of_comp_comm_of_natDegree_eq_one`: over an algebraically
  closed field, a polynomial of degree at least two and nonzero in the field shares a fixed
  point with each linear polynomial commuting with it.

## References

* T. J. Rivlin, *Chebyshev Polynomials*, 2nd ed., Wiley, 1990, Theorems 4.2 and 4.3, pp. 194–195,
  where `Polynomial.eq_of_comp_comm_of_natDegree_eq_two` and `Polynomial.comp_X_pow_eq_iff` are
  proved over `ℝ`.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] {f g : R[X]}

/-- If `g ∘ f = h ∘ g` for a nonconstant polynomial `g`, then `f` and `h` have the same degree. -/
theorem natDegree_eq_of_comp_eq_comp {S : Type*} [Semiring S] [NoZeroDivisors S] {f g h : S[X]}
    (hgf : g.comp f = h.comp g) (hg : g.natDegree ≠ 0) : f.natDegree = h.natDegree := by
  have hd := congrArg natDegree hgf
  rw [natDegree_comp, natDegree_comp, mul_comm] at hd
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hg) hd

/-- If `g ∘ f = h ∘ g` for nonconstant polynomials `f` and `g` of degrees `n` and `k`, the leading
coefficients satisfy `lc(h) * lc(g) ^ (n - 1) = lc(f) ^ k`. -/
theorem leadingCoeff_mul_pow_eq_of_comp_eq_comp {h : R[X]} (hgf : g.comp f = h.comp g)
    (hf : f.natDegree ≠ 0) (hg : g.natDegree ≠ 0) :
    h.leadingCoeff * g.leadingCoeff ^ (f.natDegree - 1) = f.leadingCoeff ^ g.natDegree := by
  have hlc : g.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr fun h0 ↦ hg (by rw [h0, natDegree_zero])
  have key := congrArg leadingCoeff hgf
  rw [leadingCoeff_comp hf, leadingCoeff_comp hg, ← natDegree_eq_of_comp_eq_comp hgf hg,
    ← mul_pow_sub_one hf, mul_left_comm] at key
  exact (mul_left_cancel₀ hlc key).symm

/-- If nonconstant polynomials `f` and `g` of degrees `n` and `k` commute under composition, their
leading coefficients satisfy `lc(g) ^ (n - 1) = lc(f) ^ (k - 1)`. -/
theorem leadingCoeff_pow_eq_of_comp_comm (h : g.comp f = f.comp g) (hf : f.natDegree ≠ 0)
    (hg : g.natDegree ≠ 0) :
    g.leadingCoeff ^ (f.natDegree - 1) = f.leadingCoeff ^ (g.natDegree - 1) := by
  have hlc : f.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr fun h0 ↦ hf (by rw [h0, natDegree_zero])
  refine mul_left_cancel₀ hlc ?_
  rw [leadingCoeff_mul_pow_eq_of_comp_eq_comp h hf hg, mul_pow_sub_one hg]

/-- Let `g ∘ f = h ∘ g` and `g' ∘ f = h' ∘ g'`, where `g` and `g'` have the same positive degree and
the same leading coefficient, and `h'` differs from `h` by a polynomial of degree less than
`deg f - 1`. If `deg f` is nonzero in the domain `R`, then `g' = g` and `h' = h`. -/
theorem eq_and_eq_of_comp_eq_comp {g' h h' : R[X]} (hf : (f.natDegree : R) ≠ 0)
    (hh : (h' - h).natDegree < f.natDegree - 1) (hg : g.natDegree ≠ 0)
    (hdeg : g'.natDegree = g.natDegree) (hlc : g'.leadingCoeff = g.leadingCoeff)
    (hgf : g.comp f = h.comp g) (hgf' : g'.comp f = h'.comp g') : g' = g ∧ h' = h := by
  have hfh := natDegree_eq_of_comp_eq_comp hgf hg
  rw [hfh] at hf hh
  have hgg : g' = g := by
    by_contra hne
    have hlow : (g' - g).natDegree < g.natDegree := by
      have hg0 : g ≠ 0 := fun h0 ↦ hg (by rw [h0, natDegree_zero])
      have hg0' : g' ≠ 0 := fun h0 ↦ hg (by rw [← hdeg, h0, natDegree_zero])
      refine natDegree_lt_natDegree (sub_ne_zero.mpr hne) (degree_sub_lt_right ?_ hg0 hlc)
      rw [degree_eq_natDegree hg0', degree_eq_natDegree hg0, hdeg]
    have hexp : (g' - g).comp f = (h' - h).comp g' + (h.comp g' - h.comp g) := by
      rw [sub_comp, sub_comp, hgf, hgf']
      ring
    have hd := congrArg natDegree hexp
    have hsmall : ((h' - h).comp g').natDegree < (h.comp g' - h.comp g).natDegree := by
      rw [natDegree_comp, natDegree_comp_sub_comp hf hdeg hlc hne, hdeg]
      exact Nat.lt_add_right _ (Nat.mul_lt_mul_of_pos_right hh (Nat.pos_of_ne_zero hg))
    rw [natDegree_add_eq_right_of_natDegree_lt hsmall, natDegree_comp,
      natDegree_comp_sub_comp hf hdeg hlc hne, hdeg, hfh] at hd
    obtain ⟨m, hm⟩ : ∃ m, h.natDegree = m + 1 := ⟨h.natDegree - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, mul_add_one, mul_comm] at hd
    exact hlow.ne (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel hd))
  refine ⟨hgg, ?_⟩
  subst hgg
  exact comp_right_cancel (hgf'.symm.trans hgf) (Nat.pos_of_ne_zero hg)

/-- Over a domain, let `f` have degree at least `2`, nonzero in the domain. Two polynomials of the
same positive degree and the same leading coefficient that commute with `f` under composition are
equal. -/
theorem eq_of_comp_comm {p q : R[X]} (hf : 2 ≤ f.natDegree) (hf' : (f.natDegree : R) ≠ 0)
    (hp : p.natDegree ≠ 0) (hdeg : p.natDegree = q.natDegree)
    (hlc : p.leadingCoeff = q.leadingCoeff) (hpf : p.comp f = f.comp p)
    (hqf : q.comp f = f.comp q) : p = q :=
  (eq_and_eq_of_comp_eq_comp hf' (by rw [sub_self, natDegree_zero]; omega) (hdeg ▸ hp) hdeg hlc
    hqf hpf).1

/-- **Polynomials intertwining two quadratics.** Over a domain in which `2 ≠ 0`, let `s` be a
quadratic polynomial and `t` any polynomial. At most one polynomial `p` of each positive degree
satisfies `p ∘ s = t ∘ p`. -/
theorem eq_of_comp_eq_comp_of_natDegree_eq_two (h2 : (2 : R) ≠ 0) {s t p q : R[X]}
    (hs : s.natDegree = 2) (hpq : p.natDegree = q.natDegree) (hp : p.natDegree ≠ 0)
    (hps : p.comp s = t.comp p) (hqs : q.comp s = t.comp q) : p = q := by
  have ht : t.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun h0 ↦ by
    simpa [h0, hs] using natDegree_eq_of_comp_eq_comp hps hp
  -- The leading coefficient of `p` is determined by its degree and by `s` and `t`.
  have hlc (r : R[X]) (hr : r.natDegree ≠ 0) (hrs : r.comp s = t.comp r) :
      t.leadingCoeff * r.leadingCoeff = s.leadingCoeff ^ r.natDegree := by
    simpa [hs] using leadingCoeff_mul_pow_eq_of_comp_eq_comp hrs (by omega) hr
  refine (eq_and_eq_of_comp_eq_comp (by rwa [hs, Nat.cast_ofNat])
    (by rw [sub_self, natDegree_zero, hs]; omega) (hpq ▸ hp) hpq ?_ hqs hps).1
  refine mul_left_cancel₀ ht ?_
  rw [hlc p hp hps, hlc q (hpq ▸ hp) hqs, hpq]

/-- **Polynomials commuting with a quadratic.** Over a domain in which `2 ≠ 0`, at most one
polynomial of each positive degree commutes with a given quadratic polynomial. In characteristic `2`
this fails: over the field with two elements every polynomial commutes with `X ^ 2`. -/
theorem eq_of_comp_comm_of_natDegree_eq_two (h2 : (2 : R) ≠ 0) {s p q : R[X]}
    (hs : s.natDegree = 2) (hpq : p.natDegree = q.natDegree) (hp : p.natDegree ≠ 0)
    (hps : p.comp s = s.comp p) (hqs : q.comp s = s.comp q) : p = q :=
  eq_of_comp_eq_comp_of_natDegree_eq_two h2 hs hpq hp hps hqs

/-- **The commutant of `X ^ n`.** Over a domain in which `n ≠ 0`, for `n ≥ 2`, the polynomials of
degree `k ≥ 1` commuting with `X ^ n` are the `ε X ^ k` with `ε ^ (n - 1) = 1`. -/
theorem comp_X_pow_eq_iff {n k : ℕ} (hn : 2 ≤ n) (hn' : (n : R) ≠ 0) (hk : k ≠ 0)
    (hg : g.natDegree = k) :
    g.comp (X ^ n) = (X ^ n).comp g ↔ ∃ ε : R, ε ^ (n - 1) = 1 ∧ g = C ε * X ^ k := by
  have hcomm {ε : R} (hε : ε ^ (n - 1) = 1) :
      (C ε * X ^ k).comp (X ^ n) = (X ^ n).comp (C ε * X ^ k) := by
    have hε' : ε ^ n = ε := by rw [← mul_pow_sub_one (by omega) ε, hε, mul_one]
    simp only [mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow, hε', ← pow_mul, mul_comm]
  refine ⟨fun h ↦ ?_, fun ⟨ε, hε, hgε⟩ ↦ hgε ▸ hcomm hε⟩
  have hε : g.leadingCoeff ^ (n - 1) = 1 := by
    simpa using leadingCoeff_pow_eq_of_comp_comm h (by rw [natDegree_X_pow]; omega) (hg ▸ hk)
  have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun h0 ↦
    hk (by rw [← hg, h0, natDegree_zero])
  refine ⟨g.leadingCoeff, hε, eq_of_comp_comm (by rwa [natDegree_X_pow])
    (by rwa [natDegree_X_pow]) (hg ▸ hk) ?_ ?_ h (hcomm hε)⟩
  · rw [natDegree_C_mul_X_pow k _ hlc, hg]
  · rw [leadingCoeff_C_mul_X_pow]

/-- **Polynomials commuting with a translation.** Over a ring without zero divisors, let `f` commute
with the translation `X + b`, where `b ≠ 0`. If `deg f` is nonzero in the ring, then `f` has degree
one. The hypothesis on the degree is needed: over a field with `p` elements, `X ^ p` commutes with
every translation. -/
theorem natDegree_eq_one_of_comp_X_add_C_eq {S : Type*} [Ring S] [NoZeroDivisors S] {f : S[X]}
    {b : S} (hb : b ≠ 0) (hf : (f.natDegree : S) ≠ 0)
    (h : f.comp (X + C b) = (X + C b).comp f) : f.natDegree = 1 := by
  by_contra h1
  have h0 : f.natDegree ≠ 0 := fun h0 ↦ hf (by rw [h0, Nat.cast_zero])
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun hf0 ↦ h0 (by simp [hf0])
  -- Compare the coefficients of degree `deg f - 1 ≥ 1`.
  have hnext := congrArg nextCoeff h
  rw [← taylor_apply, nextCoeff_taylor, add_comp, X_comp, C_comp,
    nextCoeff_of_natDegree_pos (p := f + C b) (by rw [natDegree_add_C]; omega), natDegree_add_C,
    coeff_add, coeff_C_of_ne_zero (by omega), add_zero,
    ← nextCoeff_of_natDegree_pos (Nat.pos_of_ne_zero h0), add_eq_left] at hnext
  exact mul_ne_zero (mul_ne_zero hf hlc) hb hnext

/-- A polynomial `f` of degree at least two, nonzero in the algebraically closed field `K`, and a
linear polynomial `g` commuting with `f` have a common fixed point. -/
theorem exists_eval_eq_self_of_comp_comm_of_natDegree_eq_one {K : Type*} [Field K]
    [IsAlgClosed K] {f g : K[X]} (hf : 2 ≤ f.natDegree)
    (hf' : (f.natDegree : K) ≠ 0) (hg : g.natDegree = 1) (hfg : f.comp g = g.comp f) :
    ∃ z, g.eval z = z ∧ f.eval z = z := by
  obtain ⟨a, ha, b, rfl⟩ := natDegree_eq_one.mp hg
  by_cases ha1 : a = 1
  · -- `g` is a translation commuting with `f`, so it is `X`.
    subst ha1
    rw [C_1, one_mul] at hfg
    have hb : b = 0 := by
      by_contra hb
      exact absurd (natDegree_eq_one_of_comp_X_add_C_eq hb hf' hfg) (by omega)
    have hdeg : (f - X).natDegree = f.natDegree :=
      natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X]; omega)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (f - X)
      (fun h0 ↦ by have := natDegree_eq_zero_iff_degree_le_zero.mpr h0.le; omega)
    exact ⟨z, by simp [hb], by simpa [sub_eq_zero] using hz⟩
  · -- `g` has a unique fixed point `z`, and `f z` is a fixed point of `g`.
    have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
    obtain ⟨z, hz⟩ : ∃ z, z * (a - 1) = -b := ⟨_, div_mul_cancel₀ _ ha1'⟩
    have hgz : a * z + b = z := by linear_combination hz
    refine ⟨z, by simpa using hgz, mul_right_cancel₀ ha1' (?_ : _ = z * (a - 1))⟩
    have := congrArg (eval z) hfg
    simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, hgz] at this
    linear_combination -this - hz

end Polynomial
