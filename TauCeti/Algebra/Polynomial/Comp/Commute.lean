/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import TauCeti.Algebra.Polynomial.Decomposition
import TauCeti.Algebra.Polynomial.Degree.Comp

/-!
# Polynomials commuting under composition

Two polynomials `f` and `g` commute under composition if `g ∘ f = f ∘ g`. Over a domain, if `f` has
degree `n ≥ 2` and `n` is nonzero in the domain, a polynomial `g` commuting with `f` is determined
by its degree and its leading coefficient (`Polynomial.eq_of_comp_comm`), and the leading
coefficients satisfy `lc(g) ^ (n - 1) = lc(f) ^ (deg g - 1)`
(`Polynomial.leadingCoeff_pow_eq_of_comp_comm`). So at most `n - 1` polynomials of each positive
degree commute with `f`, and at most one if `n = 2`. The powers `ε X ^ k` with `ε ^ (n - 1) = 1` are
the nonconstant polynomials commuting with `X ^ n`.

The uniqueness compares degrees. If `g` and `g'` commute with `f` and have the same degree `k` and
the same leading coefficient, then `(g' - g) ∘ f = f ∘ g' - f ∘ g`. For `g ≠ g'` and
`d = deg (g' - g)`, the left side has degree `d n` and the right side has degree `(n - 1) k + d`, so
`d = k`, although the leading terms of `g` and `g'` cancel. The same comparison applies when `g'`
intertwines `f` with a polynomial `f'` that agrees with `f` in its two highest coefficients, and
then it also shows `f' = f` (`Polynomial.eq_and_eq_of_comp_eq_comp`).

The hypothesis on `n` is needed: over a field with `p` elements every polynomial commutes with
`X ^ p`.

## Main results

* `Polynomial.eq_and_eq_of_comp_eq_comp`: the uniqueness of solutions `(g, f')` of
  `g ∘ f = f' ∘ g` with given degree and leading coefficient of `g`, for `f'` near `f`.
* `Polynomial.eq_of_comp_comm`: a polynomial commuting with `f` is determined by its degree and
  leading coefficient.
* `Polynomial.eq_of_comp_comm_of_natDegree_eq_two`: at most one polynomial of each positive degree
  commutes with a given quadratic polynomial.
* `Polynomial.comp_X_pow_eq_iff`: the polynomials commuting with `X ^ n`.

## References

* T. J. Rivlin, *Chebyshev Polynomials*, 2nd ed., Wiley, 1990, Theorems 4.2 and 4.3, pp. 194–195,
  where the last two results are proved over `ℝ`.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] {f g : R[X]}

/-- If nonconstant polynomials `f` and `g` of degrees `n` and `k` commute under composition, their
leading coefficients satisfy `lc(g) ^ (n - 1) = lc(f) ^ (k - 1)`. -/
theorem leadingCoeff_pow_eq_of_comp_comm (h : g.comp f = f.comp g) (hf : f.natDegree ≠ 0)
    (hg : g.natDegree ≠ 0) :
    g.leadingCoeff ^ (f.natDegree - 1) = f.leadingCoeff ^ (g.natDegree - 1) := by
  have hlc (p : R[X]) (hp : p.natDegree ≠ 0) : p.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr fun h0 ↦ hp (by rw [h0, natDegree_zero])
  have key := congrArg leadingCoeff h
  rw [leadingCoeff_comp hf, leadingCoeff_comp hg, ← mul_pow_sub_one hf, ← mul_pow_sub_one hg,
    mul_left_comm] at key
  exact (mul_left_cancel₀ (hlc g hg) (mul_left_cancel₀ (hlc f hf) key)).symm

/-- Let `g ∘ f = f ∘ g` and `g' ∘ f = f' ∘ g'`, where `g` and `g'` have the same positive degree and
the same leading coefficient, and `f'` differs from `f` by a polynomial of degree less than
`deg f - 1`. If `deg f` is nonzero in the domain `R`, then `g' = g` and `f' = f`. -/
theorem eq_and_eq_of_comp_eq_comp {f' g' : R[X]} (hf : (f.natDegree : R) ≠ 0)
    (hf' : (f' - f).natDegree < f.natDegree - 1) (hg : g.natDegree ≠ 0)
    (hdeg : g'.natDegree = g.natDegree) (hlc : g'.leadingCoeff = g.leadingCoeff)
    (h : g.comp f = f.comp g) (h' : g'.comp f = f'.comp g') : g' = g ∧ f' = f := by
  have hgg : g' = g := by
    by_contra hne
    have hlow : (g' - g).natDegree < g.natDegree := by
      have hg0 : g ≠ 0 := fun h0 ↦ hg (by rw [h0, natDegree_zero])
      have hg0' : g' ≠ 0 := fun h0 ↦ hg (by rw [← hdeg, h0, natDegree_zero])
      refine natDegree_lt_natDegree (sub_ne_zero.mpr hne) (degree_sub_lt_right ?_ hg0 hlc)
      rw [degree_eq_natDegree hg0', degree_eq_natDegree hg0, hdeg]
    have hexp : (g' - g).comp f = (f' - f).comp g' + (f.comp g' - f.comp g) := by
      rw [sub_comp, sub_comp, h, h']
      ring
    have hd := congrArg natDegree hexp
    have hsmall : ((f' - f).comp g').natDegree < (f.comp g' - f.comp g).natDegree := by
      rw [natDegree_comp, natDegree_comp_sub_comp hf hdeg hlc hne, hdeg]
      exact Nat.lt_add_right _ (Nat.mul_lt_mul_of_pos_right hf' (Nat.pos_of_ne_zero hg))
    rw [natDegree_add_eq_right_of_natDegree_lt hsmall, natDegree_comp,
      natDegree_comp_sub_comp hf hdeg hlc hne, hdeg] at hd
    obtain ⟨m, hm⟩ : ∃ m, f.natDegree = m + 1 := ⟨f.natDegree - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, mul_add_one, mul_comm] at hd
    exact hlow.ne (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel hd))
  refine ⟨hgg, ?_⟩
  subst hgg
  exact comp_right_cancel (h'.symm.trans h) (Nat.pos_of_ne_zero hg)

/-- Over a domain, let `f` have degree at least `2`, nonzero in the domain. Two polynomials of the
same positive degree and the same leading coefficient that commute with `f` under composition are
equal. -/
theorem eq_of_comp_comm {p q : R[X]} (hf : 2 ≤ f.natDegree) (hf' : (f.natDegree : R) ≠ 0)
    (hp : p.natDegree ≠ 0) (hdeg : p.natDegree = q.natDegree)
    (hlc : p.leadingCoeff = q.leadingCoeff) (hpf : p.comp f = f.comp p)
    (hqf : q.comp f = f.comp q) : p = q :=
  (eq_and_eq_of_comp_eq_comp hf' (by rw [sub_self, natDegree_zero]; omega) (hdeg ▸ hp) hdeg hlc
    hqf hpf).1

/-- **Polynomials commuting with a quadratic.** Over a domain in which `2 ≠ 0`, at most one
polynomial of each positive degree commutes with a given quadratic polynomial. In characteristic `2`
this fails: over the field with two elements every polynomial commutes with `X ^ 2`. -/
theorem eq_of_comp_comm_of_natDegree_eq_two (h2 : (2 : R) ≠ 0) {s p q : R[X]}
    (hs : s.natDegree = 2) (hpq : p.natDegree = q.natDegree) (hp : p.natDegree ≠ 0)
    (hps : p.comp s = s.comp p) (hqs : q.comp s = s.comp q) : p = q := by
  refine eq_of_comp_comm hs.ge (by rwa [hs, Nat.cast_ofNat]) hp hpq ?_ hps hqs
  have hp' := leadingCoeff_pow_eq_of_comp_comm hps (by omega) hp
  have hq' := leadingCoeff_pow_eq_of_comp_comm hqs (by omega) (hpq ▸ hp)
  rw [hs, Nat.add_one_sub_one, pow_one] at hp' hq'
  rw [hp', hq', hpq]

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

end Polynomial
