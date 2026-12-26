/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Ring.Action.ConjAct

/-!
# Minimal polynomials of pure elements, nilpotent translates, quadratics and non-zero-divisors

This file collects reusable facts about minimal polynomials of elements with a power in the base
ring, of elements differing from a base field element by a nilpotent, of quadratic elements, and
of non-zero-divisors, the fact that a minimal polynomial over a field has a non-root in the
field, and the nilpotence of an element that a unit conjugates to a multiple of itself.

## Main results

* `TauCeti.Algebra.pow_eq_algebraMap_of_minpoly_eq_X_pow_sub_C` gives the relation `x ^ n = r`
  in an algebra over a commutative ring when the minimal polynomial of `x` is `X ^ n - C r`.
* `TauCeti.Algebra.minpoly_eq_X_pow_sub_C_of_pow_eq_of_natDegree_eq`: the minimal polynomial
  of an element `x` of an `F`-algebra with `x ^ n = r ∈ F` and minimal polynomial of degree `n`
  is `X ^ n - r`.
* `TauCeti.Algebra.exists_quadratic_relation_of_natDegree_minpoly_eq_two`: an element whose
  minimal polynomial has degree two satisfies a monic quadratic relation over the commutative
  base ring.
* `minpoly.coeff_zero_ne_zero_of_mem_nonZeroDivisors`: the minimal polynomial of an integral
  non-zero-divisor, in particular of an integral unit, has nonzero constant coefficient.
* `minpoly.ne_zero_of_mem_rootSet`: a root, in a domain that is a faithful algebra over the
  commutative base ring, of the minimal polynomial of a non-zero-divisor is nonzero.
* `minpoly.eq_X_sub_C_pow`: if `(x - a) ^ n = 0` but `(x - a) ^ (n - 1) ≠ 0` for some `a` in the
  base field, then the minimal polynomial of `x` is `(X - a) ^ n`.
* `minpoly.exists_eval_ne_zero`: the minimal polynomial of an integral element of a domain over a
  field does not vanish at every point of the field.
* `IsIntegral.isNilpotent_of_mul_eq_smul_mul`: an integral element `u` with `x * u = c • (u * x)`,
  for a unit `x` and a scalar `c` that is not a root of unity, is nilpotent.
-/

public section

open Polynomial nonZeroDivisors

namespace TauCeti.Algebra

/-- An element with minimal polynomial `X ^ n - C r` has `n`th power equal to the image of `r`
in the algebra. -/
theorem pow_eq_algebraMap_of_minpoly_eq_X_pow_sub_C {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {x : A} {n : ℕ} {r : R} (hmin : minpoly R x = X ^ n - C r) :
    x ^ n = algebraMap R A r := by
  apply sub_eq_zero.mp
  simpa only [hmin, map_sub, map_pow, aeval_X, aeval_C] using minpoly.aeval R x

/-- If `x ^ n = r` for some `r` in the base field and the minimal polynomial of `x` has degree
`n ≠ 0`, then this minimal polynomial is `X ^ n - r`.

Only the base `F` need be a field; `L` is an arbitrary `F`-algebra ring, so this also covers
elements of noncommutative algebras, such as `i` in a quaternion algebra. -/
theorem minpoly_eq_X_pow_sub_C_of_pow_eq_of_natDegree_eq {F L : Type*} [Field F] [Ring L]
    [Algebra F L] {x : L} {n : ℕ} {r : F} (hn : n ≠ 0)
    (hxn : x ^ n = algebraMap F L r) (hdegree : (minpoly F x).natDegree = n) :
    minpoly F x = X ^ n - C r := by
  have hxint : IsIntegral F x :=
    minpoly.ne_zero_iff.mp fun hzero ↦ hn <| by simpa [hzero, eq_comm] using hdegree
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hxint) (monic_X_pow_sub_C r hn)
    (minpoly.dvd F x (by simp [hxn])) ?_).symm
  rw [hdegree, natDegree_X_pow_sub_C]

/-- An element whose minimal polynomial has degree two satisfies a monic quadratic relation over
the base ring. -/
theorem exists_quadratic_relation_of_natDegree_minpoly_eq_two {K L : Type*} [CommRing K] [Ring L]
    [Algebra K L] {y : L} (hdeg : (minpoly K y).natDegree = 2) :
    ∃ b c : K, y ^ 2 + algebraMap K L b * y + algebraMap K L c = 0 := by
  cases subsingleton_or_nontrivial K
  · simp [natDegree_of_subsingleton] at hdeg
  have hyint : IsIntegral K y := by
    by_contra h
    simp [minpoly.eq_zero h] at hdeg
  obtain ⟨b, c, hpoly⟩ := isMonicOfDegree_two_iff.mp ⟨hdeg, minpoly.monic hyint⟩
  refine ⟨b, c, ?_⟩
  simpa [hpoly] using minpoly.aeval K y

end TauCeti.Algebra

/-- The minimal polynomial of an integral non-zero-divisor over a nontrivial commutative ring has
nonzero constant coefficient. Unlike `minpoly.coeff_zero_ne_zero`, neither the base ring nor the
algebra need be a domain; integral units are the main example. -/
theorem minpoly.coeff_zero_ne_zero_of_mem_nonZeroDivisors {A B : Type*} [CommRing A]
    [Nontrivial A] [Ring B] [Algebra A B] {x : B} (hx : IsIntegral A x) (hx₀ : x ∈ B⁰) :
    (minpoly A x).coeff 0 ≠ 0 := by
  intro h0
  have hm := minpoly.monic hx
  have h : divX (minpoly A x) * X = minpoly A x := by
    simpa [h0] using divX_mul_X_add (minpoly A x)
  have hq : (divX (minpoly A x)).Monic := monic_X.of_mul_monic_right (by rwa [h])
  have hX : Polynomial.aeval x (divX (minpoly A x)) = 0 :=
    (mem_nonZeroDivisors_iff.mp hx₀).2 _ <| by
      have hmx := minpoly.aeval A x
      rwa [← h, map_mul, aeval_X] at hmx
  exact (degree_divX_lt hm.ne_zero).not_ge (minpoly.min A x hq hX)

/-- A root, in a domain `L` that is a faithful `k`-algebra, of the minimal polynomial over a
commutative ring `k` of a non-zero-divisor `x` of a ring `A` is nonzero: the constant coefficient
of `minpoly k x` is nonzero. -/
theorem minpoly.ne_zero_of_mem_rootSet {k A L : Type*} [CommRing k] [Ring A] [Algebra k A]
    [CommRing L] [IsDomain L] [Algebra k L] [FaithfulSMul k L] {x : A}
    (hx0 : x ∈ nonZeroDivisors A) {w : L} (hw : w ∈ (minpoly k x).rootSet L) : w ≠ 0 := by
  have : Nontrivial k := (algebraMap k L).domain_nontrivial
  have hx : IsIntegral k x := minpoly.ne_zero_iff.1 (Polynomial.ne_zero_of_mem_rootSet hw)
  rintro rfl
  have h := Polynomial.aeval_eq_zero_of_mem_rootSet hw
  rw [← coeff_zero_eq_aeval_zero'] at h
  exact minpoly.coeff_zero_ne_zero_of_mem_nonZeroDivisors hx hx0
    ((FaithfulSMul.algebraMap_eq_zero_iff k L).1 h)

/-- If `(x - a) ^ n = 0` but `(x - a) ^ (n - 1) ≠ 0` for some `a` in the base field `K`, then the
minimal polynomial of `x` over `K` is `(X - a) ^ n`. For `a = 0` this is the minimal polynomial
`X ^ n` of a nilpotent element of nilpotency index `n`. -/
theorem minpoly.eq_X_sub_C_pow {K B : Type*} [Field K] [Ring B] [Algebra K B] {x : B} {a : K}
    {n : ℕ} (hn : (x - algebraMap K B a) ^ n = 0) (hn' : (x - algebraMap K B a) ^ (n - 1) ≠ 0) :
    minpoly K x = (X - C a) ^ n := by
  have hint : IsIntegral K x := ⟨(X - C a) ^ n, (monic_X_sub_C a).pow n, by simp [hn]⟩
  -- The minimal polynomial divides `(X - a) ^ n`, so it is `(X - a) ^ i` for some `i ≤ n`.
  obtain ⟨i, hi, hassoc⟩ := (dvd_prime_pow (prime_X_sub_C a) n).mp (minpoly.dvd K x (by simp [hn]))
  have heq : minpoly K x = (X - C a) ^ i :=
    eq_of_monic_of_associated (minpoly.monic hint) ((monic_X_sub_C a).pow i) hassoc
  -- If `i < n`, then `(x - a) ^ i = 0` would force `(x - a) ^ (n - 1) = 0`.
  obtain rfl | hlt := hi.eq_or_lt
  · exact heq
  · refine absurd (pow_eq_zero_of_le (Nat.le_sub_one_of_lt hlt) ?_) hn'
    simpa [heq] using minpoly.aeval K x

/-- The minimal polynomial of an integral element `x` of a domain over a field `K` does not vanish
at every point of `K`: it has at most one root in `K`, namely `x` if `x` lies in `K`. -/
theorem minpoly.exists_eval_ne_zero {K B : Type*} [Field K] [Ring B] [IsDomain B] [Algebra K B]
    {x : B} (hx : IsIntegral K x) : ∃ c : K, (minpoly K x).eval c ≠ 0 := by
  by_contra! h
  have hr (c : K) : algebraMap K B c = x := minpoly.root hx (h c)
  simpa using (hr 0).trans (hr 1).symm

/-- Let `x * u = c • (u * x)` in an algebra over a field, with `x` a unit, `u` integral and `c` not
a root of unity. Then `u` is nilpotent: its minimal polynomial `p` satisfies
`p (c X) = c ^ deg p • p`, hence is a power of `X`. The field may have any characteristic. -/
theorem IsIntegral.isNilpotent_of_mul_eq_smul_mul {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {x u : A} {c : K} (hu : IsIntegral K u) (hx : IsUnit x) (hc : ¬IsOfFinOrder c)
    (h : x * u = c • (u * x)) : IsNilpotent u := by
  obtain rfl | hc0 := eq_or_ne c 0
  · exact hx.mul_right_eq_zero.1 (h.trans (zero_smul K _)) ▸ IsNilpotent.zero
  obtain ⟨x, rfl⟩ := hx
  let σ := MulSemiringAction.toAlgEquiv K A (ConjAct.toConjAct x)
  have hσ : σ u = c • u := by
    rw [MulSemiringAction.toAlgEquiv_apply, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, h,
      smul_mul_assoc, Units.mul_inv_cancel_right]
  have hmonic := minpoly.monic hu
  have hroot := minpoly.aeval K u
  have hdvd (r : K[X]) (hr : aeval u r = 0) := minpoly.dvd K u hr
  generalize minpoly K u = p at hmonic hroot hdvd
  -- Conjugation by `x` shows that `p(c X)` kills `u`, so it is `c ^ deg p • p`.
  have hscale : p.comp (C c * X) - C (c ^ p.natDegree) * p = 0 := by
    refine eq_zero_of_dvd_of_degree_lt (hdvd _ ?_) ?_
    · rw [map_sub, map_mul, hroot, mul_zero, sub_zero, aeval_comp, map_mul, aeval_C, aeval_X,
        ← Algebra.smul_def, ← hσ, aeval_algHom_apply, hroot, map_zero]
    · rw [degree_eq_natDegree hmonic.ne_zero, degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_sub, comp_C_mul_X_coeff, coeff_C_mul]
      obtain rfl | hm := hm.eq_or_lt
      · rw [mul_comm, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt hm, zero_mul, mul_zero, sub_zero]
  -- Compare coefficients: `c ^ i ≠ c ^ deg p` for `i < deg p`, so `p` is a power of `X`.
  have hpX : p = X ^ p.natDegree := by
    refine hmonic.as_sum.trans ?_
    rw [Finset.sum_eq_zero fun i hi ↦ ?_, add_zero]
    have hi := Finset.mem_range.1 hi
    by_contra hne
    have h1 := congrArg (fun r : K[X] ↦ r.coeff i) hscale
    simp only [coeff_sub, comp_C_mul_X_coeff, coeff_C_mul, coeff_zero, sub_eq_zero,
      mul_comm (p.coeff i)] at h1
    have h2 := mul_right_cancel₀ (fun h0 ↦ hne (by rw [h0, C_0, zero_mul])) h1
    exact hc (isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.sub_pos_of_lt hi, by
      rw [pow_sub₀ c hc0 hi.le, h2, mul_inv_cancel₀ (pow_ne_zero _ hc0)]⟩)
  exact ⟨p.natDegree, by rwa [hpX, aeval_X_pow] at hroot⟩
