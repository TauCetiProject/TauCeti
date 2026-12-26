/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.Basic
public import TauCeti.NumberTheory.WeilPolynomial.Symmetric
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.Polynomial.Order
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta

/-!
# The roots of the real Weil polynomial and the real Weil polynomial criterion

Let `0 < q` and let `P` be a monic `q`-symmetric polynomial of genus `g`, with real Weil
polynomial `h_P`. Over an algebraically closed field, `P = ∏_u (X ^ 2 - u X + q)`, the product
over the roots `u` of `h_P` with multiplicity. So the roots of `P` come in pairs `α`, `q / α`,
one pair for each root `u = α + q / α` of `h_P`, and a root `s` of `P` with `s ^ 2 = q ≠ 0` has
twice the multiplicity of the root `2 s` of `h_P`. Over `ℂ`, these are the facts through which
the roots `α + conj α = 2 √q cos(π θ)` of `h_P` enter arguments such as the proofs of the bounds
of Serre and Ihara on the number of rational points of a curve.

A monic `q`-symmetric polynomial `P` of genus `g` is a Weil `q`-polynomial exactly when every
complex root of its real Weil polynomial `h_P` is a real number in `[-2 √q, 2 √q]`. The roots
correspond through `P(z) = z ^ g * h_P(z + q / z)`
(`TauCeti.IsWeilSymmetric.aeval_eq_pow_mul_aeval_add`): for a root `z` of `P`, `z + q / z` is a
root of `h_P`, and for a root `u` of `h_P`, the roots of `z ^ 2 - u z + q` are roots of `P`.

## Main statements

* `TauCeti.IsWeilSymmetric.map_eq_prod_aroots_realWeilPolynomial`: for `0 < q` and a monic
  `q`-symmetric `P` of genus `g`, over an algebraically closed field `K`,
  `P = ∏_{u ∈ h_P.aroots K} (X ^ 2 - u X + q)`.
* `TauCeti.IsWeilSymmetric.aroots_eq_bind`: the roots of `P` in `K` are the roots of the
  quadratics `X ^ 2 - u X + q`, for `u` running over the roots of `h_P` in `K`.
* `TauCeti.IsWeilSymmetric.exists_aroots_eq_add_map_div`: there is a multiset `S` with
  `P.aroots K = S + S.map (q / ·)` and `h_P.aroots K = S.map (fun α ↦ α + q / α)`: one root of `P`
  from each reciprocal pair.
* `TauCeti.IsWeilSymmetric.count_aroots_eq_two_mul`: if `s * s = q` and `q ≠ 0` in `K`, the
  multiplicity of `s` as a root of `P` is twice that of `2 s` as a root of `h_P`; for `s = ±√q` in
  `ℂ`, a root `±√q` of `P` of multiplicity `2 m` gives the root `±2 √q` of `h_P` of
  multiplicity `m`.

* `TauCeti.isWeilPolynomial_iff_realWeilPolynomial`: for `0 < q` and a monic `q`-symmetric `P` of
  genus `g`, `IsWeilPolynomial q P` holds if and only if every
  `z ∈ (realWeilPolynomial q g P).aroots ℂ` has `z.im = 0` and `|z.re| ≤ 2 * √q`.
* `TauCeti.IsWeilSymmetric.norm_eq_sqrt_of_mem_aroots`: for `0 < q` and a `q`-symmetric `P` of
  genus `g`, not necessarily monic, if every complex root of `realWeilPolynomial q g P` is real in
  `[-2 √q, 2 √q]`, then every complex root of `P` has absolute value `√q`.
* `TauCeti.isWeilPolynomial_weilLift`: for a monic `h ∈ ℤ[X]` whose complex roots are real numbers
  in `[-2 √q, 2 √q]`, the Weil lift `TauCeti.weilLift q h.natDegree h` is a Weil `q`-polynomial.
* `TauCeti.IsWeilPolynomial.eval_one_nonneg`: `0 ≤ P(1)` for a Weil `q`-polynomial `P` which
  is `q`-symmetric of genus `g`.

## References

* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. ÉNS (4) 2 (1969), 521–560,
  Chapter 2, pp. 527–528.
-/

public section

namespace TauCeti

open Polynomial

variable {q g : ℕ} {P : ℤ[X]}

/-- For `0 < q` and a `q`-symmetric polynomial `P` of genus `g`, not necessarily monic: if every
complex root of the real Weil polynomial `h_P` is a real number in `[-2 √q, 2 √q]`, then every
complex root of `P` has absolute value `√q`. -/
theorem IsWeilSymmetric.norm_eq_sqrt_of_mem_aroots (hq : 0 < q)
    (hP : IsWeilSymmetric q g P)
    (H : ∀ u ∈ (realWeilPolynomial q g P).aroots ℂ, u.im = 0 ∧ |u.re| ≤ 2 * √q) {z : ℂ}
    (hz : z ∈ P.aroots ℂ) : ‖z‖ = √q := by
  obtain ⟨hP0, hz⟩ := mem_aroots.1 hz
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  -- `z ≠ 0`, since the constant term of `P` is `q ^ g * leadingCoeff P ≠ 0`
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [← coeff_zero_eq_aeval_zero', hP.coeff_zero_eq,
      map_eq_zero_iff _ (RingHom.injective_int _)] at hz
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hq.ne')) hlc hz
  -- `u = z + q / z` is a root of `h_P`, hence real in `[-2 √q, 2 √q]`
  have hzw : z * (q / z) = q := mul_div_cancel₀ _ hz0
  have hu : z + q / z ∈ (realWeilPolynomial q g P).aroots ℂ := by
    -- `h_P ≠ 0`, since its coefficient of `X ^ g` is `leadingCoeff P ≠ 0`
    have hh : realWeilPolynomial q g P ≠ 0 := fun h0 ↦ hlc <| by
      rw [leadingCoeff, hP.natDegree_eq, ← coeff_realWeilPolynomial_self, h0, coeff_zero]
    refine mem_aroots.2 ⟨hh, ?_⟩
    rw [hP.aeval_eq_pow_mul_aeval_add hq hzw] at hz
    exact (mul_eq_zero.1 hz).resolve_left (pow_ne_zero g hz0)
  obtain ⟨him, hre⟩ := H _ hu
  exact norm_eq_sqrt_of_im_add_div_eq_zero (Nat.cast_nonneg q) hz0 (by simpa using him)
    (by simpa using hre)

/-- **The real Weil polynomial criterion.** For `0 < q`, a monic `q`-symmetric polynomial `P` of
genus `g` is a Weil `q`-polynomial if and only if every complex root of its real Weil polynomial
is a real number in `[-2 √q, 2 √q]`. -/
theorem isWeilPolynomial_iff_realWeilPolynomial (hq : 0 < q) (hP : IsWeilSymmetric q g P)
    (hm : P.Monic) : IsWeilPolynomial q P ↔
      ∀ z ∈ (realWeilPolynomial q g P).aroots ℂ, z.im = 0 ∧ |z.re| ≤ 2 * √q := by
  refine ⟨fun hW u hu ↦ ?_, fun H ↦ ⟨hm, fun _ hz ↦ hP.norm_eq_sqrt_of_mem_aroots hq H hz⟩⟩
  obtain ⟨-, hu⟩ := mem_aroots.1 hu
  -- each root `z` of `z ^ 2 - u z + q` is a root of `P`, since `z * (u - z) = q`
  refine im_eq_zero_and_abs_re_le_of_forall_norm_eq_sqrt fun z hz ↦
    hW.norm_eq_of_mem_aroots <| mem_aroots.2 ⟨hW.monic.ne_zero, ?_⟩
  rw [Complex.ofReal_natCast] at hz
  rw [hP.aeval_eq_pow_mul_aeval_add hq (y := u - z) (by linear_combination -hz), add_sub_cancel,
    hu, mul_zero]

/-- **The Weil lift of a polynomial with roots in `[-2 √q, 2 √q]` is a Weil polynomial.** If
`h ∈ ℤ[X]` is monic and every complex root of `h` is a real number in `[-2 √q, 2 √q]`, then
`weilLift q h.natDegree h` is a Weil `q`-polynomial. -/
theorem isWeilPolynomial_weilLift {h : ℤ[X]} (hh : h.Monic)
    (H : ∀ u ∈ h.aroots ℂ, u.im = 0 ∧ |u.re| ≤ 2 * √q) :
    IsWeilPolynomial q (weilLift (q : ℤ) h.natDegree h) := by
  refine ⟨monic_weilLift hh.coeff_natDegree, fun z hz ↦ ?_⟩
  obtain ⟨-, hz⟩ := mem_aroots.1 hz
  rcases eq_or_ne z 0 with rfl | hz0
  · -- the constant term `q ^ deg h` of the Weil lift vanishes, so `q = 0`
    rw [← coeff_zero_eq_aeval_zero', coeff_zero_weilLift, hh.coeff_natDegree, mul_one,
      map_eq_zero_iff _ (RingHom.injective_int _)] at hz
    obtain rfl : q = 0 := Nat.cast_eq_zero.1 (pow_eq_zero_iff'.1 hz).1
    simp
  -- `u = z + q / z` is a root of `h`, hence real in `[-2 √q, 2 √q]`
  have hzw : z * (q / z) = algebraMap ℤ ℂ q := by rw [mul_div_cancel₀ _ hz0, map_natCast]
  rw [aeval_weilLift le_rfl hzw] at hz
  obtain ⟨him, hre⟩ := H _ <| mem_aroots.2
    ⟨hh.ne_zero, (mul_eq_zero.1 hz).resolve_left (pow_ne_zero _ hz0)⟩
  exact norm_eq_sqrt_of_im_add_div_eq_zero (Nat.cast_nonneg q) hz0 (by simpa using him)
    (by simpa using hre)

/-- A monic `q`-symmetric Weil `q`-polynomial `P` satisfies `0 ≤ P(1)`. -/
theorem IsWeilPolynomial.eval_one_nonneg {q g : ℕ} {P : ℤ[X]} (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) : 0 ≤ P.eval 1 := by
  rcases q.eq_zero_or_pos with rfl | hq
  · -- for `q = 0` the polynomial is a power of `X`
    obtain ⟨n, rfl⟩ := isWeilPolynomial_zero_iff_exists_eq_X_pow.mp hP
    simp
  -- `P(1) = h(1 + q)` for the real Weil polynomial `h`, whose roots are at most `2 √q`
  have hm : (realWeilPolynomial q g P).Monic :=
    monic_realWeilPolynomial (hs.natDegree_eq ▸ hP.monic.coeff_natDegree)
  have h1 : P.eval 1 = (realWeilPolynomial q g P).eval (1 + q : ℤ) := by
    simpa using hs.aeval_eq_pow_mul_aeval_add (A := ℤ) hq (one_mul _)
  have h2 : 0 ≤ ((realWeilPolynomial q g P).map (Int.castRingHom ℝ)).eval ((1 + q : ℤ) : ℝ) := by
    refine zero_le_eval_of_roots_le_of_leadingCoeff_nonneg (fun y hy ↦ ?_)
      (by simp [(hm.map _).leadingCoeff])
    have hy' : (y : ℂ) ∈ (realWeilPolynomial q g P).aroots ℂ := by
      rw [← aroots_map ℂ ℝ, algebraMap_int_eq, ← Complex.coe_algebraMap]
      exact mem_roots'.2 ⟨((hm.map _).map _).ne_zero, hy.map (algebraMap ℝ ℂ)⟩
    have hbound := ((isWeilPolynomial_iff_realWeilPolynomial hq hs hP.monic).1 hP _ hy').2
    rw [Complex.ofReal_re] at hbound
    have hsqrt : 2 * √(q : ℝ) ≤ 1 + q := by
      simpa [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)] using
        two_mul_le_add_sq (1 : ℝ) (√(q : ℝ))
    push_cast
    exact (le_abs_self y).trans (hbound.trans hsqrt)
  rw [eval_intCast_map, eq_intCast, Int.cast_id] at h2
  rw [h1]
  exact_mod_cast h2

section Roots

variable {K : Type*} [Field K]

/-- If `x * (u - x) = c`, the roots of `X ^ 2 - u X + c` are `x` and `u - x` (Vieta). -/
private theorem roots_X_sq_sub_C_mul_X_add_C {u c x : K} (hx : x * (u - x) = c) :
    (X ^ 2 - C u * X + C c).roots = {x, u - x} := by
  rw [show (X ^ 2 - C u * X + C c : K[X]) = C 1 * X ^ 2 + C (-u) * X + C c by simp [sub_eq_add_neg],
    roots_quadratic_eq_pair_iff_of_ne_zero one_ne_zero]
  exact ⟨by ring, by rw [← hx]; ring⟩

variable [IsAlgClosed K]

/-- Over an algebraically closed field, `X ^ 2 - u X + c` has a root `x`, so `x * (u - x) = c`;
when `c = 0` the root may be taken to be `u`, and in all cases `u - x = c / x`. -/
private theorem exists_mul_sub_eq_and_sub_eq_div (u c : K) :
    ∃ x : K, x * (u - x) = c ∧ u - x = c / x := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨u, by simp⟩
  have hdeg : (X ^ 2 - C u * X + C c : K[X]).degree ≠ 0 := by
    rw [show (X ^ 2 - C u * X + C c : K[X]) = C 1 * X ^ 2 + C (-u) * X + C c by
      simp [sub_eq_add_neg], degree_quadratic one_ne_zero]
    exact two_ne_zero
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
  have hx : x * (u - x) = c := by
    simp only [IsRoot, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hx
    linear_combination -hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hc (by simpa using hx.symm)
  exact ⟨x, hx, by rw [eq_div_iff hx0, mul_comm, hx]⟩

/-- **The factorization through the real Weil polynomial.** For `0 < q` and a monic `q`-symmetric
polynomial `P` of genus `g`, over an algebraically closed field `K`,
`P = ∏_u (X ^ 2 - u X + q)`, the product over the roots `u` of `h_P` in `K` with multiplicity. -/
theorem IsWeilSymmetric.map_eq_prod_aroots_realWeilPolynomial (hq : 0 < q)
    (hP : IsWeilSymmetric q g P) (hm : P.Monic) :
    P.map (algebraMap ℤ K) =
      (((realWeilPolynomial q g P).aroots K).map fun u ↦ X ^ 2 - C u * X + C (q : K)).prod := by
  have h2g : P.coeff (2 * g) = 1 := hP.natDegree_eq ▸ hm.coeff_natDegree
  have hh : ((realWeilPolynomial q g P).map (algebraMap ℤ K)).Monic :=
    (monic_realWeilPolynomial h2g).map _
  -- `h_P` splits over `K` into `g` linear factors
  have hcard : Multiset.card ((realWeilPolynomial q g P).aroots K) = g := by
    rw [aroots_def, IsAlgClosed.card_roots_eq_natDegree,
      (monic_realWeilPolynomial h2g).natDegree_map,
      natDegree_realWeilPolynomial (h2g ▸ one_ne_zero)]
  have hsplit := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hh
    (IsAlgClosed.card_roots_eq_natDegree)
  -- so the Weil lift `P` of `h_P` is the product of the Weil lifts of the linear factors
  calc P.map (algebraMap ℤ K)
      = (weilLift (q : ℤ) g (realWeilPolynomial q g P)).map (algebraMap ℤ K) := by
        rw [← realWeilPolynomial_spec hq hP]
    _ = weilLift (q : K) (Multiset.card ((realWeilPolynomial q g P).aroots K))
          (((realWeilPolynomial q g P).aroots K).map fun u ↦ X - C u).prod := by
        rw [weilLift_map, map_natCast, hcard, aroots_def, hsplit]
    _ = _ := weilLift_multiset_prod_X_sub_C _ _

/-- **The roots of a symmetric polynomial through its real Weil polynomial.** For `0 < q` and a
monic `q`-symmetric polynomial `P` of genus `g`, over an algebraically closed field `K`, the roots
of `P` are the roots of the quadratics `X ^ 2 - u X + q`, for `u` running over the roots of `h_P`
with multiplicity. -/
theorem IsWeilSymmetric.aroots_eq_bind (hq : 0 < q) (hP : IsWeilSymmetric q g P) (hm : P.Monic) :
    P.aroots K = ((realWeilPolynomial q g P).aroots K).bind
      fun u ↦ (X ^ 2 - C u * X + C (q : K)).roots := by
  rw [aroots_def, hP.map_eq_prod_aroots_realWeilPolynomial hq hm, roots_multiset_prod,
    Multiset.bind_map]
  -- each quadratic factor is nonzero, since it has two roots
  rw [Multiset.mem_map]
  rintro ⟨u, -, hu⟩
  obtain ⟨x, hx, -⟩ := exists_mul_sub_eq_and_sub_eq_div u (q : K)
  have h := roots_X_sq_sub_C_mul_X_add_C hx
  rw [hu, roots_zero] at h
  exact Multiset.cons_ne_zero h.symm

/-- **The roots of the real Weil polynomial are the `α + q / α`, one per reciprocal pair.** For
`0 < q` and a monic `q`-symmetric polynomial `P` of genus `g`, over an algebraically closed field
`K`, there is a multiset `S`, consisting of one root from each pair `α`, `q / α` of roots of `P`,
such that `P.aroots K = S + S.map (q / ·)` and `h_P.aroots K = S.map (fun α ↦ α + q / α)`. -/
theorem IsWeilSymmetric.exists_aroots_eq_add_map_div (hq : 0 < q) (hP : IsWeilSymmetric q g P)
    (hm : P.Monic) : ∃ S : Multiset K, P.aroots K = S + S.map (fun α ↦ (q : K) / α) ∧
      (realWeilPolynomial q g P).aroots K = S.map fun α ↦ α + (q : K) / α := by
  choose x hx hdiv using fun u : K ↦ exists_mul_sub_eq_and_sub_eq_div u (q : K)
  refine ⟨((realWeilPolynomial q g P).aroots K).map x, ?_, ?_⟩
  · rw [hP.aroots_eq_bind hq hm, Multiset.map_map]
    simp_rw [roots_X_sq_sub_C_mul_X_add_C (hx _), Multiset.insert_eq_cons, ← Multiset.singleton_add,
      Multiset.bind_add, Multiset.bind_singleton, Function.comp_def, ← hdiv]
  · simp [← hdiv]

/-- **The square roots of `q` among the roots.** For a monic
`q`-symmetric polynomial `P` of genus `g`, over an algebraically closed field `K` in which `q ≠ 0`,
and `s ∈ K` with `s * s = q`, the multiplicity of `s` as a root of `P` is twice the multiplicity of
`2 s` as a root of `h_P`. For `s = ±√q` in `ℂ`: a root `±√q` of `P` of multiplicity `2 m` gives the
root `±2 √q` of `h_P` of multiplicity `m`. -/
theorem IsWeilSymmetric.count_aroots_eq_two_mul [DecidableEq K] (hqK : (q : K) ≠ 0)
    (hP : IsWeilSymmetric q g P) (hm : P.Monic) {s : K} (hs : s * s = q) :
    (P.aroots K).count s = 2 * ((realWeilPolynomial q g P).aroots K).count (2 * s) := by
  have hq : 0 < q := Nat.pos_of_ne_zero fun h ↦ hqK (by rw [h, Nat.cast_zero])
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hqK (by rw [← hs, zero_mul])
  -- the quadratic factor for `u` has `s` as a double root if `u = 2 s`, and not at all otherwise
  have hcount (u : K) :
      (X ^ 2 - C u * X + C (q : K)).roots.count s = if 2 * s = u then 2 else 0 := by
    split_ifs with hu
    · rw [roots_X_sq_sub_C_mul_X_add_C (x := s) (by rw [← hu, ← hs]; ring),
        ← hu, show 2 * s - s = s by ring]
      simp
    · rw [Multiset.count_eq_zero, mem_roots', not_and_or, not_not]
      refine Or.inr fun h ↦ hu ?_
      simp only [IsRoot, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at h
      have : s * (2 * s - u) = 0 := by linear_combination h + hs
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hs0)
  rw [hP.aroots_eq_bind hq hm, Multiset.count_bind]
  simp_rw [hcount]
  induction ((realWeilPolynomial q g P).aroots K) using Multiset.induction_on with
  | empty => simp
  | cons u t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    split_ifs <;> omega

end Roots

end TauCeti
