/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.GreenTau.Twist
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Basic

import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.RingTheory.Polynomial.ScaleRoots

/-!
# Determinant twisting and linear-factor evaluation of Green's class functions `Ξ_c`

Let `k` be a finite field, `K` a field extension of `k`, and `T : MulChar K ℂ` a multiplicative
character. Lifting `MulChar.greenTau_X_sub_C` and `MulChar.greenTau_scaleRoots` along the monoid
homomorphism `TauCeti.HallAlgebra.labelChar T : k[X] →* HallAlgebra k` and the `ℂ`-algebra
endomorphism `MulChar.detTwist χ`, this file establishes:

* `MulChar.labelChar_X_sub_C`: in degree `1`, `Ξ_{X - a}` equals the rank-`1` part of `χ.detChar`
  whenever `χ : MulChar k ℂ` agrees with `T.thetaChar (|k| - 1) (algebraMap k K a)` on `k`.
* `MulChar.toClassFunction_labelChar_X_sub_C`: evaluation of `Ξ_{X - a}` on `GL_n(k)`.
* `MulChar.labelChar_prod_X_sub_C`: for a split product `∏ i ∈ s, (X - C (a i))`, `Ξ_c` is the
  Hall-algebra product of the rank-`1` determinant characters `rankPart 1 (χ i).detChar`.
* `MulChar.labelChar_scaleRoots`: for any polynomial `c ∈ k[X]` with `c.coeff 0 ≠ 0` that splits
  over `K` and any unit `a : kˣ`, `Ξ_{c.scaleRoots a} = χ.detTwist Ξ_c`.
* `MulChar.toClassFunction_labelChar_scaleRoots`: on `GL_n(k)`, scaling the roots of `c` by `a`
  multiplies `Ξ_c` pointwise by `χ ∘ det`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* Adapted from `src/Lib/LocalGL/Green/LabelCharacters.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.labelChar_X_sub_C` and `New.evalGL_labelChar_mul_det`, generalized from labels over an
  algebraically closed field to arbitrary polynomials with nonzero constant term that split over
  `K`.
-/

public section

open Polynomial TauCeti.HallAlgebra TauCeti.SimilarityClass UniqueFactorizationMonoid

namespace MulChar

variable {k : Type*} [Field k] [Finite k] {K : Type*} [Field K] [Algebra k K]

/-- In degree `1`, Green's class function `Ξ_{X - a}` equals the rank-`1` part of `χ.detChar`
for any multiplicative character `χ : MulChar k ℂ` agreeing with
`T.thetaChar (|k| - 1) (algebraMap k K a)` on `k`. -/
theorem labelChar_X_sub_C (T : MulChar K ℂ) (a : k) (χ : MulChar k ℂ)
    (hχ : ∀ x : k,
      χ x = T.thetaChar (Nat.card k - 1) (algebraMap k K a) (algebraMap k K x)) :
    labelChar T (X - C a) = rankPart 1 χ.detChar := by
  rw [labelChar_eq_greenTau T (irreducible_X_sub_C a) (monic_X_sub_C a),
    T.greenTau_X_sub_C a χ hχ]

/-- On `GL_n(k)`, Green's class function `Ξ_{X - a}` evaluates to `χ (det g)` when `|n| = 1`
and `0` otherwise, where `χ : MulChar k ℂ` agrees with
`T.thetaChar (|k| - 1) (algebraMap k K a)` on `k`. -/
theorem toClassFunction_labelChar_X_sub_C (T : MulChar K ℂ) (a : k) (χ : MulChar k ℂ)
    (hχ : ∀ x : k,
      χ x = T.thetaChar (Nat.card k - 1) (algebraMap k K a) (algebraMap k K x))
    {n : Type*} [Fintype n] [DecidableEq n] (g : Matrix.GeneralLinearGroup n k) :
    ((labelChar T (X - C a)).toClassFunction n).val g =
      if Fintype.card n = 1 then χ (g : Matrix n n k).det else 0 := by
  rw [T.labelChar_X_sub_C a χ hχ, toClassFunction_apply, rankPart_apply, dim_ofEnd,
    Module.finrank_fintype_fun_eq_card, detChar_ofEnd, Matrix.toLin'_apply', Matrix.det_mulVecLin]

/-- For a finite product of linear factors `∏ i ∈ s, (X - C (a i))`, Green's class function `Ξ_c`
is the Hall-algebra product of the rank-`1` determinant characters `rankPart 1 (χ i).detChar`,
where each `χ i` agrees with `T.thetaChar (|k| - 1) (algebraMap k K (a i))` on `k`. -/
theorem labelChar_prod_X_sub_C (T : MulChar K ℂ) {ι : Type*} (s : Finset ι)
    (a : ι → k) (χ : ι → MulChar k ℂ)
    (hχ : ∀ i ∈ s, ∀ x : k,
      χ i x = T.thetaChar (Nat.card k - 1) (algebraMap k K (a i)) (algebraMap k K x)) :
    labelChar T (∏ i ∈ s, (X - C (a i))) = ∏ i ∈ s, rankPart 1 (χ i).detChar := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun i hi ↦ T.labelChar_X_sub_C (a i) (χ i) (hχ i hi)

/-- Scaling the roots of a polynomial `c ∈ k[X]` with `c.coeff 0 ≠ 0` that splits over `K` by a
unit `a : kˣ` twists Green's class function `Ξ_c` by `χ.detTwist`, where `χ : MulChar k ℂ` agrees
with `T.thetaChar (|k| - 1) (algebraMap k K a)` on `k`. -/
theorem labelChar_scaleRoots (T : MulChar K ℂ) (a : kˣ) (χ : MulChar k ℂ)
    (hχ : ∀ x : k,
      χ x = T.thetaChar (Nat.card k - 1) (algebraMap k K (a : k)) (algebraMap k K x))
    {c : k[X]} (hc0 : c.coeff 0 ≠ 0) (hcK : (c.map (algebraMap k K)).Splits) :
    labelChar T (c.scaleRoots (a : k)) = χ.detTwist (labelChar T c) := by
  classical
  have hc : c ≠ 0 := fun h ↦ hc0 (by simp [h])
  obtain ⟨u, hu⟩ := prod_normalizedFactors hc
  have hunit : ∀ v : k[X], IsUnit v → labelChar T v = 1 := fun v hv ↦ by
    obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hv
    exact labelChar_C T hr.ne_zero
  have hfactor : ∀ P ∈ normalizedFactors c,
      labelChar T (P.scaleRoots (a : k)) = χ.detTwist (labelChar T P) := fun P hP ↦ by
    have hP_irred : Irreducible P := irreducible_of_normalized_factor P hP
    have hP_monic : P.Monic :=
      (normalize_eq_self_iff_monic hP_irred.ne_zero).mp (normalize_normalized_factor P hP)
    have hP_dvd : P ∣ c := dvd_of_mem_normalizedFactors hP
    have hP0 : P.coeff 0 ≠ 0 := by
      obtain ⟨Q, rfl⟩ := hP_dvd
      intro h0
      exact hc0 (by simp [h0])
    have hP_splits : (P.map (algebraMap k K)).Splits :=
      hcK.of_dvd (Polynomial.map_ne_zero hc) (Polynomial.map_dvd _ hP_dvd)
    have hP_deg : (P.map (algebraMap k K)).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective (algebraMap k K).injective]
      exact Polynomial.degree_ne_of_natDegree_ne hP_irred.natDegree_pos.ne'
    obtain ⟨x, hx⟩ := hP_splits.exists_eval_eq_zero hP_deg
    have hPK : ∃ x : K, aeval x P = 0 := ⟨x, by rwa [aeval_def, ← eval_map]⟩
    rw [labelChar_eq_greenTau T (hP_irred.scaleRoots a.isUnit)
        ((monic_scaleRoots_iff _).mpr hP_monic),
      labelChar_eq_greenTau T hP_irred hP_monic,
      T.greenTau_scaleRoots a χ hχ hP_irred hP0 hPK]
  rw [← hu, ← scaleRootsMulEquiv_apply, map_mul, map_mul, map_mul,
    hunit _ (u.isUnit.map (scaleRootsMulEquiv a)), hunit _ u.isUnit, mul_one, mul_one,
    map_multiset_prod, map_multiset_prod, map_multiset_prod, map_multiset_prod,
    Multiset.map_map, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun P hP ↦ by
    simpa only [Function.comp_apply, scaleRootsMulEquiv_apply] using hfactor P hP

/-- For a polynomial `c ∈ k[X]` with `c.coeff 0 ≠ 0` that splits over `K`, a unit `a : kˣ`, and
`χ : MulChar k ℂ` agreeing with `T.thetaChar (|k| - 1) (algebraMap k K a)` on `k`, the value of
`Ξ_{c.scaleRoots a}` at `g ∈ GL_n(k)` is `χ (det g) * Ξ_c(g)`. -/
theorem toClassFunction_labelChar_scaleRoots (T : MulChar K ℂ) (a : kˣ) (χ : MulChar k ℂ)
    (hχ : ∀ x : k,
      χ x = T.thetaChar (Nat.card k - 1) (algebraMap k K (a : k)) (algebraMap k K x))
    {c : k[X]} (hc0 : c.coeff 0 ≠ 0) (hcK : (c.map (algebraMap k K)).Splits)
    {n : Type*} [Fintype n] [DecidableEq n] (g : Matrix.GeneralLinearGroup n k) :
    ((labelChar T (c.scaleRoots (a : k))).toClassFunction n).val g =
      χ (g : Matrix n n k).det * ((labelChar T c).toClassFunction n).val g := by
  rw [T.labelChar_scaleRoots a χ hχ hc0 hcK, toClassFunction_detTwist]

end MulChar
