/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Polynomial.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.ConjPlace

/-!
# Hecke polynomial coefficients at a split place and at its conjugate

For a vector spherical at a split finite place `w` of a CM field `E` and at `conj w`, the operator
inversion `T_{w,n} T_{conj w, j} = T_{w,n-j}`
(`Representation.splitHeckeOperator_apply_conjPlace_apply`) relates the coefficients of its monic
Hecke polynomials `H_w = ∑ (-1)^i q_w^{i(i-1)/2} t_i X^{n-i}` and `H_{conj w}`:
`H_w(0) · [X^{n-i}] H_{conj w} = q_w^{i(n-1)} · [X^i] H_w` for `0 ≤ i ≤ n`. In rank `k + 1` and for
`i = 1` this is `H_w(0) · [X^k] H_{conj w} = q_w^k · [X] H_w`.

## Main results

* `Representation.HasSplitHeckePolynomialAt.coeff_zero_mul_coeff_conjPlace`:
  `H_w(0) · [X^{n-i}] H_{conj w} = q_w^{i(n-1)} · [X^i] H_w`.
* `Representation.HasSplitHeckePolynomialAt.coeff_zero_mul_coeff_conjPlace_one`: the case `i = 1` in
  rank `k + 1`, `H_w(0) · [X^k] H_{conj w} = q_w^k · [X] H_w`.

## Attribution

Adapted from `New.Selmer.coeff_zero_mul_coeff_star` of grh-lean
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial
open NumberField.IsCMField TauCeti

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {w : HeightOneSpectrum (𝓞 E)}
  (hw : w.conjPlace ≠ w) {A W : Type*} [CommRing A] [AddCommMonoid W] [Module A W] {v : W}

/-- **The Hecke polynomials at `w` and `conj w`.** If `v` has Hecke polynomials `H_w` at `w` and
`H_{conj w}` at `conj w` in rank `n`, and `a ↦ a • v` is injective, then
`H_w(0) · [X^{n-i}] H_{conj w} = q_w^{i(n-1)} · [X^i] H_w` for `0 ≤ i ≤ n`. -/
theorem HasSplitHeckePolynomialAt.coeff_zero_mul_coeff_conjPlace {n : ℕ}
    {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W} {P P' : A[X]}
    (hv : Function.Injective (fun a : A ↦ a • v)) (hP : ρ.HasSplitHeckePolynomialAt w hw v P)
    (hP' : ρ.HasSplitHeckePolynomialAt w.conjPlace (conjPlace_conjPlace_ne hw) v P')
    (i : Fin (n + 1)) :
    P.coeff 0 * P'.coeff (n - i) =
      (Nat.card (𝓞 E ⧸ w.asIdeal) : A) ^ ((i : ℕ) * (n - 1)) * P.coeff i := by
  have hsph := hP.mem_splitSphericalVectors
  obtain ⟨t, rfl, ht⟩ := hP.exists_eigenvalues
  obtain ⟨s, rfl, hs⟩ := hP'.exists_eigenvalues
  have hrel (j : Fin (n + 1)) : s j * t (Fin.last n) = t j.rev := by
    have key := splitHeckeOperator_apply_conjPlace_apply hw hsph j
    have h1 := ht (Fin.last n)
    have h2 := ht j.rev
    rw [Fin.val_last] at h1
    rw [Fin.val_rev, Nat.add_sub_add_right] at h2
    rw [hs j, map_smul, h1, h2, smul_smul] at key
    exact hv key
  rw [natCard_quotient_asIdeal_conjPlace, mul_comm]
  exact coeff_glnHeckePolynomial_sub_mul_coeff_zero _ t hrel i

/-- The case `i = 1` of `HasSplitHeckePolynomialAt.coeff_zero_mul_coeff_conjPlace` in rank `k + 1`:
`H_w(0) · [X^k] H_{conj w} = q_w^k · [X] H_w`. -/
theorem HasSplitHeckePolynomialAt.coeff_zero_mul_coeff_conjPlace_one {k : ℕ}
    {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin (k + 1))) W} {P P' : A[X]}
    (hv : Function.Injective (fun a : A ↦ a • v)) (hP : ρ.HasSplitHeckePolynomialAt w hw v P)
    (hP' : ρ.HasSplitHeckePolynomialAt w.conjPlace (conjPlace_conjPlace_ne hw) v P') :
    P.coeff 0 * P'.coeff k = (Nat.card (𝓞 E ⧸ w.asIdeal) : A) ^ k * P.coeff 1 := by
  simpa using hP.coeff_zero_mul_coeff_conjPlace hw hv hP' 1

end Representation
