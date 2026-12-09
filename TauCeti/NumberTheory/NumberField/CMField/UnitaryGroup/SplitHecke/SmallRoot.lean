/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.RepresentationTheory.HeckeOperator.Norm

/-!
# Hecke polynomials at split places have no small roots on bounded vectors

Let `E` be a CM field, `G_f = U(1_n)(𝔸_f)` its finite adelic unitary group and `w` a split finite
place of `E` with residue cardinality `q = q_w`. For a representation `ρ` of `G_f` on a normed
space `W` and a vector `v` spherical at `w` whose translates `ρ g v` have norm at most `‖v‖` (for
instance a bounded function with the sup norm, under right translation), each Hecke operator
`T_{w,j}` (`Representation.splitHeckeOperator`) is a sum of `[n, j]_q` translates of `v`, so
`‖T_{w,j} v‖ ≤ [n, j]_q ‖v‖` (`Representation.norm_doubleCosetOperator_apply_le` with
`HeckeRing.GLn.natCard_quotient_conjAct_minusculeDiag`).

If `v` is killed by the Hecke polynomial operator
`H_w(X) = ∑_{0 ≤ j ≤ n} (-X)^j q^{j(j-1)/2} T_{w,j}` at a point `X`, the term `j = 0` is `v`, so
Cauchy's `q`-binomial theorem (`TauCeti.prod_one_add_pow_mul_eq_sum_gaussianBinomial`) gives
`‖v‖ ≤ (∏_{i<n} (1 + q^i ‖X‖) - 1) ‖v‖`. Hence `v = 0` as soon as the product is less than `2`,
in particular when `q^{n+1} ‖X‖ ≤ 1`.

## Main results

* `Representation.norm_splitHeckeOperator_apply_le`: `‖T_{w,j} v‖ ≤ [n, j]_q ‖v‖` for `j ≤ n` and
  `v` spherical at `w` with `‖ρ g v‖ ≤ ‖v‖` for all `g`.
* `Representation.eq_zero_of_sum_smul_splitHeckeOperator_eq_zero_of_prod_lt_two`: such a `v`
  killed by `H_w(X)` is zero when `∏_{i<n} (1 + q^i ‖X‖) < 2`.
* `Representation.eq_zero_of_sum_smul_splitHeckeOperator_eq_zero`: such a `v` killed by `H_w(X)`
  is zero when `q^{n+1} ‖X‖ ≤ 1`.

## References

* Compare the formal statement `New.SiegelWeil.eq_zero_of_heckePolyOp_eq_zero` in
  `New/OneLift/FalseLifts/HyperbolicPlaneStep.lean` of the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

open IsDedekindDomain NumberField HeckeRing.GLn Finset TauCeti
open scoped Pointwise

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)

section Norm

variable {A W : Type*} [CommSemiring A] [SeminormedAddCommGroup W] [Module A W]
  {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W} {v : W}

/-- **`T_{w,j}` has norm at most `[n, j]_q` on vectors with non-expanding translates.** If `v` is
spherical at the split place `w` and `‖ρ g v‖ ≤ ‖v‖` for every `g`, then for `j ≤ n` the Hecke
operator `T_{w,j}`, a sum of `[n, j]_q` translates of `v`, satisfies
`‖T_{w,j} v‖ ≤ [n, j]_q ‖v‖`, where `q = Nat.card (𝓞 E ⧸ w.asIdeal)`. -/
theorem norm_splitHeckeOperator_apply_le (hv : v ∈ ρ.splitSphericalVectors w hw)
    (hρv : ∀ g, ‖ρ g v‖ ≤ ‖v‖) {j : ℕ} (hj : j ≤ n) :
    ‖ρ.splitHeckeOperator w hw j v‖ ≤
      gaussianBinomial (Nat.card (𝓞 E ⧸ w.asIdeal) : ℝ) n j * ‖v‖ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (w.adicCompletionIntegers E)
  set π : (w.adicCompletion E)ˣ := Units.mk0 (algebraMap _ _ ϖ)
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hϖ.ne_zero)
  have hπ : algebraMap _ (w.adicCompletion E) ϖ = π := (Units.val_mk0 _).symm
  -- `T_{w,j}` is a double coset operator whose double coset has `[n, j]_q` single cosets
  rw [mem_splitSphericalVectors_iff_mem_weightSpace] at hv
  rw [splitHeckeOperator_eq hw ρ hϖ hπ]
  refine (norm_doubleCosetOperator_apply_le _ hv fun _ ↦ hρv _).trans_eq ?_
  rw [natCard_quotient_conjAct_minusculeDiag hϖ hπ hj]
  exact congrArg (· * ‖v‖) (map_gaussianBinomial (Nat.castRingHom ℝ) _ n j)

end Norm

variable {𝕜 W : Type*} [NormedField 𝕜] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {ρ : Representation 𝕜 (finiteAdelicUnitaryGroup E (Fin n)) W} {v : W}

/-- **Hecke polynomials have no small roots on vectors with non-expanding translates.** Let `v`
be spherical at the split place `w`, with `‖ρ g v‖ ≤ ‖v‖` for every `g`, and killed by the Hecke
polynomial operator `∑_{0 ≤ j ≤ n} (-X)^j q^{j(j-1)/2} T_{w,j}` at a point `X`, where
`q = Nat.card (𝓞 E ⧸ w.asIdeal)`. If `∏_{i<n} (1 + q^i ‖X‖) < 2`, then `v = 0`. -/
theorem eq_zero_of_sum_smul_splitHeckeOperator_eq_zero_of_prod_lt_two
    (hv : v ∈ ρ.splitSphericalVectors w hw) (hρv : ∀ g, ‖ρ g v‖ ≤ ‖v‖) {X : 𝕜}
    (hX : ∏ i ∈ range n, (1 + (Nat.card (𝓞 E ⧸ w.asIdeal) : ℝ) ^ i * ‖X‖) < 2)
    (hH : ∑ j ∈ range (n + 1),
      ((-X) ^ j * (Nat.card (𝓞 E ⧸ w.asIdeal) : 𝕜) ^ j.choose 2) •
        ρ.splitHeckeOperator w hw j v = 0) :
    v = 0 := by
  set q := Nat.card (𝓞 E ⧸ w.asIdeal)
  set c : ℕ → ℝ := fun j ↦ (q : ℝ) ^ j.choose 2 * gaussianBinomial (q : ℝ) n j * ‖X‖ ^ j
  -- the term of index `j` has norm at most `c j ‖v‖`
  have hterm (j : ℕ) (hj : j ≤ n) : ‖((-X) ^ j * (q : 𝕜) ^ j.choose 2) •
      ρ.splitHeckeOperator w hw j v‖ ≤ c j * ‖v‖ := by
    have hq : ‖(q : 𝕜)‖ ≤ q := by simpa using Nat.norm_cast_le (α := 𝕜) q
    simp only [norm_smul, norm_mul, norm_pow, norm_neg]
    calc _ ≤ ‖X‖ ^ j * (q : ℝ) ^ j.choose 2 * (gaussianBinomial (q : ℝ) n j * ‖v‖) := by
          gcongr
          exact norm_splitHeckeOperator_apply_le hw hv hρv hj
      _ = c j * ‖v‖ := by ring
  -- the term of index `0` is `v` itself
  have h0 : ((-X) ^ 0 * (q : 𝕜) ^ (0 : ℕ).choose 2) • ρ.splitHeckeOperator w hw 0 v = v := by
    simp [splitHeckeOperator_zero_apply hw hv]
  rw [sum_range_succ', h0] at hH
  have hle : ‖v‖ ≤ (∑ j ∈ range n, c (j + 1)) * ‖v‖ := by
    conv_lhs => rw [eq_neg_of_add_eq_zero_right hH, norm_neg]
    rw [sum_mul]
    exact (norm_sum_le _ _).trans
      (sum_le_sum fun j hj ↦ hterm (j + 1) (Nat.succ_le_of_lt (mem_range.1 hj)))
  -- by the `q`-binomial theorem, `1 + ∑_{j<n} c (j + 1)` is the product
  have hprod : ∏ i ∈ range n, (1 + (q : ℝ) ^ i * ‖X‖) = ∑ j ∈ range n, c (j + 1) + 1 := by
    rw [prod_one_add_pow_mul_eq_sum_gaussianBinomial, sum_range_succ']
    simp [c, gaussianBinomial_zero_right]
  rw [hprod] at hX
  exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg v])

/-- **Small roots of Hecke polynomials.** Let `v` be spherical at the split place `w`, with
`‖ρ g v‖ ≤ ‖v‖` for every `g` (for instance a bounded function with the sup norm, under right
translation), and killed by the Hecke polynomial operator
`∑_{0 ≤ j ≤ n} (-X)^j q^{j(j-1)/2} T_{w,j}` at a point `X` with `q^{n+1} ‖X‖ ≤ 1`, where
`q = Nat.card (𝓞 E ⧸ w.asIdeal)`. Then `v = 0`. -/
theorem eq_zero_of_sum_smul_splitHeckeOperator_eq_zero
    (hv : v ∈ ρ.splitSphericalVectors w hw) (hρv : ∀ g, ‖ρ g v‖ ≤ ‖v‖) {X : 𝕜}
    (hX : (Nat.card (𝓞 E ⧸ w.asIdeal) : ℝ) ^ (n + 1) * ‖X‖ ≤ 1)
    (hH : ∑ j ∈ range (n + 1),
      ((-X) ^ j * (Nat.card (𝓞 E ⧸ w.asIdeal) : 𝕜) ^ j.choose 2) •
        ρ.splitHeckeOperator w hw j v = 0) :
    v = 0 := by
  refine eq_zero_of_sum_smul_splitHeckeOperator_eq_zero_of_prod_lt_two hw hv hρv ?_ hH
  set q := Nat.card (𝓞 E ⧸ w.asIdeal)
  have : Nontrivial (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.nontrivial_iff.2 w.isPrime.ne_top
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast Finite.one_lt_card (α := 𝓞 E ⧸ w.asIdeal)
  -- `∑_{i<n} q^i ≤ q^n - 1`, so the exponent below is at most `q^n ‖X‖ ≤ 1 / 2`
  have hgeom := geom_sum_mul (q : ℝ) n
  have hS : 0 ≤ ∑ i ∈ range n, (q : ℝ) ^ i := sum_nonneg fun _ _ ↦ by positivity
  have hsum : ∑ i ∈ range n, (q : ℝ) ^ i * ‖X‖ ≤ 1 / 2 := by
    rw [← sum_mul]
    rw [pow_succ] at hX
    nlinarith [norm_nonneg X, mul_nonneg hS (norm_nonneg X),
      mul_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ q) n) (norm_nonneg X)]
  refine (Real.prod_one_add_le_exp_sum _ fun _ ↦ by positivity).trans_lt
    ((Real.lt_log_iff_exp_lt two_pos).1 ?_)
  linarith [Real.log_two_gt_d9]

end Representation
