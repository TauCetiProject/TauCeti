/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.NumberField.FinitePlace.NormFactors
import TauCeti.NumberTheory.Padics.Basic

/-!
# Prime-adic normalization of the branching scalar

Restriction along the last-coordinate inclusion in a theta-lift chain multiplies the branching
operator by a product of inverse powers of embeddings of the conjugate level factor. Away from
the level prime this scalar has norm one. At the level prime the compensating powers are
indexed only by the embeddings whose induced prime contains the conjugate factor.

The scalar and the correction come from `New.Data.GaugeLe.restrictToY` and
`New.Data.GaugeLe.restrictToY_of_diag` in `New/UpperBound/Divisibility/ChainValuation.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at
`72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open NumberField NumberField.IsCMField

namespace TauCeti.ThetaLift

/-- Away from the level, the branching scalar (the product of inverse powers of the images
of the conjugate level factor) has prime-adic norm one. The family of embeddings can repeat
an embedding, or be empty. -/
theorem norm_branchingScalar_eq_one_of_coprime {E F ι : Type*} [Field E] [CharZero E]
    [Algebra.IsIntegral ℚ E] [IsCMField E] [NormedField F]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    {N : ℕ} (hpN : p.Coprime N) {z : 𝓞 E} (hz : z * ringOfIntegersComplexConj E z = N)
    (s : Finset ι) (φ : ι → E →+* F) (e : ι → ℕ) :
    ‖∏ i ∈ s, φ i (ringOfIntegersComplexConj E z : E) ^ (-(e i : ℤ))‖ = 1 := by
  rw [norm_prod]
  apply Finset.prod_eq_one
  intro i _
  have hz' := (mul_comm (ringOfIntegersComplexConj E z) z).trans hz
  rw [norm_zpow, (φ i).norm_apply_eq_one_of_mul_eq_natCast p hpN hz', one_zpow]

open Classical in
/-- At an unramified level prime, each embedding for which the conjugate level factor is a
nonunit contributes exactly its branching exponent to the compensating power of `p`. After
multiplication by this power the branching scalar has norm one. -/
theorem norm_pow_mul_branchingScalar_eq_one {E F ι : Type*} [Field E] [NumberField E]
    [IsCMField E] [NormedField F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    {z : 𝓞 E} (hz : z * ringOfIntegersComplexConj E z = p)
    (s : Finset ι) (φ : ι → E →+* F) (e : ι → ℕ)
    (hφ : ∀ i ∈ s, ((φ i).padicPrime p).asIdeal.ramificationIdx ℤ = 1) :
    ‖(p : F) ^ (∑ i ∈ s.filter (fun i ↦
        ringOfIntegersComplexConj E z ∈ ((φ i).padicPrime p).asIdeal), e i) *
      (∏ i ∈ s, φ i (ringOfIntegersComplexConj E z : E) ^ (-(e i : ℤ)))‖ = 1 := by
  rw [Finset.sum_filter, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, norm_prod]
  apply Finset.prod_eq_one
  intro i hi
  have hz' := (mul_comm (ringOfIntegersComplexConj E z) z).trans hz
  rw [norm_mul, norm_pow, norm_zpow,
    (φ i).norm_apply_eq_ite_of_mul_eq_prime p (hφ i hi) hz', TauCeti.norm_natCast_p]
  split_ifs
  · rw [zpow_neg, zpow_natCast, inv_pow, inv_inv]
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    exact inv_mul_cancel₀ (pow_ne_zero _ hp)
  · simp

end TauCeti.ThetaLift
