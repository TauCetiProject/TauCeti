/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ProjectionLoss

/-!
# Discarded energy from a weighted Bessel compression bound

The squared Frobenius seminorm of the discarded part of a Poincaré map is controlled by two
estimates: a trace bound for its Bessel model and a norm bound for the weighted compression
residual. The latter is a norm of a sum, not a sum of norms, so it can exploit cancellation in
the compression residual. The resulting bound is used separately at each level factor.

The quantitative estimate follows the statement of
`New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_asAlgebraHom_comp_sq_le` in
`grh/src/New/Spanning/Unfolding/Moments.lean` of lsernau/grh-lean (revision `72fead1`).
-/

public section

open LinearMap Module TauCeti.UnitarilyInvariantSeminorm
open scoped InnerProductSpace

namespace Representation

/-- At scale `b ≥ 1`, a model trace of at most `dim S / b⁴` and a weighted residual of squared
Frobenius seminorm at most `dim S / b¹²` give a projection loss of at most `2 * dim S / b⁴`.
The representation may be the restriction of the level-group action to just one factor. -/
theorem sq_frobenius_asAlgebraHom_comp_le_two_mul_inv_pow {𝕜 G S T : Type*}
    [RCLike 𝕜] [Group G] [Fintype G]
    [NormedAddCommGroup S] [InnerProductSpace 𝕜 S] [FiniteDimensional 𝕜 S]
    [NormedAddCommGroup T] [InnerProductSpace 𝕜 T] [FiniteDimensional 𝕜 T]
    (ρ : Representation 𝕜 G T) (hρ : ∀ g v w, ⟪ρ g v, ρ g w⟫_𝕜 = ⟪v, w⟫_𝕜)
    {e : MonoidAlgebra 𝕜 G} (he : IsStarProjection e) (P : S →ₗ[𝕜] T) (R : G → End 𝕜 S)
    {b : ℝ} (hb : 1 ≤ b)
    (htrace : RCLike.re (∑ g, e.coeff g * trace 𝕜 S (R g)) ≤ (b ^ 4)⁻¹ * finrank 𝕜 S)
    (hresidual : frobenius 𝕜 S S (∑ g, e.coeff g • (P.adjoint ∘ₗ ρ g ∘ₗ P - R g)) ^ 2 ≤
      (b ^ 12)⁻¹ * finrank 𝕜 S) :
    frobenius 𝕜 S T (ρ.asAlgebraHom e ∘ₗ P) ^ 2 ≤ 2 * (b ^ 4)⁻¹ * finrank 𝕜 S := by
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hpow : b ^ 8 ≤ b ^ 12 := pow_le_pow_right₀ hb (by norm_num)
  have hinv := inv_anti₀ (pow_pos hb₀ 8) hpow
  let r := frobenius 𝕜 S S (∑ g, e.coeff g • (P.adjoint ∘ₗ ρ g ∘ₗ P - R g))
  have hres : r ^ 2 ≤ ((b ^ 4)⁻¹) ^ 2 * finrank 𝕜 S := by
    rw [inv_pow, ← pow_mul]
    exact hresidual.trans (mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg _))
  have herr : √(finrank 𝕜 S : ℝ) * r ≤ (b ^ 4)⁻¹ * finrank 𝕜 S := by
    refine le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) ?_
    calc
      (√(finrank 𝕜 S : ℝ) * r) ^ 2 = finrank 𝕜 S * r ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      _ ≤ finrank 𝕜 S * (((b ^ 4)⁻¹) ^ 2 * finrank 𝕜 S) := by gcongr
      _ = ((b ^ 4)⁻¹ * finrank 𝕜 S) ^ 2 := by ring
  exact (ρ.sq_frobenius_asAlgebraHom_comp_le_of_weighted_residual hρ he P R).trans
    (by linarith only [htrace, herr])

end Representation
