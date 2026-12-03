/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.SingularValues

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The `k`-volume growth of a linear map

For a continuous linear map `B : E →L[ℝ] F` between finite-dimensional real inner product spaces,
`TauCeti.wedgeNorm k B` is the operator norm `‖⋀ᵏ B‖` of the exterior power
`exteriorPower.map k B` on Mathlib's inner product spaces `⋀[ℝ]^k E` and `⋀[ℝ]^k F`. It is the
largest factor by which `B` multiplies the `k`-dimensional volume of a parallelepiped.

Since `‖⋀ᵏ B‖ = σ₀(B) ⋯ σ_{k-1}(B)` is the product of the `k` largest singular values of `B`
(`LinearMap.norm_exteriorPower_map_eq_prod_singularValues`), the volume growth recovers the
operator norm in degree one and `|det B|` in the top degree of an endomorphism, it is positive
exactly up to the rank of `B`, and it is log-concave in `k` because the singular values decrease.
The logarithms `log ‖⋀ᵏ A_n‖` of the volume growths of the products `A_n` of a linear cocycle
are subadditive; their growth rates are the sums of the largest Lyapunov exponents.

## Main definitions

* `TauCeti.wedgeNorm k B`: the operator norm of the `k`-th exterior power of `B`.

## Main results

* `TauCeti.wedgeNorm_eq_prod_singularValues`: `‖⋀ᵏ B‖ = σ₀(B) ⋯ σ_{k-1}(B)`.
* `TauCeti.wedgeNorm_one`: `‖⋀¹ B‖ = ‖B‖`.
* `TauCeti.wedgeNorm_finrank`: `‖⋀ᵈ B‖ = |det B|` for an endomorphism of a space of
  dimension `d`.
* `TauCeti.wedgeNorm_mul_wedgeNorm_le_sq`: log-concavity,
  `‖⋀ᵏ B‖ ‖⋀ᵏ⁺² B‖ ≤ ‖⋀ᵏ⁺¹ B‖²`.
* `TauCeti.wedgeNorm_pos_iff`: `‖⋀ᵏ B‖ > 0` exactly when `k` is at most the rank of `B`, and
  `TauCeti.wedgeNorm_pos`: an invertible endomorphism has positive volume growth in every degree
  `k ≤ dim E`.
* `TauCeti.wedgeNorm_le_norm_pow`: `‖⋀ᵏ B‖ ≤ ‖B‖ᵏ`.

## References

* L. Barreira, *Lyapunov Exponents*, Birkhäuser, 2017, (7.1) on p. 137 and (7.2) on p. 138.
-/

public section

noncomputable section

open Module Finset

namespace TauCeti

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The `k`-volume growth `‖⋀ᵏ B‖` of a continuous linear map `B` between finite-dimensional real
inner product spaces: the operator norm of `exteriorPower.map k B` for Mathlib's inner product on
`⋀[ℝ]^k`. It is the largest factor by which `B` multiplies `k`-dimensional volumes. -/
def wedgeNorm (k : ℕ) (B : E →L[ℝ] F) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (exteriorPower.map k (B : E →ₗ[ℝ] F))‖

/-- Unfolds `wedgeNorm` to the operator norm of the exterior power of the underlying linear map,
the form in which the exterior-power norm lemmas of
`TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic` are stated. -/
theorem wedgeNorm_def (k : ℕ) (B : E →L[ℝ] F) :
    wedgeNorm k B = ‖LinearMap.toContinuousLinearMap (exteriorPower.map k (B : E →ₗ[ℝ] F))‖ :=
  (rfl)

/-- The volume growth is nonnegative. -/
theorem wedgeNorm_nonneg (k : ℕ) (B : E →L[ℝ] F) : 0 ≤ wedgeNorm k B :=
  (wedgeNorm_def k B).symm ▸ ContinuousLinearMap.opNorm_nonneg _

/-- The `k`-volume growth of `B` is the product of the `k` largest singular values of `B`. -/
theorem wedgeNorm_eq_prod_singularValues (k : ℕ) (B : E →L[ℝ] F) :
    wedgeNorm k B = ∏ i ∈ range k, (B : E →ₗ[ℝ] F).singularValues i :=
  (B : E →ₗ[ℝ] F).norm_exteriorPower_map_eq_prod_singularValues k

/-- In degree zero the volume growth is `1`, the norm of the identity of `⋀⁰ = ℝ`. -/
@[simp]
theorem wedgeNorm_zero (B : E →L[ℝ] F) : wedgeNorm 0 B = 1 := by
  simp [wedgeNorm_eq_prod_singularValues]

/-- Passing from degree `k` to degree `k + 1` multiplies the volume growth by the `k`-th singular
value. -/
theorem wedgeNorm_succ (k : ℕ) (B : E →L[ℝ] F) :
    wedgeNorm (k + 1) B = wedgeNorm k B * (B : E →ₗ[ℝ] F).singularValues k := by
  simp only [wedgeNorm_eq_prod_singularValues, prod_range_succ]

/-- **Degree one.** The first exterior power recovers the operator norm: `‖⋀¹ B‖ = ‖B‖`. -/
@[simp]
theorem wedgeNorm_one (B : E →L[ℝ] F) : wedgeNorm 1 B = ‖B‖ := by
  rw [wedgeNorm_succ, wedgeNorm_zero, one_mul,
    ← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
    LinearMap.toContinuousLinearMap_coe]

/-- The volume growth in degree `k` is at most the `k`-th power of the operator norm. -/
theorem wedgeNorm_le_norm_pow (k : ℕ) (B : E →L[ℝ] F) : wedgeNorm k B ≤ ‖B‖ ^ k := by
  set σ := (B : E →ₗ[ℝ] F).singularValues
  rw [wedgeNorm_eq_prod_singularValues, ← wedgeNorm_one, wedgeNorm_eq_prod_singularValues,
    prod_range_one]
  calc ∏ i ∈ range k, σ i ≤ ∏ _i ∈ range k, σ 0 :=
        prod_le_prod₀ (fun i _ ↦ (B : E →ₗ[ℝ] F).singularValues_nonneg i)
          fun i _ ↦ (B : E →ₗ[ℝ] F).singularValues_antitone (Nat.zero_le i)
    _ = σ 0 ^ k := by rw [prod_const, card_range]

/-- In the dimension of the source, the volume growth is Mathlib's norm determinant
`LinearMap.normDet`, the factor by which `B` scales the volume of the whole source space. -/
theorem wedgeNorm_finrank_eq_normDet (B : E →L[ℝ] F) :
    wedgeNorm (finrank ℝ E) B = (B : E →ₗ[ℝ] F).normDet := by
  rw [wedgeNorm_eq_prod_singularValues, LinearMap.normDet_eq_prod_singularValues]

/-- **Top degree.** For an endomorphism of a space of dimension `d`, `‖⋀ᵈ B‖ = |det B|`. -/
theorem wedgeNorm_finrank (B : E →L[ℝ] E) :
    wedgeNorm (finrank ℝ E) B = |LinearMap.det (B : E →ₗ[ℝ] E)| := by
  rw [wedgeNorm_finrank_eq_normDet, LinearMap.normDet_eq_abs_det]

/-- **Log-concavity.** `‖⋀ᵏ B‖ ‖⋀ᵏ⁺² B‖ ≤ ‖⋀ᵏ⁺¹ B‖²`, so `k ↦ log ‖⋀ᵏ B‖` is concave where it is
finite: the factor `σ_{k+1}(B)` gained from degree `k + 1` to `k + 2` is at most the factor
`σ_k(B)` gained from degree `k` to `k + 1`. -/
theorem wedgeNorm_mul_wedgeNorm_le_sq (k : ℕ) (B : E →L[ℝ] F) :
    wedgeNorm k B * wedgeNorm (k + 2) B ≤ wedgeNorm (k + 1) B ^ 2 := by
  set σ := (B : E →ₗ[ℝ] F).singularValues
  rw [wedgeNorm_succ (k + 1), wedgeNorm_succ k]
  have hσ : σ (k + 1) ≤ σ k := (B : E →ₗ[ℝ] F).singularValues_antitone (Nat.le_succ k)
  have h₀ : 0 ≤ wedgeNorm k B ^ 2 * σ k :=
    mul_nonneg (sq_nonneg _) ((B : E →ₗ[ℝ] F).singularValues_nonneg k)
  calc wedgeNorm k B * (wedgeNorm k B * σ k * σ (k + 1))
      = wedgeNorm k B ^ 2 * σ k * σ (k + 1) := by ring
    _ ≤ wedgeNorm k B ^ 2 * σ k * σ k := mul_le_mul_of_nonneg_left hσ h₀
    _ = (wedgeNorm k B * σ k) ^ 2 := by ring

/-- The volume growth in degree `k` vanishes exactly when `k` exceeds the rank of `B`. -/
theorem wedgeNorm_eq_zero_iff {k : ℕ} {B : E →L[ℝ] F} :
    wedgeNorm k B = 0 ↔ finrank ℝ (LinearMap.range (B : E →ₗ[ℝ] F)) < k := by
  rw [wedgeNorm_eq_prod_singularValues, prod_eq_zero_iff]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ((B : E →ₗ[ℝ] F).singularValues_eq_zero_iff_le_finrank_range.1 h).trans_lt
      (mem_range.1 hi)
  · exact fun hk ↦ ⟨_, mem_range.2 hk, (B : E →ₗ[ℝ] F).singularValues_finrank_range_self⟩

/-- The volume growth in degree `k` is positive exactly when `k` is at most the rank of `B`. -/
theorem wedgeNorm_pos_iff {k : ℕ} {B : E →L[ℝ] F} :
    0 < wedgeNorm k B ↔ k ≤ finrank ℝ (LinearMap.range (B : E →ₗ[ℝ] F)) := by
  rw [(wedgeNorm_nonneg k B).lt_iff_ne', Ne, wedgeNorm_eq_zero_iff, not_lt]

/-- Beyond the dimension of the source, `⋀ᵏ E` is zero and so is the volume growth. -/
theorem wedgeNorm_of_finrank_lt {k : ℕ} (B : E →L[ℝ] F) (hk : finrank ℝ E < k) :
    wedgeNorm k B = 0 :=
  wedgeNorm_eq_zero_iff.2 ((LinearMap.finrank_range_le (B : E →ₗ[ℝ] F)).trans_lt hk)

/-- An injective linear map has positive volume growth in every degree `k ≤ dim E`. -/
theorem wedgeNorm_pos_of_injective {B : E →L[ℝ] F} (hB : Function.Injective B) {k : ℕ}
    (hk : k ≤ finrank ℝ E) : 0 < wedgeNorm k B := by
  rwa [wedgeNorm_pos_iff, LinearMap.finrank_range_of_inj hB]

/-- **Positivity.** An invertible endomorphism has positive volume growth in every degree
`k ≤ dim E`. -/
theorem wedgeNorm_pos {B : E →L[ℝ] E} (hB : IsUnit B) {k : ℕ} (hk : k ≤ finrank ℝ E) :
    0 < wedgeNorm k B :=
  wedgeNorm_pos_of_injective (ContinuousLinearMap.isUnit_iff_bijective.1 hB).injective hk

end TauCeti
