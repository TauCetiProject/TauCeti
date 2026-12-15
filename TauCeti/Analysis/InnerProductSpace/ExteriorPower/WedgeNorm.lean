/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.SingularValues
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# The `k`-volume growth of a linear map

For a continuous linear map `B : E →L[ℝ] F` between finite-dimensional real inner product spaces,
`ContinuousLinearMap.wedgeNorm k B` is the operator norm `‖⋀ᵏB‖` of the `k`-th exterior power
`exteriorPower.map k B` on Mathlib's inner product spaces `⋀[ℝ]^k E` and `⋀[ℝ]^k F`. It is the
largest factor by which `B` multiplies `k`-dimensional volumes, and it is the product
`σ₀(B) ⋯ σ_{k-1}(B)` of the `k` largest singular values of `B`
(`LinearMap.norm_exteriorPower_map_eq_prod_singularValues`). This file records the consequences of
that product formula used for volume growth along linear cocycles.

## Main results

* `ContinuousLinearMap.wedgeNorm_eq_prod_singularValues`: `‖⋀ᵏB‖ = ∏_{i < k} σᵢ(B)`.
* `ContinuousLinearMap.wedgeNorm_one`: `‖⋀¹B‖ = ‖B‖`, and
  `ContinuousLinearMap.wedgeNorm_le_norm_pow`: `‖⋀ᵏB‖ ≤ ‖B‖ᵏ`.
* `ContinuousLinearMap.wedgeNorm_finrank_eq_normDet`: `‖⋀ᵈB‖ = normDet B` for `d = dim E`, and
  `ContinuousLinearMap.wedgeNorm_finrank`: `‖⋀ᵈB‖ = |det B|` for an endomorphism.
* `ContinuousLinearMap.wedgeNorm_mul_wedgeNorm_le_sq`: the log-concavity
  `‖⋀ᵏB‖ ‖⋀ᵏ⁺²B‖ ≤ ‖⋀ᵏ⁺¹B‖²`.
* `ContinuousLinearMap.wedgeNorm_pos_iff`: `0 < ‖⋀ᵏB‖` exactly when `k` is at most the rank of
  `B`, and `ContinuousLinearMap.wedgeNorm_pos`: an injective `B` has `0 < ‖⋀ᵏB‖` for `k ≤ dim E`.

## References

* L. Barreira, *Lyapunov Exponents*, Birkhäuser, 2017, (7.1) and (7.2), pp. 137–138.
-/

public section

noncomputable section

open Module Finset

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The `k`-volume growth `‖⋀ᵏB‖` of a continuous linear map `B` between finite-dimensional real
inner product spaces: the operator norm of its `k`-th exterior power `exteriorPower.map k B`, for
Mathlib's inner products on `⋀[ℝ]^k E` and `⋀[ℝ]^k F`. -/
def wedgeNorm (k : ℕ) (B : E →L[ℝ] F) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (exteriorPower.map k (B : E →ₗ[ℝ] F))‖

/-- Unfolding `wedgeNorm`: the operator norm of `exteriorPower.map k B`. -/
theorem wedgeNorm_def (k : ℕ) (B : E →L[ℝ] F) :
    wedgeNorm k B = ‖LinearMap.toContinuousLinearMap (exteriorPower.map k (B : E →ₗ[ℝ] F))‖ :=
  (rfl)

/-- The `k`-volume growth of `B` is the product of the `k` largest singular values of `B`. -/
theorem wedgeNorm_eq_prod_singularValues (k : ℕ) (B : E →L[ℝ] F) :
    wedgeNorm k B = ∏ i ∈ range k, (B : E →ₗ[ℝ] F).singularValues i :=
  LinearMap.norm_exteriorPower_map_eq_prod_singularValues _ k

/-- Volume growth in any fixed degree is continuous in the operator norm. -/
@[fun_prop]
theorem continuous_wedgeNorm (k : ℕ) : Continuous fun B : E →L[ℝ] F ↦ wedgeNorm k B := by
  simp only [wedgeNorm_eq_prod_singularValues, ← singularValue_eq_linearMap_singularValues]
  exact continuous_finsetProd _ fun i _ ↦ NNReal.continuous_coe.comp (continuous_singularValue i)

/-- The `k`-volume growth is nonnegative. -/
theorem wedgeNorm_nonneg (k : ℕ) (B : E →L[ℝ] F) : 0 ≤ wedgeNorm k B :=
  opNorm_nonneg _

/-- The volume growth of a composition is at most the product of the volume growths. -/
theorem wedgeNorm_comp_le {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] (k : ℕ) (C : F →L[ℝ] G) (B : E →L[ℝ] F) :
    wedgeNorm k (C.comp B) ≤ wedgeNorm k C * wedgeNorm k B := by
  simpa only [wedgeNorm_def, toLinearMap_comp] using
    LinearMap.norm_exteriorPower_map_comp_le (C : F →ₗ[ℝ] G) (B : E →ₗ[ℝ] F) k

/-- Logarithmic volume growth is subadditive under composition whenever the composite
has positive volume growth in degree `k`. -/
theorem log_wedgeNorm_comp_le {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] {k : ℕ} {C : F →L[ℝ] G} {B : E →L[ℝ] F}
    (h : 0 < wedgeNorm k (C.comp B)) :
    Real.log (wedgeNorm k (C.comp B)) ≤ Real.log (wedgeNorm k C) + Real.log (wedgeNorm k B) := by
  have hle := wedgeNorm_comp_le k C B
  obtain ⟨hC, hB⟩ := mul_ne_zero_iff.mp (h.trans_le hle).ne'
  rw [← Real.log_mul hC hB]
  exact Real.log_le_log h hle

/-- Precomposing with a map `B` that has a right inverse `B'` changes the logarithmic volume
growth by at most a constant depending only on `B` and `B'`; for an invertible `B` take
`B' = B⁻¹`. No positivity is assumed: `‖⋀ᵏC‖` and `‖⋀ᵏ(C ∘ B)‖` vanish together, and then both
logarithms are `0`. -/
theorem abs_log_wedgeNorm_comp_sub_log_wedgeNorm_le {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] (k : ℕ) (C : F →L[ℝ] G) {B : E →L[ℝ] F}
    {B' : F →L[ℝ] E} (hB : B.comp B' = ContinuousLinearMap.id ℝ F) :
    |Real.log (wedgeNorm k (C.comp B)) - Real.log (wedgeNorm k C)| ≤
      max |Real.log (wedgeNorm k B)| |Real.log (wedgeNorm k B')| := by
  have hC : (C.comp B).comp B' = C := by rw [comp_assoc, hB, comp_id]
  have hle := wedgeNorm_comp_le k (C.comp B) B'
  rw [hC] at hle
  rcases (wedgeNorm_nonneg k C).eq_or_lt with h0 | hpos
  · have h0' : wedgeNorm k (C.comp B) = 0 :=
      le_antisymm (by simpa [← h0] using wedgeNorm_comp_le k C B) (wedgeNorm_nonneg k _)
    simp [← h0, h0']
  · have hpos' : 0 < wedgeNorm k (C.comp B) :=
      (wedgeNorm_nonneg k _).lt_of_ne' fun h ↦ hpos.not_ge (by simpa [h] using hle)
    have h₁ := log_wedgeNorm_comp_le hpos'
    have h₂ := log_wedgeNorm_comp_le (C := C.comp B) (B := B') (hC ▸ hpos)
    rw [hC] at h₂
    grind

/-- The `0`-th exterior power multiplies `0`-dimensional volumes by `1`. -/
@[simp]
theorem wedgeNorm_zero_left (B : E →L[ℝ] F) : wedgeNorm 0 B = 1 := by
  simp [wedgeNorm_eq_prod_singularValues]

/-- Raising the degree by one multiplies the volume growth by the next singular value:
`‖⋀ᵏ⁺¹B‖ = ‖⋀ᵏB‖ σₖ(B)`. -/
theorem wedgeNorm_succ (k : ℕ) (B : E →L[ℝ] F) :
    wedgeNorm (k + 1) B = wedgeNorm k B * (B : E →ₗ[ℝ] F).singularValues k := by
  simp only [wedgeNorm_eq_prod_singularValues, prod_range_succ]

/-- **Degree one.** The first exterior power recovers the operator norm: `‖⋀¹B‖ = ‖B‖`. -/
@[simp]
theorem wedgeNorm_one (B : E →L[ℝ] F) : wedgeNorm 1 B = ‖B‖ := by
  rw [wedgeNorm_succ, wedgeNorm_zero_left, one_mul,
    ← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
  -- The inverse of `toContinuousLinearMap` forgets continuity, so the round trip is the identity.
  rw [← LinearMap.coe_toContinuousLinearMap_symm, LinearEquiv.apply_symm_apply]

/-- The `k`-volume growth is at most the `k`-th power of the operator norm: `‖⋀ᵏB‖ ≤ ‖B‖ᵏ`. -/
theorem wedgeNorm_le_norm_pow (k : ℕ) (B : E →L[ℝ] F) : wedgeNorm k B ≤ ‖B‖ ^ k := by
  set A : E →ₗ[ℝ] F := (B : E →ₗ[ℝ] F)
  rw [wedgeNorm_eq_prod_singularValues, ← wedgeNorm_one, wedgeNorm_eq_prod_singularValues,
    prod_range_one]
  calc ∏ i ∈ range k, A.singularValues i ≤ ∏ _i ∈ range k, A.singularValues 0 :=
        prod_le_prod₀ (fun i _ ↦ A.singularValues_nonneg i)
          fun i _ ↦ A.singularValues_antitone (Nat.zero_le i)
    _ = A.singularValues 0 ^ k := by rw [prod_const, card_range]

/-- **Top degree.** The `dim E`-th exterior power of `B : E →L[ℝ] F` multiplies volumes by the
Jacobian `LinearMap.normDet B`. -/
theorem wedgeNorm_finrank_eq_normDet (B : E →L[ℝ] F) :
    wedgeNorm (finrank ℝ E) B = (B : E →ₗ[ℝ] F).normDet := by
  rw [wedgeNorm_eq_prod_singularValues, LinearMap.normDet_eq_prod_singularValues]

/-- **Top degree, endomorphisms.** The top exterior power of an endomorphism multiplies volumes by
`|det B|`. -/
theorem wedgeNorm_finrank (B : E →L[ℝ] E) :
    wedgeNorm (finrank ℝ E) B = |LinearMap.det (B : E →ₗ[ℝ] E)| := by
  rw [wedgeNorm_finrank_eq_normDet, LinearMap.normDet_eq_abs_det]

/-- **Log-concavity.** `‖⋀ᵏB‖ ‖⋀ᵏ⁺²B‖ ≤ ‖⋀ᵏ⁺¹B‖²`, so `k ↦ log ‖⋀ᵏB‖` is concave where it is
finite. -/
theorem wedgeNorm_mul_wedgeNorm_le_sq (k : ℕ) (B : E →L[ℝ] F) :
    wedgeNorm k B * wedgeNorm (k + 2) B ≤ wedgeNorm (k + 1) B ^ 2 := by
  set A : E →ₗ[ℝ] F := (B : E →ₗ[ℝ] F)
  have hσ : A.singularValues (k + 1) ≤ A.singularValues k :=
    A.singularValues_antitone (Nat.le_succ k)
  have h := mul_le_mul_of_nonneg_left hσ
    (mul_nonneg (sq_nonneg (wedgeNorm k B)) (A.singularValues_nonneg k))
  rw [wedgeNorm_succ (k + 1), wedgeNorm_succ]
  linear_combination h

/-- **Positivity.** The `k`-volume growth of `B` is positive exactly when `k` is at most the rank
of `B`. -/
theorem wedgeNorm_pos_iff {k : ℕ} {B : E →L[ℝ] F} :
    0 < wedgeNorm k B ↔ k ≤ finrank ℝ (LinearMap.range (B : E →ₗ[ℝ] F)) := by
  set A : E →ₗ[ℝ] F := (B : E →ₗ[ℝ] F)
  rw [(wedgeNorm_nonneg k B).lt_iff_ne', wedgeNorm_eq_prod_singularValues, prod_ne_zero_iff,
    ← range_subset_range]
  refine forall₂_congr fun i _ ↦ ?_
  rw [mem_range, ← A.singularValues_pos_iff_lt_finrank_range,
    (A.singularValues_nonneg i).lt_iff_ne']

/-- The `k`-volume growth of `B` vanishes exactly when `k` exceeds the rank of `B`; in particular
it vanishes for `k > dim E`. -/
@[simp]
theorem wedgeNorm_eq_zero_iff {k : ℕ} {B : E →L[ℝ] F} :
    wedgeNorm k B = 0 ↔ finrank ℝ (LinearMap.range (B : E →ₗ[ℝ] F)) < k := by
  rw [← not_le, ← wedgeNorm_pos_iff, (wedgeNorm_nonneg k B).lt_iff_ne', not_not]

/-- Beyond the dimension of the source the `k`-volume growth vanishes, since `⋀ᵏE = 0`. -/
theorem wedgeNorm_eq_zero_of_finrank_lt {k : ℕ} (B : E →L[ℝ] F) (hk : finrank ℝ E < k) :
    wedgeNorm k B = 0 :=
  wedgeNorm_eq_zero_iff.2 ((LinearMap.finrank_range_le (B : E →ₗ[ℝ] F)).trans_lt hk)

/-- **Positivity for injective maps.** An injective `B` has positive `k`-volume growth for every
`k ≤ dim E`. -/
theorem wedgeNorm_pos {B : E →L[ℝ] F} (hB : Function.Injective B) {k : ℕ}
    (hk : k ≤ finrank ℝ E) : 0 < wedgeNorm k B := by
  rwa [wedgeNorm_pos_iff, LinearMap.finrank_range_of_inj (f := (B : E →ₗ[ℝ] F)) hB]

end ContinuousLinearMap
