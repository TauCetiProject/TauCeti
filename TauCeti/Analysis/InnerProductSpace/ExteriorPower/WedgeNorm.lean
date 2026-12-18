/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.SingularValues
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic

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
* `ContinuousLinearMap.log_wedgeNorm_add_log_wedgeNorm_le`: its logarithmic form
  `log ‖⋀ᵏB‖ + log ‖⋀ᵏ⁺²B‖ ≤ 2 log ‖⋀ᵏ⁺¹B‖`, for `k + 2` at most the rank of `B`.
* `ContinuousLinearMap.wedgeNorm_pos_iff`: `0 < ‖⋀ᵏB‖` exactly when `k` is at most the rank of
  `B`, and `ContinuousLinearMap.wedgeNorm_pos`: an injective `B` has `0 < ‖⋀ᵏB‖` for `k ≤ dim E`.
* `ContinuousLinearMap.abs_log_wedgeNorm_le`: `|log ‖⋀ᵏB‖| ≤ k (log⁺ ‖B‖ + log⁺ ‖B'‖)` for a left
  inverse `B'` of `B`.
* `ContinuousLinearMap.wedgeNorm_finrank_sub_one_mul_minimalStretch`: the least singular value
  times `‖⋀ᵈ⁻¹B‖` is `‖⋀ᵈB‖`, for `d = dim E > 0`; hence
  `ContinuousLinearMap.log_inv_norm_inverse_eq_sub`: `log ‖B⁻¹‖⁻¹ = log ‖⋀ᵈB‖ - log ‖⋀ᵈ⁻¹B‖` for
  an invertible endomorphism.

## References

* L. Barreira, *Lyapunov Exponents*, Birkhäuser, 2017, (7.1) and (7.2), pp. 137–138.
-/

public section

noncomputable section

open Module Finset
open scoped Ring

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

/-- **Log-concavity, logarithmic form.** If `k + 2` is at most the rank of `B`, then
`log ‖⋀ᵏB‖ + log ‖⋀ᵏ⁺²B‖ ≤ 2 log ‖⋀ᵏ⁺¹B‖`. Without the rank condition this can fail, by the
convention `Real.log 0 = 0`. -/
theorem log_wedgeNorm_add_log_wedgeNorm_le {k : ℕ} {B : E →L[ℝ] F}
    (hk : k + 2 ≤ finrank ℝ (LinearMap.range (B : E →ₗ[ℝ] F))) :
    Real.log (wedgeNorm k B) + Real.log (wedgeNorm (k + 2) B) ≤
      2 * Real.log (wedgeNorm (k + 1) B) := by
  have hpos : ∀ j ≤ k + 2, 0 < wedgeNorm j B := fun j hj ↦ wedgeNorm_pos_iff.2 (hj.trans hk)
  calc Real.log (wedgeNorm k B) + Real.log (wedgeNorm (k + 2) B)
      = Real.log (wedgeNorm k B * wedgeNorm (k + 2) B) :=
        (Real.log_mul (hpos k (by omega)).ne' (hpos (k + 2) le_rfl).ne').symm
    _ ≤ Real.log (wedgeNorm (k + 1) B ^ 2) :=
        Real.log_le_log (mul_pos (hpos k (by omega)) (hpos (k + 2) le_rfl))
          (wedgeNorm_mul_wedgeNorm_le_sq k B)
    _ = 2 * Real.log (wedgeNorm (k + 1) B) := by simp [Real.log_pow]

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

/-- On a nonzero space of dimension `d`, the volume growth in the top degree is the volume growth
in degree `d - 1` times the least singular value: `‖⋀ᵈ⁻¹B‖ ℓ(B) = ‖⋀ᵈB‖`. -/
theorem wedgeNorm_finrank_sub_one_mul_minimalStretch [Nontrivial E] (B : E →L[ℝ] F) :
    wedgeNorm (finrank ℝ E - 1) B * (B : E →ₗ[ℝ] F).minimalStretch = wedgeNorm (finrank ℝ E) B := by
  rw [LinearMap.minimalStretch_def, ← wedgeNorm_succ, Nat.sub_add_cancel finrank_pos]

/-- The logarithmic volume growth in degree `k` of a map `B` with a left inverse `B'` is at most
`k (log⁺ ‖B‖ + log⁺ ‖B'‖)` in absolute value. For `k > dim E` the left-hand side is `0` by the
convention `Real.log 0 = 0`. -/
theorem abs_log_wedgeNorm_le (k : ℕ) {B : E →L[ℝ] F} {B' : F →L[ℝ] E}
    (hB : B'.comp B = ContinuousLinearMap.id ℝ E) :
    |Real.log (wedgeNorm k B)| ≤ k * (Real.posLog ‖B‖ + Real.posLog ‖B'‖) := by
  rcases lt_or_ge (finrank ℝ E) k with hk | hk
  · rw [wedgeNorm_eq_zero_of_finrank_lt B hk, Real.log_zero, abs_zero]
    exact mul_nonneg k.cast_nonneg (add_nonneg Real.posLog_nonneg Real.posLog_nonneg)
  have hinj : Function.Injective B :=
    Function.LeftInverse.injective (g := B') fun x ↦ by simpa using congr($hB x)
  have hpos := wedgeNorm_pos hinj hk
  have hid : 1 ≤ wedgeNorm k (ContinuousLinearMap.id ℝ E) :=
    (le_mul_iff_one_le_left (wedgeNorm_pos Function.injective_id hk)).1
      (wedgeNorm_comp_le k (ContinuousLinearMap.id ℝ E) (ContinuousLinearMap.id ℝ E))
  have hinv : (wedgeNorm k B)⁻¹ ≤ ‖B'‖ ^ k := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    calc 1 ≤ wedgeNorm k (B'.comp B) := hB ▸ hid
      _ ≤ wedgeNorm k B' * wedgeNorm k B := wedgeNorm_comp_le k B' B
      _ ≤ ‖B'‖ ^ k * wedgeNorm k B := by gcongr; exact wedgeNorm_le_norm_pow k B'
  rw [Real.abs_log_eq_posLog_add_posLog_inv, mul_add, ← Real.posLog_pow, ← Real.posLog_pow]
  exact add_le_add (Real.posLog_le_posLog (by linarith) (wedgeNorm_le_norm_pow k B))
    (Real.posLog_le_posLog (by linarith [inv_pos.2 hpos]) hinv)

/-- The logarithm of the conorm `‖B⁻¹‖⁻¹` of an invertible endomorphism is the difference of its
logarithmic volume growths in the degrees `dim E` and `dim E - 1`. On the zero space both sides
are `0`. -/
theorem log_inv_norm_inverse_eq_sub {B : E →L[ℝ] E} (hB : IsUnit B) :
    Real.log ‖B⁻¹ʳ‖⁻¹ =
      Real.log (wedgeNorm (finrank ℝ E) B) - Real.log (wedgeNorm (finrank ℝ E - 1) B) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [finrank_zero_of_subsingleton, Subsingleton.elim (B⁻¹ʳ) 0]
  obtain ⟨u, rfl⟩ := hB
  -- `e` is `u` as a continuous linear equivalence; `e` and `e.symm` act as `u` and `u⁻¹`.
  set e : E ≃L[ℝ] E := ContinuousLinearEquiv.unitsEquiv ℝ E u
  have hℓ : ((u : E →L[ℝ] E) : E →ₗ[ℝ] E).minimalStretch * ‖(u : E →L[ℝ] E)⁻¹ʳ‖ = 1 := by
    rw [Ring.inverse_unit]
    exact LinearMap.minimalStretch_mul_norm_symm e.toLinearEquiv
  have hpos : 0 < ((u : E →L[ℝ] E) : E →ₗ[ℝ] E).minimalStretch :=
    (LinearMap.minimalStretch_pos_iff _).2 e.injective
  rw [← wedgeNorm_finrank_sub_one_mul_minimalStretch, Real.log_mul
    (wedgeNorm_pos e.injective (Nat.sub_le _ _)).ne' hpos.ne', eq_inv_of_mul_eq_one_left hℓ,
    add_sub_cancel_left]

end ContinuousLinearMap
