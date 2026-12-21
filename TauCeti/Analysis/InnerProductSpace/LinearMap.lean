/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# The inner product as a continuous sesquilinear map

Forgetting the continuity of the inner product `innerSL 𝕜 : E →L⋆[𝕜] E →L[𝕜] 𝕜` gives the
sesquilinear map `innerₛₗ 𝕜` (`ContinuousLinearMap.toLinearMap₁₂_innerSL`); over `ℝ` this is the
bilinear form `innerₗ E`, which is defined as `innerₛₗ ℝ`. Together with the conversion rules
of `TauCeti/Topology/Algebra/Module/Spaces/ContinuousLinearMap.lean`, this turns metric lowerings
`innerSL ℝ ∘L T` into the bilinear forms `innerₗ E ∘ₗ T`, to which the algebraic API of bilinear
forms applies.

An operator `T` whose matrix coefficients satisfy `‖⟪η, T ξ⟫‖ ≤ C ‖ξ‖ ‖η‖` has norm at most `C`
(`ContinuousLinearMap.opNorm_le_of_norm_inner_le`), and the coefficients of a bilinear map `T`
into a real inner product space satisfy `|⟪T a b, c⟫| ≤ ‖T‖ ‖a‖ ‖b‖ ‖c‖`
(`ContinuousLinearMap.abs_inner_apply₂_le`). An operator `D` with
`⟪D f, g⟫ = ⟪H (T f), T g⟫ + ⟪w, S f g⟫` has norm at most `‖T‖² ‖H‖ + ‖S‖ ‖w‖`
(`ContinuousLinearMap.opNorm_le_of_forall_inner_eq`); this is the pointwise bound for the Hessian
of a composition `u ∘ Φ`, with `T = DΦ` and `S = D²Φ`.

A linear map multiplying all norms by `c` multiplies inner products by `c²`
(`LinearMap.inner_map_map_of_norm_map_eq_mul`); this generalises the case `c = 1` of
`LinearIsometry.inner_map_map`. A conjugate-linear isometry conjugates inner products
(`LinearIsometry.inner_map_map_eq_conj`). When it is involutive the resulting pairing is symmetric.
-/

public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

/-- Forgetting continuity of the inner product gives the sesquilinear map `innerₛₗ 𝕜`. -/
@[simp]
theorem toLinearMap₁₂_innerSL {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] :
    toLinearMap₁₂ (innerSL 𝕜 : E →L⋆[𝕜] E →L[𝕜] 𝕜) = innerₛₗ 𝕜 :=
  LinearMap.ext₂ fun _ _ ↦ by
    rw [toLinearMap₁₂_apply_apply_apply, innerSL_apply_apply, innerₛₗ_apply_apply]

/-- An operator whose matrix coefficients satisfy `‖⟪η, T ξ⟫‖ ≤ C ‖ξ‖ ‖η‖` has norm at most `C`.
This is `ContinuousLinearMap.opNorm_le_of_re_inner_le` with the bound on all vectors. -/
theorem opNorm_le_of_norm_inner_le {𝕜 G G' : Type*} [RCLike 𝕜] [NormedAddCommGroup G]
    [InnerProductSpace 𝕜 G] [NormedAddCommGroup G'] [InnerProductSpace 𝕜 G']
    {T : G →L[𝕜] G'} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ξ η, ‖⟪η, T ξ⟫_𝕜‖ ≤ C * ‖ξ‖ * ‖η‖) : ‖T‖ ≤ C :=
  opNorm_le_of_re_inner_le hC fun ξ η hξ hη ↦ by
    rw [← inner_conj_symm, RCLike.conj_re]
    simpa [hξ, hη] using (RCLike.re_le_norm _).trans (h ξ η)

/-- The coefficients of a continuous bilinear map `T` into a real inner product space satisfy
`|⟪T a b, c⟫| ≤ ‖T‖ ‖a‖ ‖b‖ ‖c‖`. -/
theorem abs_inner_apply₂_le {E F G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (T : E →L[ℝ] F →L[ℝ] G) (a : E) (b : F) (c : G) :
    |⟪T a b, c⟫_ℝ| ≤ ‖T‖ * ‖a‖ * ‖b‖ * ‖c‖ :=
  (abs_real_inner_le_norm _ _).trans (by gcongr; exact T.le_opNorm₂ a b)

/-- If `⟪D f, g⟫ = ⟪H (T f), T g⟫ + ⟪w, S f g⟫` for all `f` and `g`, with `‖T‖ ≤ L` and
`‖S‖ ≤ M`, then `‖D‖ ≤ L² ‖H‖ + M ‖w‖`. For `D` the Hessian of `u ∘ Φ`, `H` and `w` the Hessian
and gradient of `u`, `T = DΦ` and `S = D²Φ`, this is the pointwise bound for the Hessian under a
change of variables. -/
theorem opNorm_le_of_forall_inner_eq {E F G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] {D : E →L[ℝ] E} {H : F →L[ℝ] F} {T : E →L[ℝ] F}
    {S : E →L[ℝ] E →L[ℝ] G} {w : G} {L M : ℝ}
    (hD : ∀ f g : E, ⟪D f, g⟫_ℝ = ⟪H (T f), T g⟫_ℝ + ⟪w, S f g⟫_ℝ) (hT : ‖T‖ ≤ L)
    (hS : ‖S‖ ≤ M) :
    ‖D‖ ≤ L ^ 2 * ‖H‖ + M * ‖w‖ := by
  have hL : 0 ≤ L := (norm_nonneg _).trans hT
  have hM : 0 ≤ M := (norm_nonneg S).trans hS
  refine opNorm_le_of_re_inner_le (by positivity) fun f g hf hg => ?_
  rw [RCLike.re_to_real, hD f g]
  have hTv (v : E) (hv : ‖v‖ = 1) : ‖T v‖ ≤ L :=
    (T.le_opNorm v).trans (by rw [hv, mul_one]; exact hT)
  have h1 : ⟪H (T f), T g⟫_ℝ ≤ L ^ 2 * ‖H‖ :=
    calc _ ≤ ‖H (T f)‖ * ‖T g‖ := real_inner_le_norm _ _
      _ ≤ (‖H‖ * L) * L := by
        gcongr
        · exact (H.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hTv f hf) (norm_nonneg _))
        · exact hTv g hg
      _ = L ^ 2 * ‖H‖ := by ring
  have h2 : ⟪w, S f g⟫_ℝ ≤ M * ‖w‖ :=
    calc _ ≤ ‖w‖ * ‖S f g‖ := real_inner_le_norm _ _
      _ ≤ ‖w‖ * M := by
        gcongr
        refine (S.le_opNorm₂ f g).trans ?_
        rw [hf, hg, mul_one, mul_one]
        exact hS
      _ = M * ‖w‖ := mul_comm _ _
  linarith

end ContinuousLinearMap

namespace LinearMap

/-- A linear map multiplying norms by `c` multiplies inner products by `c²`, by polarization. -/
theorem inner_map_map_of_norm_map_eq_mul {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (T : E →ₗ[𝕜] F)
    {c : ℝ} (hT : ∀ x, ‖T x‖ = c * ‖x‖) (x y : E) :
    ⟪T x, T y⟫_𝕜 = ((c ^ 2 : ℝ) : 𝕜) * ⟪x, y⟫_𝕜 := by
  rw [inner_eq_sum_norm_sq_div_four (T x), inner_eq_sum_norm_sq_div_four x y]
  simp only [← map_add, ← map_sub, ← map_smul, hT]
  push_cast
  ring

end LinearMap

namespace LinearIsometry

open scoped ComplexConjugate

variable {𝕜 E E' : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [SeminormedAddCommGroup E'] [InnerProductSpace 𝕜 E']

/-- A conjugate-linear isometry conjugates the inner product: `⟪f x, f y⟫ = conj ⟪x, y⟫`. -/
@[simp]
theorem inner_map_map_eq_conj (f : E →ₗᵢ⋆[𝕜] E') (x y : E) :
    ⟪f x, f y⟫_𝕜 = conj ⟪x, y⟫_𝕜 := by
  -- Polarize: `f` turns `x ∓ I • y` into `f x ± I • f y`, which swaps the imaginary terms.
  have h₁ : f x - (RCLike.I : 𝕜) • f y = f (x + (RCLike.I : 𝕜) • y) := by
    simp [map_add, map_smulₛₗ, sub_eq_add_neg]
  have h₂ : f x + (RCLike.I : 𝕜) • f y = f (x - (RCLike.I : 𝕜) • y) := by
    simp [map_sub, map_smulₛₗ]
  rw [inner_eq_sum_norm_sq_div_four (f x), inner_eq_sum_norm_sq_div_four x, h₁, h₂, ← map_add,
    ← map_sub, norm_map, norm_map, norm_map, norm_map]
  simp only [map_div₀, map_add, map_sub, map_mul, map_pow, RCLike.conj_ofReal, RCLike.conj_I,
    map_ofNat]
  ring

/-- The pairing associated to an involutive conjugate-linear isometry is symmetric. -/
theorem inner_map_comm_of_involutive (J : E →ₗᵢ⋆[𝕜] E) (hJ : Function.Involutive J) (x y : E) :
    ⟪x, J y⟫_𝕜 = ⟪y, J x⟫_𝕜 := by
  have h := J.inner_map_map_eq_conj (J x) y
  rwa [hJ, inner_conj_symm] at h

/-- An involutive semilinear isometry gives a symmetric pairing for any real inner product
inducing the given norm. -/
theorem real_inner_map_comm_of_involutive {R F : Type*} [Semiring R] {σ : R →+* R}
    [SeminormedAddCommGroup F] [Module R F] [InnerProductSpace ℝ F]
    (J : F →ₛₗᵢ[σ] F) (hJ : Function.Involutive J) (x y : F) :
    inner ℝ x (J y) = inner ℝ y (J x) := by
  have h : ‖x + J y‖ = ‖y + J x‖ := by
    rw [← J.norm_map (x + J y), map_add, hJ, add_comm]
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    J.norm_map, J.norm_map, h, sub_right_comm]

end LinearIsometry
