/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import TauCeti.Analysis.Normed.Operator.BilinFormSpace
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.Analysis.InnerProductSpace.Projection.Nested

/-!
# Bilinear maps and orthogonal projections

Let `U ≤ E` and `V ≤ F` be subspaces of inner product spaces, with orthogonal projections `P_U` and
`P_V`. This file estimates how much a sum `∑ d ∈ s, β d (P_U (x d)) (P_V (y d))` changes when the
subspaces increase, for continuous bilinear maps `β d` on `E × F` of norm at most `C`. If `U ≤ U'`
and `V ≤ V'`, the change is at most
`C * (√(∑ ‖x d - P_U (x d)‖²) * √(∑ ‖y d‖²) + √(∑ ‖x d‖²) * √(∑ ‖y d - P_V (y d)‖²))`, uniformly in
`U'` and `V'`. The maps `β d` may be semilinear in each variable, along isometric endomorphisms of
the scalars, so that the estimates apply to the complex inner product. The estimates for one pair
of vectors and for the diagonal case need no continuity, only a bound `‖β x y‖ ≤ C * ‖x‖ * ‖y‖`.

If `b` and `c` are orthonormal bases of `U` and `V`, then `β (P_U x) (P_V y)` is the sum of the
`(⟪b i, x⟫ * ⟪c j, y⟫) • β (b i) (c j)` (`OrthonormalBasis.sum_sum_smul_apply_apply`). This file
states this for the evaluations of continuous bilinear forms, summed over a finite family of
vectors.

In the diagonal case `F = E`, `V = U` and `y = x`, when the vectors `x d` are the increments of a
path along a partition, the sums are weighted quadratic-variation sums of the path, with weights
`β d`. The estimate then controls the change of their finite-dimensional compressions, uniformly
over the weights of norm at most `1`.

## Main results

* `Submodule.norm_apply_starProjection_sub_le`: the change of one value `β (P_U x) (P_V y)` when the
  subspaces increase, for a sesquilinear map `β` with `‖β x y‖ ≤ C * ‖x‖ * ‖y‖`.
* `Submodule.norm_sum_apply_starProjection_sub_le`: the change of a sum of diagonal values
  `β d (P_U (z d)) (P_U (z d))` for such maps.
* `TauCeti.norm_sum_apply_starProjection_sub_le`: the change of a sum of values at projections when
  the subspaces increase, and `TauCeti.norm_sum_apply_self_starProjection_sub_le` for the diagonal
  values, both for continuous maps of norm at most `C`.
* `TauCeti.norm_sum_apply_self_sub_apply_starProjection_le`: the comparison of the diagonal values
  with those at the projections.
* `Finset.norm_sum_evalL_starProjection_sub_le`: the same bound in the dual of the space of
  continuous bilinear forms.
* `OrthonormalBasis.sum_smul_evalL_eq_sum_evalL_starProjection`: the sum of the evaluations at the
  projections of a finite family of pairs of vectors, in orthonormal bases of the subspaces.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §26.

## Provenance

The estimates and the expansion in orthonormal bases are adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/Ito/TraceQuadVariation.lean` by Rémy Degenne,
declarations `abs_sum_sub_apply_starProjection_le` and `sum_smul_evalL_apply`. The estimates are
extended to vector-valued sesquilinear maps of two variables over `ℝ` or `ℂ`, with a sharper bound.
-/

public section

namespace Submodule

variable {𝕜 E F G κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [SeminormedAddCommGroup G] [Module 𝕜 G]
  {σ τ : 𝕜 →+* 𝕜} {C : ℝ}

/-- **Increasing the subspaces in a sesquilinear map at orthogonal projections**: if
`‖B x y‖ ≤ C * ‖x‖ * ‖y‖`, the values of `B` at the projections of `(x, y)` onto `U' × V'` and onto
smaller subspaces `U × V` differ by an amount controlled by the distances of `x` to `U` and of `y`
to `V`. -/
theorem norm_apply_starProjection_sub_le {U U' : Submodule 𝕜 E} {V V' : Submodule 𝕜 F}
    [U.HasOrthogonalProjection] [U'.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    [V'.HasOrthogonalProjection] (hU : U ≤ U') (hV : V ≤ V') {B : E →ₛₗ[σ] F →ₛₗ[τ] G}
    (hB : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖) (x : E) (y : F) :
    ‖B (U'.starProjection x) (V'.starProjection y) - B (U.starProjection x) (V.starProjection y)‖ ≤
      C * (‖x - U.starProjection x‖ * ‖y‖ + ‖x‖ * ‖y - V.starProjection y‖) := by
  rcases le_total C 0 with hC | hC
  · -- If `C ≤ 0`, then `‖B x y‖ = 0` for all `x` and `y`, and the right-hand side is nonnegative.
    have hB0 (x : E) (y : F) : ‖B x y‖ ≤ 0 := (hB x y).trans <|
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hC (norm_nonneg x))
        (norm_nonneg y)
    refine ((norm_sub_le _ _).trans (add_nonpos (hB0 _ _) (hB0 _ _))).trans ?_
    rw [mul_add, ← mul_assoc, ← mul_assoc]
    exact add_nonneg ((norm_nonneg _).trans (hB _ _)) ((norm_nonneg _).trans (hB _ _))
  have key : B (U'.starProjection x) (V'.starProjection y) -
      B (U.starProjection x) (V.starProjection y) =
      B (U'.starProjection x - U.starProjection x) (V'.starProjection y) +
        B (U.starProjection x) (V'.starProjection y - V.starProjection y) := by
    simp only [map_sub, LinearMap.sub_apply]
    abel
  rw [key, mul_add, ← mul_assoc, ← mul_assoc]
  refine norm_add_le_of_le ((hB _ _).trans ?_) ((hB _ _).trans ?_)
  · gcongr
    exacts [norm_starProjection_sub_starProjection_le hU x, V'.norm_starProjection_apply_le y]
  · gcongr
    exacts [U.norm_starProjection_apply_le x, norm_starProjection_sub_starProjection_le hV y]

/-- **Increasing the subspace in a sum of diagonal values of sesquilinear maps at orthogonal
projections**: if `‖B d x y‖ ≤ C * ‖x‖ * ‖y‖` for all `d` in a finite set `s`, the sums over `s` of
the values of `B d` at the projections of `(z d, z d)` onto `U'` and onto a smaller subspace `U`
differ by an amount controlled by the distances of the `z d` to `U`, uniformly in `U'`. -/
theorem norm_sum_apply_starProjection_sub_le {U U' : Submodule 𝕜 E} [U.HasOrthogonalProjection]
    [U'.HasOrthogonalProjection] (hU : U ≤ U') (s : Finset κ) {B : κ → E →ₛₗ[σ] E →ₛₗ[τ] G}
    (hB : ∀ d ∈ s, ∀ x y, ‖B d x y‖ ≤ C * ‖x‖ * ‖y‖) (z : κ → E) :
    ‖∑ d ∈ s, (B d (U'.starProjection (z d)) (U'.starProjection (z d)) -
        B d (U.starProjection (z d)) (U.starProjection (z d)))‖ ≤
      2 * C * (√(∑ d ∈ s, ‖z d‖ ^ 2) * √(∑ d ∈ s, ‖z d - U.starProjection (z d)‖ ^ 2)) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨d₀, hd₀⟩
  · simp
  rcases lt_or_ge C 0 with hC | hC
  · -- If `C < 0`, the bound on `B d₀ x x` forces every vector `x` to vanish.
    have hE (x : E) : x = 0 := by
      have := (norm_nonneg _).trans (hB d₀ hd₀ x x)
      rw [mul_assoc] at this
      exact norm_eq_zero.1 <| mul_self_eq_zero.1 <|
        (nonpos_of_mul_nonneg_right this hC).antisymm (mul_self_nonneg _)
    simp [hE]
  calc _ ≤ ∑ d ∈ s, 2 * C * (‖z d‖ * ‖z d - U.starProjection (z d)‖) :=
        norm_sum_le_of_le s fun d hd ↦
          (norm_apply_starProjection_sub_le hU hU (hB d hd) (z d) (z d)).trans_eq (by ring)
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        gcongr
        exact Real.sum_mul_le_sqrt_mul_sqrt s _ _

end Submodule

namespace TauCeti

section Estimates

variable {𝕜 E F G κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  {σ τ : 𝕜 →+* 𝕜} [RingHomIsometric σ] [RingHomIsometric τ] {s : Finset κ} {C : ℝ}

/-- **Increasing the subspaces in a sum of sesquilinear maps at orthogonal projections.** Let
`U ≤ U'` and `V ≤ V'`, and let `β d` be continuous sesquilinear maps of norm at most `C`: each is
semilinear in both variables, along isometric endomorphisms `σ` and `τ` of `𝕜`. Replacing the
projections of `x d` and `y d` onto `U` and `V` by those onto `U'` and `V'` changes the sum of the
`β d` by an amount controlled by the distances of the `x d` to `U` and of the `y d` to `V`,
uniformly in `U'` and `V'`. -/
theorem norm_sum_apply_starProjection_sub_le {β : κ → E →SL[σ] F →SL[τ] G}
    (hβ : ∀ d ∈ s, ‖β d‖ ≤ C) {U U' : Submodule 𝕜 E} {V V' : Submodule 𝕜 F}
    [U.HasOrthogonalProjection] [U'.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    [V'.HasOrthogonalProjection] (hU : U ≤ U') (hV : V ≤ V') (x : κ → E) (y : κ → F) :
    ‖∑ d ∈ s, (β d (U'.starProjection (x d)) (V'.starProjection (y d)) -
        β d (U.starProjection (x d)) (V.starProjection (y d)))‖ ≤
      C * (√(∑ d ∈ s, ‖x d - U.starProjection (x d)‖ ^ 2) * √(∑ d ∈ s, ‖y d‖ ^ 2) +
        √(∑ d ∈ s, ‖x d‖ ^ 2) * √(∑ d ∈ s, ‖y d - V.starProjection (y d)‖ ^ 2)) := by
  obtain rfl | ⟨d₀, hd₀⟩ := s.eq_empty_or_nonempty
  · simp
  have hC : 0 ≤ C := (norm_nonneg (β d₀)).trans (hβ d₀ hd₀)
  calc _ ≤ ∑ d ∈ s, C * (‖x d - U.starProjection (x d)‖ * ‖y d‖ +
        ‖x d‖ * ‖y d - V.starProjection (y d)‖) := norm_sum_le_of_le _ fun d hd ↦
      Submodule.norm_apply_starProjection_sub_le hU hV (B := (β d).toLinearMap₁₂)
        (fun _ _ ↦ (β d).le_of_opNorm₂_le_of_le (hβ d hd) le_rfl le_rfl) (x d) (y d)
    _ = C * (∑ d ∈ s, ‖x d - U.starProjection (x d)‖ * ‖y d‖ +
        ∑ d ∈ s, ‖x d‖ * ‖y d - V.starProjection (y d)‖) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := by gcongr <;> exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- Increasing the subspace in a sum of diagonal values of sesquilinear maps at orthogonal
projections: the case `F = E`, `y = x` of `TauCeti.norm_sum_apply_starProjection_sub_le`. -/
theorem norm_sum_apply_self_starProjection_sub_le {β : κ → E →SL[σ] E →SL[τ] G}
    (hβ : ∀ d ∈ s, ‖β d‖ ≤ C) {U U' : Submodule 𝕜 E} [U.HasOrthogonalProjection]
    [U'.HasOrthogonalProjection] (hU : U ≤ U') (z : κ → E) :
    ‖∑ d ∈ s, (β d (U'.starProjection (z d)) (U'.starProjection (z d)) -
        β d (U.starProjection (z d)) (U.starProjection (z d)))‖ ≤
      2 * C * (√(∑ d ∈ s, ‖z d‖ ^ 2) * √(∑ d ∈ s, ‖z d - U.starProjection (z d)‖ ^ 2)) :=
  (norm_sum_apply_starProjection_sub_le hβ hU hU z z).trans_eq (by ring)

/-- The error made in a sum of diagonal values of sesquilinear maps when the vectors are replaced by
their orthogonal projections onto a subspace. -/
theorem norm_sum_apply_self_sub_apply_starProjection_le {β : κ → E →SL[σ] E →SL[τ] G}
    (hβ : ∀ d ∈ s, ‖β d‖ ≤ C) (U : Submodule 𝕜 E) [U.HasOrthogonalProjection] (z : κ → E) :
    ‖∑ d ∈ s, (β d (z d) (z d) - β d (U.starProjection (z d)) (U.starProjection (z d)))‖ ≤
      2 * C * (√(∑ d ∈ s, ‖z d‖ ^ 2) * √(∑ d ∈ s, ‖z d - U.starProjection (z d)‖ ^ 2)) := by
  have h := norm_sum_apply_self_starProjection_sub_le hβ (le_top : U ≤ ⊤) z
  simp only [Submodule.starProjection_top, ContinuousLinearMap.id_apply] at h
  exact h

end Estimates

end TauCeti

section Dual

open TauCeti
open scoped InnerProductSpace

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Increasing the subspace in a sum of evaluations of continuous bilinear forms at orthogonal
projections, measured in the dual norm. This is the bound of
`TauCeti.norm_sum_apply_self_starProjection_sub_le`, uniformly over the forms of norm at most
`1`. -/
theorem Finset.norm_sum_evalL_starProjection_sub_le (s : Finset κ) {U U' : Submodule ℝ E}
    [U.HasOrthogonalProjection] [U'.HasOrthogonalProjection] (hU : U ≤ U') (z : κ → E) :
    ‖∑ d ∈ s, (BilinFormSpace₂.evalL (U'.starProjection (z d)) (U'.starProjection (z d)) -
        BilinFormSpace₂.evalL (U.starProjection (z d)) (U.starProjection (z d)))‖ ≤
      2 * (√(∑ d ∈ s, ‖z d‖ ^ 2) * √(∑ d ∈ s, ‖z d - U.starProjection (z d)‖ ^ 2)) := by
  simpa using norm_sum_apply_self_starProjection_sub_le
    (fun _ _ ↦ BilinFormSpace₂.norm_evalL_le_one) hU z

/-- For orthonormal bases `b` of `U` and `c` of `V`, the combination of the evaluations at the pairs
`(b i, c j)` with coefficients `∑ d ∈ s, ⟪b i, x d⟫ * ⟪c j, y d⟫` is the sum over `d ∈ s` of the
evaluations at the projections of `(x d, y d)` onto `U × V`. -/
theorem OrthonormalBasis.sum_smul_evalL_eq_sum_evalL_starProjection {F ι ι' : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι] [Fintype ι'] {U : Submodule ℝ E}
    {V : Submodule ℝ F} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (b : OrthonormalBasis ι ℝ U) (c : OrthonormalBasis ι' ℝ V) (s : Finset κ) (x : κ → E)
    (y : κ → F) :
    ∑ i, ∑ j, (∑ d ∈ s, ⟪(b i : E), x d⟫_ℝ * ⟪(c j : F), y d⟫_ℝ) •
        BilinFormSpace₂.evalL (b i : E) (c j : F) =
      ∑ d ∈ s, BilinFormSpace₂.evalL (U.starProjection (x d)) (V.starProjection (y d)) := by
  have h (d : κ) := b.sum_sum_smul_apply_apply c
    (BilinFormSpace₂.evalL (F := E) (F' := F)).toLinearMap₁₂ (x d) (y d)
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply] at h
  simp only [← h, Finset.sum_smul]
  rw [Finset.sum_comm (s := s)]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

end Dual
