/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Operator.BilinFormSpace
import TauCeti.Analysis.InnerProductSpace.Projection.Nested

/-!
# Bilinear maps and orthogonal projections

Let `B` be a bilinear map on `E × F`, for inner product spaces `E` and `F`. In orthonormal bases,
`B v w` is a finite sum of the products of the coordinates of `v` and `w` with the values of `B` on
the basis vectors. For orthonormal bases `(e i)` and `(f j)` of two subspaces `U ≤ E` and `V ≤ F`,
the same sum over the vectors of these bases is `B (P_U u) (P_V v)`, where `P_U` and `P_V` are the
orthogonal projections.

The second part of the file estimates how much a sum `∑ d ∈ s, β d (P_U (x d)) (P_V (y d))` changes
when the subspaces increase, for continuous bilinear maps `β d` of norm at most `C`. If `U ≤ U'` and
`V ≤ V'`, the change is at most
`C * (√(∑ ‖x d - P_U (x d)‖²) * √(∑ ‖y d‖²) + √(∑ ‖x d‖²) * √(∑ ‖y d - P_V (y d)‖²))`, uniformly in
`U'` and `V'`. When the vectors `x d` are the increments of a path along a partition, the sums are
Riemann sums for its quadratic variation, and this estimate shows that their finite-dimensional
compressions form a Cauchy family, uniformly over the bilinear forms of norm at most `1`.

## Main results

* `OrthonormalBasis.apply_apply_eq_sum`: a bilinear map in orthonormal coordinates.
* `OrthonormalBasis.sum_sum_smul_apply_apply`: the sum over orthonormal bases of two subspaces is
  the value of the bilinear map at the orthogonal projections.
* `TauCeti.norm_sum_apply_starProjection_sub_le`: the change of a sum of values at projections when
  the subspaces increase, and `TauCeti.norm_sum_apply_self_starProjection_sub_le` for the diagonal
  values `β d (P_U (z d)) (P_U (z d))`.
* `TauCeti.norm_sum_apply_self_sub_apply_starProjection_le`: the comparison of the diagonal values
  with those at the projections.
* `TauCeti.norm_sum_evalL_starProjection_sub_le`: the same bound in the dual of the space of
  continuous bilinear forms.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §26.

## Provenance

The statements are adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/Ito/TraceQuadVariation.lean` by Rémy Degenne,
declarations `sum_sum_evalL_mul_inner` and `abs_sum_sub_apply_starProjection_le`. They are extended
to vector-valued bilinear maps of two variables over `ℝ` or `ℂ`, with a sharper bound.
-/

public section

open scoped InnerProductSpace

section Coordinates

variable {𝕜 E F G ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [AddCommGroup G] [Module 𝕜 G]
  [Fintype ι] [Fintype κ]

/-- A bilinear map in the coordinates of two orthonormal bases. -/
theorem OrthonormalBasis.apply_apply_eq_sum (b : OrthonormalBasis ι 𝕜 E)
    (c : OrthonormalBasis κ 𝕜 F) (B : E →ₗ[𝕜] F →ₗ[𝕜] G) (v : E) (w : F) :
    B v w = ∑ i, ∑ j, (⟪b i, v⟫_𝕜 * ⟪c j, w⟫_𝕜) • B (b i) (c j) := by
  conv_lhs => rw [← b.sum_repr' v, ← c.sum_repr' w]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _

/-- For orthonormal bases of two subspaces, the sum of the values of a bilinear map on the basis
vectors, weighted by the coordinates of `u` and `v`, is its value at the orthogonal projections of
`u` and `v`. -/
theorem OrthonormalBasis.sum_sum_smul_apply_apply {U : Submodule 𝕜 E} {V : Submodule 𝕜 F}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (b : OrthonormalBasis ι 𝕜 U)
    (c : OrthonormalBasis κ 𝕜 V) (B : E →ₗ[𝕜] F →ₗ[𝕜] G) (u : E) (v : F) :
    ∑ i, ∑ j, (⟪(b i : E), u⟫_𝕜 * ⟪(c j : F), v⟫_𝕜) • B (b i) (c j) =
      B (U.starProjection u) (V.starProjection v) := by
  simpa using (b.apply_apply_eq_sum c (B.compl₁₂ U.subtype V.subtype)
    (U.orthogonalProjectionOnto u) (V.orthogonalProjectionOnto v)).symm

end Coordinates

namespace TauCeti

section Estimates

variable {𝕜 E F G κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  {s : Finset κ} {C : ℝ}

/-- **Increasing the subspaces in a sum of bilinear maps at orthogonal projections.** Let `U ≤ U'`
and `V ≤ V'`, and let `β d` be continuous bilinear maps of norm at most `C`. Replacing the
projections of `x d` and `y d` onto `U` and `V` by those onto `U'` and `V'` changes the sum of the
`β d` by an amount controlled by the distances of the `x d` to `U` and of the `y d` to `V`,
uniformly in `U'` and `V'`. -/
theorem norm_sum_apply_starProjection_sub_le {β : κ → E →L[𝕜] F →L[𝕜] G}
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
        ‖x d‖ * ‖y d - V.starProjection (y d)‖) := norm_sum_le_of_le _ fun d hd ↦ ?_
    _ = C * (∑ d ∈ s, ‖x d - U.starProjection (x d)‖ * ‖y d‖ +
        ∑ d ∈ s, ‖x d‖ * ‖y d - V.starProjection (y d)‖) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := by gcongr <;> exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hsplit : β d (U'.starProjection (x d)) (V'.starProjection (y d)) -
      β d (U.starProjection (x d)) (V.starProjection (y d)) =
      β d (U'.starProjection (x d) - U.starProjection (x d)) (V'.starProjection (y d)) +
        β d (U.starProjection (x d)) (V'.starProjection (y d) - V.starProjection (y d)) := by
    rw [(β d).map_sub₂, map_sub]
    abel
  rw [hsplit, mul_add, ← mul_assoc, ← mul_assoc]
  refine norm_add_le_of_le (((β d).le_opNorm₂ _ _).trans ?_) (((β d).le_opNorm₂ _ _).trans ?_)
  · gcongr
    exacts [hβ d hd, Submodule.norm_starProjection_sub_starProjection_le hU _,
      V'.norm_starProjection_apply_le _]
  · gcongr
    exacts [hβ d hd, U.norm_starProjection_apply_le _,
      Submodule.norm_starProjection_sub_starProjection_le hV _]

/-- Increasing the subspace in a sum of diagonal values of bilinear maps at orthogonal projections:
the case `F = E`, `y = x` of `TauCeti.norm_sum_apply_starProjection_sub_le`. -/
theorem norm_sum_apply_self_starProjection_sub_le {β : κ → E →L[𝕜] E →L[𝕜] G}
    (hβ : ∀ d ∈ s, ‖β d‖ ≤ C) {U U' : Submodule 𝕜 E} [U.HasOrthogonalProjection]
    [U'.HasOrthogonalProjection] (hU : U ≤ U') (z : κ → E) :
    ‖∑ d ∈ s, (β d (U'.starProjection (z d)) (U'.starProjection (z d)) -
        β d (U.starProjection (z d)) (U.starProjection (z d)))‖ ≤
      2 * C * (√(∑ d ∈ s, ‖z d‖ ^ 2) * √(∑ d ∈ s, ‖z d - U.starProjection (z d)‖ ^ 2)) :=
  (norm_sum_apply_starProjection_sub_le hβ hU hU z z).trans_eq (by ring)

/-- The error made in a sum of diagonal values of bilinear maps when the vectors are replaced by
their orthogonal projections onto a subspace. -/
theorem norm_sum_apply_self_sub_apply_starProjection_le {β : κ → E →L[𝕜] E →L[𝕜] G}
    (hβ : ∀ d ∈ s, ‖β d‖ ≤ C) (U : Submodule 𝕜 E) [U.HasOrthogonalProjection] (z : κ → E) :
    ‖∑ d ∈ s, (β d (z d) (z d) - β d (U.starProjection (z d)) (U.starProjection (z d)))‖ ≤
      2 * C * (√(∑ d ∈ s, ‖z d‖ ^ 2) * √(∑ d ∈ s, ‖z d - U.starProjection (z d)‖ ^ 2)) := by
  have h := norm_sum_apply_self_starProjection_sub_le hβ (le_top : U ≤ ⊤) z
  simp only [Submodule.starProjection_top, ContinuousLinearMap.id_apply] at h
  exact h

end Estimates

section Dual

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Increasing the subspace in a sum of evaluations of continuous bilinear forms at orthogonal
projections, measured in the dual norm. This is the bound of
`TauCeti.norm_sum_apply_self_starProjection_sub_le`, uniformly over the forms of norm at most
`1`. -/
theorem norm_sum_evalL_starProjection_sub_le (s : Finset κ) {U U' : Submodule ℝ E}
    [U.HasOrthogonalProjection] [U'.HasOrthogonalProjection] (hU : U ≤ U') (z : κ → E) :
    ‖∑ d ∈ s, (BilinFormSpace₂.evalL (U'.starProjection (z d)) (U'.starProjection (z d)) -
        BilinFormSpace₂.evalL (U.starProjection (z d)) (U.starProjection (z d)))‖ ≤
      2 * (√(∑ d ∈ s, ‖z d‖ ^ 2) * √(∑ d ∈ s, ‖z d - U.starProjection (z d)‖ ^ 2)) := by
  simpa using norm_sum_apply_self_starProjection_sub_le
    (fun _ _ ↦ BilinFormSpace₂.norm_evalL_le_one) hU z

end Dual

end TauCeti
