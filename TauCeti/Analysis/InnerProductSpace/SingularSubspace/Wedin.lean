/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularSubspace.Basic
public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Wedin's `sin Θ` theorem

Let `A, B : E →ₗ[𝕜] F` be linear maps between finite-dimensional real or complex inner product
spaces, `a ≥ 0` and `δ` real. Let `V_B`, `U_B` be the right and left singular subspaces of `B`
for the singular values at least `a + δ`, and `V_A`, `U_A` those of `A` for the singular values
above `a`. Wedin's theorem bounds both directed sines by the perturbation:

`δ * max ‖sin Θ(V_B, V_A)‖ ‖sin Θ(U_B, U_A)‖ ≤ ‖B - A‖`,

where `sin Θ(U, V)` is the directed sine map `Submodule.sinThetaMap U V = P_{Vᗮ} P_U`.

The subspaces are selected by a gap, not by a number of singular values, so no rank or
dimension hypothesis is needed and ties among singular values are allowed. The selections may
be any sets of squared singular values contained in `[(a + δ)², ∞)` for `B` and containing
`(a², ∞)` for `A`.

## Proof outline

With `P`, `P'` the projections onto `V_Aᗮ` and `U_Aᗮ`, the adjoint `B†` expands
`U_B` by at least `a + δ`, `A†` maps `U_Aᗮ` into `V_Aᗮ` with norm at most `a`, and the singular
subspace projections intertwine `B†`. Hence `(a + δ) ‖P_(U_B) P'‖ ≤ a ‖P_(V_B) P‖ + ‖B - A‖`,
and the same with the roles of the left and right subspaces exchanged; the two inequalities
together give the bound.

## Main results

* `LinearMap.mul_norm_starProjection_leftSingularSubspace_le`: the vector form of the one-sided
  inequality, `b ‖P_(U_B) y‖ ≤ (a ‖P_(V_B) P_(V_Aᗮ)‖ + ‖B - A‖) ‖y‖` for `y ∈ U_Aᗮ`.
* `LinearMap.mul_norm_sinThetaMap_leftSingularSubspace_le_add`: the one-sided inequality
  `b ‖sin Θ(U_B, U_A)‖ ≤ a ‖sin Θ(V_B, V_A)‖ + ‖B - A‖`.
* `LinearMap.mul_max_norm_sinThetaMap_singularSubspace_le`: Wedin's `sin Θ` theorem for linear
  maps.
* `Matrix.mul_max_norm_sinThetaMap_singularSubspace_le`: Wedin's `sin Θ` theorem for matrices,
  with the spectral norm.

## References

* G. W. Stewart, J.-G. Sun, *Matrix Perturbation Theory*, Academic Press (1990),
  Theorem V.4.4, p. 262, with (4.1) and Theorem V.4.1, p. 260.
* P.-Å. Wedin, *Perturbation bounds in connection with singular value decomposition*,
  BIT **12** (1972), 99–111.
-/

public section

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **Vector form of the one-sided Wedin inequality.** Let `a ≥ 0` and `b` be real, let the
singular subspaces `U_B`, `V_B` of `B` be selected by a set `s` of squared singular values at
least `b²`, and those `U_A`, `V_A` of `A` by a set `t` containing every squared singular value
above `a²`. Then every `y ∈ U_Aᗮ` satisfies
`b ‖P_(U_B) y‖ ≤ (a ‖P_(V_B) P_(V_Aᗮ)‖ + ‖B - A‖) ‖y‖`. -/
theorem mul_norm_starProjection_leftSingularSubspace_le (A B : E →ₗ[𝕜] F) {s t : Set ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hs : s ⊆ Set.Ici (b ^ 2)) (ht : tᶜ ⊆ Set.Iic (a ^ 2)) {y : F}
    (hy : y ∈ (A.leftSingularSubspace t)ᗮ) :
    b * ‖(B.leftSingularSubspace s).starProjection y‖ ≤
      (a * ‖(B.rightSingularSubspace s).starProjection ∘L
          (A.rightSingularSubspace t)ᗮ.starProjection‖ + ‖(B - A).toContinuousLinearMap‖) *
        ‖y‖ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
  set VB := B.rightSingularSubspace s
  set UB := B.leftSingularSubspace s
  set VA := A.rightSingularSubspace t
  set σ := ‖VB.starProjection ∘L VAᗮ.starProjection‖
  rw [orthogonal_leftSingularSubspace] at hy
  -- `B†` expands `U_B` by at least `b`, and the singular subspace projections intertwine `B†`.
  have h1 : b * ‖UB.starProjection y‖ ≤ ‖VB.starProjection (B.adjoint y)‖ := by
    have h := (B.adjoint.starProjection_leftSingularSubspace_apply s y).symm
    simp only [leftSingularSubspace_adjoint, rightSingularSubspace_adjoint] at h
    rw [← h]
    exact B.adjoint.mul_norm_le_norm_apply_of_mem_rightSingularSubspace hs
      ((B.rightSingularSubspace_adjoint s).symm ▸ UB.starProjection_apply_mem y)
  -- `A†` maps `U_Aᗮ` into `V_Aᗮ`, with norm at most `a`.
  have hAy : A.adjoint y ∈ VAᗮ := by
    rw [orthogonal_rightSingularSubspace]
    exact A.map_adjoint_leftSingularSubspace_le_rightSingularSubspace tᶜ
      (Submodule.mem_map_of_mem hy)
  have hA : ‖A.adjoint y‖ ≤ a * ‖y‖ :=
    A.adjoint.norm_apply_le_mul_norm_of_mem_rightSingularSubspace ha ht
      ((A.rightSingularSubspace_adjoint tᶜ).symm ▸ hy)
  have h2 : ‖VB.starProjection (A.adjoint y)‖ ≤ σ * (a * ‖y‖) := by
    have h := (VB.starProjection ∘L VAᗮ.starProjection).le_opNorm (A.adjoint y)
    rw [ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.2 hAy] at h
    exact h.trans (by gcongr)
  have h3 : ‖VB.starProjection ((B - A).adjoint y)‖ ≤ ‖(B - A).toContinuousLinearMap‖ * ‖y‖ := by
    refine (VB.norm_starProjection_apply_le _).trans ?_
    have h := (B - A).adjoint.toContinuousLinearMap.le_opNorm y
    rwa [adjoint_toContinuousLinearMap, ContinuousLinearMap.adjoint.norm_map] at h
  have hsplit : B.adjoint y = A.adjoint y + (B - A).adjoint y := by
    rw [map_sub, LinearMap.sub_apply, add_sub_cancel]
  rw [hsplit, map_add] at h1
  linarith [norm_add_le (VB.starProjection (A.adjoint y)) (VB.starProjection ((B - A).adjoint y))]

/-- **One-sided Wedin inequality.** Let `a ≥ 0` and `b` be real, let the left and right singular
subspaces of `B` be selected by a set `s` of squared singular values at least `b²`, and those of
`A` by a set `t` containing every squared singular value above `a²`. Then
`b ‖sin Θ(U_B, U_A)‖ ≤ a ‖sin Θ(V_B, V_A)‖ + ‖B - A‖`. -/
theorem mul_norm_sinThetaMap_leftSingularSubspace_le_add (A B : E →ₗ[𝕜] F) {s t : Set ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hs : s ⊆ Set.Ici (b ^ 2)) (ht : tᶜ ⊆ Set.Iic (a ^ 2)) :
    b * ‖(B.leftSingularSubspace s).sinThetaMap (A.leftSingularSubspace t)‖ ≤
      a * ‖(B.rightSingularSubspace s).sinThetaMap (A.rightSingularSubspace t)‖ +
        ‖(B - A).toContinuousLinearMap‖ := by
  rcases le_or_gt b 0 with hb | hb
  · exact (mul_nonpos_of_nonpos_of_nonneg hb (norm_nonneg _)).trans (by positivity)
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
  rw [← ContinuousLinearMap.adjoint.norm_map, Submodule.adjoint_sinThetaMap,
    ← ContinuousLinearMap.adjoint.norm_map (Submodule.sinThetaMap _ _),
    Submodule.adjoint_sinThetaMap, mul_comm b, ← le_div_iff₀ hb]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hb, ContinuousLinearMap.comp_apply, mul_comm _ b]
  refine (A.mul_norm_starProjection_leftSingularSubspace_le B ha hs ht
    (Submodule.starProjection_apply_mem _ y)).trans ?_
  gcongr
  exact Submodule.norm_starProjection_apply_le _ y

/-- **Wedin's `sin Θ` theorem.** Let `a ≥ 0` and `δ` be real, let the left and right singular
subspaces `U_B`, `V_B` of `B` be selected by a set `s` of squared singular values at least
`(a + δ)²`, and those `U_A`, `V_A` of `A` by a set `t` containing every squared singular value
above `a²`. Then `δ * max ‖sin Θ(V_B, V_A)‖ ‖sin Θ(U_B, U_A)‖ ≤ ‖B - A‖`. -/
theorem mul_max_norm_sinThetaMap_singularSubspace_le (A B : E →ₗ[𝕜] F) {s t : Set ℝ}
    {a δ : ℝ} (ha : 0 ≤ a) (hs : s ⊆ Set.Ici ((a + δ) ^ 2)) (ht : tᶜ ⊆ Set.Iic (a ^ 2)) :
    δ * max ‖(B.rightSingularSubspace s).sinThetaMap (A.rightSingularSubspace t)‖
        ‖(B.leftSingularSubspace s).sinThetaMap (A.leftSingularSubspace t)‖ ≤
      ‖(B - A).toContinuousLinearMap‖ := by
  have hU := A.mul_norm_sinThetaMap_leftSingularSubspace_le_add B ha hs ht
  have hV := A.adjoint.mul_norm_sinThetaMap_leftSingularSubspace_le_add B.adjoint ha hs ht
  simp only [leftSingularSubspace_adjoint, rightSingularSubspace_adjoint, ← map_sub,
    adjoint_toContinuousLinearMap, ContinuousLinearMap.adjoint.norm_map] at hV
  rcases le_total ‖(B.rightSingularSubspace s).sinThetaMap (A.rightSingularSubspace t)‖
    ‖(B.leftSingularSubspace s).sinThetaMap (A.leftSingularSubspace t)‖ with h | h
  · rw [max_eq_right h]; nlinarith [mul_le_mul_of_nonneg_left h ha]
  · rw [max_eq_left h]; nlinarith [mul_le_mul_of_nonneg_left h ha]

end LinearMap

open scoped Matrix.Norms.L2Operator in
/-- **Wedin's `sin Θ` theorem** for matrices. Let `A`, `B` be `m × n` matrices over `ℝ` or `ℂ`,
`a ≥ 0` and `δ` real. Let `V_B`, `U_B` be the right and left singular subspaces of `B` for the
singular values at least `a + δ`, and `V_A`, `U_A` those of `A` for the singular values above
`a`. Then `δ * max ‖sin Θ(V_B, V_A)‖ ‖sin Θ(U_B, U_A)‖ ≤ ‖B - A‖` in the spectral norm. -/
theorem Matrix.mul_max_norm_sinThetaMap_singularSubspace_le {𝕜 : Type*} [RCLike 𝕜]
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A B : Matrix m n 𝕜) {a δ : ℝ}
    (ha : 0 ≤ a) :
    δ * max
        ‖((Matrix.toEuclideanLin B).rightSingularSubspace (Set.Ici ((a + δ) ^ 2))).sinThetaMap
          ((Matrix.toEuclideanLin A).rightSingularSubspace (Set.Ioi (a ^ 2)))‖
        ‖((Matrix.toEuclideanLin B).leftSingularSubspace (Set.Ici ((a + δ) ^ 2))).sinThetaMap
          ((Matrix.toEuclideanLin A).leftSingularSubspace (Set.Ioi (a ^ 2)))‖ ≤
      ‖B - A‖ := by
  rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, map_sub]
  exact LinearMap.mul_max_norm_sinThetaMap_singularSubspace_le _ _ ha subset_rfl
    Set.compl_Ioi.subset
