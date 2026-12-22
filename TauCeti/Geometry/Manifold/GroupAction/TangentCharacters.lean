/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Geometry.Manifold.GroupAction.TangentRepresentation
import TauCeti.Geometry.Manifold.GroupAction.IdentityPrinciple

/-!
# Stabilizer elements are determined by the characters of their tangent rotations

Let a compact group `G`, itself a manifold, act smoothly and effectively on a connected Hausdorff
σ-compact manifold `M` without boundary, and let `x : M`. Suppose that the differentials `dg_x` of
the elements `g` of the stabilizer `G_x` rotate every plane `span(qⱼ, pⱼ)` of a basis
`(q₁, p₁, …, qₙ, pₙ)` of `T_x M` by a character `χⱼ : G_x → S¹`, as in a weight decomposition of
the tangent representation (`TauCeti.tangentRepresentation`). Then two elements of `G_x` with the
same characters are equal (`TauCeti.eq_of_forall_apply_eq_of_tangentRepresentation`): they have
the same differential at `x`, so the quotient of the two fixes `x` with derivative the identity, and
it is `1` by the identity principle for effective compact group actions
(`TauCeti.eq_one_of_mfderiv_eq_id`).
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [ChartedSpace H G] [IsManifold I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [SigmaCompactSpace M] [PreconnectedSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]

include I in
/-- **Elements of the stabilizer are determined by their weights.** Let a compact group act smoothly
and effectively on a connected manifold, and let the differentials `dg_x` of the stabilizer of `x`
rotate every plane `span(qⱼ, pⱼ)` of a basis of `T_x M` by a character `χⱼ`. Two elements of the
stabilizer with the same characters are equal. -/
theorem eq_of_forall_apply_eq_of_tangentRepresentation [FaithfulSMul G M] {x : M}
    (hd : ∀ g ∈ MulAction.stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x)
    {n : ℕ} {b : Module.Basis (Fin n × Fin 2) ℝ E'}
    {χ : Fin n → MulAction.stabilizer G x →ₜ* Circle}
    (hrot : ∀ g k, (tangentRepresentation hd g : E' →L[ℝ] E') (b (k, 0)) =
      (χ k g : ℂ).re • b (k, 0) + (χ k g : ℂ).im • b (k, 1) ∧
      (tangentRepresentation hd g : E' →L[ℝ] E') (b (k, 1)) =
        -(χ k g : ℂ).im • b (k, 0) + (χ k g : ℂ).re • b (k, 1))
    {g g' : MulAction.stabilizer G x} (h : ∀ k, χ k g = χ k g') : g = g' := by
  -- The two elements have the same differential at `x`.
  let T : MulAction.stabilizer G x → E' →L[ℝ] E' := fun g ↦ tangentRepresentation hd g
  have key : (T g : E' →ₗ[ℝ] E') = T g' := b.ext fun ⟨k, i⟩ ↦ by
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · exact ((hrot g k).1.trans (by rw [h k])).trans (hrot g' k).1.symm
    · exact ((hrot g k).2.trans (by rw [h k])).trans (hrot g' k).2.symm
  have hρ : tangentRepresentation hd g = tangentRepresentation hd g' :=
    ContinuousLinearMap.coe_injective key
  -- So `g'⁻¹ g` fixes `x` with derivative the identity, and it is `1`.
  have h1 : tangentRepresentation hd (g'⁻¹ * g) = 1 := by
    rw [map_mul, hρ, ← map_mul, inv_mul_cancel, map_one]
  rw [tangentRepresentation_apply, ContinuousLinearMap.one_def] at h1
  have := eq_one_of_mfderiv_eq_id I' I (p := x) (g'⁻¹ * g).property h1
  exact (inv_mul_eq_one.1 (Subtype.ext this)).symm

end TauCeti
