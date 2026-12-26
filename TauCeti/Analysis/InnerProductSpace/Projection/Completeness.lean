/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.RingTheory.Finiteness.Cofinite
public import TauCeti.LinearAlgebra.Projection.ProdEquiv
-- Private: closedness of subspaces containing a closed subspace of finite codimension is used only
-- in a proof.
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Closedness and completeness of projected subspaces

A subspace that admits an orthogonal projection is the range of a continuous idempotent and is
therefore closed. `Submodule.isClosed_of_hasOrthogonalProjection` provides this closedness as
an instance, without assuming ambient completeness. In a complete ambient inner-product space,
such a subspace is itself complete.
Closedness, completeness and existence of an orthogonal projection are equivalent there, so
the intersection of two such subspaces admits an orthogonal projection
(`Submodule.HasOrthogonalProjection.inf`). The orthogonal projection onto a projected subspace
`U` sends any dense set to a set with closure `U`
(`Submodule.closure_image_starProjection_of_dense`). Orthogonality of submodules is invariant under
topological closure (`Submodule.isOrtho_topologicalClosure_left`,
`Submodule.isOrtho_topologicalClosure_right`), and for orthogonal `U` and `V` the closure of `V` is
the orthogonal complement of `U` in the closure of `U ⊔ V`
(`Submodule.IsOrtho.topologicalClosure_sup_inf_orthogonal`).

Every subspace containing a closed subspace `K` of finite codimension is closed, so it is the
whole space as soon as its orthogonal complement is trivial. Hence `K ⊔ S = ⊤` once the only
vector orthogonal to both `K` and `S` is zero (`Submodule.sup_eq_top_of_isClosed_of_coFG`): the
form in which transversality arguments show that a Fredholm range and a space of variations
together span.

The sum `U ⊔ V` of two orthogonal subspaces admitting orthogonal projections equals
`(Uᗮ ⊓ Vᗮ)ᗮ` and is therefore closed (`Submodule.IsOrtho.sup_eq_orthogonal_inf_orthogonal`,
`Submodule.IsOrtho.isClosed_sup`). It also admits an orthogonal projection equal to the sum of the
two projections (`Submodule.IsOrtho.hasOrthogonalProjection_sup`,
`Submodule.IsOrtho.starProjection_sup`).

The completeness observation also appears in
`ForTauCeti/Analysis/InnerProductSpace/ReducingSubspace.lean` of the
[AIQ-Kitware DKPS formalization](https://github.com/AIQ-Kitware/aiq-dkps-formalization)
(Kitware, Inc.; Apache-2.0).
-/

public section

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A submodule is orthogonal to the topological closure of another if and only if it is orthogonal
to the submodule itself. -/
@[simp]
theorem isOrtho_topologicalClosure_right {U V : Submodule 𝕜 E} :
    U ⟂ V.topologicalClosure ↔ U ⟂ V := by
  simp only [isOrtho_iff_le, orthogonal_closure]

/-- The topological closure of a submodule is orthogonal to another submodule if and only if the
submodule itself is orthogonal to it. -/
@[simp]
theorem isOrtho_topologicalClosure_left {U V : Submodule 𝕜 E} :
    U.topologicalClosure ⟂ V ↔ U ⟂ V :=
  isOrtho_comm.trans <| isOrtho_topologicalClosure_right.trans isOrtho_comm

/-- If `U` and `V` are orthogonal, then the closure of `V` is the orthogonal complement of `U` in
the closure of `U ⊔ V`. -/
theorem IsOrtho.topologicalClosure_sup_inf_orthogonal {U V : Submodule 𝕜 E}
    (h : U ⟂ V) : (U ⊔ V).topologicalClosure ⊓ Uᗮ = V.topologicalClosure := by
  refine le_antisymm (fun x hx ↦ ?_) (le_inf (topologicalClosure_mono le_sup_right)
    (topologicalClosure_minimal _ h.symm.le (isClosed_orthogonal _)))
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx.1 ε hε
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.1 hy
  refine ⟨b, hb, lt_of_le_of_lt ?_ hxy⟩
  -- `x - b` is orthogonal to `a`, so subtracting `a` does not make it shorter.
  have hab : inner 𝕜 (x - b) a = 0 :=
    inner_left_of_mem_orthogonal ha (sub_mem hx.2 (h.symm.le hb))
  rw [dist_eq_norm, dist_eq_norm, show x - (a + b) = x - b - a by abel]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [@norm_sub_sq 𝕜 _ _ _ _ (x - b) a, hab]
  simp

/-- A subspace admitting an orthogonal projection is closed, without ambient completeness.
This theorem supplies the `IsClosed` instance for the canonical normed quotient. -/
@[instance]
theorem isClosed_of_hasOrthogonalProjection (U : Submodule 𝕜 E) [U.HasOrthogonalProjection] :
    IsClosed (U : Set E) := by
  rw [← U.range_starProjection]
  exact ContinuousLinearMap.IsIdempotentElem.isClosed_range U.isIdempotentElem_starProjection

/-- If `S` is dense in `E`, then the closure of the image of `S` under the orthogonal projection
onto `U` equals `U`. -/
theorem closure_image_starProjection_of_dense (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
    {S : Set E} (hS : Dense S) :
    closure (U.starProjection '' S) = (U : Set E) := by
  refine Set.Subset.antisymm (closure_minimal ?_ U.isClosed_of_hasOrthogonalProjection) ?_
  · rintro _ ⟨x, -, rfl⟩
    exact U.starProjection_apply_mem x
  · have hrange : Set.range U.starProjection = (U : Set E) := by
      simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using
        congrArg SetLike.coe U.range_starProjection
    rw [← hrange]
    exact U.starProjection.continuous.range_subset_closure_image_dense hS

/-- A subspace admitting an orthogonal projection is complete when the ambient space is. -/
theorem isComplete_coe_of_hasOrthogonalProjection [CompleteSpace E] (U : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] : IsComplete (U : Set E) :=
  (U.isClosed_of_hasOrthogonalProjection).isComplete

variable [CompleteSpace E]

/-- In a complete space, a subspace admitting an orthogonal projection is a complete space.

This is not an instance, since `HasOrthogonalProjection.ofCompleteSpace` goes the other way. -/
theorem completeSpace_coe_of_hasOrthogonalProjection (U : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] : CompleteSpace U :=
  U.isComplete_coe_of_hasOrthogonalProjection.completeSpace_coe

/-- In a complete space, a subspace has an orthogonal projection exactly when it is closed. -/
theorem hasOrthogonalProjection_iff_isClosed {U : Submodule 𝕜 E} :
    U.HasOrthogonalProjection ↔ IsClosed (U : Set E) :=
  ⟨fun _ ↦ U.isClosed_of_hasOrthogonalProjection, fun h ↦
    have := h.isComplete.completeSpace_coe
    .ofCompleteSpace U⟩

/-- In a complete space, a subspace has an orthogonal projection exactly when it is complete. -/
theorem hasOrthogonalProjection_iff_completeSpace {U : Submodule 𝕜 E} :
    U.HasOrthogonalProjection ↔ CompleteSpace U :=
  ⟨fun _ ↦ U.completeSpace_coe_of_hasOrthogonalProjection, fun _ ↦ .ofCompleteSpace U⟩

/-- In a complete space, the intersection of two subspaces admitting orthogonal projections is
closed and so admits an orthogonal projection. -/
instance HasOrthogonalProjection.inf (U V : Submodule 𝕜 E) [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] : (U ⊓ V).HasOrthogonalProjection :=
  hasOrthogonalProjection_iff_isClosed.mpr
    (U.isClosed_of_hasOrthogonalProjection.inter V.isClosed_of_hasOrthogonalProjection)

/-- **A closed subspace of finite codimension and a subspace span when no nonzero vector is
orthogonal to both.** In a complete space, the sum `K ⊔ S` contains the closed subspace `K` of
finite codimension, so it is closed; it is therefore everything once its orthogonal complement
`Kᗮ ⊓ Sᗮ` is trivial. -/
theorem sup_eq_top_of_isClosed_of_coFG {K S : Submodule 𝕜 E} (hK : IsClosed (K : Set E))
    (hKf : K.CoFG) (h : ∀ v ∈ Kᗮ, v ∈ Sᗮ → v = 0) : K ⊔ S = ⊤ := by
  -- `CoFG` is the finite dimensionality of the quotient; put it in scope as an instance.
  have : FiniteDimensional 𝕜 (E ⧸ K) := hKf
  have := hasOrthogonalProjection_iff_isClosed.2
    (isClosed_mono_of_finiteDimensional_quotient hK (le_sup_left (b := S)))
  rw [← orthogonal_eq_bot_iff, eq_bot_iff, ← inf_orthogonal]
  exact fun v hv ↦ h v hv.1 hv.2

end Submodule

namespace Submodule.IsOrtho

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {U V : Submodule 𝕜 E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- The sum of two orthogonal subspaces admitting orthogonal projections is the orthogonal
complement of `Uᗮ ⊓ Vᗮ`. -/
theorem sup_eq_orthogonal_inf_orthogonal (h : U ⟂ V) : U ⊔ V = (Uᗮ ⊓ Vᗮ)ᗮ := by
  set M := (Uᗮ ⊓ Vᗮ)ᗮ
  have hU : U ≤ M := U.le_orthogonal_orthogonal.trans (orthogonal_le inf_le_left)
  have hV : V ≤ Uᗮ ⊓ M :=
    le_inf (isOrtho_iff_le.1 h.symm) (V.le_orthogonal_orthogonal.trans (orthogonal_le inf_le_right))
  -- Split `M` along `U`, then its part in `Uᗮ` along `V`; what is left is orthogonal to itself.
  have hM : Uᗮ ⊓ M = V := by
    rw [← sup_orthogonal_inf_of_hasOrthogonalProjection hV, ← inf_assoc, inf_comm Vᗮ,
      inf_orthogonal_eq_bot, sup_bot_eq]
  rw [← sup_orthogonal_inf_of_hasOrthogonalProjection hU, hM]

/-- The sum of two orthogonal subspaces admitting orthogonal projections is closed. -/
theorem isClosed_sup (h : U ⟂ V) : IsClosed ((U ⊔ V : Submodule 𝕜 E) : Set E) := by
  rw [h.sup_eq_orthogonal_inf_orthogonal]
  exact Submodule.isClosed_orthogonal _

/-- For orthogonal subspaces `U` and `V` admitting orthogonal projections, subtracting the sum of
their orthogonal projections of `x` from `x` leaves a vector orthogonal to `U ⊔ V`. -/
theorem sub_add_starProjection_mem_orthogonal (hUV : U.IsOrtho V) (x : E) :
    x - (U.starProjection x + V.starProjection x) ∈ (U ⊔ V)ᗮ := by
  rw [← Submodule.inf_orthogonal, Submodule.mem_inf]
  refine ⟨?_, ?_⟩
  · have hVx : V.starProjection x ∈ Uᗮ := hUV.symm (V.starProjection_apply_mem x)
    simpa only [sub_add_eq_sub_sub] using
      Submodule.sub_mem _ (U.sub_starProjection_mem_orthogonal x) hVx
  · have hUx : U.starProjection x ∈ Vᗮ := hUV (U.starProjection_apply_mem x)
    simpa only [sub_add_eq_sub_sub, sub_right_comm] using
      Submodule.sub_mem _ (V.sub_starProjection_mem_orthogonal x) hUx

/-- The sum of two orthogonal subspaces admitting orthogonal projections admits an orthogonal
projection. -/
theorem hasOrthogonalProjection_sup (hUV : U.IsOrtho V) :
    (U ⊔ V).HasOrthogonalProjection :=
  ⟨fun x ↦ ⟨U.starProjection x + V.starProjection x,
    Submodule.add_mem_sup (U.starProjection_apply_mem x) (V.starProjection_apply_mem x),
    hUV.sub_add_starProjection_mem_orthogonal x⟩⟩

/-- The orthogonal projection onto the sum of two orthogonal subspaces is the sum of their
orthogonal projections. -/
theorem starProjection_sup (hUV : U.IsOrtho V) :
    letI := hUV.hasOrthogonalProjection_sup
    (U ⊔ V).starProjection = U.starProjection + V.starProjection := by
  let := hUV.hasOrthogonalProjection_sup
  ext x
  exact Submodule.eq_starProjection_of_mem_orthogonal
    (Submodule.add_mem_sup (U.starProjection_apply_mem x) (V.starProjection_apply_mem x))
    (hUV.sub_add_starProjection_mem_orthogonal x)

/-- Under the sum equivalence for orthogonal subspaces, projection to the sum splits into the
two component projections. -/
@[simp]
theorem prodEquivSupOfDisjoint_symm_orthogonalProjectionOnto (hUV : U.IsOrtho V) (x : E) :
    letI := hUV.hasOrthogonalProjection_sup
    (U.prodEquivSupOfDisjoint V hUV.disjoint).symm ((U ⊔ V).orthogonalProjectionOnto x) =
      (U.orthogonalProjectionOnto x, V.orthogonalProjectionOnto x) := by
  let := hUV.hasOrthogonalProjection_sup
  apply (U.prodEquivSupOfDisjoint V hUV.disjoint).injective
  apply Subtype.ext
  simpa only [LinearEquiv.apply_symm_apply, Submodule.coe_prodEquivSupOfDisjoint_apply,
    Submodule.coe_orthogonalProjectionOnto_apply, add_apply] using
    DFunLike.congr_fun hUV.starProjection_sup x

end Submodule.IsOrtho
