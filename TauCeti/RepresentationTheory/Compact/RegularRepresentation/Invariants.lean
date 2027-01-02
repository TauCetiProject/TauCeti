/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.RegularRepresentation
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.RepresentationTheory.Continuous.Average

/-!
# Functions on a compact group invariant under a subgroup

Let `G` be a compact group and `H` a subgroup of `G`. This file describes the space `L²(G)^H` of
left `H`-invariant functions in `L²(G)`, for the normalized Haar measure, as the invariants of the
restriction to `H` of the left regular representation `TauCeti.leftRegularLp`. The main result is
that the continuous left `H`-invariant functions are dense in it. The subgroup `H` need not be
closed.

The space `C(G)^H` of continuous left `H`-invariant functions is Mathlib's
`ContRepresentation.coindV`, for the trivial representation of `H` and the inclusion of `H` in `G`.

## Main definitions

* `TauCeti.invariantsToLp`: the map from `C(G)^H` to `L²(G)^H`.

## Main results

* `TauCeti.mem_invariants_restrict_leftRegularLp_iff`: an element `v` of `L²(G)` lies in `L²(G)^H`
  if and only if, for every `h ∈ H`, `v (h * x) = v x` for almost every `x`.
* `TauCeti.denseRange_invariantsToLp`: the image of `C(G)^H` is dense in `L²(G)^H`.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]

/-- The coinduction of the trivial representation of a subgroup `H` consists of the continuous left
`H`-invariant functions. -/
theorem mem_coindV_trivial_subgroupSubtype_iff (H : Subgroup G) (f : C(G, 𝕜)) :
    f ∈ (ContRepresentation.trivial 𝕜 H 𝕜).coindV (ContinuousMonoidHom.subgroupSubtype H) ↔
      ∀ (h : H) (x : G), f ((h : G) * x) = f x := by
  simp only [ContRepresentation.mem_coindV, ContinuousMonoidHom.subgroupSubtype_apply,
    ContRepresentation.trivial_apply]

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (H : Subgroup G)

/-- An element of `L²(G)` is fixed by left translation by a subgroup `H` if and only if it is almost
everywhere invariant under left multiplication by each element of `H`. -/
theorem mem_invariants_restrict_leftRegularLp_iff (v : Lp 𝕜 2 (haarProb G)) :
    v ∈ ((leftRegularLp 𝕜 G).restrict H.subtype).invariants ↔
      ∀ h : H, (fun x ↦ v ((h : G) * x)) =ᵐ[haarProb G] v := by
  rw [ContRepresentation.mem_invariants, ← (Equiv.inv H).forall_congr_right]
  refine forall_congr' fun h ↦ ?_
  have hv := coeFn_leftRegularLp (h : G)⁻¹ v
  rw [inv_inv] at hv
  rw [ContRepresentation.restrict_apply_apply, Equiv.inv_apply, H.coe_subtype, H.coe_inv,
    Lp.ext_iff]
  exact ⟨hv.symm.trans, hv.trans⟩

/-- The class in `L²(G)` of a continuous left `H`-invariant function is fixed by left translation by
`H`. -/
theorem toLp_mem_invariants_restrict_leftRegularLp (f : C(G, 𝕜))
    (hf : ∀ (h : H) (x : G), f ((h : G) * x) = f x) :
    ContinuousMap.toLp 2 (haarProb G) 𝕜 f ∈
      ((leftRegularLp 𝕜 G).restrict H.subtype).invariants := by
  refine (ContRepresentation.mem_invariants _).mpr fun h ↦ ?_
  rw [ContRepresentation.restrict_apply_apply, H.coe_subtype, leftRegularLp_toLp]
  congr 1
  ext x
  rw [ContinuousMap.comp_apply, ContinuousMap.coe_mulLeft, ← H.coe_inv, hf]

variable (𝕜) in
/-- The map from the space `C(G)^H` of continuous left `H`-invariant functions to `L²(G)^H`. -/
noncomputable def invariantsToLp :
    (ContRepresentation.trivial 𝕜 H 𝕜).coindV (ContinuousMonoidHom.subgroupSubtype H) →L[𝕜]
      ((leftRegularLp 𝕜 G).restrict H.subtype).invariants :=
  ((ContinuousMap.toLp 2 (haarProb G) 𝕜).comp (Submodule.subtypeL _)).codRestrict _ fun f ↦ by
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    exact toLp_mem_invariants_restrict_leftRegularLp H _
      ((mem_coindV_trivial_subgroupSubtype_iff H _).mp f.property)

/-- As an element of `L²(G)`, the image of `f` is the class of `f`. -/
@[simp]
theorem coe_invariantsToLp
    (f : (ContRepresentation.trivial 𝕜 H 𝕜).coindV (ContinuousMonoidHom.subgroupSubtype H)) :
    (invariantsToLp 𝕜 H f : Lp 𝕜 2 (haarProb G)) = ContinuousMap.toLp 2 (haarProb G) 𝕜 f := by
  rw [invariantsToLp, ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]

variable (𝕜) in
/-- **The continuous left `H`-invariant functions are dense in `L²(G)^H`**, for every subgroup `H`
of the compact group `G`. -/
theorem denseRange_invariantsToLp : DenseRange (invariantsToLp 𝕜 H) := by
  refine Metric.denseRange_iff.mpr fun v ε hε ↦ ?_
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp
    (ContinuousMap.toLp_denseRange (E := 𝕜) (haarProb G) 𝕜 (by norm_num)) v.val ε hε
  let T := ContinuousMap.toLp (E := 𝕜) 2 (haarProb G) 𝕜
  -- `L` is the closure of `H`, and `σ` is its representation on `C(G)` by left translation.
  let L := H.topologicalClosure
  have : CompactSpace L := isCompact_iff_compactSpace.mp H.isClosed_topologicalClosure.isCompact
  let σ := (ContRepresentation.trivial 𝕜 G 𝕜).coind₁.restrict L.subtype
  have hσ_apply (l : L) (φ : C(G, 𝕜)) : σ l φ = φ.comp (.mulLeft (l : G)⁻¹) := by
    ext x
    rw [ContRepresentation.restrict_apply_apply, ContRepresentation.coind₁_apply_apply,
      ContRepresentation.trivial_apply, L.coe_subtype, ContinuousMap.comp_apply,
      ContinuousMap.coe_mulLeft]
  have hσ : Continuous fun l ↦ σ l f := by
    refine (ContinuousMap.curry ⟨fun x : L × G ↦ f ((x.1 : G)⁻¹ * x.2),
      by fun_prop⟩).continuous.congr fun l ↦ ?_
    ext x
    rw [ContinuousMap.curry_apply, ContinuousMap.coe_mk, hσ_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_mulLeft]
  let F := ∫ l, σ l f ∂haarProb L
  have hF (h : H) (x : G) : F ((h : G) * x) = F x := by
    have hinv := (ContRepresentation.mem_invariants _).mp
      (σ.integral_apply_mem_invariants (haarProb L) f) ⟨h, H.le_topologicalClosure h.property⟩⁻¹
    rw [hσ_apply, L.coe_inv, inv_inv] at hinv
    exact congr($hinv x)
  -- By strong continuity, the vector `v` is invariant under `L`.
  have hv {g : G} (hg : g ∈ L) : leftRegularLp 𝕜 G g v.val = v.val := by
    refine closure_minimal (t := {g : G | leftRegularLp 𝕜 G g v.val = v.val}) (fun h hh ↦ ?_)
      (isClosed_eq (continuous_leftRegularLp_apply _) continuous_const) hg
    have hvh := (ContRepresentation.mem_invariants _).mp v.property ⟨h, hh⟩
    rwa [ContRepresentation.restrict_apply_apply, H.coe_subtype] at hvh
  -- The average `F` of `f` over `L` is as close to `v` as `f` is.
  have hball : T F ∈ Metric.closedBall v.val (dist (T f) v.val) := by
    rw [← T.integral_comp_comm hσ.integrable_of_compactSpace]
    refine (convex_closedBall _ _).integral_mem Metric.isClosed_closedBall (.of_forall fun l ↦ ?_)
      (T.continuous.comp hσ).integrable_of_compactSpace
    have h := ((isUnitary_leftRegularLp 𝕜 G).isometry (l : G)).dist_eq (T f) v.val
    rw [leftRegularLp_toLp, hv l.property, ← hσ_apply] at h
    exact h.le
  refine ⟨⟨F, (mem_coindV_trivial_subgroupSubtype_iff H F).mpr hF⟩, ?_⟩
  rw [Subtype.dist_eq, coe_invariantsToLp, dist_comm]
  exact hball.trans_lt (dist_comm v.val _ ▸ hf)

end TauCeti
