/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.RegularRepresentation
public import TauCeti.RepresentationTheory.Continuous.Coinduced
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.RepresentationTheory.Continuous.Average

/-!
# Functions on a compact group invariant under a subgroup

Let `G` be a compact group, `H` a subgroup of `G` and `E` a normed space. This file describes the
space `Lᵖ(G, E)^H` of left `H`-invariant functions in `Lᵖ(G, E)`, for the normalized Haar measure,
as the invariants of the restriction to `H` of the left regular representation
`MeasureTheory.Measure.leftRegular`. The main result is that the continuous left `H`-invariant
functions are dense in it, for `1 ≤ p < ∞` and `E` complete. The subgroup `H` need not be closed.

The space `C(G, E)^H` of continuous left `H`-invariant functions is Mathlib's
`ContRepresentation.coindV`, for the trivial representation of `H` on `E` and the inclusion of `H`
in `G`.

For `p = 2` and scalar values, `MeasureTheory.Measure.leftRegular` is `TauCeti.leftRegularLp`
(`TauCeti.leftRegularLp_eq_leftRegular`).

## Main definitions

* `TauCeti.invariantsToLp`: the map from `C(G, E)^H` to `Lᵖ(G, E)^H`.

## Main results

* `TauCeti.mem_invariants_restrict_leftRegularLp_iff`: an element `v` of `L²(G)` lies in `L²(G)^H`
  if and only if, for every `h ∈ H`, `v (h * x) = v x` for almost every `x`. The criterion for
  `Lᵖ(G, E)` is `MeasureTheory.Measure.mem_invariants_restrict_leftRegular_iff`.
* `TauCeti.denseRange_invariantsToLp`: the image of `C(G, E)^H` is dense in `Lᵖ(G, E)^H`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- An element of `L²(G)` is fixed by left translation by a subgroup `H` if and only if it is almost
everywhere invariant under left multiplication by each element of `H`. -/
theorem mem_invariants_restrict_leftRegularLp_iff {𝕜 : Type*} [RCLike 𝕜] (H : Subgroup G)
    (v : Lp 𝕜 2 (haarProb G)) :
    v ∈ ((leftRegularLp 𝕜 G).restrict H.subtype).invariants ↔
      ∀ h : H, (fun x ↦ v ((h : G) * x)) =ᵐ[haarProb G] v := by
  rw [leftRegularLp_eq_leftRegular]
  exact (haarProb G).mem_invariants_restrict_leftRegular_iff 2 H.subtype

variable {𝕜 E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  [SecondCountableTopologyEither G E] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The class in `Lᵖ(G, E)` of a continuous function that is invariant under left multiplication by
each `φ h`, for a homomorphism `φ : H →* G`, is fixed by left translation by each `φ h`. -/
theorem toLp_mem_invariants_restrict_leftRegular {H : Type*} [Monoid H] (φ : H →* G) (f : C(G, E))
    (hf : ∀ (h : H) (x : G), f (φ h * x) = f x) :
    ContinuousMap.toLp p (haarProb G) 𝕜 f ∈
      (((haarProb G).leftRegular 𝕜 E p).restrict φ).invariants := by
  refine (ContRepresentation.mem_invariants _).mpr fun h ↦ ?_
  rw [ContRepresentation.restrict_apply_apply, Measure.leftRegular_apply]
  refine (Lp.compMeasurePreserving_toLp 𝕜 f (.mulLeft (φ h)⁻¹)
    (measurePreserving_mul_left (haarProb G) (φ h)⁻¹)).trans ?_
  congr 1
  ext x
  rw [ContinuousMap.comp_apply, ContinuousMap.coe_mulLeft, ← hf h, mul_inv_cancel_left]

variable (H : Subgroup G)

variable (𝕜 E) in
/-- The map from the space `C(G, E)^H` of continuous left `H`-invariant functions to
`Lᵖ(G, E)^H`. -/
noncomputable def invariantsToLp :
    (ContRepresentation.trivial 𝕜 H E).coindV (ContinuousMonoidHom.subgroupSubtype H) →L[𝕜]
      (((haarProb G).leftRegular 𝕜 E p).restrict H.subtype).invariants :=
  ((ContinuousMap.toLp p (haarProb G) 𝕜).comp (Submodule.subtypeL _)).codRestrict _ fun f ↦ by
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    exact toLp_mem_invariants_restrict_leftRegular p H.subtype _
      ((ContRepresentation.mem_coindV_trivial_subgroupSubtype_iff H _).mp f.property)

/-- As an element of `Lᵖ(G, E)`, the image of `f` is the class of `f`. -/
@[simp]
theorem coe_invariantsToLp
    (f : (ContRepresentation.trivial 𝕜 H E).coindV (ContinuousMonoidHom.subgroupSubtype H)) :
    (invariantsToLp 𝕜 E p H f : Lp E p (haarProb G)) =
      ContinuousMap.toLp p (haarProb G) 𝕜 f := by
  rw [invariantsToLp, ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]

variable (𝕜 E) {p} in
/-- **The continuous left `H`-invariant functions are dense in `Lᵖ(G, E)^H`**, for every subgroup
`H` of the compact group `G`, every Banach space `E` and `1 ≤ p < ∞`. -/
theorem denseRange_invariantsToLp [NormedSpace ℝ E] [CompleteSpace E] (hp : p ≠ ∞) :
    DenseRange (invariantsToLp 𝕜 E p H) := by
  refine Metric.denseRange_iff.mpr fun v ε hε ↦ ?_
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp
    (ContinuousMap.toLp_denseRange E (haarProb G) ℝ hp) v.val ε hε
  let T := ContinuousMap.toLp (E := E) p (haarProb G) ℝ
  -- `L` is the closure of `H`, and `σ` is its representation on `C(G, E)` by left translation.
  let L := H.topologicalClosure
  have : CompactSpace L := isCompact_iff_compactSpace.mp H.isClosed_topologicalClosure.isCompact
  let σ := (ContRepresentation.trivial ℝ G E).coind₁.restrict L.subtype
  have hσ_apply (l : L) (φ : C(G, E)) : σ l φ = φ.comp (.mulLeft (l : G)⁻¹) := by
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
  have hv {g : G} (hg : g ∈ L) : (haarProb G).leftRegular 𝕜 E p g v.val = v.val := by
    refine closure_minimal (t := {g : G | (haarProb G).leftRegular 𝕜 E p g v.val = v.val})
      (fun h hh ↦ ?_)
      (isClosed_eq ((haarProb G).continuous_leftRegular_apply p hp _) continuous_const) hg
    have hvh := (ContRepresentation.mem_invariants _).mp v.property ⟨h, hh⟩
    rwa [ContRepresentation.restrict_apply_apply, H.coe_subtype] at hvh
  -- The average `F` of `f` over `L` is as close to `v` as `f` is.
  have hball : T F ∈ Metric.closedBall v.val (dist (T f) v.val) := by
    rw [← T.integral_comp_comm hσ.integrable_of_compactSpace]
    refine (convex_closedBall _ _).integral_mem Metric.isClosed_closedBall (.of_forall fun l ↦ ?_)
      (T.continuous.comp hσ).integrable_of_compactSpace
    have h : T (σ l f) = (haarProb G).leftRegular 𝕜 E p l (T f) := by
      rw [hσ_apply, Measure.leftRegular_apply]
      exact (Lp.compMeasurePreserving_toLp ℝ f (.mulLeft (l : G)⁻¹) _).symm
    rw [Metric.mem_closedBall, h, dist_eq_norm, ← hv l.property, ← map_sub,
      Measure.norm_leftRegular_apply, hv l.property, dist_eq_norm]
  refine ⟨⟨F, (ContRepresentation.mem_coindV_trivial_subgroupSubtype_iff H F).mpr hF⟩, ?_⟩
  rw [Subtype.dist_eq, coe_invariantsToLp, dist_comm]
  exact hball.trans_lt (dist_comm v.val _ ▸ hf)

end TauCeti
