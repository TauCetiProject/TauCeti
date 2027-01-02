/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Regular
public import TauCeti.RepresentationTheory.Continuous.LpKoopman
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.RepresentationTheory.Compact.Haar
import TauCeti.RepresentationTheory.Continuous.Invariants

/-!
# Density of the continuous invariant functions in the invariants of `Lᵖ`

Let a topological group `G` act continuously on a compact R₁ space `X`, preserving a finite measure
`μ` that is inner regular for compact sets, and let `H` be a subgroup of `G` whose closure is
compact. For a Banach space `E` and `1 ≤ p < ∞`, every `H`-invariant class in `Lᵖ(X, E)` is a limit
of classes of continuous `H`-invariant functions
(`TauCeti.closure_toLp_image_eq_invariants_restrict_lpKoopman`). Neither `G` nor `H` need be
compact, and `H` need not be closed.

The proof approximates an invariant class by a continuous function `f` and averages `f` over the
closure of `H`. For a compact group acting on itself by left multiplication, this is
`TauCeti.denseRange_invariantsToLp`.

## Main results

* `TauCeti.closure_toLp_image_eq_invariants_restrict_lpKoopman`: the closure in `Lᵖ(X, E)` of the
  classes of continuous `H`-invariant functions is the space of `H`-invariant classes.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {G X 𝕜 E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X]
  [TopologicalSpace X] [CompactSpace X] [R1Space X] [ContinuousSMul G X] [MeasurableSpace X]
  [BorelSpace X] [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  [SecondCountableTopologyEither X E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure X}
  [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop] {hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ}

/-- An invariant class in `Lᵖ` is as close to a continuous invariant function as it is to a given
continuous function `f`: average `f` over the closure of `H`. -/
private theorem exists_invariant_dist_toLp_le [NormedSpace ℝ E] [CompleteSpace E] (H : Subgroup G)
    [CompactSpace H.topologicalClosure] (hp : p ≠ ∞) {v : Lp E p μ}
    (hv : v ∈ ((lpKoopman 𝕜 E p μ hμ).restrict H.subtype).invariants) (f : C(X, E)) :
    ∃ F : C(X, E), (∀ (h : H) (x : X), F (h • x) = F x) ∧
      dist (ContinuousMap.toLp p μ 𝕜 F) v ≤ dist (ContinuousMap.toLp p μ 𝕜 f) v := by
  let L := H.topologicalClosure
  borelize ↥L
  -- `T` is `ContinuousMap.toLp`, as a real linear map, and `σ l` is the translate of `f` by `l`.
  let T := ContinuousMap.toLp (E := E) p μ ℝ
  -- The class of a continuous function does not depend on the scalars.
  have hT (g : C(X, E)) : ContinuousMap.toLp p μ 𝕜 g = T g :=
    Lp.ext ((ContinuousMap.coeFn_toLp μ g).trans (ContinuousMap.coeFn_toLp μ g).symm)
  let σ (l : L) : C(X, E) := f.comp ⟨((l : G)⁻¹ • ·), continuous_const_smul _⟩
  have hσ : Continuous σ :=
    (ContinuousMap.curry ⟨fun x : L × X ↦ f ((x.1 : G)⁻¹ • x.2), by fun_prop⟩).continuous
  have hσ_int : Integrable σ (haarProb L) := hσ.integrable_of_compactSpace
  -- By strong continuity, the vector `v` is invariant under `L`.
  have hvL (l : L) : lpKoopman 𝕜 E p μ hμ l v = v := by
    refine closure_minimal (t := {g : G | lpKoopman 𝕜 E p μ hμ g v = v}) (fun h hh ↦ ?_)
      (isClosed_eq (continuous_lpKoopman_apply hp _) continuous_const) l.property
    exact (ContRepresentation.mem_invariants _).mp hv ⟨h, hh⟩
  refine ⟨∫ l, σ l ∂haarProb L, fun h x ↦ ?_, ?_⟩
  · rw [ContinuousMap.integral_apply hσ_int, ContinuousMap.integral_apply hσ_int,
      ← integral_mul_left_eq_self _ (⟨h, H.le_topologicalClosure h.property⟩ : L)]
    simp [σ, mul_smul, Subgroup.smul_def]
  · -- Each `T (σ l)` lies in the closed ball around `v` through `T f`, hence so does the average.
    rw [hT, hT, ← Metric.mem_closedBall, ← T.integral_comp_comm hσ_int]
    refine (convex_closedBall _ _).integral_mem Metric.isClosed_closedBall (.of_forall fun l ↦ ?_)
      (T.continuous.comp hσ).integrable_of_compactSpace
    have h : T (σ l) = lpKoopman 𝕜 E p μ hμ l (T f) := by
      rw [← hT, ← hT, lpKoopman_toLp]
    rw [Metric.mem_closedBall, h, dist_eq_norm, ← hvL l, ← map_sub, norm_lpKoopman_apply, hvL l,
      dist_eq_norm]

/-- **The continuous `H`-invariant functions are dense in the `H`-invariants of `Lᵖ(X, E)`**, for a
continuous action of a topological group `G` on a compact R₁ space `X` that preserves a finite
measure inner regular for compact sets, a subgroup `H` of `G` with compact closure, a Banach space
`E` and `1 ≤ p < ∞`. -/
theorem closure_toLp_image_eq_invariants_restrict_lpKoopman [NormedSpace ℝ E] [CompleteSpace E]
    (H : Subgroup G) [CompactSpace H.topologicalClosure] (hp : p ≠ ∞) :
    closure (ContinuousMap.toLp p μ 𝕜 '' {f : C(X, E) | ∀ (h : H) (x : X), f (h • x) = f x}) =
      (((lpKoopman 𝕜 E p μ hμ).restrict H.subtype).invariants : Set (Lp E p μ)) := by
  refine (closure_minimal ?_ (ContRepresentation.isClosed_invariants _)).antisymm fun v hv ↦ ?_
  · rintro _ ⟨f, hf, rfl⟩
    exact toLp_mem_invariants_restrict_lpKoopman H.subtype f hf
  · refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp (ContinuousMap.toLp_denseRange E μ 𝕜 hp) v ε hε
    obtain ⟨F, hF, hFv⟩ := exists_invariant_dist_toLp_le H hp hv f
    rw [dist_comm] at hf
    refine ⟨_, mem_image_of_mem _ hF, ?_⟩
    rw [dist_comm]
    exact hFv.trans_lt hf

end TauCeti
