/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Dual
public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Projection
public import TauCeti.Analysis.Normed.Operator.Completion
import TauCeti.Topology.Closure

/-!
# Completion of finite coefficient spaces

Postcomposition by a continuous linear map acts on finite coefficient sums. A dense map
of vector spaces induces a dense map of coefficient spaces, even at the essential-supremum
exponent. An isometry preserves the coefficient norm.

For biorthogonal scalar coordinates, completing the vector space therefore completes the
finite coefficient space isometrically. The target coefficient space is closed by the
biorthogonal projection. The equivalence `BiorthogonalAt.synthesisCompletionEquiv` works with
any Banach completion model; taking `UniformSpace.Completion.toComplₗᵢ` gives the canonical
completion. The image of the original closed coefficient span is dense in the target span.
These identifications permit finite coefficient duality to be used with incomplete vector
spaces without changing the norm of any finite sum.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.4 and its proof, pp. 29–33.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate Topology

namespace TauCeti

variable {Ω ι 𝕜 X Y : Type*} [MeasurableSpace Ω] [Fintype ι]
  {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]

section Synthesis

variable [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {a : ι → Ω → 𝕜} (ha : ∀ i, MemLp (a i) p μ)

/-- The map between finite coefficient spaces induced by a continuous linear map on vectors.
The spaces carry their inherited Bochner norms. -/
def synthesisRangeMap (L : X →L[𝕜] Y) :
    LinearMap.range (synthesisLp ha (X := X)) →L[𝕜]
      LinearMap.range (synthesisLp ha (X := Y)) :=
  (L.compLpL p μ).restrict (p := LinearMap.range (synthesisLp ha (X := X))) (by
      rintro _ ⟨x, rfl⟩
      rw [ContinuousLinearMap.compLpL_apply]
      exact ⟨fun i ↦ L (x i), (compLp_synthesisLp ha L x).symm⟩)

/-- The induced coefficient-space map sends each class to its postcomposition. -/
@[simp]
theorem coe_synthesisRangeMap (L : X →L[𝕜] Y)
    (f : LinearMap.range (synthesisLp ha (X := X))) :
    (synthesisRangeMap ha L f : Lp Y p μ) = L.compLp f := by
  rw [synthesisRangeMap, ContinuousLinearMap.coe_restrict_apply,
    ContinuousLinearMap.compLpL_apply]

/-- Isometric vector maps induce isometric maps of finite coefficient spaces. -/
theorem isometry_synthesisRangeMap (L : X →L[𝕜] Y) (hL : Isometry L) :
    Isometry (synthesisRangeMap ha L) := by
  intro f g
  simpa only [Subtype.edist_eq, coe_synthesisRangeMap, ContinuousLinearMap.compLpL_apply] using
    (ContinuousLinearMap.isometry_compLpL (p := p) (μ := μ) hL).edist_eq
      (f : Lp X p μ) (g : Lp X p μ)

/-- The linear isometry of finite coefficient spaces induced by a vector-space isometry. -/
def synthesisRangeIsometry (L : X →ₗᵢ[𝕜] Y) :
    LinearMap.range (synthesisLp ha (X := X)) →ₗᵢ[𝕜]
      LinearMap.range (synthesisLp ha (X := Y)) :=
  (synthesisRangeMap ha L.toContinuousLinearMap).toLinearMap.toLinearIsometry
    (isometry_synthesisRangeMap ha L.toContinuousLinearMap L.isometry)

/-- The coefficient-space isometry agrees with the induced continuous linear map. -/
@[simp]
theorem synthesisRangeIsometry_apply (L : X →ₗᵢ[𝕜] Y)
    (f : LinearMap.range (synthesisLp ha (X := X))) :
    synthesisRangeIsometry ha L f = synthesisRangeMap ha L.toContinuousLinearMap f := (rfl)

/-- A dense vector map induces a dense map of finite coefficient spaces. No independence,
biorthogonality, completeness, or restriction to finite exponents is required. -/
theorem denseRange_synthesisRangeMap (L : X →L[𝕜] Y) (hL : DenseRange L) :
    DenseRange (synthesisRangeMap ha L) := by
  have hpi : DenseRange (fun x : ι → X ↦ fun i ↦ L (x i)) := DenseRange.piMap (fun _ ↦ hL)
  let S : (ι → Y) → LinearMap.range (synthesisLp ha (X := Y)) :=
    (synthesisLp ha (X := Y)).rangeRestrict
  have hS : Continuous S := (continuous_synthesisLp ha).subtype_mk _
  have hsurj : Function.Surjective S := (synthesisLp ha (X := Y)).surjective_rangeRestrict
  have hd := hsurj.denseRange.comp hpi hS
  refine hd.mono ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨synthesisLp ha x, ⟨x, rfl⟩⟩, Subtype.ext ?_⟩
  simp only [coe_synthesisRangeMap, compLp_synthesisLp, Function.comp_apply, S,
    LinearMap.rangeRestrict, LinearMap.codRestrict_apply]

/-- The image of the closed finite coefficient span is dense in the closed span over the
new vector space whenever the vector map has dense range. This includes exponent infinity. -/
theorem closure_image_topologicalClosure_range_synthesisLp
    (L : X →L[𝕜] Y) (hL : DenseRange L) :
    closure ((L.compLpL p μ) ''
      ((LinearMap.range (synthesisLp ha (X := X))).topologicalClosure : Set (Lp X p μ))) =
      closure (LinearMap.range (synthesisLp ha (X := Y)) : Set (Lp Y p μ)) := by
  rw [Submodule.topologicalClosure_coe, closure_image_closure (L.compLpL p μ).continuous]
  simp_rw [LinearMap.coe_range, ← Set.range_comp, Function.comp_def,
    ContinuousLinearMap.compLpL_apply, compLp_synthesisLp]
  have hpi : DenseRange (fun x : ι → X ↦ fun i ↦ L (x i)) := DenseRange.piMap (fun _ ↦ hL)
  simpa only [← Set.range_comp, Function.comp_def] using
    (continuous_synthesisLp ha).closure_image_of_dense hpi

end Synthesis

variable [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] {a : ι → Ω → 𝕜}

/-- Biorthogonal scalar coordinates have closed synthesis range over a Banach target. -/
theorem BiorthogonalAt.isClosed_range_synthesisLp {b : ι → Ω → 𝕜}
    (hab : BiorthogonalAt a b p μ) :
    IsClosed (LinearMap.range (synthesisLp hab.memLp_left (X := Y)) : Set (Lp Y p μ)) := by
  classical
  let := NormedSpace.restrictScalars ℝ 𝕜 Y
  rw [range_synthesisLp]
  exact isClosed_span_toSpanSingleton_compLp
    (fun i ↦ (hab.memLp_left i).toLp (a i)) (fun i ↦ (hab.memLp_right i).toLp (b i)) (by
      intro i j
      rw [← hab.integral_mul_conj i j]
      apply integral_congr_ae
      filter_upwards [(hab.memLp_left i).coeFn_toLp, (hab.memLp_right j).coeFn_toLp] with ω h₁ h₂
      rw [h₁, h₂])

/-- A dense isometric embedding into a Banach vector space identifies the completion of a
finite biorthogonal coefficient space with the coefficient space over the Banach target. -/
def BiorthogonalAt.synthesisCompletionEquiv {b : ι → Ω → 𝕜}
    (hab : BiorthogonalAt a b p μ) (L : X →ₗᵢ[𝕜] Y) (hL : DenseRange L) :
    UniformSpace.Completion (LinearMap.range (synthesisLp hab.memLp_left (X := X))) ≃ₗᵢ[𝕜]
      LinearMap.range (synthesisLp hab.memLp_left (X := Y)) := by
  letI : CompleteSpace (LinearMap.range (synthesisLp hab.memLp_left (X := Y))) :=
    (hab.isClosed_range_synthesisLp).completeSpace_coe
  let T := synthesisRangeIsometry hab.memLp_left L
  have hT : (T : _ → _) = synthesisRangeMap hab.memLp_left L.toContinuousLinearMap :=
    funext (synthesisRangeIsometry_apply hab.memLp_left L)
  exact LinearIsometryEquiv.ofSurjective T.fromCompletion
    (T.fromCompletion_surjective_of_denseRange (by
      rw [hT]
      exact denseRange_synthesisRangeMap hab.memLp_left L.toContinuousLinearMap hL))

/-- The completion equivalence agrees with postcomposition on every original coefficient sum. -/
@[simp]
theorem BiorthogonalAt.synthesisCompletionEquiv_apply_coe {b : ι → Ω → 𝕜}
    (hab : BiorthogonalAt a b p μ) (L : X →ₗᵢ[𝕜] Y) (hL : DenseRange L)
    (f : LinearMap.range (synthesisLp hab.memLp_left (X := X))) :
    hab.synthesisCompletionEquiv L hL f =
      synthesisRangeMap hab.memLp_left L.toContinuousLinearMap f := by
  simp only [BiorthogonalAt.synthesisCompletionEquiv, LinearIsometryEquiv.coe_ofSurjective,
    LinearIsometry.fromCompletion_apply_coe, synthesisRangeIsometry_apply]

end TauCeti
