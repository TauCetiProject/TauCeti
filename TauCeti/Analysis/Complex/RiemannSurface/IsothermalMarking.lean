/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Marking
public import TauCeti.Geometry.Manifold.Complex.Isothermal
public import TauCeti.Geometry.Manifold.ModelTransport.Interior
public import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.Complex.Diffeomorph
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Orientation

/-!
# Realizing an almost complex structure by a marking

A smooth almost complex structure on an oriented real surface without boundary gives a complex
atlas on a copy of the surface. The marking takes each point to the corresponding point of the
copy. Its differential intertwines the original and canonical complex structures, so it preserves
orientation when every frame `(v, J v)` with `v ≠ 0` is positive.

## Main declarations

* `TauCeti.MarkedRiemannSurface.ofAlmostComplexStructure` constructs the marked isothermal surface.
* `TauCeti.MarkedRiemannSurface.ofAlmostComplexStructure_marking_apply` identifies its marking
  with `ULift.up`.
* `TauCeti.MarkedRiemannSurface.pullbackComplexStructure_ofAlmostComplexStructure` recovers the
  original smooth almost complex structure by pullback.

## References

* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, §§1.3 and 1.5.
* The public reference illustrates the construction on a lifted copy in
  [`RawMetricIsothermalAtlas.lean`](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/RawMetricIsothermalAtlas.lean)
  and the identity marking in
  [`RawMetricIsothermalMarking.lean`](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/RawMetricIsothermalMarking.lean).
  Both files are distributed under the
  [Apache 2.0 license](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public noncomputable section

open Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.MarkedRiemannSurface

open Manifold.Orientation SmoothAlmostComplexStructure

universe u

variable {E H : Type*} {S : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

private theorem pullback_isothermalMarking
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
    [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ∞ N]
    (J : SmoothAlmostComplexStructure I S) (ψ : S ≃ₘ⟮I, 𝓘(ℝ, ℂ)⟯ M)
    (g : IsothermalSurface (pullback ψ.symm J) ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ N) :
    pullback ((ψ.trans (IsothermalSurface.diffeomorph (pullback ψ.symm J)).symm).trans
      (g.restrictScalarsSelf ℝ)) (ofComplexManifold ℂ N) = J := by
  rw [pullback_trans, g.pullback_ofComplexManifold_restrictScalarsSelf, pullback_trans]
  have h := IsothermalSurface.isPseudoholomorphic_homeomorph_symm (pullback ψ.symm J)
  rw [← IsothermalSurface.coe_diffeomorph_symm] at h
  rw [← (eq_pullback_iff_isPseudoholomorphic _ _).2 h, pullback_pullback_symm]

variable [BoundarylessManifold I S] {o : Manifold.Orientation I S (Fin 2)}
  (J : SmoothAlmostComplexStructure I S)
  (hJ : ∀ x (b : Basis (Fin 2) ℝ (TangentSpace I x)),
    b 1 = J x (b 0) → b.orientation = o.orientationAt x)

/-- The marked isothermal surface of `J` on `ULift S`, when every `J`-adapted tangent frame
is positive for the reference orientation. -/
@[expose]
def ofAlmostComplexStructure : MarkedRiemannSurface.{u} o := by
  -- Give the boundaryless surface a real atlas with values in `ℂ`.
  let L : E ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq (by simpa using o.card_eq.symm)
  let φ := L.toTransContinuousLinearEquiv (n := ∞) I S
  letI : BoundarylessManifold (I.transContinuousLinearEquiv L) S := φ.boundarylessManifold (by simp)
  letI := BoundarylessModel.interiorChartedSpace (I.transContinuousLinearEquiv L) (M := S)
  let ψ := φ.trans (BoundarylessModel.interiorDiffeomorph (I.transContinuousLinearEquiv L) ∞)
  let K := pullback ψ.symm J
  let f := (IsothermalSurface.diffeomorph K).symm
  -- Use `ULift` as the carrier so its identification with the reference surface is explicit.
  let e : ULift.{0} S ≃ₜ IsothermalSurface K :=
    Homeomorph.ulift.trans (ψ.toHomeomorph.trans (IsothermalSurface.homeomorph K).symm)
  letI := e.pullbackChartedSpace (H := ℂ)
  letI : IsManifold 𝓘(ℂ, ℂ) ∞ (ULift.{0} S) := e.pullback_isManifold 𝓘(ℂ, ℂ) ∞
  let g := e.pullbackDiffeomorph 𝓘(ℂ, ℂ) ∞
  let m := (ψ.trans f).trans (g.symm.restrictScalarsSelf ℝ)
  -- The marking uses the scalar restriction of the complex model on its target.
  let marking : S ≃ₘ⟮I, 𝓘(ℂ, ℂ).restrictScalars ℝ⟯ ULift.{0} S :=
    { toEquiv := m.toEquiv
      contMDiff_toFun := by
        rw [modelWithCornersSelf_restrictScalars]
        exact m.contMDiff
      contMDiff_invFun := by
        rw [modelWithCornersSelf_restrictScalars]
        exact m.symm.contMDiff }
  exact
    { carrier := ULift.{0} S
      marking := marking
      orientation_preserving := by
        intro x
        rw [← isOrientationPreservingAt_congrModel_right (modelWithCornersSelf_restrictScalars ℝ)]
        have hf := (eq_pullback_iff_isPseudoholomorphic m _).mp
          (pullback_isothermalMarking J ψ g.symm).symm
        refine (hf.isPseudoholomorphicAt x).isOrientationPreservingAt (hJ x) (fun b hb ↦ ?_) ?_
        · have hb' := orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold (by simp)
            (m x) b hb
          rw [orientationAt_reindex_complexManifoldOrientation_complex] at hb'
          rw [orientationAt_congrModel, orientationAt_reindex,
            ModelWithCorners.orientationAt_complexManifoldOrientation_eq_complexOrientation]
          exact hb'.trans reindex_complexOrientation_complex.symm
        -- The tangent space at the target point in the real self model is definitionally `ℂ`.
        · exact (m.mfderiv_ne_zero_iff (by simp)).2 (show Nontrivial ℂ from inferInstance) }

/-- The marking sends a point to the corresponding point on the lifted carrier. -/
theorem ofAlmostComplexStructure_marking_apply (x : S) :
    (ofAlmostComplexStructure J hJ).marking x = (ULift.up x : ULift.{0} S) := by
  unfold ofAlmostComplexStructure
  extract_lets _ _ _ _ f e g m
  -- The marking stores `m.toEquiv`, so its underlying map is the composite `m`.
  change m x = ULift.up x
  simp only [m, Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.coe_restrictScalarsSelf,
    g, Homeomorph.coe_pullbackDiffeomorph_symm, f, IsothermalSurface.coe_diffeomorph_symm]
  exact e.symm_apply_apply (ULift.up x)

/-- The marking pulls the canonical complex structure back to `J`. -/
@[simp]
theorem pullbackComplexStructure_ofAlmostComplexStructure :
    (ofAlmostComplexStructure J hJ).pullbackComplexStructure = J := by
  rw [pullbackComplexStructure_def]
  unfold ofAlmostComplexStructure
  extract_lets L φ ψ _ _ e g m _ marking
  let : BoundarylessManifold (I.transContinuousLinearEquiv L) S := φ.boundarylessManifold (by simp)
  let := BoundarylessModel.interiorChartedSpace (I.transContinuousLinearEquiv L) (M := S)
  let := e.pullbackChartedSpace (H := ℂ)
  let : IsManifold 𝓘(ℂ, ℂ) ∞ (ULift.{0} S) := e.pullback_isManifold 𝓘(ℂ, ℂ) ∞
  -- The lifted instances are those of the carrier, so `ofComplexManifold` uses its atlas.
  change pullback (marking.toRestrictScalarsSelfModel ℝ) (ofComplexManifold ℂ (ULift.{0} S)) = J
  have hm : marking.toRestrictScalarsSelfModel ℝ = m :=
    Diffeomorph.toEquiv_injective (Diffeomorph.toRestrictScalarsSelfModel_toEquiv ℝ marking)
  rw [hm]
  exact pullback_isothermalMarking J ψ g.symm

end TauCeti.MarkedRiemannSurface
