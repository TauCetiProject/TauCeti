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

* `TauCeti.MarkedRiemannSurface.ofSmoothAlmostComplexStructure` constructs the marked
  isothermal surface.
* `TauCeti.MarkedRiemannSurface.ofSmoothAlmostComplexStructure_marking_apply` identifies its marking
  with `ULift.up`.
* `TauCeti.MarkedRiemannSurface.ofSmoothAlmostComplexStructure_marking_symm_apply` identifies
  the inverse with `ULift.down`.
* `TauCeti.MarkedRiemannSurface.pullbackComplexStructure_ofSmoothAlmostComplexStructure` recovers
  the original smooth almost complex structure by pullback.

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

variable {E H : Type*} {S : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- A real atlas with values in `ℂ`, together with its identification with the reference surface. -/
private structure RealComplexModel (I : ModelWithCorners ℝ E H) (S : Type u)
    [TopologicalSpace S] [ChartedSpace H S] where
  carrier : Type u
  [topology : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace ℂ carrier]
  [isManifold : IsManifold 𝓘(ℝ, ℂ) ∞ carrier]
  diffeomorph : S ≃ₘ⟮I, 𝓘(ℝ, ℂ)⟯ carrier

attribute [local instance] RealComplexModel.topology RealComplexModel.chartedSpace
  RealComplexModel.isManifold

private def realComplexModel [BoundarylessManifold I S] (o : Manifold.Orientation I S (Fin 2)) :
    RealComplexModel I S :=
  let L : E ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq (by simpa using o.card_eq.symm)
  let φ := L.toTransContinuousLinearEquiv (n := ∞) I S
  letI : BoundarylessManifold (I.transContinuousLinearEquiv L) S :=
    φ.boundarylessManifold (by simp)
  letI := BoundarylessModel.interiorChartedSpace (I.transContinuousLinearEquiv L) (M := S)
  { carrier := BoundarylessModel (I.transContinuousLinearEquiv L) S
    diffeomorph := φ.trans
      (BoundarylessModel.interiorDiffeomorph (I.transContinuousLinearEquiv L) ∞) }

private abbrev transportedStructure (R : RealComplexModel I S)
    (J : SmoothAlmostComplexStructure I S) : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) R.carrier :=
  pullback R.diffeomorph.symm J

private def liftedHomeomorph (R : RealComplexModel I S) (J : SmoothAlmostComplexStructure I S) :
    ULift.{0} S ≃ₜ IsothermalSurface (M := R.carrier) (transportedStructure R J) :=
  (Homeomorph.ulift : ULift.{0} S ≃ₜ S).trans (R.diffeomorph.toHomeomorph.trans
    (IsothermalSurface.homeomorph (M := R.carrier) (transportedStructure R J)).symm)

/-- The lifted homeomorphism sends `ULift.up x` to the isothermal point over `R.diffeomorph x`. -/
private theorem liftedHomeomorph_apply_up (R : RealComplexModel I S)
    (J : SmoothAlmostComplexStructure I S) (x : S) :
    liftedHomeomorph R J (ULift.up x) =
      (IsothermalSurface.homeomorph (M := R.carrier) (transportedStructure R J)).symm
        (R.diffeomorph x) :=
  rfl

private abbrev liftedChartedSpace (R : RealComplexModel I S)
    (J : SmoothAlmostComplexStructure I S) : ChartedSpace ℂ (ULift.{0} S) :=
  (liftedHomeomorph R J).pullbackChartedSpace

private theorem liftedIsManifold (R : RealComplexModel I S) (J : SmoothAlmostComplexStructure I S) :
    letI := liftedChartedSpace R J
    IsManifold 𝓘(ℂ, ℂ) ∞ (ULift.{0} S) :=
  (liftedHomeomorph R J).pullback_isManifold 𝓘(ℂ, ℂ) ∞

private def liftedDiffeomorph (R : RealComplexModel I S) (J : SmoothAlmostComplexStructure I S) :
    letI := liftedChartedSpace R J
    S ≃ₘ⟮I, 𝓘(ℝ, ℂ)⟯ ULift.{0} S :=
  letI := liftedChartedSpace R J
  let f := (IsothermalSurface.diffeomorph (M := R.carrier) (transportedStructure R J)).symm
  let g := (liftedHomeomorph R J).pullbackDiffeomorph 𝓘(ℂ, ℂ) ∞
  (R.diffeomorph.trans f).trans (g.symm.restrictScalarsSelf ℝ)

private theorem liftedDiffeomorph_apply (R : RealComplexModel I S)
    (J : SmoothAlmostComplexStructure I S) (x : S) : liftedDiffeomorph R J x = ULift.up x := by
  simp only [liftedDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
    Diffeomorph.coe_restrictScalarsSelf, Homeomorph.coe_pullbackDiffeomorph_symm,
    IsothermalSurface.coe_diffeomorph_symm]
  rw [← liftedHomeomorph_apply_up R J x, Homeomorph.symm_apply_apply]

private theorem pullback_liftedDiffeomorph (R : RealComplexModel I S)
    (J : SmoothAlmostComplexStructure I S) :
    letI := liftedChartedSpace R J
    letI := liftedIsManifold R J
    pullback (liftedDiffeomorph R J) (ofComplexManifold ℂ (ULift.{0} S)) = J := by
  simp only [liftedDiffeomorph, pullback_trans,
    Diffeomorph.pullback_ofComplexManifold_restrictScalarsSelf]
  have h := IsothermalSurface.isPseudoholomorphic_homeomorph_symm (M := R.carrier)
    (transportedStructure R J)
  rw [← IsothermalSurface.coe_diffeomorph_symm] at h
  rw [← (eq_pullback_iff_isPseudoholomorphic _ _).2 h, pullback_pullback_symm]

variable [BoundarylessManifold I S] {o : Manifold.Orientation I S (Fin 2)}
  (J : SmoothAlmostComplexStructure I S)
  (hJ : ∀ x (b : Basis (Fin 2) ℝ (TangentSpace I x)),
    b 1 = J x (b 0) → b.orientation = o.orientationAt x)

omit [BoundarylessManifold I S] in
include hJ in
private theorem isOrientationPreservingAt_liftedDiffeomorph (R : RealComplexModel I S) (x : S) :
    letI := liftedChartedSpace R J
    letI := liftedIsManifold R J
    o.IsOrientationPreservingAt
      ((𝓘(ℂ, ℂ).complexManifoldOrientation (ULift.{0} S)).reindex (finCongr (by simp)))
      ((liftedDiffeomorph R J).ofRestrictScalarsSelfModel ℂ) x :=
  letI := liftedChartedSpace R J
  letI := liftedIsManifold R J
  by
    let m := liftedDiffeomorph R J
    rw [Diffeomorph.coe_ofRestrictScalarsSelfModel,
      ← isOrientationPreservingAt_congrModel_right (modelWithCornersSelf_restrictScalars ℝ)]
    have hf := (eq_pullback_iff_isPseudoholomorphic m _).mp (pullback_liftedDiffeomorph R J).symm
    refine (hf.isPseudoholomorphicAt x).isOrientationPreservingAt (hJ x) (fun b hb ↦ ?_) ?_
    · have hb' := orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold (by simp)
        (m x) b hb
      rw [orientationAt_reindex_complexManifoldOrientation_complex] at hb'
      rw [orientationAt_congrModel, orientationAt_reindex,
        ModelWithCorners.orientationAt_complexManifoldOrientation_eq_complexOrientation]
      exact hb'.trans reindex_complexOrientation_complex.symm
    · exact (m.mfderiv_ne_zero_iff (by simp)).2 (inferInstanceAs (Nontrivial ℂ))

/-- The marked isothermal surface of `J` on `ULift S`, when every `J`-adapted tangent frame
is positive for the reference orientation. -/
@[expose]
def ofSmoothAlmostComplexStructure : MarkedRiemannSurface.{u} o :=
  -- Keep the lifted atlas data private while exposing the carrier `ULift S`.
  let R := private_decl% (realComplexModel o)
  letI : ChartedSpace ℂ (ULift.{0} S) := private_decl% (liftedChartedSpace R J)
  { carrier := ULift.{0} S
    isManifold := by
      have : IsManifold 𝓘(ℂ, ℂ) ∞ (ULift.{0} S) := liftedIsManifold R J
      infer_instance
    -- The typed binding uses the carrier's charted space in the type of the private marking.
    marking := private_decl% (
      let m : S ≃ₘ⟮I, 𝓘(ℝ, ℂ)⟯ ULift.{0} S := liftedDiffeomorph R J
      m.ofRestrictScalarsSelfModel ℂ)
    -- The tactic proof can unfold the private atlas to apply the orientation theorem.
    orientation_preserving := by
      exact isOrientationPreservingAt_liftedDiffeomorph J hJ R }

/-- The marking uses the same lifted charted space as the real diffeomorphism. -/
private theorem ofSmoothAlmostComplexStructure_marking_eq :
    letI := liftedChartedSpace (realComplexModel o) J
    (ofSmoothAlmostComplexStructure J hJ).marking =
      (liftedDiffeomorph (realComplexModel o) J).ofRestrictScalarsSelfModel ℂ :=
  rfl

/-- The marking sends a point to the corresponding point on the lifted carrier. -/
@[simp]
theorem ofSmoothAlmostComplexStructure_marking_apply (x : S) :
    (ofSmoothAlmostComplexStructure J hJ).marking x = (ULift.up x : ULift.{0} S) := by
  rw [ofSmoothAlmostComplexStructure_marking_eq]
  -- The coercion now uses the lifted carrier and its charted space explicitly.
  let : ChartedSpace ℂ (ULift.{0} S) := liftedChartedSpace (realComplexModel o) J
  change (liftedDiffeomorph (realComplexModel o) J).ofRestrictScalarsSelfModel ℂ x = ULift.up x
  rw [Diffeomorph.coe_ofRestrictScalarsSelfModel, liftedDiffeomorph_apply]

/-- The inverse marking sends a lifted point back to the corresponding reference point. -/
@[simp]
theorem ofSmoothAlmostComplexStructure_marking_symm_apply (y : ULift.{0} S) :
    (ofSmoothAlmostComplexStructure J hJ).marking.symm y = y.down := by
  simpa only [ofSmoothAlmostComplexStructure_marking_apply, ULift.up_down] using
    (ofSmoothAlmostComplexStructure J hJ).marking.symm_apply_apply y.down

/-- The marking pulls the canonical complex structure back to `J`. -/
@[simp]
theorem pullbackComplexStructure_ofSmoothAlmostComplexStructure :
    (ofSmoothAlmostComplexStructure J hJ).pullbackComplexStructure = J := by
  rw [pullbackComplexStructure_def, ofSmoothAlmostComplexStructure_marking_eq]
  let R := realComplexModel o
  let : ChartedSpace ℂ (ULift.{0} S) := liftedChartedSpace R J
  have : IsManifold 𝓘(ℂ, ℂ) ∞ (ULift.{0} S) := liftedIsManifold R J
  -- The carrier and charted-space projections of `ofSmoothAlmostComplexStructure J hJ` reduce to
  -- `ULift S` and `liftedChartedSpace R J`, so both arguments of the pullback use that atlas.
  change pullback
    ((liftedDiffeomorph R J).ofRestrictScalarsSelfModel ℂ |>.toRestrictScalarsSelfModel ℝ)
    (ofComplexManifold ℂ (ULift.{0} S)) = J
  rw [Diffeomorph.toRestrictScalarsSelfModel_ofRestrictScalarsSelfModel]
  exact pullback_liftedDiffeomorph R J

end TauCeti.MarkedRiemannSurface
