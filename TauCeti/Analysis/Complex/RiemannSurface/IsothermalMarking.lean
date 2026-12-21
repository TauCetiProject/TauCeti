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
* `TauCeti.MarkedRiemannSurface.ofAlmostComplexStructure_marking_symm_apply` identifies the inverse
  with `ULift.down`.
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
  exact (liftedHomeomorph R J).symm_apply_apply (ULift.up x)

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

section RestrictScalars

variable {N : Type*} [TopologicalSpace N] [cN : ChartedSpace ℂ N]

/-- Use the scalar restriction of the complex self model as the marking's target model. -/
private def markingOfDiffeomorph (m : S ≃ₘ⟮I, 𝓘(ℝ, ℂ)⟯ N) :
    S ≃ₘ⟮I, 𝓘(ℂ, ℂ).restrictScalars ℝ⟯ N where
  toEquiv := m.toEquiv
  contMDiff_toFun := by
    rw [modelWithCornersSelf_restrictScalars, Diffeomorph.coe_toEquiv]
    exact m.contMDiff
  contMDiff_invFun := by
    rw [modelWithCornersSelf_restrictScalars, Diffeomorph.toEquiv_coe_symm]
    exact m.symm.contMDiff

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
private theorem coe_markingOfDiffeomorph (m : S ≃ₘ⟮I, 𝓘(ℝ, ℂ)⟯ N) :
    ⇑(markingOfDiffeomorph m) = m := rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
private theorem markingOfDiffeomorph_toRestrictScalarsSelfModel (m : S ≃ₘ⟮I, 𝓘(ℝ, ℂ)⟯ N) :
    (markingOfDiffeomorph m).toRestrictScalarsSelfModel ℝ = m :=
  Diffeomorph.toEquiv_injective (Diffeomorph.toRestrictScalarsSelfModel_toEquiv ℝ _)

end RestrictScalars

variable [BoundarylessManifold I S] {o : Manifold.Orientation I S (Fin 2)}
  (J : SmoothAlmostComplexStructure I S)
  (hJ : ∀ x (b : Basis (Fin 2) ℝ (TangentSpace I x)),
    b 1 = J x (b 0) → b.orientation = o.orientationAt x)

/-- The marked isothermal surface of `J` on `ULift S`, when every `J`-adapted tangent frame
is positive for the reference orientation. -/
@[expose]
def ofAlmostComplexStructure : MarkedRiemannSurface.{u} o :=
  let R := private_decl% (realComplexModel o)
  letI : ChartedSpace ℂ (ULift.{0} S) := private_decl% (liftedChartedSpace R J)
  letI : IsManifold 𝓘(ℂ, ℂ) ∞ (ULift.{0} S) := by exact liftedIsManifold R J
  let m : S ≃ₘ⟮I, 𝓘(ℝ, ℂ)⟯ ULift.{0} S :=
    private_decl% (id (α := S ≃ₘ⟮I, 𝓘(ℝ, ℂ)⟯ ULift.{0} S) (liftedDiffeomorph R J))
  let marking : S ≃ₘ⟮I, 𝓘(ℂ, ℂ).restrictScalars ℝ⟯ ULift.{0} S :=
    private_decl% (markingOfDiffeomorph m)
  { carrier := ULift.{0} S
    marking := marking
    orientation_preserving x := by
      rw [show ⇑marking = m from coe_markingOfDiffeomorph m,
        ← isOrientationPreservingAt_congrModel_right (modelWithCornersSelf_restrictScalars ℝ)]
      have hf := (eq_pullback_iff_isPseudoholomorphic m _).mp (pullback_liftedDiffeomorph R J).symm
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
@[simp]
theorem ofAlmostComplexStructure_marking_apply (x : S) :
    (ofAlmostComplexStructure J hJ).marking x = (ULift.up x : ULift.{0} S) :=
  liftedDiffeomorph_apply (realComplexModel o) J x

/-- The inverse marking sends a lifted point back to the corresponding reference point. -/
@[simp]
theorem ofAlmostComplexStructure_marking_symm_apply (y : ULift.{0} S) :
    (ofAlmostComplexStructure J hJ).marking.symm y = y.down := by
  simpa only [ofAlmostComplexStructure_marking_apply, ULift.up_down] using
    (ofAlmostComplexStructure J hJ).marking.symm_apply_apply y.down

/-- The marking pulls the canonical complex structure back to `J`. -/
@[simp]
theorem pullbackComplexStructure_ofAlmostComplexStructure :
    (ofAlmostComplexStructure J hJ).pullbackComplexStructure = J := by
  let X := ofAlmostComplexStructure J hJ
  let R := realComplexModel o
  rw [pullbackComplexStructure_def]
  refine Eq.trans ?_ (pullback_liftedDiffeomorph R J)
  exact congrArg (fun m ↦ pullback m (ofComplexManifold ℂ X.carrier))
    (markingOfDiffeomorph_toRestrictScalarsSelfModel (cN := X.chartedSpace) (liftedDiffeomorph R J))

end TauCeti.MarkedRiemannSurface
