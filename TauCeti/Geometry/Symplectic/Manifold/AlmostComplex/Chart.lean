/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Trivialization
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Analysis.Calculus.FDeriv.PullbackEnd
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.CoordChange
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Endomorphism.Chart
import TauCeti.LinearAlgebra.Complex.Module
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.VectorBundle.Coordinates
import TauCeti.Geometry.Manifold.ExtChartAt.ChartSource

/-!
# Finite almost complex structures in charts and reconstruction

Let `J` be a finite-regularity almost complex structure on a smooth manifold `M` modelled on `E`.
Read in the
trivialization of the tangent bundle at `x`, along the inverse of the extended chart at `x`, the
structure becomes a map `E → (E →L[ℝ] E)`. It squares to `-1` on the chart target and equals
`J x` at the chart point. For smooth structures the coordinate field is differentiable there,
and its derivative at the chart point anticommutes with `J x`. More generally, along a chart `ψ`
of `M` with values in a normed space, `J` reads as the field `dψ ∘ J ∘ dψ⁻¹`.

The finite field is C^n on the full extended target, with ordinary pointwise C^n regularity in
boundaryless models. `ContMDiffAlmostComplexStructure.chartEquiv` reconstructs an actual structure
on the intrinsic open chart source from a C^n model-endomorphism field on the open target in H.
For models with corners that target need not be open in E. Both reconstruction round trips are
part of the equivalence; native tangent-frame transitions give coordinate conjugation.

## Main declarations

* `ContMDiffAlmostComplexStructure.inChart`, `contDiffOn_inChart`: the full finite coordinate field.
* `ContMDiffAlmostComplexStructure.chartEquiv`: chart-source reconstruction and both round trips.
* `ContMDiffAlmostComplexStructure.inChart_extChartAt_eq_conj`: derivative conjugation on overlaps,
  with the intertwining form `ContMDiffAlmostComplexStructure.tangentCoordChange_comp_inChart` and,
  on a boundaryless manifold, its ordinary-derivative form
  `ContMDiffAlmostComplexStructure.eventually_fderiv_extChartAt_comp_extChartAt_symm_comp_inChart`,
  with its pointwise form on the whole overlap
  `ContMDiffAlmostComplexStructure.fderiv_extChartAt_comp_extChartAt_symm_comp_inChart`;
  `ContMDiffAlmostComplexStructure.exists_hasStrictFDerivAt_extChartAt_comp_extChartAt_symm`: this
  derivative is a strict derivative and a linear isomorphism;
  `ContMDiffAlmostComplexStructure.continuous_inChart_extChartAt_comp_extChartAt_symm_comp`: the
  coordinate field of a second chart is continuous along the change of charts of a map with values
  in the overlap.
* `ContMDiffAlmostComplexStructure.inChart_modelWithCornersSelf`: on a model space the chart
  expression is the structure's own endomorphism field.
* `ContMDiffAlmostComplexStructure.chartPushforward`: the structure read in the coordinates of a
  chart with values in a normed space; `chartPushforward_apply_chartPushforward_apply`,
  `chartPushforward_mul_self`, `chartPushforward_mul_self_of_contMDiffOn`,
  `mfderiv_comp_toEndomorphism` and
  `chartPushforward_eq_pullbackEnd_inChart`: it squares to `-1`,
  the chart derivative intertwines it with `J`, and it is a pullback of `J` read in the extended
  chart.
* `ContMDiffAlmostComplexStructure.chartPushforward_symm_trans_comp_fderiv`: the derivative of a
  transition `ψ₂ ∘ ψ₁⁻¹` between two such charts intertwines the structures read in them.
* `ContMDiffAlmostComplexStructure.fderiv_chart_comp_add_eq_zero_iff`: for a map from the plane,
  the coordinate Cauchy–Riemann equation `∂ₛ(ψ ∘ g) + ψ_* J ∂ₜ(ψ ∘ g) = 0` at a point says that
  the derivative of `g` there intertwines multiplication by `i` with `J`;
  `ContMDiffAlmostComplexStructure.fderivWithin_chart_comp_add_eq_zero_iff` is the same for
  derivatives within a set, such as the closed upper half-plane at a boundary point, and
  `ContMDiffAlmostComplexStructure.fderiv_extChartAt_comp_add_eq_zero_iff` is the equation read in
  an extended chart.
* `ContMDiffAlmostComplexStructure.contDiffOn_chartPushforward`,
  `SmoothAlmostComplexStructure.contDiffOn_chartPushforward`: on a boundaryless manifold, the
  structure pushed forward along a chart with values in a normed space, of class `C^r` with
  inverse of class `C^r` for some `r ≥ n + 1`, is `C^n` on the chart target.

* `TauCeti.SmoothAlmostComplexStructure.inChart`: the almost complex structure read in a chart.
* `TauCeti.SmoothAlmostComplexStructure.contDiffAt_inChart`: on a boundaryless model it is
  smooth at each point of the chart target.
* `SmoothAlmostComplexStructure.eventually_fderiv_extChartAt_comp_extChartAt_symm_comp_inChart`:
  on a boundaryless model, the derivative of a chart transition intertwines it with the field in
  the other chart.
* `SmoothAlmostComplexStructure.exists_hasStrictFDerivAt_extChartAt_comp_extChartAt_symm`:
  this derivative is a strict derivative and a linear isomorphism.
* `TauCeti.SmoothAlmostComplexStructure.chartPushforward`: the smooth structure pushed forward
  along a chart with values in a normed space.
* `TauCeti.SmoothAlmostComplexStructure.inChart_apply_eq_mfderiv`,
  `TauCeti.SmoothAlmostComplexStructure.inChart_extChartAt_apply_eq_mfderiv`: it is `J`
  conjugated by the derivatives of the chart and of its inverse.
* `TauCeti.SmoothAlmostComplexStructure.mfderivWithin_extChartAt_symm_inChart_apply`,
  `TauCeti.SmoothAlmostComplexStructure.mfderiv_extChartAt_symm_inChart_apply`: the derivative of
  the inverse chart, within the range of the model or on a boundaryless model, carries it to `J`.
* `TauCeti.SmoothAlmostComplexStructure.fderiv_extChartAt_comp_apply_eq_inChart`,
  `TauCeti.SmoothAlmostComplexStructure.fderiv_comp_extChartAt_symm_inChart_apply`: relations
  between derivatives of maps into and out of `M` involving `J` read in the chart.
* `TauCeti.SmoothAlmostComplexStructure.inChart_inChart`,
  `TauCeti.SmoothAlmostComplexStructure.inChart_comp_inChart`: it squares to `-1` on the chart
  target, pointwise and as a composite of continuous linear maps.
* `TauCeti.SmoothAlmostComplexStructure.eventually_inChart_inChart_writtenInExtChartAt`: for a
  boundaryless model, it squares to `-1` near the chart image of `u p`, for any map `u`.
* `TauCeti.SmoothAlmostComplexStructure.differentiableAt_inChart_writtenInExtChartAt`: for a
  boundaryless model, it is differentiable at the chart image of `u p`, for any map `u`.
* `TauCeti.SmoothAlmostComplexStructure.inChart_extChartAt_self`: it is `J x` at the chart point.
* `TauCeti.SmoothAlmostComplexStructure.inChart_modelWithCornersSelf`: on a model space it is the
  structure's own endomorphism field.
* `TauCeti.SmoothAlmostComplexStructure.fderivWithin_inChart_apply_apply`: its derivative at the
  chart point anticommutes with `J x`.
-/

public section

noncomputable section

open Bundle Bundle.Trivialization
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace ContMDiffAlmostComplexStructure

variable {n m : ℕ∞} (J : ContMDiffAlmostComplexStructure I n M) (x : M)

/-- Read a finite-regularity structure through the inverse extended chart and its tangent frame.
The formula is total; the square and regularity assertions concern the actual chart target. -/
def inChart (z : E) : E →L[ℝ] E :=
  almostComplexCoordinates (trivializationAt E (TangentSpace I) x) J ((extChartAt I x).symm z)

/-- The finite chart field is the native Hom-bundle coordinate expression. -/
theorem inChart_def (z : E) :
    J.inChart x z = ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) x
      ((extChartAt I x).symm z) x ((extChartAt I x).symm z)
        (J.toEndomorphism ((extChartAt I x).symm z)) := by
  unfold inChart
  ext v
  rw [almostComplexCoordinates_apply]
  -- `inCoordinates` is by definition the same composite `continuousLinearMapAt ∘ J ∘ symmL`.
  rfl

/-- On a chart source, a structure read in the chart at the centre is the structure conjugated by
the tangent frame of the chart source. -/
theorem inChart_chartSource (x : M)
    (j : ContMDiffAlmostComplexStructure I n (chartSource (H := H) x))
    (y : chartSource (H := H) x) :
    j.inChart ⟨x, mem_chart_source H x⟩ (extChartAt I ⟨x, mem_chart_source H x⟩ y) =
      ((TangentBundle.chartFrame (I := I) x).continuousLinearMapAt ℝ y).comp
        ((j.toEndomorphism y).comp ((TangentBundle.chartFrame (I := I) x).symmL ℝ y)) := by
  rw [inChart_def, (extChartAt I _).left_inv (mem_extChartAt_chartSource_source x y),
    ContinuousLinearMap.inCoordinates]

/-- The full coordinate field has the specified finite regularity on the full extended target.
For a model with corners this is regularity within that target, not a claim that it is open in E. -/
theorem contDiffOn_inChart : ContDiffOn ℝ n (J.inChart x) (extChartAt I x).target :=
  (EndomorphismField.contDiffOn_inChart J.toEndomorphism x).congr fun z _ ↦ by
    rw [J.inChart_def, EndomorphismField.inChart_def]

/-- On the actual chart target the model endomorphism squares to minus the identity. -/
theorem inChart_inChart {z : E} (hz : z ∈ (extChartAt I x).target) (v : E) :
    J.inChart x z (J.inChart x z v) = -v :=
  almostComplexCoordinates_apply_apply _ J
    (TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hz) v

/-- On the actual chart target the model endomorphism composed with itself is minus the
identity. -/
theorem inChart_comp_inChart {z : E} (hz : z ∈ (extChartAt I x).target) :
    J.inChart x z ∘L J.inChart x z = -ContinuousLinearMap.id ℝ E :=
  ContinuousLinearMap.ext (J.inChart_inChart x hz)

/-- At the chart center the model field agrees with the original fibre endomorphism. -/
theorem inChart_extChartAt_self : J.inChart x (extChartAt I x x) = J.toEndomorphism x := by
  rw [inChart_def, extChartAt_to_inv]
  ext w
  simp only [ContinuousLinearMap.inCoordinates,
    TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source H x),
    TangentBundle.symmL_trivializationAt (mem_chart_source H x), mfderiv_extChartAt_self,
    mfderivWithin_range_extChartAt_symm]
  -- Both chart derivatives are the identities on the native model tangent spaces.
  rfl

/-- On the chart target, the finite coordinate field is `J` at the corresponding point,
conjugated by the derivatives of the chart and of its inverse. -/
theorem inChart_apply_eq_mfderiv {z : E} (hz : z ∈ (extChartAt I x).target) (w : E) :
    J.inChart x z w =
      mfderiv I 𝓘(ℝ, E) (extChartAt I x) ((extChartAt I x).symm z)
        (J ((extChartAt I x).symm z)
          (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (Set.range I) z w)) := by
  have hz' : (extChartAt I x).symm z ∈ (chartAt H x).source := by
    rw [← extChartAt_source I]
    exact (extChartAt I x).map_target hz
  rw [inChart_def, ContinuousLinearMap.inCoordinates,
    TangentBundle.continuousLinearMapAt_trivializationAt hz',
    TangentBundle.symmL_trivializationAt hz', (extChartAt I x).right_inv hz]
  -- The trivialization at `x` acts on fibres over its base set by the chart derivatives.
  rfl

section Pushforward

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The structure `J` pushed forward along a chart `ψ` of `M` with values in a normed space `G`:
at `p`, the endomorphism `dψ ∘ J ∘ dψ⁻¹` of `G`, taken at `ψ⁻¹ p` and written with the manifold
derivatives of `ψ` and of its inverse. On the target of `ψ` this is `J` in the coordinates
of `ψ`. -/
def chartPushforward (ψ : OpenPartialHomeomorph M G) (p : G) : G →L[ℝ] G :=
  (mfderiv I 𝓘(ℝ, G) ψ (ψ.symm p)).comp
    ((J.toEndomorphism (ψ.symm p)).comp (mfderiv 𝓘(ℝ, G) I ψ.symm p))

/-- Evaluate a pushed-forward structure. -/
theorem chartPushforward_apply (ψ : OpenPartialHomeomorph M G) (p w : G) :
    J.chartPushforward ψ p w =
      mfderiv I 𝓘(ℝ, G) ψ (ψ.symm p) (J (ψ.symm p) (mfderiv 𝓘(ℝ, G) I ψ.symm p w)) :=
  (rfl)

/-- Forgetting regularity does not change the pushed-forward structure. -/
@[simp]
theorem chartPushforward_ofLE (h : m ≤ n) (ψ : OpenPartialHomeomorph M G) :
    (J.ofLE h).chartPushforward ψ = J.chartPushforward ψ := by
  funext p
  ext w
  rw [chartPushforward_apply, chartPushforward_apply, ofLE_apply]

/-- Pushing forward the negated structure gives the negated pushforward. -/
@[simp]
theorem chartPushforward_neg (ψ : OpenPartialHomeomorph M G) :
    (-J).chartPushforward ψ = -J.chartPushforward ψ := by
  funext p
  ext w
  simp only [chartPushforward_apply, neg_toEndomorphism, ContMDiffSection.coe_neg, Pi.neg_apply,
    neg_apply, map_neg]
  -- The two negations live on `TangentSpace 𝓘(ℝ, G) p` and on `G`, which agree by definition.
  rfl

/-- **The pushed-forward structure is an almost complex structure.** At a point of the target
where the chart and its inverse are differentiable, `ψ_* J` squares to `-1`. -/
theorem chartPushforward_apply_chartPushforward_apply (ψ : OpenPartialHomeomorph M G) {p : G}
    (hp : p ∈ ψ.target) (hψ : MDifferentiableAt I 𝓘(ℝ, G) ψ (ψ.symm p))
    (hψs : MDifferentiableAt 𝓘(ℝ, G) I ψ.symm p) (w : G) :
    J.chartPushforward ψ p (J.chartPushforward ψ p w) = -w := by
  -- Restate the left inverse property at `p`, which is `ψ (ψ.symm p)`.
  have hleft : ∀ q, ψ (ψ.symm p) = q → ∀ v : TangentSpace I (ψ.symm p),
      mfderiv 𝓘(ℝ, G) I ψ.symm q (mfderiv I 𝓘(ℝ, G) ψ (ψ.symm p) v) = v := by
    rintro q rfl
    exact ψ.mfderiv_symm_apply_mfderiv_apply (ψ.map_target hp) hψ (by rwa [ψ.right_inv hp])
  have hright : mfderiv I 𝓘(ℝ, G) ψ (ψ.symm p) (mfderiv 𝓘(ℝ, G) I ψ.symm p w) = w :=
    ψ.mfderiv_apply_mfderiv_symm_apply hp hψ hψs w
  rw [chartPushforward_apply, chartPushforward_apply, hleft p (ψ.right_inv hp), J.apply_apply,
    map_neg, hright]
  -- The two negations live on `TangentSpace 𝓘(ℝ, G) p` and on `G`, which agree by definition.
  rfl

/-- **The pushed-forward structure squares to `-1`**, as a product of endomorphisms of `G`, at a
point of the target where the chart and its inverse are differentiable. -/
theorem chartPushforward_mul_self (ψ : OpenPartialHomeomorph M G) {p : G} (hp : p ∈ ψ.target)
    (hψ : MDifferentiableAt I 𝓘(ℝ, G) ψ (ψ.symm p))
    (hψs : MDifferentiableAt 𝓘(ℝ, G) I ψ.symm p) :
    J.chartPushforward ψ p * J.chartPushforward ψ p = -1 := by
  ext w
  rw [mul_apply_eq_comp, J.chartPushforward_apply_chartPushforward_apply ψ hp hψ hψs w]
  simp

/-- **The pushed-forward structure squares to `-1`** on the target of a chart that is `Cʳ` with
`Cʳ` inverse, for some `r ≠ 0`. -/
theorem chartPushforward_mul_self_of_contMDiffOn {r : ℕ∞ω} (ψ : OpenPartialHomeomorph M G)
    (hψ : ContMDiffOn I 𝓘(ℝ, G) r ψ ψ.source) (hψs : ContMDiffOn 𝓘(ℝ, G) I r ψ.symm ψ.target)
    (hr : r ≠ 0) {p : G} (hp : p ∈ ψ.target) :
    J.chartPushforward ψ p * J.chartPushforward ψ p = -1 :=
  J.chartPushforward_mul_self ψ hp
    ((hψ.mdifferentiableOn hr).mdifferentiableAt (ψ.open_source.mem_nhds (ψ.map_target hp)))
    ((hψs.mdifferentiableOn hr).mdifferentiableAt (ψ.open_target.mem_nhds hp))

/-- The derivative of a chart intertwines `J` with the pushed-forward structure. -/
theorem mfderiv_comp_toEndomorphism (ψ : OpenPartialHomeomorph M G) {y : M} (hy : y ∈ ψ.source)
    (hψ : MDifferentiableAt I 𝓘(ℝ, G) ψ y) (hψs : MDifferentiableAt 𝓘(ℝ, G) I ψ.symm (ψ y)) :
    (mfderiv I 𝓘(ℝ, G) ψ y).comp (J.toEndomorphism y) =
      (J.chartPushforward ψ (ψ y)).comp (mfderiv I 𝓘(ℝ, G) ψ y) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hleft := ψ.mfderiv_symm_apply_mfderiv_apply hy hψ hψs v
  -- Generalize `ψ.symm (ψ y)`, which is `y`, so that the tangent spaces can be identified.
  have key : ∀ z, z = y → mfderiv I 𝓘(ℝ, G) ψ z
      (J z (mfderiv 𝓘(ℝ, G) I ψ.symm (ψ y) (mfderiv I 𝓘(ℝ, G) ψ y v))) =
        mfderiv I 𝓘(ℝ, G) ψ y (J y v) := by
    rintro z rfl
    rw [hleft]
  exact (key _ (ψ.left_inv hy)).symm

/-- **Changing the chart.** For two charts `ψ₁` and `ψ₂` of `M` with values in normed spaces
and a point `w` of the source of the transition `Θ = ψ₂ ∘ ψ₁⁻¹`, the derivative of `Θ` at `w`
intertwines the structure read in `ψ₁` at `w` with the structure read in `ψ₂` at `Θ w`, provided
`ψ₁` is differentiable at `ψ₁⁻¹ w`, `ψ₂⁻¹` at `Θ w` and `Θ` at `w`. -/
theorem chartPushforward_symm_trans_comp_fderiv {G' : Type*} [NormedAddCommGroup G']
    [NormedSpace ℝ G'] {ψ₁ : OpenPartialHomeomorph M G} {ψ₂ : OpenPartialHomeomorph M G'} {w : G}
    (hw : w ∈ (ψ₁.symm.trans ψ₂).source) (hψ₁ : MDifferentiableAt I 𝓘(ℝ, G) ψ₁ (ψ₁.symm w))
    (hψ₂s : MDifferentiableAt 𝓘(ℝ, G') I ψ₂.symm (ψ₁.symm.trans ψ₂ w))
    (hΘ : DifferentiableAt ℝ (ψ₁.symm.trans ψ₂) w) :
    (J.chartPushforward ψ₂ (ψ₁.symm.trans ψ₂ w)).comp (fderiv ℝ (ψ₁.symm.trans ψ₂) w) =
      (fderiv ℝ (ψ₁.symm.trans ψ₂) w).comp (J.chartPushforward ψ₁ w) := by
  have hw' : w ∈ ψ₁.target ∧ ψ₁.symm w ∈ ψ₂.source := by simpa using hw
  have hy : ψ₂.symm (ψ₁.symm.trans ψ₂ w) = ψ₁.symm w := by simp [ψ₂.left_inv hw'.2]
  have hsymm : ∀ v : G, mfderiv 𝓘(ℝ, G) I ψ₁.symm w v =
      mfderiv 𝓘(ℝ, G') I ψ₂.symm (ψ₁.symm.trans ψ₂ w) (fderiv ℝ (ψ₁.symm.trans ψ₂) w v) :=
    DFunLike.congr_fun (ψ₁.mfderiv_symm_eq_mfderiv_symm_comp_fderiv_symm_trans hw hψ₂s hΘ)
  ext v
  simp only [ContinuousLinearMap.comp_apply]
  rw [chartPushforward_apply, chartPushforward_apply, ← hsymm, hy]
  have h := DFunLike.congr_fun (ψ₁.mvfderiv_eq_fderiv_symm_trans_comp hw hψ₁ hΘ)
    (J (ψ₁.symm w) (mfderiv 𝓘(ℝ, G) I ψ₁.symm w v))
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    ContinuousLinearMap.comp_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply] at h
  exact h

/-- **The Cauchy–Riemann equation within a set, read in a chart.** For a map `g` from the plane
into `M`, differentiable within a set `t` at a point `z` where `t` has unique derivatives, and a
chart `ψ` of `M` with values in a normed space, which is differentiable at `g z` with inverse
differentiable at `ψ (g z)`, the coordinate equation `∂ₛ(ψ ∘ g) + ψ_* J ∂ₜ(ψ ∘ g) = 0` at `z`,
for the derivatives within `t`, holds exactly when the derivative of `g` within `t` at `z`
intertwines multiplication by `i` with `J`. For `t` the closed upper half-plane this is the
equation at a boundary point. -/
theorem fderivWithin_chart_comp_add_eq_zero_iff {ψ : OpenPartialHomeomorph M G} {g : ℂ → M}
    {t : Set ℂ} {z : ℂ} (hg : MDifferentiableWithinAt 𝓘(ℝ, ℂ) I g t z)
    (ht : UniqueDiffWithinAt ℝ t z) (hgz : g z ∈ ψ.source)
    (hψ : MDifferentiableAt I 𝓘(ℝ, G) ψ (g z))
    (hψs : MDifferentiableAt 𝓘(ℝ, G) I ψ.symm (ψ (g z))) :
    fderivWithin ℝ (ψ ∘ g) t z 1 +
        J.chartPushforward ψ ((ψ ∘ g) z) (fderivWithin ℝ (ψ ∘ g) t z Complex.I) = 0 ↔
      ∀ w : ℂ, mfderivWithin 𝓘(ℝ, ℂ) I g t z (Complex.I * w) =
        J (g z) (mfderivWithin 𝓘(ℝ, ℂ) I g t z w) := by
  have hD : ∀ w : TangentSpace 𝓘(ℝ, ℂ) z, fderivWithin ℝ (ψ ∘ g) t z w =
      mfderiv I 𝓘(ℝ, G) ψ (g z) (mfderivWithin 𝓘(ℝ, ℂ) I g t z w) := fun w ↦ by
    have h := DFunLike.congr_fun
      (mfderiv_comp_mfderivWithin z hψ hg (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 ht)) w
    rw [mfderivWithin_eq_fderivWithin, ContinuousLinearMap.comp_apply] at h
    -- `h` is stated in the tangent space at `ψ (g z)`, which is `G` by definition.
    exact h
  have hA := J.chartPushforward_apply_chartPushforward_apply ψ (ψ.map_source hgz)
    (by rwa [ψ.left_inv hgz]) hψs
  have hinv := ψ.mfderiv_symm_apply_mfderiv_apply hgz hψ hψs
  refine (LinearMap.forall_apply_I_mul_eq_iff (fderivWithin ℝ (ψ ∘ g) t z : ℂ →ₗ[ℝ] G)
    (A := (J.chartPushforward ψ (ψ (g z))).toLinearMap) hA).symm.trans
    (forall_congr' fun w ↦ ?_)
  have hJ : mfderiv I 𝓘(ℝ, G) ψ (g z) (J (g z) (mfderivWithin 𝓘(ℝ, ℂ) I g t z w)) =
      J.chartPushforward ψ (ψ (g z))
        (mfderiv I 𝓘(ℝ, G) ψ (g z) (mfderivWithin 𝓘(ℝ, ℂ) I g t z w)) :=
    DFunLike.congr_fun (J.mfderiv_comp_toEndomorphism ψ hgz hψ hψs) _
  simp only [ContinuousLinearMap.coe_coe]
  rw [hD (Complex.I * w), hD w, ← hJ]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rw [← hinv (mfderivWithin 𝓘(ℝ, ℂ) I g t z (Complex.I * w)), h, hinv]

/-- **The Cauchy–Riemann equation at a point, read in a chart.** For a map `g` from the plane
into `M`, differentiable at `z`, and a chart `ψ` of `M` with values in a normed space, which is
differentiable at `g z` with inverse differentiable at `ψ (g z)`, the coordinate equation
`∂ₛ(ψ ∘ g) + ψ_* J ∂ₜ(ψ ∘ g) = 0` at `z` holds exactly when the derivative of `g` at `z`
intertwines multiplication by `i` with `J`. -/
theorem fderiv_chart_comp_add_eq_zero_iff {ψ : OpenPartialHomeomorph M G} {g : ℂ → M} {z : ℂ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) I g z) (hgz : g z ∈ ψ.source)
    (hψ : MDifferentiableAt I 𝓘(ℝ, G) ψ (g z))
    (hψs : MDifferentiableAt 𝓘(ℝ, G) I ψ.symm (ψ (g z))) :
    fderiv ℝ (ψ ∘ g) z 1 + J.chartPushforward ψ ((ψ ∘ g) z) (fderiv ℝ (ψ ∘ g) z Complex.I) = 0 ↔
      ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) I g z (Complex.I * w) = J (g z) (mfderiv 𝓘(ℝ, ℂ) I g z w) := by
  simpa only [fderivWithin_univ, mfderivWithin_univ] using
    J.fderivWithin_chart_comp_add_eq_zero_iff hg.mdifferentiableWithinAt uniqueDiffWithinAt_univ
      hgz hψ hψs

/-- **Pushforward along a chart through the extended chart.** If, near the relevant points, a
chart `ψ` is `e⁻¹ ∘ χ` and its inverse is `χ⁻¹ ∘ e` for the extended chart `χ` at `x` and an open
partial homeomorphism `e` of normed spaces, then `ψ_* J` is the pullback by `e` of `J` read in
`χ`. -/
theorem chartPushforward_eq_pullbackEnd_inChart [I.Boundaryless] (ψ : OpenPartialHomeomorph M G)
    (e : OpenPartialHomeomorph G E) {p : G} (hp : e p ∈ (extChartAt I x).target)
    (hψ : ⇑ψ =ᶠ[𝓝 (ψ.symm p)] e.symm ∘ extChartAt I x)
    (hψs : ⇑ψ.symm =ᶠ[𝓝 p] (extChartAt I x).symm ∘ e) (he : DifferentiableAt ℝ e p)
    (hes : DifferentiableAt ℝ e.symm (e p)) :
    J.chartPushforward ψ p = e.pullbackEnd (J.inChart x) p := by
  have hy : ψ.symm p = (extChartAt I x).symm (e p) := hψs.eq_of_nhds
  have hχy : extChartAt I x (ψ.symm p) = e p := by rw [hy, (extChartAt I x).right_inv hp]
  have hχs : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x).symm (e p) := by
    have := mdifferentiableWithinAt_extChartAt_symm (I := I) (x := x) hp
    rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at this
  have hχ : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I x) (ψ.symm p) := by
    refine mdifferentiableAt_extChartAt ?_
    rw [hy, ← extChartAt_source I]
    exact (extChartAt I x).map_target hp
  have hes' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, G) e.symm (extChartAt I x (ψ.symm p)) := by
    rw [hχy]
    exact hes.mdifferentiableAt
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [chartPushforward_apply, hψ.mfderiv_eq, mfderiv_comp _ hes' hχ, hψs.mfderiv_eq,
    mfderiv_comp _ hχs he.mdifferentiableAt, OpenPartialHomeomorph.pullbackEnd_apply,
    J.inChart_apply_eq_mfderiv x hp, I.range_eq_univ, mfderivWithin_univ, ← hy, hχy,
    mfderiv_eq_fderiv, mfderiv_eq_fderiv]
  -- Both sides are the same composite, read on tangent spaces of normed spaces.
  rfl

end Pushforward

@[simp]
theorem inChart_ofLE (h : m ≤ n) : (J.ofLE h).inChart x = J.inChart x := by
  funext z
  simp [inChart]

@[simp]
theorem inChart_neg : (-J).inChart x = -J.inChart x := by
  funext z
  rw [Pi.neg_apply, inChart_def, inChart_def, neg_toEndomorphism,
    ← EndomorphismField.inChart_def, ← EndomorphismField.inChart_def,
    EndomorphismField.inChart_neg]

/-- On a normed space viewed as its own model, the chart expression of a structure is its own
endomorphism field. -/
@[simp]
theorem inChart_modelWithCornersSelf {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : ContMDiffAlmostComplexStructure 𝓘(ℝ, V) n V) (x z : V) :
    J.inChart x z = J.toEndomorphism z := by
  rw [inChart_def]
  exact inCoordinates_tangent_bundle_core_model_space _ _ _ _ _

/-- The chart expression of a constant structure on its model space is the constant map. -/
theorem inChart_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Jc : V →L[ℝ] V) (hJc : ∀ v, Jc (Jc v) = -v) (x z : V) :
    (const n Jc hJc).inChart x z = Jc := by
  rw [inChart_modelWithCornersSelf, const_toEndomorphism_apply]

/-- At each point of a boundaryless chart target the coordinate field is an ordinary C^n map. -/
theorem contDiffAt_inChart [I.Boundaryless] {z : E} (hz : z ∈ (extChartAt I x).target) :
    ContDiffAt ℝ n (J.inChart x) z :=
  (J.contDiffOn_inChart x z hz).contDiffAt ((isOpen_extChartAt_target x).mem_nhds hz)

/-- Chart-coordinate fields are conjugated by the actual derivative of the chart transition.
`tangentCoordChange` is the native derivative within `range I` of the extended transition map. -/
theorem inChart_extChartAt_eq_conj {y : M} (hy : y ∈ (chartAt H x).source)
    {x' : M} (hy' : y ∈ (chartAt H x').source) :
    J.inChart x' (extChartAt I x' y) =
      (tangentCoordChange I x x' y).comp
        ((J.inChart x (extChartAt I x y)).comp (tangentCoordChange I x' x y)) := by
  have hchange {a b : M} (ha : y ∈ (chartAt H a).source) (hb : y ∈ (chartAt H b).source) :
      ((trivializationAt E (TangentSpace I) a).coordChangeL ℝ
        (trivializationAt E (TangentSpace I) b) y).toContinuousLinearMap =
          tangentCoordChange I a b y :=
    (tangentBundleCore I M).trivializationAt_coordChangeL ⟨ha, hb⟩
  unfold inChart
  rw [(extChartAt I x).left_inv (by simpa only [extChartAt_source] using hy),
    (extChartAt I x').left_inv (by simpa only [extChartAt_source] using hy')]
  have h := almostComplexCoordinates_eq_conj
    (trivializationAt E (TangentSpace I) x) (trivializationAt E (TangentSpace I) x') J
    (by simpa using hy) (by simpa using hy')
  rw [hchange hy hy', hchange hy' hy] at h
  exact h

/-- The tangent coordinate change between two charts intertwines the chart-coordinate fields. This
is `inChart_extChartAt_eq_conj` with one transition moved to the other side. -/
theorem tangentCoordChange_comp_inChart {p q y : M}
    (hp : y ∈ (extChartAt I p).source) (hq : y ∈ (extChartAt I q).source) :
    tangentCoordChange I p q y ∘L J.inChart p (extChartAt I p y) =
      J.inChart q (extChartAt I q y) ∘L tangentCoordChange I p q y := by
  rw [J.inChart_extChartAt_eq_conj p (x' := q) (by rwa [← extChartAt_source I])
    (by rwa [← extChartAt_source I])]
  ext v
  simp only [ContinuousLinearMap.comp_apply]
  rw [tangentCoordChange_tangentCoordChange hp hq]

/-- On a boundaryless manifold, near the image of a point of two chart sources under the first
chart, the derivative of the change of extended charts intertwines the chart-coordinate fields.
This is the ordinary-derivative form of `tangentCoordChange_comp_inChart`. -/
theorem eventually_fderiv_extChartAt_comp_extChartAt_symm_comp_inChart [I.Boundaryless]
    {p q y : M} (hp : y ∈ (extChartAt I p).source) (hq : y ∈ (extChartAt I q).source) :
    ∀ᶠ z in 𝓝 (extChartAt I p y),
      fderiv ℝ (extChartAt I q ∘ (extChartAt I p).symm) z ∘L J.inChart p z =
        J.inChart q ((extChartAt I q ∘ (extChartAt I p).symm) z) ∘L
          fderiv ℝ (extChartAt I q ∘ (extChartAt I p).symm) z := by
  filter_upwards [extChartAt_target_mem_nhds' ((extChartAt I p).map_source hp),
    extChartAt_preimage_mem_nhds' hp (extChartAt_source_mem_nhds' hq)] with z hz hzq
  have h := J.tangentCoordChange_comp_inChart ((extChartAt I p).map_target hz) hzq
  rw [← fderiv_extChartAt_comp_extChartAt_symm (I := I), (extChartAt I p).right_inv hz] at h
  simpa only [Function.comp_apply] using h

/-- On a boundaryless manifold, at every point of the domain of the change of extended charts, its
derivative intertwines the chart-coordinate fields. This is the pointwise form of
`eventually_fderiv_extChartAt_comp_extChartAt_symm_comp_inChart` on the whole overlap. -/
theorem fderiv_extChartAt_comp_extChartAt_symm_comp_inChart [I.Boundaryless] {p q : M} {z : E}
    (hz : z ∈ ((extChartAt I p).symm ≫ extChartAt I q).source) :
    fderiv ℝ (extChartAt I q ∘ (extChartAt I p).symm) z ∘L J.inChart p z =
      J.inChart q ((extChartAt I q ∘ (extChartAt I p).symm) z) ∘L
        fderiv ℝ (extChartAt I q ∘ (extChartAt I p).symm) z := by
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hz
  have h := J.eventually_fderiv_extChartAt_comp_extChartAt_symm_comp_inChart
    ((extChartAt I p).map_target hz.1) hz.2
  rw [(extChartAt I p).right_inv hz.1] at h
  exact h.self_of_nhds

/-- On a boundaryless manifold, the change from the extended chart at `p` to the one at `q` is
strictly differentiable at the image of a point `y` of both chart sources, and its derivative there
is a linear isomorphism intertwining the chart-coordinate fields. -/
theorem exists_hasStrictFDerivAt_extChartAt_comp_extChartAt_symm [I.Boundaryless] {p q y : M}
    (hp : y ∈ (extChartAt I p).source) (hq : y ∈ (extChartAt I q).source) :
    ∃ T : E ≃L[ℝ] E, HasStrictFDerivAt (extChartAt I q ∘ (extChartAt I p).symm) (T : E →L[ℝ] E)
        (extChartAt I p y) ∧
      ∀ v, J.inChart q (extChartAt I q y) (T v) = T (J.inChart p (extChartAt I p y) v) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hmem : extChartAt I p y ∈ ((extChartAt I p).symm ≫ extChartAt I q).source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    exact ⟨(extChartAt I p).map_source hp, by rwa [Set.mem_preimage, (extChartAt I p).left_inv hp]⟩
  have hT := fderiv_extChartAt_comp_extChartAt_symm (I := I) p q y
  have hC := contDiffWithinAt_ext_coord_change (I := I) (n := 1) q p hmem
  rw [I.range_eq_univ, contDiffWithinAt_univ] at hC
  have hd := (hC.differentiableAt one_ne_zero).hasFDerivAt
  rw [hT] at hd
  refine ⟨.ofContinuousLinearMap (tangentCoordChange I p q y) (tangentCoordChange I q p y)
    (ContinuousLinearMap.ext (tangentCoordChange_tangentCoordChange hq hp))
    (ContinuousLinearMap.ext (tangentCoordChange_tangentCoordChange hp hq)),
    hC.hasStrictFDerivAt hd one_ne_zero, fun v ↦ ?_⟩
  exact congr($(J.tangentCoordChange_comp_inChart hp hq) v).symm

/-- The coordinate field in the chart at `y` is continuous along the change of charts from the
chart at `x` of a continuous map with values in the chart overlap. -/
theorem continuous_inChart_extChartAt_comp_extChartAt_symm_comp {X : Type*} [TopologicalSpace X]
    {x y : M} {g : X → E} (hg : Continuous g)
    (h : ∀ t, g t ∈ ((extChartAt I x).symm ≫ extChartAt I y).source) :
    Continuous fun t ↦ J.inChart y ((extChartAt I y ∘ (extChartAt I x).symm) (g t)) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by exact_mod_cast le_top)
  exact (J.contDiffOn_inChart y).continuousOn.comp_continuous
    ((contDiffOn_ext_coord_change (n := 1) y x).continuousOn.comp_continuous hg h)
    fun t ↦ (extChartAt I y).map_source (h t).2

/-- Exact reconstruction on an intrinsic open chart source from finite-regularity endomorphism
fields on its open target in H. For models with corners the target need not be open in E. -/
def chartEquiv (x : M) :
    ContMDiffAlmostComplexStructure I n
      (⟨(chartAt H x).source, (chartAt H x).open_source⟩ : TopologicalSpace.Opens M) ≃
      {A : ContMDiffMap I 𝓘(ℝ, E →L[ℝ] E)
        (⟨(chartAt H x).target, (chartAt H x).open_target⟩ : TopologicalSpace.Opens H)
        (E →L[ℝ] E) n // ∀ z v, A z (A z v) = -v} :=
  almostComplexEquiv
    (trivializationAt E (TangentSpace I :
      (⟨(chartAt H x).source, (chartAt H x).open_source⟩ : TopologicalSpace.Opens M) → Type _)
        (⟨x, mem_chart_source H x⟩ :
          (⟨(chartAt H x).source, (chartAt H x).open_source⟩ : TopologicalSpace.Opens M)))
    (TangentBundle.trivializationAt_chartSource_baseSet (I := I) x)
    ((chartAt H x).toDiffeomorphSourceTarget
      (IsManifold.chart_mem_maximalAtlas (I := I) (n := (n : ℕ∞ω)) x))

/-- Reconstruct on the intrinsic chart source directly from a normed-space field on the
extended target. Its finite regularity and square identity are required only on that target. -/
def ofChart (A : E → E →L[ℝ] E)
    (hA : ContDiffOn ℝ n A (extChartAt I x).target)
    (hAA : ∀ z ∈ (extChartAt I x).target, ∀ v, A z (A z v) = -v) :
    ContMDiffAlmostComplexStructure I n
      (⟨(chartAt H x).source, (chartAt H x).open_source⟩ : TopologicalSpace.Opens M) :=
  (chartEquiv (I := I) (n := n) x).symm
    ⟨⟨fun z ↦ A (I z.val), by
      have hOn : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) n (fun z : H ↦ A (I z))
          (chartAt H x).target :=
        hA.contMDiffOn.comp I.contMDiff.contMDiffOn fun z hz ↦ by
          rw [extChartAt_target]
          exact ⟨by simpa only [Set.mem_preimage, I.left_inv] using hz, ⟨z, rfl⟩⟩
      intro z
      exact contMDiffAt_subtype_iff.2
        ((hOn z.val z.property).contMDiffAt ((chartAt H x).open_target.mem_nhds z.property))⟩,
      fun z v ↦ hAA (I z.val) (by
        rw [extChartAt_target]
        exact ⟨by simpa only [Set.mem_preimage, I.left_inv, TopologicalSpace.Opens.mem_mk]
          using z.property, ⟨z.val, rfl⟩⟩) v⟩

/-- Reading the reconstructed chart structure recovers the prescribed normed-space field. -/
@[simp]
theorem chartEquiv_ofChart (A : E → E →L[ℝ] E)
    (hA : ContDiffOn ℝ n A (extChartAt I x).target)
    (hAA : ∀ z ∈ (extChartAt I x).target, ∀ v, A z (A z v) = -v)
    (z : (⟨(chartAt H x).target, (chartAt H x).open_target⟩ : TopologicalSpace.Opens H)) :
    (chartEquiv (I := I) (n := n) x (ofChart x A hA hAA)).val z = A (I z.val) := by
  unfold ofChart
  rw [Equiv.apply_symm_apply]
  -- The field fed to `chartEquiv.symm` is by definition `z ↦ A (I z.val)`.
  rfl

/-- The chart equivalence evaluates the coordinate field at the forward chart value. -/
theorem chartEquiv_apply
    (Jc : ContMDiffAlmostComplexStructure I n
      (⟨(chartAt H x).source, (chartAt H x).open_source⟩ : TopologicalSpace.Opens M))
    (y : (⟨(chartAt H x).source, (chartAt H x).open_source⟩ : TopologicalSpace.Opens M)) :
    (chartEquiv (I := I) (n := n) x Jc).val
      (⟨chartAt H x y, (chartAt H x).map_source y.property⟩ :
        (⟨(chartAt H x).target, (chartAt H x).open_target⟩ : TopologicalSpace.Opens H)) =
      almostComplexCoordinates
        (trivializationAt E (TangentSpace I)
          (⟨x, mem_chart_source H x⟩ :
            (⟨(chartAt H x).source, (chartAt H x).open_source⟩ : TopologicalSpace.Opens M)))
        Jc y := by
  let h := (chartAt H x).toDiffeomorphSourceTarget
    (IsManifold.chart_mem_maximalAtlas (I := I) (n := (n : ℕ∞ω)) x)
  have hy : h y = ⟨chartAt H x y, (chartAt H x).map_source y.property⟩ :=
    Subtype.ext ((chartAt H x).toDiffeomorphSourceTarget_apply_coe _ y)
  unfold chartEquiv
  rw [← hy, almostComplexEquiv_apply, h.symm_apply_apply]

/-- The inverse chart equivalence is inverse tangent-frame conjugation of the given field. -/
theorem chartEquiv_symm_apply
    (A : {A : ContMDiffMap I 𝓘(ℝ, E →L[ℝ] E)
      (⟨(chartAt H x).target, (chartAt H x).open_target⟩ : TopologicalSpace.Opens H)
      (E →L[ℝ] E) n // ∀ z v, A z (A z v) = -v})
    (y : (⟨(chartAt H x).source, (chartAt H x).open_source⟩ : TopologicalSpace.Opens M))
    (v : TangentSpace I y) :
    (chartEquiv (I := I) (n := n) x).symm A y v =
      (trivializationAt E (TangentSpace I)
        (⟨x, mem_chart_source H x⟩ :
          (⟨(chartAt H x).source, (chartAt H x).open_source⟩ : TopologicalSpace.Opens M))).symmL
        ℝ y (A.val ⟨chartAt H x y, (chartAt H x).map_source y.property⟩
          (continuousLinearMapAt ℝ
            (trivializationAt E (TangentSpace I)
              (⟨x, mem_chart_source H x⟩ :
                (⟨(chartAt H x).source, (chartAt H x).open_source⟩ : TopologicalSpace.Opens M)))
            y v)) := by
  let h := (chartAt H x).toDiffeomorphSourceTarget
    (IsManifold.chart_mem_maximalAtlas (I := I) (n := (n : ℕ∞ω)) x)
  have hy : h y = ⟨chartAt H x y, (chartAt H x).map_source y.property⟩ :=
    Subtype.ext ((chartAt H x).toDiffeomorphSourceTarget_apply_coe _ y)
  unfold chartEquiv
  rw [almostComplexEquiv_symm_apply, hy]

/-- The chart-coordinate equivalence preserves the underlying field when regularity is lowered. -/
theorem chartEquiv_ofLE
    (Jc : ContMDiffAlmostComplexStructure I n
      (⟨(chartAt H x).source, (chartAt H x).open_source⟩ : TopologicalSpace.Opens M))
    (h : m ≤ n) :
    ⇑(chartEquiv (I := I) (n := m) x (Jc.ofLE h)).val =
      ⇑(chartEquiv (I := I) (n := n) x Jc).val := by
  funext z
  unfold chartEquiv
  rw [almostComplexEquiv_apply, almostComplexEquiv_apply]
  simp only [almostComplexCoordinates_ofLE]
  congr 1
  apply Subtype.ext
  rw [OpenPartialHomeomorph.toDiffeomorphSourceTarget_symm_apply_coe,
    OpenPartialHomeomorph.toDiffeomorphSourceTarget_symm_apply_coe]

/-- Negating a structure negates its chart-coordinate field. -/
theorem chartEquiv_neg
    (Jc : ContMDiffAlmostComplexStructure I n
      (⟨(chartAt H x).source, (chartAt H x).open_source⟩ : TopologicalSpace.Opens M)) :
    ⇑(chartEquiv (I := I) (n := n) x (-Jc)).val =
      fun z ↦ -(chartEquiv (I := I) (n := n) x Jc).val z := by
  funext z
  unfold chartEquiv
  rw [almostComplexEquiv_apply, almostComplexEquiv_apply]
  exact congrFun (almostComplexCoordinates_neg _ Jc) _

end ContMDiffAlmostComplexStructure

namespace SmoothAlmostComplexStructure

variable (J : SmoothAlmostComplexStructure I M) (x : M)

/-- The almost complex structure read in the trivialization of the tangent bundle at `x`, along
the inverse of the extended chart at `x`. -/
def inChart (z : E) : E →L[ℝ] E :=
  ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) x
    ((extChartAt I x).symm z) x ((extChartAt I x).symm z)
      (J.toEndomorphism ((extChartAt I x).symm z))

/-- The defining formula of `inChart`: `J` at `(extChartAt I x).symm z`, written in the
coordinates of the trivialization of the tangent bundle at `x`. -/
theorem inChart_def (z : E) :
    J.inChart x z = ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) x
      ((extChartAt I x).symm z) x ((extChartAt I x).symm z)
        (J.toEndomorphism ((extChartAt I x).symm z)) :=
  (rfl)

/-- Reading a smooth structure in a chart agrees with every finite-regularity specialization. -/
@[simp]
theorem toContMDiff_inChart (n : ℕ∞) : (J.toContMDiff n).inChart x = J.inChart x := by
  funext z
  rw [ContMDiffAlmostComplexStructure.inChart_def, toContMDiff_toEndomorphism_apply, inChart_def]

/-- On a normed space viewed as its own model, the chart expression of a smooth structure is its
own endomorphism field. -/
@[simp]
theorem inChart_modelWithCornersSelf {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, V) V) (x z : V) :
    J.inChart x z = J.toEndomorphism z :=
  inCoordinates_tangent_bundle_core_model_space _ _ _ _ _

section Pushforward

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The smooth structure `J` pushed forward along a chart `ψ` of `M` with values in a normed
space `G`: at `p`, the endomorphism `dψ ∘ J ∘ dψ⁻¹` of `G`, as in
`ContMDiffAlmostComplexStructure.chartPushforward`. -/
def chartPushforward (ψ : OpenPartialHomeomorph M G) (p : G) : G →L[ℝ] G :=
  (mfderiv I 𝓘(ℝ, G) ψ (ψ.symm p)).comp
    ((J.toEndomorphism (ψ.symm p)).comp (mfderiv 𝓘(ℝ, G) I ψ.symm p))

/-- Pushing forward a smooth structure agrees with every finite-regularity specialization. -/
@[simp]
theorem toContMDiff_chartPushforward (n : ℕ∞) (ψ : OpenPartialHomeomorph M G) :
    (J.toContMDiff n).chartPushforward ψ = J.chartPushforward ψ := by
  funext p
  ext w
  rw [ContMDiffAlmostComplexStructure.chartPushforward_apply, toContMDiff_apply]
  -- The remaining goal unfolds the smooth `chartPushforward` at `w`.
  rfl

end Pushforward

/-- The smooth coordinate field is smooth on its full chart target. -/
theorem contDiffOn_inChart : ContDiffOn ℝ ∞ (J.inChart x) (extChartAt I x).target := by
  simpa only [toContMDiff_inChart] using (J.toContMDiff ⊤).contDiffOn_inChart x

/-- At each point of a boundaryless chart target the smooth coordinate field is an ordinary smooth
map. -/
theorem contDiffAt_inChart [I.Boundaryless] {z : E} (hz : z ∈ (extChartAt I x).target) :
    ContDiffAt ℝ ∞ (J.inChart x) z :=
  (J.contDiffOn_inChart x z hz).contDiffAt ((isOpen_extChartAt_target x).mem_nhds hz)

/-- On a boundaryless manifold, near the image of a point of two chart sources under the first
chart, the derivative of the change of extended charts intertwines the smooth chart-coordinate
fields. This is the `ContMDiffAlmostComplexStructure` lemma of the same name for a smooth
structure. -/
theorem eventually_fderiv_extChartAt_comp_extChartAt_symm_comp_inChart [I.Boundaryless]
    {p q y : M} (hp : y ∈ (extChartAt I p).source) (hq : y ∈ (extChartAt I q).source) :
    ∀ᶠ z in 𝓝 (extChartAt I p y),
      fderiv ℝ (extChartAt I q ∘ (extChartAt I p).symm) z ∘L J.inChart p z =
        J.inChart q ((extChartAt I q ∘ (extChartAt I p).symm) z) ∘L
          fderiv ℝ (extChartAt I q ∘ (extChartAt I p).symm) z := by
  simpa only [toContMDiff_inChart] using
    (J.toContMDiff ⊤).eventually_fderiv_extChartAt_comp_extChartAt_symm_comp_inChart hp hq

/-- On a boundaryless manifold, the change from the extended chart at `p` to the one at `q` is
strictly differentiable at the image of a point `y` of both chart sources, and its derivative there
is a linear isomorphism intertwining the smooth chart-coordinate fields. -/
theorem exists_hasStrictFDerivAt_extChartAt_comp_extChartAt_symm [I.Boundaryless] {p q y : M}
    (hp : y ∈ (extChartAt I p).source) (hq : y ∈ (extChartAt I q).source) :
    ∃ T : E ≃L[ℝ] E, HasStrictFDerivAt (extChartAt I q ∘ (extChartAt I p).symm) (T : E →L[ℝ] E)
        (extChartAt I p y) ∧
      ∀ v, J.inChart q (extChartAt I q y) (T v) = T (J.inChart p (extChartAt I p y) v) := by
  simpa only [toContMDiff_inChart] using
    (J.toContMDiff ⊤).exists_hasStrictFDerivAt_extChartAt_comp_extChartAt_symm hp hq

/-- At the image of a point `y` of the chart at `x`, the almost complex structure read in the chart
is `J y` in the coordinates of the trivialization of the tangent bundle at `x`. -/
theorem inChart_extChartAt_apply {y : M} (hy : y ∈ (extChartAt I x).source) (u : E) :
    J.inChart x (extChartAt I x y) u =
      (trivializationAt E (TangentSpace I) x
        ⟨y, J y ((trivializationAt E (TangentSpace I) x).symm y u)⟩).2 := by
  have hy' : y ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  simp only [inChart, ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [(extChartAt I x).left_inv hy,
    Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hy',
    Trivialization.symmL_apply _ hy']

/-- On the chart target, the almost complex structure read in the chart is `J` at the
corresponding point, conjugated by the derivatives of the chart and of its inverse. -/
theorem inChart_apply_eq_mfderiv {z : E} (hz : z ∈ (extChartAt I x).target) (w : E) :
    J.inChart x z w =
      mfderiv I 𝓘(ℝ, E) (extChartAt I x) ((extChartAt I x).symm z)
        (J ((extChartAt I x).symm z)
          (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (Set.range I) z w)) := by
  simpa only [toContMDiff_inChart, toContMDiff_apply] using
    (J.toContMDiff ⊤).inChart_apply_eq_mfderiv x hz w

/-- The derivative of the inverse of the extended chart at `x`, within the range of the model,
carries the almost complex structure read in the chart to `J`. -/
theorem mfderivWithin_extChartAt_symm_inChart_apply {z : E} (hz : z ∈ (extChartAt I x).target)
    (w : E) :
    mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (Set.range I) z (J.inChart x z w) =
      J ((extChartAt I x).symm z)
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (Set.range I) z w) := by
  rw [J.inChart_apply_eq_mfderiv x hz]
  exact congr($(mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hz)
    (J ((extChartAt I x).symm z)
      (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (Set.range I) z w)))

/-- On a boundaryless model, the derivative of the inverse of the extended chart at `x` carries
the almost complex structure read in the chart to `J`. -/
theorem mfderiv_extChartAt_symm_inChart_apply [I.Boundaryless] {z : E}
    (hz : z ∈ (extChartAt I x).target) (w : E) :
    mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm z (J.inChart x z w) =
      J ((extChartAt I x).symm z) (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm z w) := by
  simpa only [I.range_eq_univ, mfderivWithin_univ] using
    J.mfderivWithin_extChartAt_symm_inChart_apply x hz w

/-- At the image of a point `y` of the chart at `x`, the almost complex structure read in the chart
is `J y`, conjugated by the derivatives of the chart at `y` and of its inverse. -/
theorem inChart_extChartAt_apply_eq_mfderiv {y : M} (hy : y ∈ (extChartAt I x).source) (w : E) :
    J.inChart x (extChartAt I x y) w =
      mfderiv I 𝓘(ℝ, E) (extChartAt I x) y
        (J y (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (Set.range I)
          (extChartAt I x y) w)) := by
  have hy' : y ∈ (chartAt H x).source := by rwa [← extChartAt_source I]
  rw [inChart_def, (extChartAt I x).left_inv hy, ContinuousLinearMap.inCoordinates,
    TangentBundle.continuousLinearMapAt_trivializationAt hy',
    TangentBundle.symmL_trivializationAt hy']
  -- The trivialization at `x` acts on fibres over its base set by the chart derivatives.
  rfl

/-- Read in the extended chart `φ` at `x`, a relation `du(a) = J du(b)` between derivatives at `w`
of a map `u` from a normed space becomes `d(φ ∘ u)(a) = J_φ d(φ ∘ u)(b)`, for the structure
`J_φ = J.inChart x` read in the chart. -/
theorem fderiv_extChartAt_comp_apply_eq_inChart {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : F → M} {w : F} (hu : ContinuousAt u w)
    (hw : u w ∈ (extChartAt I x).source) {a b : F}
    (h : mfderiv 𝓘(ℝ, F) I u w a = J (u w) (mfderiv 𝓘(ℝ, F) I u w b)) :
    fderiv ℝ (extChartAt I x ∘ u) w a =
      J.inChart x ((extChartAt I x ∘ u) w) (fderiv ℝ (extChartAt I x ∘ u) w b) := by
  have hinv := congr($(mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hw)
    (mfderiv 𝓘(ℝ, F) I u w b))
  rw [hu.fderiv_extChartAt_comp_apply hw, hu.fderiv_extChartAt_comp_apply hw,
    Function.comp_apply, h]
  exact (congrArg _ (congrArg _ hinv)).symm.trans
    (J.inChart_extChartAt_apply_eq_mfderiv x hw _).symm

/-- On the chart target, the derivative of the coordinate expression `f ∘ φ⁻¹` of a map `f` into a
normed space, applied after the structure `J.inChart x` read in the chart `φ` at `x`, is the
derivative of `f` applied after `J`. -/
theorem fderiv_comp_extChartAt_symm_inChart_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : M → F} {z : E} (hz : z ∈ (extChartAt I x).target)
    (hf : DifferentiableAt ℝ (f ∘ (extChartAt I x).symm) z) (w : E) :
    fderiv ℝ (f ∘ (extChartAt I x).symm) z (J.inChart x z w) =
      mvfderiv I f ((extChartAt I x).symm z)
        (J ((extChartAt I x).symm z)
          (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (Set.range I) z w)) := by
  have hy := (extChartAt I x).map_target hz
  have h := congr($(mfderiv_eq_fderiv_comp_mfderiv_extChartAt (f := f) hy
    (by rwa [(extChartAt I x).right_inv hz]))
    (J ((extChartAt I x).symm z)
      (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (Set.range I) z w)))
  rw [(extChartAt I x).right_inv hz] at h
  rw [J.inChart_apply_eq_mfderiv x hz]
  -- `h` is the chain rule, up to the identifications of tangent spaces of `E` and `F`.
  exact h.symm

/-- In the chart, the almost complex structure still squares to `-1`. -/
theorem inChart_inChart {z : E} (hz : z ∈ (extChartAt I x).target) (w : E) :
    J.inChart x z (J.inChart x z w) = -w := by
  simpa only [toContMDiff_inChart] using (J.toContMDiff ⊤).inChart_inChart x hz w

/-- In the chart, the almost complex structure composed with itself is minus the identity. -/
theorem inChart_comp_inChart {z : E} (hz : z ∈ (extChartAt I x).target) :
    J.inChart x z ∘L J.inChart x z = -ContinuousLinearMap.id ℝ E :=
  ContinuousLinearMap.ext (J.inChart_inChart x hz)

/-- For a boundaryless model, near the chart image of `u p`, the structure read in the chart at
`u p` squares to `-1`. The base point is written as the coordinate expression of `u : X → M` at
the centre of the chart at `p`, the form in which the Cauchy–Riemann equation in charts is
stated. -/
theorem eventually_inChart_inChart_writtenInExtChartAt [I.Boundaryless]
    {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    (u : X → M) (p : X) :
    ∀ᶠ z in 𝓝 (writtenInExtChartAt IX I p u (extChartAt IX p p)),
      ∀ v, J.inChart (u p) z (J.inChart (u p) z v) = -v := by
  rw [writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source p)]
  filter_upwards [extChartAt_target_mem_nhds (I := I) (u p)] with z hz v
  exact J.inChart_inChart (u p) hz v

/-- For a boundaryless model, the structure read in the chart at `u p` is differentiable at the
coordinate expression of `u : X → M` at the centre of the chart at `p`. -/
theorem differentiableAt_inChart_writtenInExtChartAt [I.Boundaryless]
    {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    (u : X → M) (p : X) :
    DifferentiableAt ℝ (J.inChart (u p)) (writtenInExtChartAt IX I p u (extChartAt IX p p)) := by
  rw [writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source p)]
  exact (J.contDiffAt_inChart (u p) (mem_extChartAt_target (u p))).differentiableAt (by simp)

/-- At the chart point, the almost complex structure read in the chart is `J x`. -/
theorem inChart_extChartAt_self : J.inChart x (extChartAt I x x) = J.toEndomorphism x := by
  simpa only [toContMDiff_inChart, toContMDiff_toEndomorphism_apply] using
    (J.toContMDiff ⊤).inChart_extChartAt_self x

/-- The almost complex structure read in the chart at `x` is differentiable at the chart point. -/
theorem differentiableWithinAt_inChart :
    DifferentiableWithinAt ℝ (J.inChart x) (Set.range I) (extChartAt I x x) := by
  have h := ((contMDiffAt_hom_bundle _).1 (J.toEndomorphism.contMDiff x)).2
  have h' := h.comp_contMDiffWithinAt_of_eq (contMDiffWithinAt_extChartAt_symm_range_self x)
    (extChartAt_to_inv x)
  exact (contMDiffWithinAt_iff_contDiffWithinAt.1 h').differentiableWithinAt (by simp)

/-- Differentiating `J² = -1` in the chart at `x`: the derivative of the almost complex structure
read in the chart anticommutes with its value at the chart point. -/
theorem fderivWithin_inChart_apply_apply (v w : E) :
    fderivWithin ℝ (J.inChart x) (Set.range I) (extChartAt I x x) v
        (J.inChart x (extChartAt I x x) w) =
      -J.inChart x (extChartAt I x x)
        (fderivWithin ℝ (J.inChart x) (Set.range I) (extChartAt I x x) v w) := by
  have hd := (J.differentiableWithinAt_inChart x).hasFDerivWithinAt
  have heq : (fun z ↦ J.inChart x z ∘L J.inChart x z) =ᶠ[𝓝[Set.range I] extChartAt I x x]
      fun _ ↦ -ContinuousLinearMap.id ℝ E := by
    filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
    ext w
    simp [J.inChart_inChart x hz]
  have h := (I.uniqueDiffOn.uniqueDiffWithinAt (Set.mem_range_self _)).eq
    ((hd.clm_comp hd).congr_of_eventuallyEq heq.symm
      (heq.symm.eq_of_nhdsWithin (Set.mem_range_self _))) (hasFDerivWithinAt_const _ _ _)
  have hvw := congrArg (fun L ↦ L v w) h
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    zero_apply] at hvw
  exact eq_neg_of_add_eq_zero_right hvw

end SmoothAlmostComplexStructure

/-! ### Regularity of pushforwards along charts -/

section ChartRegularity

variable [I.Boundaryless] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {n r : ℕ∞}

/-- **Regularity of a pushed-forward structure.** On a boundaryless manifold, a `C^n` almost
complex structure pushed forward along a chart `ψ` of `M` with values in a normed space `G`,
which is `C^r` with `C^r` inverse for some `r ≥ n + 1`, is `C^n` on the target of `ψ`. -/
theorem ContMDiffAlmostComplexStructure.contDiffOn_chartPushforward
    (J : ContMDiffAlmostComplexStructure I n M) {ψ : OpenPartialHomeomorph M G}
    (hψ : ContMDiffOn I 𝓘(ℝ, G) r ψ ψ.source) (hψs : ContMDiffOn 𝓘(ℝ, G) I r ψ.symm ψ.target)
    (hn : n + 1 ≤ r) : ContDiffOn ℝ n (J.chartPushforward ψ) ψ.target := by
  -- Near each point it is the pullback of the structure read in the chart at the corresponding
  -- point of `M`, by the `C^r` transition map `e`.
  refine contDiffOn_of_locally_contDiffOn fun p₀ hp₀ ↦ ?_
  set x := ψ.symm p₀
  set χ := (chartAt H x).extendTrans I (Homeomorph.refl E)
  have hχ : ContMDiffOn I 𝓘(ℝ, E) r χ χ.source :=
    ((chartAt H x).contMDiffOn_extendTrans (n := ∞) (IsManifold.chart_mem_maximalAtlas x)
      contDiff_id.contDiffOn).of_le (by exact_mod_cast le_top)
  have hχs : ContMDiffOn 𝓘(ℝ, E) I r χ.symm χ.target :=
    ((chartAt H x).contMDiffOn_extendTrans_symm (n := ∞) (IsManifold.chart_mem_maximalAtlas x)
      contDiff_id.contDiffOn).of_le (by exact_mod_cast le_top)
  set e := ψ.symm.trans χ
  have hes : e.source = ψ.target ∩ ψ.symm ⁻¹' (chartAt H x).source := by
    simp [e, χ]
  have hp₀e : p₀ ∈ e.source := by
    rw [hes]
    exact ⟨hp₀, mem_chart_source H x⟩
  have he : ContDiffOn ℝ r e e.source :=
    contMDiffOn_iff_contDiffOn.1 (hχ.comp (hψs.mono Set.inter_subset_left) fun _ hp ↦ hp.2)
  have hesymm : ContDiffOn ℝ r e.symm e.target :=
    contMDiffOn_iff_contDiffOn.1 (hψ.comp (hχs.mono Set.inter_subset_left) fun _ hp ↦ hp.2)
  have hr : (r : ℕ∞ω) ≠ 0 := by
    have h1 : (1 : ℕ∞) ≤ r := le_add_self.trans hn
    exact_mod_cast (zero_lt_one.trans_le h1).ne'
  have htgt : e.target ⊆ (extChartAt I x).target := fun q hq ↦ by
    simpa [e, χ, extChartAt_target, I.range_eq_univ] using hq.1
  have hpull : ContDiffOn ℝ n (e.pullbackEnd (J.inChart x)) e.source :=
    e.contDiffOn_pullbackEnd he hesymm ((J.contDiffOn_inChart x).mono htgt)
      (by exact_mod_cast hn)
  refine ⟨e.source, e.open_source, hp₀e, (hpull.congr fun p hp ↦ ?_).mono Set.inter_subset_right⟩
  have hp' : p ∈ ψ.target ∧ ψ.symm p ∈ (chartAt H x).source := by
    rw [hes] at hp
    exact hp
  have hdiff : DifferentiableAt ℝ e p :=
    (he.contDiffAt (e.open_source.mem_nhds hp)).differentiableAt hr
  have hdiffs : DifferentiableAt ℝ e.symm (e p) :=
    (hesymm.contDiffAt (e.open_target.mem_nhds (e.map_source hp))).differentiableAt hr
  refine J.chartPushforward_eq_pullbackEnd_inChart x ψ e (htgt (e.map_source hp)) ?_ ?_ hdiff
    hdiffs
  · filter_upwards [(chartAt H x).open_source.mem_nhds hp'.2] with y hy
    simp [e, χ, (chartAt H x).left_inv hy]
  · filter_upwards [e.open_source.mem_nhds hp] with q hq
    rw [hes] at hq
    simp [e, χ, (chartAt H x).left_inv hq.2]

/-- **Regularity of a pushed-forward smooth structure.** On a boundaryless manifold, a smooth
almost complex structure pushed forward along a smooth chart `ψ` of `M` with values in a normed
space, with smooth inverse, is smooth on the target of `ψ`. -/
theorem SmoothAlmostComplexStructure.contDiffOn_chartPushforward
    (J : SmoothAlmostComplexStructure I M) {ψ : OpenPartialHomeomorph M G}
    (hψ : ContMDiffOn I 𝓘(ℝ, G) ∞ ψ ψ.source) (hψs : ContMDiffOn 𝓘(ℝ, G) I ∞ ψ.symm ψ.target) :
    ContDiffOn ℝ ∞ (J.chartPushforward ψ) ψ.target := by
  simpa only [toContMDiff_chartPushforward] using
    (J.toContMDiff ⊤).contDiffOn_chartPushforward hψ hψs le_top

/-- On a boundaryless manifold, the structure pushed forward along the chart at `x`, read in the
model vector space, is the structure read in the extended chart at `x`. -/
theorem ContMDiffAlmostComplexStructure.chartPushforward_extendTrans_refl
    (J : ContMDiffAlmostComplexStructure I n M) (x : M) {z : E}
    (hz : z ∈ (extChartAt I x).target) :
    J.chartPushforward ((chartAt H x).extendTrans I (Homeomorph.refl E)) z = J.inChart x z := by
  rw [J.chartPushforward_eq_pullbackEnd_inChart x _ (OpenPartialHomeomorph.refl E) hz
    (.of_eq (by ext; simp)) (.of_eq (by ext; simp)) differentiableAt_id differentiableAt_id]
  ext v
  simp [OpenPartialHomeomorph.pullbackEnd_apply]

/-- **The Cauchy–Riemann equation at a point, read in an extended chart.** For a map `g` from the
plane into a boundaryless manifold `M`, differentiable at `z` with `g z` in the source of the
extended chart `φ` at `x`, the coordinate equation `∂ₛ(φ ∘ g) + J_φ ∂ₜ(φ ∘ g) = 0` at `z`, for the
structure `J_φ = J.inChart x` read in the chart, holds exactly when the derivative of `g` at `z`
intertwines multiplication by `i` with `J`. -/
theorem ContMDiffAlmostComplexStructure.fderiv_extChartAt_comp_add_eq_zero_iff
    (J : ContMDiffAlmostComplexStructure I n M) (x : M) {g : ℂ → M} {z : ℂ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) I g z) (hgz : g z ∈ (extChartAt I x).source) :
    fderiv ℝ (extChartAt I x ∘ g) z 1 +
        J.inChart x ((extChartAt I x ∘ g) z) (fderiv ℝ (extChartAt I x ∘ g) z Complex.I) = 0 ↔
      ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) I g z (Complex.I * w) = J (g z) (mfderiv 𝓘(ℝ, ℂ) I g z w) := by
  have hy : g z ∈ (chartAt H x).source := by rwa [← extChartAt_source I]
  have hatlas := IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) x
  have hχ := ((chartAt H x).contMDiffAt_extendTrans hatlas (Ψ := Homeomorph.refl E)
    contDiff_id.contDiffAt hy).mdifferentiableAt (by simp)
  have hχs := ((chartAt H x).contMDiffAt_extendTrans_symm hatlas (Ψ := Homeomorph.refl E)
    (v := (chartAt H x).extendTrans I (Homeomorph.refl E) (g z)) contDiff_id.contDiffAt
      (((chartAt H x).extendTrans I _).map_source (by simpa using hy))).mdifferentiableAt (by simp)
  have h := J.fderiv_chart_comp_add_eq_zero_iff hg (by simpa using hy) hχ hχs
  rw [Function.comp_apply, J.chartPushforward_extendTrans_refl x (by
    simpa using (extChartAt I x).map_source hgz)] at h
  rw [(chartAt H x).coe_extendTrans_refl] at h
  exact h

end ChartRegularity

/-! ### Pushforward along the identity chart of a normed space -/

section Refl

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞}

/-- Along the identity chart of a normed space, the pushed-forward structure is the structure
itself. -/
@[simp]
theorem ContMDiffAlmostComplexStructure.chartPushforward_refl
    (J : ContMDiffAlmostComplexStructure 𝓘(ℝ, F) n F) :
    J.chartPushforward (OpenPartialHomeomorph.refl F) = fun p ↦ J.toEndomorphism p := by
  funext p
  ext w
  rw [chartPushforward_apply, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply,
    id_eq, mfderiv_id]
  -- Both identity maps are the identity of `F`, read on tangent spaces of a normed space.
  rfl

/-- Along the identity chart of a normed space, the pushed-forward smooth structure is the
structure itself. -/
@[simp]
theorem SmoothAlmostComplexStructure.chartPushforward_refl
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, F) F) :
    J.chartPushforward (OpenPartialHomeomorph.refl F) = fun p ↦ J.toEndomorphism p := by
  rw [← J.toContMDiff_chartPushforward ⊤, ContMDiffAlmostComplexStructure.chartPushforward_refl]
  ext p w
  rw [toContMDiff_toEndomorphism_apply]

end Refl

end TauCeti

end
