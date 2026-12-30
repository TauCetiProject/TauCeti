/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.Boundary.Basic
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Coordinate expressions of tangent-space homomorphisms along a map

For manifolds `X` and `M` modelled on `J : ModelWithCorners 𝕜 E H'` and
`I : ModelWithCorners 𝕜 F H`, `TauCeti.chartTangentHom J I φ ψ u du` reads a section
`du : ∀ x, TangentSpace J x →L[𝕜] TangentSpace I (u x)` along `u : X → M` in charts `φ` and `ψ` as
`E → E →L[𝕜] F`.

## Main declarations

* `OpenPartialHomeomorph.sourceChartTangentHom`: coordinate expression in the source chart alone,
  leaving the target tangent space at the actual image point. For the differential of a map it is
  the differential of the map read in the source chart
  (`OpenPartialHomeomorph.sourceChartTangentHom_mfderiv`).
* `TauCeti.chartTangentHom`: coordinate expression of `du` in charts `φ` and `ψ`, agreeing in
  preferred charts with `ContinuousLinearMap.inCoordinates`
  (`TauCeti.chartTangentHom_chartAt_eq_inCoordinates`).
* `TauCeti.chartTangentHom_eq_mvfderiv_comp_sourceChartTangentHom`: for a source modelled on a
  normed space, the two-chart reading is the source-chart reading followed by the differential of
  the target chart.
* `TauCeti.chartTangentHom_comp_chartTangentHom`: the coordinate expression of a composition of
  tangent-space homomorphisms is the composition of the coordinate expressions.
* `TauCeti.chartTangentHom_comp_fderiv_transition`, `TauCeti.fderiv_extend_comp_chartTangentHom`:
  source and target chart-transition laws for `chartTangentHom`.
* `TauCeti.chartTangentHom_prodMk`: in the preferred charts of a product manifold, the coordinate
  expression of a pair of homomorphisms along a pair of maps is the pair of the coordinate
  expressions.
* `TauCeti.chartTangentHom_comp_of_extChartAt_symm_eq`,
  `TauCeti.chartTangentHom_comp_of_extChartAt_eq`: pre- and postcomposition with a map that reads
  as the identity in preferred charts.
* `TauCeti.chartTangentHom_comp_subtypeVal_eq_restr`: the coordinate expression of the restriction
  to an open subset is that of `du` in the restricted chart.
-/

public section

open Bundle Filter Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Read a tangent-space homomorphism along a map in a source chart with model `𝓘(𝕜, E)`.
The output remains a map into the actual tangent space at the image point. -/
def sourceChartTangentHom (φ : OpenPartialHomeomorph X E) (u : X → M)
    (du : ∀ x, TangentSpace 𝓘(𝕜, E) x →L[𝕜] TangentSpace I (u x)) (z : E) :
    E →L[𝕜] TangentSpace I (u (φ.symm z)) :=
  du (φ.symm z) ∘L mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) φ.symm z ∘L
    (NormedSpace.fromTangentSpace (𝕜 := 𝕜) z).symm.toContinuousLinearMap

/-- The source-chart reading composes the homomorphism with the derivative of the inverse chart. -/
theorem sourceChartTangentHom_def (φ : OpenPartialHomeomorph X E) (u : X → M)
    (du : ∀ x, TangentSpace 𝓘(𝕜, E) x →L[𝕜] TangentSpace I (u x)) (z : E) :
    φ.sourceChartTangentHom u du z =
      du (φ.symm z) ∘L mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) φ.symm z ∘L
        (NormedSpace.fromTangentSpace (𝕜 := 𝕜) z).symm.toContinuousLinearMap := by
  rfl

/-- Evaluate the source-chart reading on a vector in the source model. -/
@[simp] theorem sourceChartTangentHom_apply (φ : OpenPartialHomeomorph X E)
    (u : X → M) (du : ∀ x, TangentSpace 𝓘(𝕜, E) x →L[𝕜] TangentSpace I (u x))
    (z v : E) :
    φ.sourceChartTangentHom u du z v =
      du (φ.symm z) (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) φ.symm z
        ((NormedSpace.fromTangentSpace (𝕜 := 𝕜) z).symm v)) := by
  simp only [sourceChartTangentHom_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]

/-- The source-chart reading of the zero homomorphism vanishes. -/
@[simp] theorem sourceChartTangentHom_zero (φ : OpenPartialHomeomorph X E)
    (u : X → M) (z : E) :
    φ.sourceChartTangentHom (I := I) u (fun _ ↦ 0) z = 0 := by
  rw [sourceChartTangentHom_def, ContinuousLinearMap.zero_comp]

/-- The source-chart reading of the differential of a map is the differential of the map read in
the source chart, at a point where both the map and the inverse chart are differentiable. -/
theorem sourceChartTangentHom_mfderiv (φ : OpenPartialHomeomorph X E) {u : X → M} {z : E}
    (hu : MDifferentiableAt 𝓘(𝕜, E) I u (φ.symm z))
    (hφ : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E) φ.symm z) :
    φ.sourceChartTangentHom u (fun x ↦ mfderiv 𝓘(𝕜, E) I u x) z =
      mfderiv 𝓘(𝕜, E) I (u ∘ φ.symm) z ∘L
        (NormedSpace.fromTangentSpace (𝕜 := 𝕜) z).symm.toContinuousLinearMap := by
  rw [sourceChartTangentHom_def, mfderiv_comp z hu hφ, ContinuousLinearMap.comp_assoc]

end OpenPartialHomeomorph

namespace TauCeti

section ChartTangentHom

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H' : Type*} [TopologicalSpace H'] {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]
  {J : ModelWithCorners 𝕜 E H'}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {H'' : Type*} [TopologicalSpace H''] {I' : ModelWithCorners 𝕜 F' H''}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H'' N]

section Linear

variable (φ : OpenPartialHomeomorph X H') (ψ : OpenPartialHomeomorph M H) (u : X → M)
  (du du₁ du₂ : ∀ x : X, TangentSpace J x →L[𝕜] TangentSpace I (u x)) (z : E)

variable (J I) in
/-- Coordinate expression of `du` along `u : X → M` in charts `φ` (via `J`) and `ψ` (via `I`). -/
def chartTangentHom : E →L[𝕜] F :=
  mvfderiv I (ψ.extend I) (u ((φ.extend J).symm z)) ∘L du ((φ.extend J).symm z) ∘L
    (mfderivWithin 𝓘(𝕜, E) J (φ.extend J).symm (range J) z ∘L
      (NormedSpace.fromTangentSpace (𝕜 := 𝕜) z).symm.toContinuousLinearMap)

/-- Unfolding `chartTangentHom` at `z ∈ E`. -/
theorem chartTangentHom_apply : chartTangentHom J I φ ψ u du z =
    mvfderiv I (ψ.extend I) (u ((φ.extend J).symm z)) ∘L du ((φ.extend J).symm z) ∘L
      (mfderivWithin 𝓘(𝕜, E) J (φ.extend J).symm (range J) z ∘L
        (NormedSpace.fromTangentSpace (𝕜 := 𝕜) z).symm.toContinuousLinearMap) := by rfl

/-- At zero, `chartTangentHom` vanishes. -/
@[simp] theorem chartTangentHom_zero : chartTangentHom J I φ ψ u (fun _ ↦ 0) z = 0 := by
  rw [chartTangentHom, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

/-- `chartTangentHom` preserves addition in `du`. -/
@[simp] theorem chartTangentHom_add : chartTangentHom J I φ ψ u (fun x ↦ du₁ x + du₂ x) z =
    chartTangentHom J I φ ψ u du₁ z + chartTangentHom J I φ ψ u du₂ z := by
  simp only [chartTangentHom, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

/-- `chartTangentHom` preserves negation in `du`. -/
@[simp] theorem chartTangentHom_neg :
    chartTangentHom J I φ ψ u (fun x ↦ -du x) z = -chartTangentHom J I φ ψ u du z := by
  simp only [chartTangentHom, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg]

/-- `chartTangentHom` preserves subtraction in `du`. -/
@[simp] theorem chartTangentHom_sub : chartTangentHom J I φ ψ u (fun x ↦ du₁ x - du₂ x) z =
    chartTangentHom J I φ ψ u du₁ z - chartTangentHom J I φ ψ u du₂ z := by
  simp only [chartTangentHom, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]

/-- `chartTangentHom` commutes with `𝕜`-scalar multiplication in `du`. -/
@[simp] theorem chartTangentHom_smul (c : 𝕜) :
    chartTangentHom J I φ ψ u (fun x ↦ c • du x) z = c • chartTangentHom J I φ ψ u du z := by
  simp only [chartTangentHom, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]

end Linear

/-- For a source modelled on `𝓘(𝕜, E)`, the two-chart formula is the source-chart reading followed
by the differential of the extended target chart at the image point. -/
theorem chartTangentHom_eq_mvfderiv_comp_sourceChartTangentHom [ChartedSpace E X]
    (φ : OpenPartialHomeomorph X E) (ψ : OpenPartialHomeomorph M H) (u : X → M)
    (du : ∀ x, TangentSpace 𝓘(𝕜, E) x →L[𝕜] TangentSpace I (u x)) (z : E) :
    chartTangentHom 𝓘(𝕜, E) I φ ψ u du z =
      mvfderiv I (ψ.extend I) (u (φ.symm z)) ∘L φ.sourceChartTangentHom u du z := by
  have hφ : ⇑(φ.extend 𝓘(𝕜, E)).symm = φ.symm := by ext; simp [mfld_simps]
  rw [chartTangentHom_apply, hφ]
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ,
    OpenPartialHomeomorph.sourceChartTangentHom_def]

/-- In a vector-space target with its identity chart, the two-chart formula uses the
source-chart reading followed by the canonical identification of the target tangent space. -/
theorem chartTangentHom_refl_target [ChartedSpace E X] (φ : OpenPartialHomeomorph X E)
    (u : X → F) (du : ∀ x, TangentSpace 𝓘(𝕜, E) x →L[𝕜] TangentSpace 𝓘(𝕜, F) (u x))
    (z : E) :
    chartTangentHom 𝓘(𝕜, E) 𝓘(𝕜, F) φ (OpenPartialHomeomorph.refl F) u du z =
      (NormedSpace.fromTangentSpace (𝕜 := 𝕜) (u (φ.symm z))).toContinuousLinearMap ∘L
        φ.sourceChartTangentHom u du z := by
  have hF : ⇑((OpenPartialHomeomorph.refl F).extend 𝓘(𝕜, F)) = id := by
    ext
    simp [mfld_simps]
  rw [chartTangentHom_eq_mvfderiv_comp_sourceChartTangentHom, hF, mvfderiv_eq_fderiv, fderiv_id,
    ContinuousLinearMap.id_comp]

variable {φ φ' : OpenPartialHomeomorph X H'} {ψ : OpenPartialHomeomorph M H} {u : X → M}

/-- `chartTangentHom` depends at `z` only on `du ((φ.extend J).symm z)`. -/
theorem chartTangentHom_congr {du du' : ∀ x : X, TangentSpace J x →L[𝕜] TangentSpace I (u x)}
    {z : E} (h : du ((φ.extend J).symm z) = du' ((φ.extend J).symm z)) :
    chartTangentHom J I φ ψ u du z = chartTangentHom J I φ ψ u du' z := by
  simp only [chartTangentHom, h]

/-- Pointwise congruence of `chartTangentHom` across maps agreeing up to `tangentSpaceCast`. -/
theorem chartTangentHom_congr_map {u' : X → M}
    {du : ∀ x : X, TangentSpace J x →L[𝕜] TangentSpace I (u x)}
    {du' : ∀ x : X, TangentSpace J x →L[𝕜] TangentSpace I (u' x)} {z : E}
    (hu : u ((φ.extend J).symm z) = u' ((φ.extend J).symm z))
    (hdu : (tangentSpaceCast I (u ((φ.extend J).symm z))
        (u' ((φ.extend J).symm z))).toContinuousLinearMap.comp (du ((φ.extend J).symm z)) =
      du' ((φ.extend J).symm z)) :
    chartTangentHom J I φ ψ u du z = chartTangentHom J I φ ψ u' du' z := by
  ext v; exact apply_eq_of_tangentSpaceCast (fun y ↦ mvfderiv I (ψ.extend I) y) hu
    (DFunLike.congr_fun hdu _)

/-- `chartTangentHom` of `mfderiv J I u` equals `fderiv 𝕜 (ψ.extend I ∘ u ∘ (φ.extend J).symm)`. -/
theorem chartTangentHom_mfderiv (hφ : φ ∈ IsManifold.maximalAtlas J 1 X)
    (hψ : ψ ∈ IsManifold.maximalAtlas I 1 M) {z : E} (hz : z ∈ interior (φ.extend J).target)
    (hy : u ((φ.extend J).symm z) ∈ ψ.source)
    (hdu : MDifferentiableAt J I u ((φ.extend J).symm z)) :
    chartTangentHom J I φ ψ u (fun x ↦ mfderiv J I u x) z =
      fderiv 𝕜 (ψ.extend I ∘ u ∘ (φ.extend J).symm) z := by
  have hdφ := φ.mdifferentiableAt_extend_symm_of_mem_interior one_ne_zero hφ hz
  have hmv := mvfderiv_comp z ((ψ.contMDiffAt_extend hψ hy).mdifferentiableAt one_ne_zero)
    (hdu.comp z hdφ)
  rw [mfderiv_comp z hdu hdφ, mvfderiv_eq_fderiv] at hmv
  rw [chartTangentHom, φ.mfderivWithin_extend_symm_of_mem_interior hz]; ext v
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using
      (DFunLike.congr_fun hmv ((NormedSpace.fromTangentSpace (𝕜 := 𝕜) z).symm v)).symm

/-- Pointwise injectivity equivalence of `chartTangentHom` in `C¹` charts `φ` and `ψ`. -/
theorem chartTangentHom_eq_iff (hφ : φ ∈ IsManifold.maximalAtlas J 1 X)
    (hψ : ψ ∈ IsManifold.maximalAtlas I 1 M)
    {du₁ du₂ : ∀ x : X, TangentSpace J x →L[𝕜] TangentSpace I (u x)} {z : E}
    (hz : z ∈ (φ.extend J).target) (hy : u ((φ.extend J).symm z) ∈ ψ.source) :
    chartTangentHom J I φ ψ u du₁ z = chartTangentHom J I φ ψ u du₂ z ↔
      du₁ ((φ.extend J).symm z) = du₂ ((φ.extend J).symm z) := by
  refine ⟨fun h ↦ ?_, chartTangentHom_congr⟩
  rcases isInvertible_mfderivWithin_extend_symm hφ hz with ⟨L₁, hL₁⟩
  rcases isInvertible_mfderiv_extend hψ hy with ⟨L₂, hL₂⟩
  ext ξ
  refine (L₂.trans (NormedSpace.fromTangentSpace (𝕜 := 𝕜)
    (ψ.extend I (u ((φ.extend J).symm z))))).injective ?_
  simpa only [chartTangentHom, mvfderiv, ← hL₁, ← hL₂, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply] using
      DFunLike.congr_fun h ((NormedSpace.fromTangentSpace (𝕜 := 𝕜) z) (L₁.symm ξ))

/-- **Reading a coordinate family back along `u`.** For charts `φ` and `ψ` of the `C¹` maximal
atlases and `G : E → E →L[𝕜] F`, the family `x ↦ dψ⁻¹ ∘ G (φ x) ∘ dφ_x` along `u` has coordinate
expression `G` in `φ` and `ψ`, at every point of the target of `φ.extend J` that `u` maps into the
source of `ψ`. -/
theorem chartTangentHom_mfderivWithin_extend_symm_comp (hφ : φ ∈ IsManifold.maximalAtlas J 1 X)
    (hψ : ψ ∈ IsManifold.maximalAtlas I 1 M) (G : E → E →L[𝕜] F) {z : E}
    (hz : z ∈ (φ.extend J).target) (hy : u ((φ.extend J).symm z) ∈ ψ.source) :
    chartTangentHom J I φ ψ u (fun x ↦ mfderivWithin 𝓘(𝕜, F) I (ψ.extend I).symm (range I)
      (ψ.extend I (u x)) ∘L G (φ.extend J x) ∘L mvfderiv J (φ.extend J) x) z = G z := by
  set x := (φ.extend J).symm z
  -- The two chart derivatives cancel against their inverses, in the source and in the target.
  have h1 (v : E) : mvfderiv J (φ.extend J) x
      (mfderivWithin 𝓘(𝕜, E) J (φ.extend J).symm (range J) z v) = v :=
    congrArg (· v) (mfderiv_extend_comp_mfderivWithin_extend_symm hφ hz)
  have h2 (w : F) : mvfderiv I (ψ.extend I) (u x)
      (mfderivWithin 𝓘(𝕜, F) I (ψ.extend I).symm (range I) (ψ.extend I (u x)) w) = w :=
    congrArg (· w) (mfderiv_extend_comp_mfderivWithin_extend_symm' hψ
      (by rwa [ψ.extend_source] : u x ∈ (ψ.extend I).source))
  ext v
  -- `ContinuousLinearMap.comp_apply` does not fire on `chartTangentHom_apply`: the maps in the
  -- composition land in tangent spaces at different points, which agree with `E` and `F` only by
  -- the definition of `TangentSpace`, so the application is unfolded by `change`.
  change mvfderiv I (ψ.extend I) (u x) (mfderivWithin 𝓘(𝕜, F) I (ψ.extend I).symm (range I)
    (ψ.extend I (u x)) (G (φ.extend J x) (mvfderiv J (φ.extend J) x
      (mfderivWithin 𝓘(𝕜, E) J (φ.extend J).symm (range J) z v)))) = G z v
  rw [h1, h2, (φ.extend J).right_inv hz]

/-- **Composition law.** For `u : X → M` and `f : M → N`, the coordinate expression of
`x ↦ dg (u x) ∘ du x` along `f ∘ u` in charts `φ` and `ψ'` is the composition of those of `dg` in
`ψ` and `ψ'` and of `du` in `φ` and `ψ`, at a point that `u` maps into the source of the
intermediate chart `ψ`. No smoothness of `u` or `f` is needed. -/
theorem chartTangentHom_comp_chartTangentHom (hψ : ψ ∈ IsManifold.maximalAtlas I 1 M)
    (φ : OpenPartialHomeomorph X H') (ψ' : OpenPartialHomeomorph N H'') {f : M → N}
    (dg : ∀ y : M, TangentSpace I y →L[𝕜] TangentSpace I' (f y))
    (du : ∀ x : X, TangentSpace J x →L[𝕜] TangentSpace I (u x)) {z : E}
    (hy : u ((φ.extend J).symm z) ∈ ψ.source) :
    (chartTangentHom I I' ψ ψ' f dg (ψ.extend I (u ((φ.extend J).symm z)))).comp
        (chartTangentHom J I φ ψ u du z) =
      chartTangentHom J I' φ ψ' (f ∘ u) (fun x ↦ (dg (u x)).comp (du x)) z := by
  set y := u ((φ.extend J).symm z)
  -- The two derivatives of the intermediate chart cancel.
  have hcancel (w : TangentSpace I y) :
      mfderivWithin 𝓘(𝕜, F) I (ψ.extend I).symm (range I) (ψ.extend I y)
        (mvfderiv I (ψ.extend I) y w) = w :=
    DFunLike.congr_fun (mfderivWithin_extend_symm_comp_mfderiv_extend' hψ hy) w
  ext v
  rw [ContinuousLinearMap.comp_apply, chartTangentHom_apply, chartTangentHom_apply,
    chartTangentHom_apply]
  exact apply_eq_of_tangentSpaceCast (I := I) (fun p ξ ↦ mvfderiv I' (ψ'.extend I') (f p) (dg p ξ))
    (ψ.extend_left_inv hy) (hcancel _)

/-- In preferred charts, `chartTangentHom` agrees with `ContinuousLinearMap.inCoordinates`. -/
theorem chartTangentHom_chartAt_eq_inCoordinates [IsManifold J 1 X] [IsManifold I 1 M]
    (du : ∀ x : X, TangentSpace J x →L[𝕜] TangentSpace I (u x)) {x₀ x : X} {y₀ : M}
    (hx : x ∈ (chartAt H' x₀).source) (hy : u x ∈ (chartAt H y₀).source) :
    chartTangentHom J I (chartAt H' x₀) (chartAt H y₀) u du (extChartAt J x₀ x) =
      ContinuousLinearMap.inCoordinates E (TangentSpace J) F (TangentSpace I)
        x₀ x y₀ (u x) (du x) := by
  -- Index `inTangentCoordinates_eq_mfderiv_comp` by `Bool` to decouple `(x₀, y₀)` from `(x, u x)`.
  let f : Bool → X := fun b ↦ bif b then x else x₀
  let g : Bool → M := fun b ↦ bif b then u x else y₀
  let ϕ : ∀ b : Bool, TangentSpace J (f b) →L[𝕜] TangentSpace I (g b) :=
    fun b ↦ match b with | false => 0 | true => du x
  have hcoord := inTangentCoordinates_eq_mfderiv_comp (I := J) (I' := I)
    (f := f) (g := g) (ϕ := ϕ) (x₀ := false) (x := true) hx hy
  dsimp only [inTangentCoordinates, f, g, ϕ, Bool.cond_true, Bool.cond_false] at hcoord
  -- Transport `du x'` along `((chartAt H' x₀).extend J).symm (extChartAt J x₀ x) = x`.
  have hchart : ∀ x' : X, x' = x →
      mvfderiv I ((chartAt H y₀).extend I) (u x') ∘L du x' ∘L
        (mfderivWithin 𝓘(𝕜, E) J ((chartAt H' x₀).extend J).symm (range J) (extChartAt J x₀ x) ∘L
          (NormedSpace.fromTangentSpace (𝕜 := 𝕜) (extChartAt J x₀ x)).symm.toContinuousLinearMap) =
      ContinuousLinearMap.inCoordinates E (TangentSpace J) F (TangentSpace I)
        x₀ x y₀ (u x) (du x) := by rintro _ rfl; exact hcoord.symm
  exact hchart _ ((extChartAt J x₀).left_inv (by simpa only [extChartAt_source] using hx))

/-- Pointwise injectivity equivalence of `chartTangentHom` in preferred charts at `x₀` and `y₀`. -/
theorem chartTangentHom_chartAt_eq_iff [IsManifold J 1 X] [IsManifold I 1 M]
    {du₁ du₂ : ∀ x : X, TangentSpace J x →L[𝕜] TangentSpace I (u x)} {x₀ x : X} {y₀ : M}
    (hx : x ∈ (chartAt H' x₀).source) (hy : u x ∈ (chartAt H y₀).source) :
    chartTangentHom J I (chartAt H' x₀) (chartAt H y₀) u du₁ (extChartAt J x₀ x) =
        chartTangentHom J I (chartAt H' x₀) (chartAt H y₀) u du₂ (extChartAt J x₀ x) ↔
      du₁ x = du₂ x := by
  have hx' : x ∈ (extChartAt J x₀).source := by simpa only [extChartAt_source] using hx
  have hleft : ((chartAt H' x₀).extend J).symm (extChartAt J x₀ x) = x :=
    (extChartAt J x₀).left_inv hx'
  rw [chartTangentHom_eq_iff (IsManifold.chart_mem_maximalAtlas x₀)
    (IsManifold.chart_mem_maximalAtlas y₀) ((extChartAt J x₀).map_source hx')
    (by rwa [hleft]), hleft]

/-- On `E` and `F` with identity charts, `chartTangentHom` conjugates `du` by `fromTangentSpace`. -/
@[simp] theorem chartTangentHom_refl {u : E → F}
    (du : ∀ z : E, TangentSpace 𝓘(𝕜, E) z →L[𝕜] TangentSpace 𝓘(𝕜, F) (u z)) (z : E) :
    chartTangentHom 𝓘(𝕜, E) 𝓘(𝕜, F) (OpenPartialHomeomorph.refl E) (OpenPartialHomeomorph.refl F)
        u du z =
      (NormedSpace.fromTangentSpace (𝕜 := 𝕜) (u z)).toContinuousLinearMap ∘L du z ∘L
        (NormedSpace.fromTangentSpace (𝕜 := 𝕜) z).symm.toContinuousLinearMap := by
  have hexF : ⇑((OpenPartialHomeomorph.refl F).extend 𝓘(𝕜, F)) = fun y : F ↦ y := by ext; simp
  have hexE : ⇑((OpenPartialHomeomorph.refl E).extend 𝓘(𝕜, E)).symm = id := by ext; simp
  rw [chartTangentHom, hexF, hexE, ModelWithCorners.Boundaryless.range_eq_univ,
    mfderivWithin_univ, mfderiv_id, ContinuousLinearMap.id_comp, mvfderiv_eq_fderiv, fderiv_fun_id]
  ext v; simp

/-- Scaling `z` by `algebraMap 𝕜 D c` in `D` scales `chartTangentHom` by `c⁻¹`. -/
theorem chartTangentHom_mulLeft₀ {D : Type*} [NontriviallyNormedField D] [NormedAlgebra 𝕜 D]
    (ψ : OpenPartialHomeomorph M H) (u : D → M)
    (du : ∀ z : D, TangentSpace 𝓘(𝕜, D) z →L[𝕜] TangentSpace I (u z))
    {c : 𝕜} (hc : algebraMap 𝕜 D c ≠ 0) (w : D) :
    chartTangentHom 𝓘(𝕜, D) I
        (Homeomorph.mulLeft₀ (algebraMap 𝕜 D c) hc).toOpenPartialHomeomorph ψ u du w =
      c⁻¹ • chartTangentHom 𝓘(𝕜, D) I (OpenPartialHomeomorph.refl D) ψ u du
        ((algebraMap 𝕜 D c)⁻¹ * w) := by
  have hsymm : ⇑((Homeomorph.mulLeft₀ (algebraMap 𝕜 D c) hc).toOpenPartialHomeomorph.extend
      𝓘(𝕜, D)).symm = c⁻¹ • (id : D → D) := by
    ext; simp [mfld_simps, Homeomorph.mulLeft₀_symm_apply, Algebra.smul_def]
  have hrefl : ⇑((OpenPartialHomeomorph.refl D).extend 𝓘(𝕜, D)).symm = id := by ext; simp
  have hcw : (algebraMap 𝕜 D c)⁻¹ * w = c⁻¹ • w := by rw [← map_inv₀, ← Algebra.smul_def]
  rw [hcw, chartTangentHom_apply, chartTangentHom_apply, hsymm, hrefl,
    ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ, mfderivWithin_univ,
    mfderiv_eq_fderiv, ((hasFDerivAt_id w).const_smul c⁻¹).fderiv, mfderiv_id]
  ext v; simp

/-- Source-chart transition law for `chartTangentHom` on an overlap interior. -/
theorem chartTangentHom_comp_fderiv_transition (hφ : φ ∈ IsManifold.maximalAtlas J 1 X)
    (hφ' : φ' ∈ IsManifold.maximalAtlas J 1 X) (ψ : OpenPartialHomeomorph M H)
    (du : ∀ x : X, TangentSpace J x →L[𝕜] TangentSpace I (u x))
    {w : E} (hw : w ∈ interior ((φ'.extend J).target ∩ (φ'.extend J).symm ⁻¹' φ.source)) :
    (chartTangentHom J I φ ψ u du (φ.extend J ((φ'.extend J).symm w))).comp
        (fderiv 𝕜 (φ.extend J ∘ (φ'.extend J).symm) w) =
      chartTangentHom J I φ' ψ u du w := by
  rw [← Function.comp_apply (f := φ.extend J)]
  set Φ := φ.extend J ∘ (φ'.extend J).symm
  have hwint : w ∈ interior (φ'.extend J).target := interior_mono inter_subset_left hw
  have hwt : w ∈ (φ'.extend J).target := interior_subset hwint
  have hxφ' : (φ'.extend J).symm w ∈ φ'.source :=
    φ'.extend_source (I := J) ▸ (φ'.extend J).map_target hwt
  have hxφ : (φ'.extend J).symm w ∈ φ.source := (interior_subset hw).2
  have hdφ' := φ'.mdifferentiableAt_extend_symm_of_mem_interior one_ne_zero hφ' hwint
  have hΦint : Φ w ∈ interior (φ.extend J).target :=
    ModelWithCorners.mem_interior_extend_target_of_mem_maximalAtlas one_ne_zero hφ' hφ hxφ' hxφ
      (by rwa [(φ'.extend J).right_inv hwt])
  have hev : (φ'.extend J).symm =ᶠ[𝓝 w] (φ.extend J).symm ∘ Φ := by
    filter_upwards [isOpen_interior.mem_nhds hw] with z hz
    simp only [Φ, Function.comp_apply, φ.extend_left_inv (interior_subset hz).2]
  have hmf := hev.mfderiv_eq (I := 𝓘(𝕜, E)) (I' := J)
  rw [mfderiv_comp w (φ.mdifferentiableAt_extend_symm_of_mem_interior one_ne_zero hφ hΦint)
    (((φ.contMDiffAt_extend hφ hxφ).mdifferentiableAt one_ne_zero).comp w hdφ')] at hmf
  ext v
  rw [ContinuousLinearMap.comp_apply, chartTangentHom_apply, chartTangentHom_apply,
    φ.mfderivWithin_extend_symm_of_mem_interior hΦint,
    φ'.mfderivWithin_extend_symm_of_mem_interior hwint]
  have hfd : (NormedSpace.fromTangentSpace (𝕜 := 𝕜) (Φ w)).symm (fderiv 𝕜 Φ w v) =
      mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) Φ w ((NormedSpace.fromTangentSpace (𝕜 := 𝕜) w).symm v) := by
    simp [mfderiv_eq_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hfd]
  exact apply_eq_of_tangentSpaceCast (I := J) (fun x ξ ↦ mvfderiv I (ψ.extend I) (u x) (du x ξ))
    (φ.extend_left_inv hxφ) (DFunLike.congr_fun hmf.symm _)

/-- Target transition / postcomposition law for `chartTangentHom` when `M` is boundaryless. -/
theorem fderiv_extend_comp_chartTangentHom [I.Boundaryless]
    (hψ : ψ ∈ IsManifold.maximalAtlas I 1 M) {ψ' : OpenPartialHomeomorph N H''}
    (hψ' : ψ' ∈ IsManifold.maximalAtlas I' 1 N) {f : M → N} {t : Set M}
    (hf : ContMDiffOn I I' 1 f t) (ht : IsOpen t)
    (du : ∀ x : X, TangentSpace J x →L[𝕜] TangentSpace I (u x)) {z : E}
    (hy : u ((φ.extend J).symm z) ∈ ψ.source ∩ (t ∩ f ⁻¹' ψ'.source)) :
    (fderiv 𝕜 (ψ'.extend I' ∘ f ∘ (ψ.extend I).symm)
        (ψ.extend I (u ((φ.extend J).symm z)))).comp (chartTangentHom J I φ ψ u du z) =
      chartTangentHom J I' φ ψ' (f ∘ u) (fun x ↦ (mfderiv I I' f (u x)).comp (du x)) z := by
  set y := u ((φ.extend J).symm z)
  set g := ψ'.extend I' ∘ f ∘ (ψ.extend I).symm
  have hO := ψ.isOpen_extend_target_inter_preimage (I := I)
    (hf.continuousOn.isOpen_inter_preimage ht ψ'.open_source)
  have hyO : ψ.extend I y ∈ (ψ.extend I).target ∩ (ψ.extend I).symm ⁻¹' (t ∩ f ⁻¹' ψ'.source) :=
    ⟨(ψ.extend I).map_source (by rw [ψ.extend_source]; exact hy.1),
      by rw [mem_preimage, ψ.extend_left_inv hy.1]; exact hy.2⟩
  have hgd : DifferentiableAt 𝕜 g (ψ.extend I y) :=
    (((ψ.contDiffOn_extend_comp hψ hψ' hf) _ hyO).differentiableWithinAt
      one_ne_zero).differentiableAt (hO.mem_nhds hyO)
  have hev : ψ'.extend I' ∘ f =ᶠ[𝓝 y] g ∘ ψ.extend I := by
    filter_upwards [ψ.open_source.mem_nhds hy.1] with y' hy'
    simp only [g, Function.comp_apply, ψ.extend_left_inv hy']
  have hmv : (fderiv 𝕜 g (ψ.extend I y)).comp (mvfderiv I (ψ.extend I) y) =
      (mvfderiv I' (ψ'.extend I') (f y)).comp (mfderiv I I' f y) := by
    have h1 := mvfderiv_comp y hgd.mdifferentiableAt
      ((ψ.contMDiffAt_extend hψ hy.1).mdifferentiableAt one_ne_zero)
    rw [mvfderiv_eq_fderiv] at h1
    have h2 := mvfderiv_comp y ((ψ'.contMDiffAt_extend hψ' hy.2.2).mdifferentiableAt one_ne_zero)
      (((hf y hy.2.1).contMDiffAt (ht.mem_nhds hy.2.1)).mdifferentiableAt one_ne_zero)
    ext w
    exact (DFunLike.congr_fun h1 w).symm.trans ((apply_eq_of_tangentSpaceCast (I := 𝓘(𝕜, F'))
      (fun p ↦ NormedSpace.fromTangentSpace (𝕜 := 𝕜) p) hev.eq_of_nhds
      (DFunLike.congr_fun hev.symm.mfderiv_eq w).symm).symm.trans (DFunLike.congr_fun h2 w))
  simp only [chartTangentHom_apply, y, Function.comp_apply, ← ContinuousLinearMap.comp_assoc, hmv]

/-- **Pairs.** In the preferred chart of `M × N` at `y`, the coordinate expression of the pair
`x ↦ (du x, dv x)` along `x ↦ (u x, v x)` is the pair of the coordinate expressions of `du` and
`dv` in the preferred charts of `M` at `y.1` and of `N` at `y.2`, at every `z` whose point
`(φ.extend J).symm z` is mapped by `u` and `v` into the sources of these charts. -/
theorem chartTangentHom_prodMk [IsManifold I 1 M] [IsManifold I' 1 N] {v : X → N}
    {du : ∀ x : X, TangentSpace J x →L[𝕜] TangentSpace I (u x)}
    {dv : ∀ x : X, TangentSpace J x →L[𝕜] TangentSpace I' (v x)} {y : M × N} {z : E}
    (hu : u ((φ.extend J).symm z) ∈ (extChartAt I y.1).source)
    (hv : v ((φ.extend J).symm z) ∈ (extChartAt I' y.2).source) :
    chartTangentHom J (I.prod I') φ (chartAt (ModelProd H H'') y) (fun x ↦ (u x, v x))
        (fun x ↦ (du x).prod (dv x)) z =
      (chartTangentHom J I φ (chartAt H y.1) u du z).prod
        (chartTangentHom J I' φ (chartAt H'' y.2) v dv z) := by
  have hq : (u ((φ.extend J).symm z), v ((φ.extend J).symm z)) ∈
      (extChartAt (I.prod I') y).source := by
    rw [extChartAt_prod, PartialEquiv.prod_source, mem_prod]
    exact ⟨hu, hv⟩
  -- The extension of the preferred chart of `M × N` is `extChartAt (I.prod I') y`, and
  -- `mvfderiv` is `mfderiv` followed by the identification `NormedSpace.fromTangentSpace`, which is
  -- the identity; both components are then those of `TauCeti.mfderiv_extChartAt_prod_apply`.
  ext w
  · exact congrArg Prod.fst (mfderiv_extChartAt_prod_apply hq _)
  · exact congrArg Prod.snd (mfderiv_extChartAt_prod_apply hq _)

/-- **Precomposition with a map reading as the identity.** If the continuous map `θ : X' → X`
carries the inverse of the preferred chart at `x` to that of the preferred chart at `θ x`, on the
target of the first, which lies in the target of the second, then the coordinate expression of
`x' ↦ du (θ x') ∘ dθ_{x'}` in the preferred chart at `x` is that of `du` in the preferred chart at
`θ x`. -/
theorem chartTangentHom_comp_of_extChartAt_symm_eq {X' : Type*} [TopologicalSpace X']
    [ChartedSpace H' X'] [IsManifold J 1 X'] {θ : X' → X} (hθ : Continuous θ)
    (htarget : ∀ x, (extChartAt J x).target ⊆ (extChartAt J (θ x)).target)
    (hsymm : ∀ x, ∀ z ∈ (extChartAt J x).target,
      θ ((extChartAt J x).symm z) = (extChartAt J (θ x)).symm z)
    (ψ : OpenPartialHomeomorph M H) {du : ∀ x : X, TangentSpace J x →L[𝕜] TangentSpace I (u x)}
    (x : X') {z : E} (hz : z ∈ (extChartAt J x).target) :
    chartTangentHom J I (chartAt H' x) ψ (u ∘ θ) (fun x' ↦ (du (θ x')).comp (mfderiv J J θ x'))
        z =
      chartTangentHom J I (chartAt H' (θ x)) ψ u du z := by
  have hev : θ ∘ (extChartAt J x).symm =ᶠ[𝓝[range J] z] (extChartAt J (θ x)).symm :=
    Filter.eventuallyEq_of_mem (extChartAt_target_mem_nhdsWithin_of_mem hz) (hsymm x)
  have hzr : z ∈ range J := extChartAt_target_subset_range x hz
  have hmf := hev.mfderivWithin_eq (I := 𝓘(𝕜, E)) (I' := J) (hsymm x z hz)
  -- `θ` reads as the identity in the preferred charts, so it is differentiable.
  have hθd : MDifferentiableAt J J θ ((extChartAt J x).symm z) :=
    (hθ.continuousAt.hasMFDerivAt_of_writtenInExtChartAt_eqOn_id fun w hw ↦ by
      rw [writtenInExtChartAt, Function.comp_apply, Function.comp_apply, hsymm _ w hw,
        (extChartAt J (θ _)).right_inv (htarget _ hw), id_eq]).mdifferentiableAt
  rw [mfderiv_comp_mfderivWithin z hθd (mdifferentiableWithinAt_extChartAt_symm hz)
    (J.uniqueMDiffOn z hzr)] at hmf
  ext v
  rw [chartTangentHom_apply, chartTangentHom_apply]
  -- `tangentSpaceCast` is definitionally the identity, so the pointwise form of `hmf` is the
  -- required `tangentSpaceCast` equation between the two tangent vectors.
  exact apply_eq_of_tangentSpaceCast (I := J) (fun x ξ ↦ mvfderiv I (ψ.extend I) (u x) (du x ξ))
    (hsymm x z hz) (DFunLike.congr_fun hmf _)

/-- For a point `z` of an open subset `U` of `X`, the coordinate expression of the restriction of
`du` to `U`, in the preferred chart of `U` at `z`, is that of `du` in the restricted chart
`(chartAt H' z).restr U`. The chart `ψ` of the target is arbitrary. -/
theorem chartTangentHom_comp_subtypeVal_eq_restr [IsManifold J 1 X] {U : Opens X} {z : X}
    (hzU : z ∈ U) (ψ : OpenPartialHomeomorph M H)
    {du : ∀ x : X, TangentSpace J x →L[𝕜] TangentSpace I (u x)} {y : E}
    (hy : y ∈ (extChartAt J (⟨z, hzU⟩ : U)).target) :
    chartTangentHom J I (chartAt H' (⟨z, hzU⟩ : U)) ψ (u ∘ ((↑) : U → X))
        (fun x : U ↦ (du x).comp (mfderiv J J ((↑) : U → X) x)) y =
      chartTangentHom J I ((chartAt H' z).restr U) ψ u du y := by
  refine (chartTangentHom_comp_of_extChartAt_symm_eq (θ := ((↑) : U → X)) continuous_subtypeVal
    U.extChartAt_target_subset (fun x _ hy ↦ U.coe_extChartAt_symm_apply x hy) ψ
    ⟨z, hzU⟩ hy).trans ?_
  -- The restricted chart has the inverse of the chart at `z`, so the two expressions agree.
  have hsymm : ⇑(((chartAt H' z).restr U).extend J).symm = ((chartAt H' z).extend J).symm := by
    ext w
    simp only [OpenPartialHomeomorph.extend_coe_symm, OpenPartialHomeomorph.restr_symm_apply,
      Function.comp_apply]
  rw [chartTangentHom_apply, chartTangentHom_apply, hsymm]

/-- **Postcomposition with a map reading as the identity.** If the preferred chart of `M` at each
point `y` is the preferred chart of `M'` at `ι y` read through the continuous map `ι : M → M'`,
then the coordinate expression of `x ↦ dι_{u x} ∘ du x` in the preferred chart at `ι y₀` is that of
`du` in the preferred chart at `y₀`. -/
theorem chartTangentHom_comp_of_extChartAt_eq {M' : Type*} [TopologicalSpace M']
    [ChartedSpace H M'] [IsManifold I 1 M'] {ι : M → M'} (hι : Continuous ι)
    (hsource : ∀ y, ι ⁻¹' (extChartAt I (ι y)).source = (extChartAt I y).source)
    (hchart : ∀ y y', extChartAt I (ι y) (ι y') = extChartAt I y y')
    (φ : OpenPartialHomeomorph X H') (y₀ : M)
    {du : ∀ x : X, TangentSpace J x →L[𝕜] TangentSpace I (u x)} {z : E}
    (hz : u ((φ.extend J).symm z) ∈ (extChartAt I y₀).source) :
    chartTangentHom J I φ (chartAt H (ι y₀)) (ι ∘ u)
        (fun x ↦ (mfderiv I I ι (u x)).comp (du x)) z =
      chartTangentHom J I φ (chartAt H y₀) u du z := by
  set b := u ((φ.extend J).symm z)
  have hιb : MDifferentiableAt I I ι b :=
    (hι.continuousAt.hasMFDerivAt_of_writtenInExtChartAt_eqOn_id fun w hw ↦ by
      rw [writtenInExtChartAt, Function.comp_apply, Function.comp_apply, hchart,
        (extChartAt I b).right_inv hw, id_eq]).mdifferentiableAt
  have hb : ι b ∈ (chartAt H (ι y₀)).source := by
    rw [← extChartAt_source (I := I)]
    exact (hsource y₀).ge hz
  have hcomp := mvfderiv_comp b (((chartAt H (ι y₀)).contMDiffAt_extend
    (IsManifold.chart_mem_maximalAtlas (I := I) (n := 1) (ι y₀)) hb).mdifferentiableAt
      one_ne_zero) hιb
  have hfun : (chartAt H (ι y₀)).extend I ∘ ι = (chartAt H y₀).extend I := funext (hchart y₀)
  rw [hfun] at hcomp
  ext v
  rw [chartTangentHom_apply, chartTangentHom_apply]
  exact (DFunLike.congr_fun hcomp _).symm

end ChartTangentHom

end TauCeti
