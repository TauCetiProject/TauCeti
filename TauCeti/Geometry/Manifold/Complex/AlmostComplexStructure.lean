/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Chart
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Tangent.CoordChange
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.Algebra.Module.ComplexSmulI
import TauCeti.Topology.Algebra.Module.Determinant
import TauCeti.Topology.OpenPartialHomeomorph.Composition

/-!
# The almost complex structure of a complex manifold

A complex manifold `M` modelled on `𝓘(ℂ, E)` is, with the same charts, a real manifold modelled on
`𝓘(ℝ, E)` (`TauCeti.ComplexManifold.isManifold_real`). Its tangent spaces are the complex vector
space `E`, and multiplication by `i` on them is a smooth almost complex structure
`TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M` of the underlying real manifold: in
the tangent coordinates of any two holomorphic charts it is multiplication by `i` again, because
the derivatives of holomorphic coordinate changes are complex linear.

This is the almost complex structure through which the type decomposition of complex-valued forms
and the operators `∂` and `∂bar` of `TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic`
apply to complex manifolds. Two properties tie it to the complex structure:

* a map between complex manifolds is pseudoholomorphic for these structures exactly when it is
  holomorphic, within a set at a point, at a point, on a set, or everywhere; that is, a map is
  holomorphic exactly when its real differential is complex linear;
* the structure is integrable: its Nijenhuis tensor vanishes. In a holomorphic chart it is the
  constant structure given by multiplication by `i`, and the Nijenhuis expression of a constant
  structure on a vector space vanishes identically.

## Main declarations

* `TauCeti.SmoothAlmostComplexStructure.ofComplexManifold`: the almost complex structure of a
  complex manifold.
* `TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply`,
  `TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace`,
  `TauCeti.SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold`,
  `TauCeti.SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold_apply`: it acts on each
  tangent space as multiplication by `i`.
* `SmoothAlmostComplexStructure.orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold`:
  on a Riemann surface with its canonical orientation, every frame `(e, i e)` is positive.
* `TauCeti.SmoothAlmostComplexStructure.inTangentCoordinates_ofComplexManifold`: it is
  multiplication by `i` in the tangent coordinates of any chart.
* `TauCeti.SmoothAlmostComplexStructure.continuousLinearMapAt_trivializationAt_ofComplexManifold`:
  the tangent trivialization at a chart centre reads the almost complex structure as `i`.
* `TauCeti.SmoothAlmostComplexStructure.inChart_ofComplexManifold_self`: on a complex normed
  space, its chart expression is constantly multiplication by `i`.
* `TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_self_eq_constSmooth`: on a
  finite-dimensional complex normed space, it is the constant structure made from
  `AlmostComplexStructure.ofComplexModule`.
* `TauCeti.isPseudoholomorphicAt_ofComplexManifold_iff` and its variants within a set, on a set
  and everywhere: pseudoholomorphic maps between complex manifolds are the holomorphic maps.
* `TauCeti.IsPseudoholomorphic.contMDiff_ofComplexManifold`: such a map is holomorphic of class
  `C^n` for every `n`, and `TauCeti.IsPseudoholomorphic.contMDiff_real`: it is of
  class `C^n` as a map between the underlying real manifolds.
* `TauCeti.isPseudoholomorphic_realContMDiffMap`: the smooth map of underlying real manifolds
  given by a holomorphic map is pseudoholomorphic.
* `TauCeti.IsPseudoholomorphic.restrictPreimage`: the restriction of such a map to the preimage of
  an open subset is pseudoholomorphic.
* `TauCeti.IsPseudoholomorphicOn.differentiableOn_comp`: a composition of pseudoholomorphic maps
  between complex normed spaces through an almost complex manifold is complex differentiable.
* `MDifferentiableOn.differentiableOn_symm_trans_of_isPseudoholomorphicAt`: pseudoholomorphic
  charts with real differentiable inverses have holomorphic transitions. This generalizes
  `IsIsothermalChart.differentiableOn_symm_trans` from `Complex/Isothermal.lean`, using
  `OpenPartialHomeomorph.MDifferentiable.isPseudoholomorphicAt_symm` and the composition lemma.
* `TauCeti.isPseudoholomorphic_ofComplexManifold_subtype_val`,
  `TauCeti.isPseudoholomorphic_ofComplexManifold_inclusion`: inclusions of open subsets are
  pseudoholomorphic.
* `TauCeti.isPseudoholomorphicAt_chartAt`, `TauCeti.isPseudoholomorphicAt_chartAt_symm`: charts
  of a finite-dimensional complex manifold and their inverses are pseudoholomorphic.
* `TauCeti.isPseudoholomorphic_equivRealProdCLM`,
  `TauCeti.isPseudoholomorphic_equivRealProdCLM_symm`: the identification of `ℂ` with the
  standard complex line `ℝ × ℝ` and its inverse are pseudoholomorphic.
* `TauCeti.isPseudoholomorphic_iff_mdifferentiable_equivRealProdCLM_symm_comp`: a map `w` to the
  standard complex line `ℝ × ℝ` is pseudoholomorphic exactly when `w₁ + i w₂` is holomorphic.
* `TauCeti.mfderiv_symm_apply_I_of_mem_maximalAtlas`: for a holomorphic chart of a complex curve,
  the coordinate vector `∂ₜ` is `j ∂ₛ`.
* `TauCeti.mfderiv_symm_comp_apply_stdComplexLineImag_of_mem_maximalAtlas`: the inverse of a
  holomorphic chart of a complex curve, read on `ℝ × ℝ`, solves `∂ₜu = j ∂ₛu`.
* `MDifferentiableAt.mfderiv_ofComplexManifold_apply`: the real differential of a holomorphic map
  commutes with the almost complex structures.
* `MDifferentiableAt.det_mfderiv_nonneg`: holomorphic maps between Riemann surfaces have
  nonnegative real Jacobian.
* `TauCeti.det_mfderiv_nonneg_of_eventuallyEq_extChartAt_symm_comp`: a self-map of a Riemann
  surface reading in a chart as a plane map of nonnegative Jacobian has nonnegative Jacobian.
* `TauCeti.mdifferentiableAt_iff_mvfderiv_ofComplexManifold_apply`: a real differentiable complex
  valued function is holomorphic at a point exactly when its real differential is complex linear.
* `TauCeti.SmoothAlmostComplexStructure.nijenhuis_ofComplexManifold`: the almost complex structure
  of a complex manifold is integrable.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 2.6.
* Shoshichi Kobayashi and Katsumi Nomizu, *Foundations of Differential Geometry*, Volume II,
  Chapter IX, Section 2.
-/

public section

open Bundle FiberBundle Set Filter VectorField
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

namespace SmoothAlmostComplexStructure

/-- The real tangent coordinate changes of a complex manifold commute with multiplication by `i`:
they are complex linear (`ModelWithCorners.tangentCoordChange_smul`). -/
private theorem tangentCoordChange_I_smul {x y z : M}
    (h : z ∈ (chartAt E x).source ∩ (chartAt E y).source) (v : E) :
    tangentCoordChange 𝓘(ℝ, E) x y z (Complex.I • v) =
      Complex.I • tangentCoordChange 𝓘(ℝ, E) x y z v := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    𝓘(ℂ, E).tangentCoordChange_smul ℝ h Complex.I v

variable (E M) in
/-- The almost complex structure of a complex manifold `M` modelled on `𝓘(ℂ, E)`, as a smooth
almost complex structure of the underlying real manifold modelled on `𝓘(ℝ, E)`: on every tangent
space, which is `E`, it is multiplication by `i` (`ofComplexManifold_apply`). -/
def ofComplexManifold : SmoothAlmostComplexStructure 𝓘(ℝ, E) M :=
  -- The real tangent coordinate changes are complex linear.
  ofTangentCoordChangeISMul 𝓘(ℝ, E) M tangentCoordChange_I_smul

/-- The almost complex structure of a complex manifold is multiplication by `i` on every tangent
space. -/
@[simp]
theorem ofComplexManifold_apply (x : M) (v : E) : ofComplexManifold E M x v = Complex.I • v :=
  ofTangentCoordChangeISMul_apply tangentCoordChange_I_smul x v

/-- `ofComplexManifold_apply` for a vector typed as a tangent vector: the tangent space
`TangentSpace 𝓘(ℝ, E) x` is `E` only by definition, so `ofComplexManifold_apply` does not rewrite
there. -/
theorem ofComplexManifold_apply_tangentSpace (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    ofComplexManifold E M x v = Complex.I • (show E from v) :=
  ofComplexManifold_apply (E := E) x v

open Module in
/-- **A Riemann surface is oriented by its complex frames.** For the canonical orientation of a
Riemann surface `N`, reindexed from `Fin (2 * finrank ℂ ℂ)` to `Fin 2`, every frame `(e, i e)` of
a tangent plane is positive: in the basis `(1, i)` of the tangent plane `ℂ`, which induces the
canonical orientation, it has determinant `|e|² > 0`. -/
theorem orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold {N : Type*}
    [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ∞ N] (h : 2 * finrank ℂ ℂ = 2)
    (c : N) (b : Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) c))
    (hb : b 1 = ofComplexManifold ℂ N c (b 0)) :
    b.orientation = ((complexManifoldOrientation ℂ N).reindex (finCongr h)).orientationAt c := by
  rw [orientationAt_reindex_complexManifoldOrientation_complex]
  -- The tangent plane `TangentSpace 𝓘(ℝ, ℂ) c` is `ℂ` itself.
  let b' : Basis (Fin 2) ℝ ℂ := b
  have hb' : b' 1 = Complex.I * b' 0 := hb.trans (ofComplexManifold_apply (M := N) c (b' 0))
  change b'.orientation = Complex.orientation
  rw [Complex.orientation, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_apply,
    Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, Complex.coe_basisOneI_repr, hb']
  simpa [Complex.normSq_apply] using Complex.normSq_pos.2 (b'.ne_zero 0)

/-- The real differential of an inverse complex chart intertwines multiplication by `i` with
its induced almost complex structure. -/
theorem ofComplexManifold_apply_mfderivWithin_extChartAt_symm {x₀ : M} {z v : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    ofComplexManifold E M ((extChartAt 𝓘(ℝ, E) x₀).symm z)
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
          (range 𝓘(ℝ, E)) z v) =
      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
        (range 𝓘(ℝ, E)) z (Complex.I • v) := by
  exact (ofComplexManifold_apply (E := E) _ _).trans
    (mfderivWithin_extChartAt_symm_smul ℝ (𝕜' := ℂ) hz Complex.I v).symm

/-- On a complex curve, the inverse-chart image of `1` is sent by the induced complex structure
to the inverse-chart image of `i`. -/
theorem ofComplexManifold_apply_mfderivWithin_extChartAt_symm_one
    {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) ∞ N]
    {x₀ : N} {z : ℂ} (hz : z ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).target) :
    ofComplexManifold ℂ N ((extChartAt 𝓘(ℝ, ℂ) x₀).symm z)
        (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x₀).symm
          (range 𝓘(ℝ, ℂ)) z (1 : ℂ)) =
      mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x₀).symm
        (range 𝓘(ℝ, ℂ)) z Complex.I := by
  simpa only [smul_eq_mul, mul_one] using
    ofComplexManifold_apply_mfderivWithin_extChartAt_symm (v := (1 : ℂ)) hz

/-- The almost complex structure of a complex manifold is multiplication by `i` on every tangent
space, as an endomorphism. -/
theorem toEndomorphism_ofComplexManifold (x : M) :
    (ofComplexManifold E M).toEndomorphism x =
      (Complex.I • ContinuousLinearMap.id ℝ E :
        TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) :=
  ContinuousLinearMap.ext fun v ↦ ofComplexManifold_apply (E := E) x v

/-- The almost complex structure of a complex manifold is multiplication by `i` on every tangent
space, applied through `toEndomorphism`: the form left by beta-reducing the coercion of
`ofComplexManifold E M` to a function, where `ofComplexManifold_apply` does not rewrite. -/
theorem toEndomorphism_ofComplexManifold_apply (x : M) (v : E) :
    (ofComplexManifold E M).toEndomorphism x v = Complex.I • v :=
  ofComplexManifold_apply x v

/-- In the tangent coordinates of the chart at any point `x₀`, the almost complex structure of a
complex manifold is multiplication by `i` on the whole chart domain. -/
theorem inTangentCoordinates_ofComplexManifold {x₀ x : M} (hx : x ∈ (chartAt E x₀).source) :
    inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id id
        (fun x ↦ (ofComplexManifold E M).toEndomorphism x) x₀ x =
      Complex.I • ContinuousLinearMap.id ℝ E :=
  inTangentCoordinates_ofTangentCoordChangeISMul tangentCoordChange_I_smul hx

/-- On the source of the chart at `c`, the tangent trivialization at `c` turns the almost complex
structure of a complex manifold into multiplication by `i`. -/
theorem continuousLinearMapAt_trivializationAt_ofComplexManifold {c x : M}
    (hx : x ∈ (chartAt E c).source) (w : TangentSpace 𝓘(ℝ, E) x) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) c).continuousLinearMapAt ℝ x
        (ofComplexManifold E M x w) =
      Complex.I • (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) c).continuousLinearMapAt
        ℝ x w := by
  set T := trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) c
  have hb : x ∈ T.baseSet := by rwa [TangentBundle.trivializationAt_baseSet]
  have h := DFunLike.congr_fun (inTangentCoordinates_ofComplexManifold (M := M) hx)
    (T.continuousLinearMapAt ℝ x w)
  rw [inTangentCoordinates, ContinuousLinearMap.inCoordinates, id, id,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    T.symmL_continuousLinearMapAt hb] at h
  simpa using h

/-- The complex structure in a holomorphic chart is multiplication by `i`
on the chart target. -/
theorem inChart_ofComplexManifold {x : M} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x).target) :
    (ofComplexManifold E M).inChart x z = Complex.I • ContinuousLinearMap.id ℝ E := by
  rw [inChart_def]
  have hs : (extChartAt 𝓘(ℝ, E) x).symm z ∈ (chartAt E x).source :=
    by simpa only [extChartAt_source] using (extChartAt 𝓘(ℝ, E) x).map_target hz
  exact inTangentCoordinates_ofComplexManifold hs

/-- On a complex normed space `E` viewed as a manifold over itself, `ofComplexManifold E E` is the
constant smooth almost complex structure given by multiplication by `i`. -/
theorem ofComplexManifold_self_eq_const
    (hI : ∀ v : E, (Complex.I • ContinuousLinearMap.id ℝ E)
      ((Complex.I • ContinuousLinearMap.id ℝ E) v) = -v) :
    ofComplexManifold E E = const (Complex.I • ContinuousLinearMap.id ℝ E) hI := by
  ext x v
  exact (ofComplexManifold_apply (E := E) x v).trans (const_apply _ hI x v).symm

/-- On a finite-dimensional complex normed space `E` viewed as a manifold over itself,
`ofComplexManifold E E` is the constant structure made from the pointwise almost complex structure
`AlmostComplexStructure.ofComplexModule E` of multiplication by `i`. -/
theorem ofComplexManifold_self_eq_constSmooth [FiniteDimensional ℂ E] :
    ofComplexManifold E E = (AlmostComplexStructure.ofComplexModule E).constSmooth := by
  refine ext fun x (v : E) ↦ ?_
  rw [AlmostComplexStructure.constSmooth_apply, AlmostComplexStructure.ofComplexModule_apply]
  exact ofComplexManifold_apply x v

/-- On a complex normed space `E`, for example `ℂⁿ`, the chart expression of multiplication
by `i` is constantly multiplication by `i`. Via `toContMDiff`, this is a structure of every
regularity with the same chart expression (`toContMDiff_inChart`). -/
theorem inChart_ofComplexManifold_self (x z : E) :
    (ofComplexManifold E E).inChart x z = Complex.I • ContinuousLinearMap.id ℝ E := by
  rw [inChart_modelWithCornersSelf, toEndomorphism_ofComplexManifold]

end SmoothAlmostComplexStructure

open SmoothAlmostComplexStructure

/-! ### Pseudoholomorphic maps are holomorphic maps -/

section Pseudoholomorphic

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {N : Type*} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
  {f : M → N} {s : Set M} {x : M}

/-- A map between complex manifolds is pseudoholomorphic within a set at a point, for their
almost complex structures, exactly when it is holomorphic within that set at that point. -/
@[simp]
theorem isPseudoholomorphicWithinAt_ofComplexManifold_iff :
    IsPseudoholomorphicWithinAt (ofComplexManifold E M) (ofComplexManifold E' N) f s x ↔
      MDifferentiableWithinAt 𝓘(ℂ, E) 𝓘(ℂ, E') f s x := by
  rw [isPseudoholomorphicWithinAt_iff_isComplexLinearMap]
  constructor
  · rintro ⟨u, hu, hJ⟩
    have hJ' (w : TangentSpace 𝓘(ℝ, E) x) :
        u (ofComplexManifold E M x w) = ofComplexManifold E' N (f x) (u w) := by
      have h := (isComplexLinearMap_iff_apply _ _ _).mp hJ w
      rwa [almostComplexStructureAt_apply, almostComplexStructureAt_apply] at h
    -- Read the real derivative between the model spaces, where multiplication by `I` acts; there
    -- it commutes with `I`, so it is complex linear.
    let u₀ : E →L[ℝ] E' := u
    -- By `ofComplexManifold_apply`, both structures act on `E` and `E'` as multiplication by `I`.
    have hI (w : E) : u₀ (Complex.I • w) = Complex.I • u₀ w := by
      have h := hJ' w
      rwa [ofComplexManifold_apply (E := E) x w,
        ofComplexManifold_apply (E := E') (f x) (u w)] at h
    -- Read in the model spaces, `complexOfMapISmul` with scalars restricted to `ℝ` is `u₀`.
    rw [← modelWithCornersSelf_restrictScalars ℝ (𝕜' := ℂ) (E := E),
      ← modelWithCornersSelf_restrictScalars ℝ (𝕜' := ℂ) (E := E')] at hu
    refine (HasMFDerivWithinAt.of_restrictScalars ℝ (f' := u₀.complexOfMapISmul hI)
      ?_).mdifferentiableWithinAt
    rwa [ContinuousLinearMap.restrictScalarsTangent_modelWithCornersSelf,
      ContinuousLinearMap.restrictScalars_complexOfMapISmul]
  · intro h
    -- The complex derivative, regarded as a real linear map between the real tangent spaces.
    let u : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E') (f x) :=
      (mfderivWithin 𝓘(ℂ, E) 𝓘(ℂ, E') f s x).restrictScalars ℝ
    have hu := h.hasMFDerivWithinAt.restrictScalars ℝ
    rw [ContinuousLinearMap.restrictScalarsTangent_modelWithCornersSelf ℝ (E := E) (E' := E')
      (mfderivWithin 𝓘(ℂ, E) 𝓘(ℂ, E') f s x), modelWithCornersSelf_restrictScalars,
      modelWithCornersSelf_restrictScalars] at hu
    refine ⟨u, hu, (isComplexLinearMap_iff_apply _ _ _).mpr fun w ↦ ?_⟩
    rw [almostComplexStructureAt_apply, almostComplexStructureAt_apply]
    exact (congrArg u (ofComplexManifold_apply (E := E) x w)).trans
      (((mfderivWithin 𝓘(ℂ, E) 𝓘(ℂ, E') f s x).map_smul Complex.I w).trans
        (ofComplexManifold_apply (E := E') (f x) (u w)).symm)

/-- A map between complex manifolds is pseudoholomorphic at a point, for their almost complex
structures, exactly when it is holomorphic at that point. -/
@[simp]
theorem isPseudoholomorphicAt_ofComplexManifold_iff :
    IsPseudoholomorphicAt (ofComplexManifold E M) (ofComplexManifold E' N) f x ↔
      MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E') f x := by
  rw [← isPseudoholomorphicWithinAt_univ, isPseudoholomorphicWithinAt_ofComplexManifold_iff,
    mdifferentiableWithinAt_univ]

/-- A map between complex manifolds is pseudoholomorphic on a set, for their almost complex
structures, exactly when it is holomorphic on that set. -/
@[simp]
theorem isPseudoholomorphicOn_ofComplexManifold_iff :
    IsPseudoholomorphicOn (ofComplexManifold E M) (ofComplexManifold E' N) f s ↔
      MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, E') f s :=
  isPseudoholomorphicOn_iff.trans
    (forall₂_congr fun _ _ ↦ isPseudoholomorphicWithinAt_ofComplexManifold_iff)

/-- A map between complex manifolds is pseudoholomorphic, for their almost complex structures,
exactly when it is holomorphic. -/
@[simp]
theorem isPseudoholomorphic_ofComplexManifold_iff :
    IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' N) f ↔
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') f :=
  isPseudoholomorphic_iff.trans (forall_congr' fun _ ↦ isPseudoholomorphicAt_ofComplexManifold_iff)

/-- A pseudoholomorphic map between complex manifolds, for their almost complex structures, is
holomorphic of class `C^n` for every `n`, including `n = ω`. -/
theorem IsPseudoholomorphic.contMDiff_ofComplexManifold [FiniteDimensional ℂ E] [CompleteSpace E']
    {n : ℕ∞ω} (hf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' N) f) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') n f :=
  have : IsManifold 𝓘(ℂ, E) 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℂ, E') 1 N := .of_le (n := ∞) (by simp)
  (isPseudoholomorphic_ofComplexManifold_iff.1 hf).contMDiff

/-- A pseudoholomorphic map between complex manifolds, for their almost complex structures, is of
class `C^n` for every `n` as a map between the underlying real manifolds. -/
theorem IsPseudoholomorphic.contMDiff_real [FiniteDimensional ℂ E]
    [CompleteSpace E'] {n : ℕ∞ω}
    (hf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' N) f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') n f :=
  have : IsManifold 𝓘(ℂ, E) 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℂ, E') 1 N := .of_le (n := ∞) (by simp)
  (isPseudoholomorphic_ofComplexManifold_iff.1 hf).contMDiff_real

/-- A holomorphic map, as a real smooth map, is pseudoholomorphic for the almost complex
structures of the two complex manifolds. -/
theorem isPseudoholomorphic_realContMDiffMap [FiniteDimensional ℂ E] [CompleteSpace E'] (f : M → N)
    (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') f) :
    IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' N) (realContMDiffMap f hf) :=
  (coe_realContMDiffMap f hf).symm ▸ isPseudoholomorphic_ofComplexManifold_iff.2 hf

/-- The composite of a pseudoholomorphic map out of a complex manifold with a holomorphic map is
pseudoholomorphic. -/
theorem IsPseudoholomorphic.comp_realContMDiffMap [FiniteDimensional ℂ E] [CompleteSpace E']
    {F H P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    {I : ModelWithCorners ℝ F H} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    {J : SmoothAlmostComplexStructure I P} {u : C^∞⟮𝓘(ℝ, E'), N; I, P⟯}
    (hu : IsPseudoholomorphic (ofComplexManifold E' N) J u) (f : M → N)
    (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') f) :
    IsPseudoholomorphic (ofComplexManifold E M) J (u.comp (realContMDiffMap f hf)) :=
  hu.contMDiffMap_comp (isPseudoholomorphic_realContMDiffMap f hf)

/-- The inclusion of an open subset of a complex manifold is pseudoholomorphic. -/
theorem isPseudoholomorphic_ofComplexManifold_subtype_val (U : TopologicalSpace.Opens M) :
    IsPseudoholomorphic (ofComplexManifold E U) (ofComplexManifold E M) (Subtype.val : U → M) :=
  isPseudoholomorphic_ofComplexManifold_iff.2
    ((contMDiff_subtypeVal (n := 1)).mdifferentiable one_ne_zero)

/-- The inclusion of an open subset of a complex manifold into a larger open subset is
pseudoholomorphic. -/
theorem isPseudoholomorphic_ofComplexManifold_inclusion {U V : TopologicalSpace.Opens M}
    (h : U ≤ V) :
    IsPseudoholomorphic (ofComplexManifold E U) (ofComplexManifold E V)
      (TopologicalSpace.Opens.inclusion h) :=
  isPseudoholomorphic_ofComplexManifold_iff.2
    ((contMDiff_inclusion h (n := 1)).mdifferentiable one_ne_zero)

/-- The restriction `f⁻¹(U) → U` of a pseudoholomorphic map `f` between complex manifolds to the
preimage of an open subset `U` is pseudoholomorphic. -/
theorem IsPseudoholomorphic.restrictPreimage
    (hf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' N) f)
    (U : TopologicalSpace.Opens N) :
    IsPseudoholomorphic
      (ofComplexManifold E (⟨f ⁻¹' U, U.isOpen.preimage hf.continuous⟩ : TopologicalSpace.Opens M))
      (ofComplexManifold E' U) ((U : Set N).restrictPreimage f) := by
  rw [isPseudoholomorphic_ofComplexManifold_iff] at hf ⊢
  exact Manifold.mdifferentiable_restrictPreimage hf U

/-- A chart of a complex manifold is pseudoholomorphic on its source, for the almost complex
structure of the manifold and multiplication by `i` on the model space. -/
theorem isPseudoholomorphicAt_chartAt [FiniteDimensional ℂ E] {x₀ x : M}
    (hx : x ∈ (chartAt E x₀).source) :
    IsPseudoholomorphicAt (ofComplexManifold E M)
      (AlmostComplexStructure.ofComplexModule E).constSmooth (chartAt E x₀) x := by
  rw [← ofComplexManifold_self_eq_constSmooth, isPseudoholomorphicAt_ofComplexManifold_iff]
  exact ((contMDiffOn_chart (I := 𝓘(ℂ, E)) (n := 1)).contMDiffAt
    ((chartAt E x₀).open_source.mem_nhds hx)).mdifferentiableAt one_ne_zero

/-- The inverse of a chart of a complex manifold is pseudoholomorphic on its target, for
multiplication by `i` on the model space and the almost complex structure of the manifold. -/
theorem isPseudoholomorphicAt_chartAt_symm [FiniteDimensional ℂ E] {x₀ : M} {z : E}
    (hz : z ∈ (chartAt E x₀).target) :
    IsPseudoholomorphicAt (AlmostComplexStructure.ofComplexModule E).constSmooth
      (ofComplexManifold E M) (chartAt E x₀).symm z := by
  rw [← ofComplexManifold_self_eq_constSmooth, isPseudoholomorphicAt_ofComplexManifold_iff]
  exact ((contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (n := 1)).contMDiffAt
    ((chartAt E x₀).open_target.mem_nhds hz)).mdifferentiableAt one_ne_zero

/-- The real differential of a map between complex manifolds that is holomorphic at a point
commutes there with their almost complex structures, multiplication by `i`. -/
theorem _root_.MDifferentiableAt.mfderiv_ofComplexManifold_apply
    (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E') f x) (v : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (ofComplexManifold E M x v) =
      ofComplexManifold E' N (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v) :=
  (isPseudoholomorphicAt_ofComplexManifold_iff.2 hf).mfderiv_apply_commute v

end Pseudoholomorphic

section ComplexModelSpace

variable {F G H' X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ F H'}
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I ∞ X]
  [NormedAddCommGroup G] [NormedSpace ℂ G] {J : SmoothAlmostComplexStructure I X}

/-- A composition of pseudoholomorphic maps through an almost complex manifold is complex
differentiable on the source set if the outer spaces are complex normed spaces with their
canonical structures and the inner map takes its source set into the outer map's source set. -/
theorem IsPseudoholomorphicOn.differentiableOn_comp {f : X → G} {r : Set X}
    (hf : IsPseudoholomorphicOn J (ofComplexManifold G G) f r)
    {g : E → X} {s : Set E}
    (hg : IsPseudoholomorphicOn (ofComplexManifold E E) J g s)
    (hgs : Set.MapsTo g s r) : DifferentiableOn ℂ (f ∘ g) s :=
  mdifferentiableOn_iff_differentiableOn.mp
    (isPseudoholomorphicOn_ofComplexManifold_iff.mp (hf.comp hg hgs))

/-- The transition from `e`, a chart with real differentiable inverse, to `e'` is holomorphic on
the overlap if both charts carry the same almost complex structure `J` to multiplication by `i`
on their sources. The two charts can take values in different complex normed spaces. -/
theorem _root_.MDifferentiableOn.differentiableOn_symm_trans_of_isPseudoholomorphicAt
    {e : OpenPartialHomeomorph X E} {e' : OpenPartialHomeomorph X G}
    (he : MDifferentiableOn 𝓘(ℝ, E) I e.symm e.target)
    (h : ∀ x ∈ e.source, IsPseudoholomorphicAt J (ofComplexManifold E E) e x)
    (h' : ∀ x ∈ e'.source, IsPseudoholomorphicAt J (ofComplexManifold G G) e' x) :
    DifferentiableOn ℂ (e.symm.trans e') (e.symm.trans e').source := by
  have hed : e.MDifferentiable I 𝓘(ℝ, E) :=
    ⟨fun x hx ↦ (h x hx).mdifferentiableAt.mdifferentiableWithinAt, he⟩
  have hinv : IsPseudoholomorphicOn (ofComplexManifold E E) J e.symm
      (e.symm.trans e').source := by
    apply isPseudoholomorphicOn_iff.mpr
    intro z hz
    have hze := (OpenPartialHomeomorph.mem_target_and_mem_source_of_mem_symm_trans_source hz).1
    exact (hed.isPseudoholomorphicAt_symm hze (h _ (e.map_target hze))).isPseudoholomorphicWithinAt
  have hout : IsPseudoholomorphicOn J (ofComplexManifold G G) e' e'.source :=
    isPseudoholomorphicOn_iff.mpr fun x hx ↦ (h' x hx).isPseudoholomorphicWithinAt
  rw [OpenPartialHomeomorph.coe_trans]
  exact hout.differentiableOn_comp hinv fun _ hz ↦
    (OpenPartialHomeomorph.mem_target_and_mem_source_of_mem_symm_trans_source hz).2

end ComplexModelSpace

/-- The identification `Complex.equivRealProdCLM` of `ℂ` with `ℝ × ℝ` is pseudoholomorphic from
the complex structure of `ℂ` to the standard structure `(a, b) ↦ (-b, a)` of `ℝ × ℝ`
(`SmoothAlmostComplexStructure.product ℝ`). -/
theorem isPseudoholomorphic_equivRealProdCLM :
    IsPseudoholomorphic (ofComplexManifold ℂ ℂ) (SmoothAlmostComplexStructure.product ℝ)
      Complex.equivRealProdCLM := isPseudoholomorphic_iff.2 fun z ↦
  isPseudoholomorphicAt_of_hasMFDerivAt
    (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).hasMFDerivAt fun v ↦ by
      -- The tangent spaces are the model spaces `ℂ` and `ℝ × ℝ`, on which the structures are
      -- multiplication by `i` and `(a, b) ↦ (-b, a)`. `simp` does not see through `TangentSpace`,
      -- so the coordinate identity `h₃` is stated on `ℂ` and applied to `v`.
      have h₁ := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ) (M := ℂ) z v
      have h₂ := SmoothAlmostComplexStructure.product_apply (V := ℝ) (Complex.equivRealProdCLM z)
        (Complex.equivRealProdCLM v)
      beta_reduce at h₁ h₂ ⊢
      rw [h₁]
      refine Eq.trans ?_ h₂.symm
      have h₃ (w : ℂ) : Complex.equivRealProdCLM (Complex.I • w) =
          (-(Complex.equivRealProdCLM w).2, (Complex.equivRealProdCLM w).1) := by
        ext <;> simp
      exact h₃ v

/-- The identification `(a, b) ↦ a + i b` of `ℝ × ℝ` with `ℂ`, the inverse of
`Complex.equivRealProdCLM`, is pseudoholomorphic from the standard structure `(a, b) ↦ (-b, a)` of
`ℝ × ℝ` to the complex structure of `ℂ`. -/
theorem isPseudoholomorphic_equivRealProdCLM_symm :
    IsPseudoholomorphic (AlmostComplexStructure.product ℝ).constSmooth (ofComplexManifold ℂ ℂ)
      Complex.equivRealProdCLM.symm := isPseudoholomorphic_iff.2 fun z ↦
  isPseudoholomorphicAt_of_hasMFDerivAt
    (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).hasMFDerivAt fun v ↦ by
      -- As in `isPseudoholomorphic_equivRealProdCLM`, the structures act on the model spaces
      -- `ℝ × ℝ` and `ℂ`, and the coordinate identity `h₃` is stated there.
      have h₁ := AlmostComplexStructure.constSmooth_apply (AlmostComplexStructure.product ℝ) z v
      have h₂ := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ) (M := ℂ)
        (Complex.equivRealProdCLM.symm z) (Complex.equivRealProdCLM.symm v)
      beta_reduce at h₁ h₂ ⊢
      rw [h₁]
      refine Eq.trans ?_ h₂.symm
      have h₃ (w : ℝ × ℝ) : Complex.equivRealProdCLM.symm (AlmostComplexStructure.product ℝ w) =
          Complex.I • Complex.equivRealProdCLM.symm w := by
        apply Complex.ext <;> simp
      exact h₃ v

/-- A map `w` from a complex manifold to the plane `ℝ × ℝ` with its standard structure
`(a, b) ↦ (-b, a)` is pseudoholomorphic exactly when `x ↦ w₁ x + i w₂ x` is holomorphic. -/
theorem isPseudoholomorphic_iff_mdifferentiable_equivRealProdCLM_symm_comp {w : M → ℝ × ℝ} :
    IsPseudoholomorphic (ofComplexManifold E M) (AlmostComplexStructure.product ℝ).constSmooth w ↔
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (Complex.equivRealProdCLM.symm ∘ w) := by
  refine ⟨fun hw ↦ isPseudoholomorphic_ofComplexManifold_iff.1
    (isPseudoholomorphic_equivRealProdCLM_symm.comp hw), fun hw ↦ ?_⟩
  have h := isPseudoholomorphic_equivRealProdCLM.comp
    (isPseudoholomorphic_ofComplexManifold_iff.2 hw)
  rwa [SmoothAlmostComplexStructure.product_eq_constSmooth, ← Function.comp_assoc,
    ContinuousLinearEquiv.self_comp_symm, Function.id_comp] at h

/-- **Coordinate vectors of a holomorphic chart.** For a holomorphic chart `φ` of a complex curve
`X` and a point `z` of its target, the coordinate vector `∂ₜ = dφ⁻¹ i` is `j ∂ₛ`, where
`∂ₛ = dφ⁻¹ 1` and `j` is the almost complex structure of `X`. -/
theorem mfderiv_symm_apply_I_of_mem_maximalAtlas {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X] {φ : OpenPartialHomeomorph X ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) {z : ℂ} (hz : z ∈ φ.target) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm z Complex.I =
      ofComplexManifold ℂ X (φ.symm z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm z (1 : ℂ)) := by
  have h := (mdifferentiableAt_symm_of_mem_maximalAtlas hφ hz).mfderiv_ofComplexManifold_apply
    (1 : ℂ)
  rwa [ofComplexManifold_apply (M := ℂ), smul_eq_mul, mul_one] at h

/-- **Chart inverses solve the Cauchy–Riemann equation.** For a holomorphic chart `φ` of a complex
curve `X`, the chart inverse read on the plane `ℝ × ℝ ≅ ℂ`, `u(s, t) = φ⁻¹(s + it)`, satisfies
`∂ₜu = j ∂ₛu` at every point of the target, where `j` is the almost complex structure of `X`. -/
theorem mfderiv_symm_comp_apply_stdComplexLineImag_of_mem_maximalAtlas {X : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X] {φ : OpenPartialHomeomorph X ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ∈ φ.target) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun y ↦ φ.symm (Complex.equivRealProdCLM.symm y)) z
        stdComplexLineImag =
      ofComplexManifold ℂ X (φ.symm (Complex.equivRealProdCLM.symm z))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun y ↦ φ.symm (Complex.equivRealProdCLM.symm y)) z
          stdComplexLineReal) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (Complex.equivRealProdCLM.symm z) :=
    by simpa using (mdifferentiableAt_symm_of_mem_maximalAtlas hφ hz).restrictScalars ℝ
  have h := (hd.hasMFDerivAt.comp z
    (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).hasMFDerivAt).mfderiv
  rw [Function.comp_def] at h
  -- The derivative of the composite applies the derivative of the chart inverse to the complex
  -- number `v.1 + i v.2`, which is `1` on `∂ₛ` and `i` on `∂ₜ`.
  have h₁ (v : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
      (fun y ↦ φ.symm (Complex.equivRealProdCLM.symm y)) z v =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (Complex.equivRealProdCLM.symm z)
        (Complex.equivRealProdCLM.symm v) := by
    -- `ContinuousLinearMap.comp_apply` does not rewrite here, because the composite is typed
    -- between tangent spaces; the application of a composite unfolds by definition.
    rw [h]
    rfl
  rw [h₁, h₁, equivRealProdCLM_symm_stdComplexLineImag, equivRealProdCLM_symm_stdComplexLineReal]
  exact mfderiv_symm_apply_I_of_mem_maximalAtlas hφ hz

/-- A real differentiable complex valued function on a complex manifold is holomorphic at a point
exactly when its real differential there is complex linear: it takes `j v` to `i` times its value
on `v`. -/
theorem mdifferentiableAt_iff_mvfderiv_ofComplexManifold_apply {f : M → ℂ} {x : M}
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f x) :
    MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f x ↔
      ∀ v : TangentSpace 𝓘(ℝ, E) x,
        mvfderiv 𝓘(ℝ, E) f x (ofComplexManifold E M x v) = Complex.I * mvfderiv 𝓘(ℝ, E) f x v := by
  rw [← isPseudoholomorphicAt_ofComplexManifold_iff (E' := ℂ) (N := ℂ),
    isPseudoholomorphicAt_iff_mfderiv]
  simp only [hf, true_and]
  refine forall_congr' fun v ↦ ?_
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  exact Iff.of_eq (congrArg (_ = ·) (ofComplexManifold_apply (E := ℂ) (f x) _))

/-! ### Integrability -/

namespace SmoothAlmostComplexStructure

/-- In the chart at `x`, the coordinate expression of the vector field `J V` is `I` times that of
`V`, since the real tangent coordinate changes are complex linear. -/
private lemma mpullbackWithin_ofComplexManifold_eventuallyEq
    (V : Π x : M, TangentSpace 𝓘(ℝ, E) x) (x : M) :
    mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm
        (fun y ↦ ofComplexManifold E M y (V y)) (range 𝓘(ℝ, E)) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)]
      fun z ↦ (Complex.I • ContinuousLinearMap.id ℝ E)
        (mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm V (range 𝓘(ℝ, E)) z) := by
  filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) x] with z hz
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ (extChartAt 𝓘(ℝ, E) x).source, extChartAt 𝓘(ℝ, E) x y = z :=
    ⟨_, (extChartAt _ x).map_target hz, (extChartAt _ x).right_inv hz⟩
  rw [mpullbackWithin_extChartAt_symm_apply _ hy, mpullbackWithin_extChartAt_symm_apply _ hy,
    TangentBundle.trivializationAt_snd_eq_tangentCoordChange,
    TangentBundle.trivializationAt_snd_eq_tangentCoordChange]
  have h : y ∈ (chartAt E y).source ∩ (chartAt E x).source := by
    simpa using hy
  rw [smul_apply, ContinuousLinearMap.id_apply]
  exact (congrArg (tangentCoordChange 𝓘(ℝ, E) y x y)
    (ofComplexManifold_apply (E := E) y (V y))).trans (tangentCoordChange_I_smul h (V y))

variable [FiniteDimensional ℂ E]

/-- **The almost complex structure of a complex manifold is integrable**: its Nijenhuis tensor
vanishes. -/
@[simp]
theorem nijenhuis_ofComplexManifold : (ofComplexManifold E M).nijenhuis = 0 := by
  rw [nijenhuis_eq_zero_iff]
  intro X Y x hX hY
  -- Compute the four Lie brackets at `x` in the chart at `x`, where `J` is the constant
  -- structure `L` given by multiplication by `I`.
  let pb : (Π y : M, TangentSpace 𝓘(ℝ, E) y) → E → E := fun V ↦
    mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm V (range 𝓘(ℝ, E))
  let z₀ := extChartAt 𝓘(ℝ, E) x x
  let L : E →L[ℝ] E := Complex.I • ContinuousLinearMap.id ℝ E
  have hbr (V W : Π y : M, TangentSpace 𝓘(ℝ, E) y) :
      mlieBracket 𝓘(ℝ, E) V W x = lieBracketWithin ℝ (pb V) (pb W) (range 𝓘(ℝ, E)) z₀ := by
    have h := lieBracketWithin_mpullbackWithin_extChartAt_symm (𝕜 := ℝ) V W univ x
    rw [preimage_univ, univ_inter, mlieBracketWithin_univ] at h
    exact h.symm
  have hd {V : Π y : M, TangentSpace 𝓘(ℝ, E) y} (hV : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun y ↦ (V y : TangentBundle 𝓘(ℝ, E) M)) x) :
      DifferentiableWithinAt ℝ (pb V) (range 𝓘(ℝ, E)) z₀ := by
    simpa only [preimage_univ, univ_inter] using
      (hV.mdifferentiableWithinAt (s := univ)).differentiableWithinAt_mpullbackWithin_vectorField
  have hJ (V : Π y : M, TangentSpace 𝓘(ℝ, E) y) :
      pb (fun y ↦ ofComplexManifold E M y (V y)) =ᶠ[𝓝 z₀] fun z ↦ L (pb V z) :=
    mpullbackWithin_ofComplexManifold_eventuallyEq V x
  have hL {V : Π y : M, TangentSpace 𝓘(ℝ, E) y} (hV : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun y ↦ (V y : TangentBundle 𝓘(ℝ, E) M)) x) :
      fderivWithin ℝ (fun z ↦ L (pb V z)) (range 𝓘(ℝ, E)) z₀ =
        L.comp (fderivWithin ℝ (pb V) (range 𝓘(ℝ, E)) z₀) :=
    (L.hasFDerivAt.comp_hasFDerivWithinAt z₀ (hd hV).hasFDerivWithinAt).fderivWithin
      (𝓘(ℝ, E).uniqueDiffOn _ (mem_range_self _))
  rw [hbr, hbr, hbr, hbr, (hJ X).lieBracketWithin_vectorField_eq_nhds (hJ Y),
    (hJ X).lieBracketWithin_vectorField_eq_nhds EventuallyEq.rfl,
    EventuallyEq.rfl.lieBracketWithin_vectorField_eq_nhds (hJ Y)]
  simp only [lieBracketWithin_eq, hL hX, hL hY, toEndomorphism_ofComplexManifold]
  -- What remains is linear algebra for the real-linear derivatives `DA`, `DB` of the coordinate
  -- expressions of `X` and `Y` and the constant structure `L`, using only `L ∘ L = -1`.
  have key (DA DB : E →L[ℝ] E) (a b : E) :
      L (DB (L a)) - L (DA (L b)) =
        DB a - DA b + L (DB (L a) - L (DA b)) + L (L (DB a) - DA (L b)) := by
    simp only [L, smul_apply, ContinuousLinearMap.id_apply, smul_sub,
      smul_smul, Complex.I_mul_I, neg_one_smul]
    abel
  exact key _ _ _ _

end SmoothAlmostComplexStructure

/-- The complex structure commutes near a point with the constant-coordinate extension in its
preferred complex chart. -/
theorem SmoothAlmostComplexStructure.extend_I_smul_eventuallyEq (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    (fun y ↦ ofComplexManifold E M y (extend E (E := TangentSpace 𝓘(ℝ, E)) v y)) =ᶠ[𝓝 x]
      extend E (E := TangentSpace 𝓘(ℝ, E)) (ofComplexManifold E M x v) := by
  filter_upwards [chart_source_mem_nhds E x] with y hy
  have hy' : y ∈ (extChartAt 𝓘(ℝ, E) x).source := by simpa only [extChartAt_source] using hy
  obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt hy'
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) y) :=
    he ▸ e.injective
  apply hinj
  have ha : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E x) y :=
    mdifferentiableAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hy
  have h := ha.mfderiv_ofComplexManifold_apply (extend E (E := TangentSpace 𝓘(ℝ, E)) v y)
  have hec : ⇑(extChartAt 𝓘(ℝ, E) x) = ⇑(chartAt E x) :=
    funext fun y ↦ extChartAt_model_apply_eq_chartAt_apply y
  have hr := Manifold.mfderiv_extChartAt_extend (I := 𝓘(ℝ, E)) (ofComplexManifold E M x v) hy
  have hv := Manifold.mfderiv_extChartAt_extend (I := 𝓘(ℝ, E)) v hy
  rw [hec] at hr hv ⊢
  have h' := h.trans (SmoothAlmostComplexStructure.ofComplexManifold_apply (M := E) _ _)
  rw [hv] at h'
  have hJv := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := M) x (v : E)
  exact h'.trans (hJv.symm.trans hr.symm)

/-! ### Orientation of derivatives on a Riemann surface -/

/-- **Holomorphic maps preserve orientation.** The real derivative of a map between Riemann
surfaces which is holomorphic at `x`, read on the tangent planes `ℂ`, commutes with multiplication
by `i`, so is a complex-linear map and has nonnegative determinant. -/
theorem _root_.MDifferentiableAt.det_mfderiv_nonneg {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [TopologicalSpace M'] [ChartedSpace ℂ M']
    [IsManifold 𝓘(ℂ) ∞ M'] {f : M → M'} {x : M} (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    0 ≤ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det := by
  set A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x
  have hI (v : ℂ) : A (Complex.I • v) = Complex.I • A v := by
    have h := hf.mfderiv_ofComplexManifold_apply v
    simp only [toEndomorphism_ofComplexManifold_apply] at h
    exact h.trans (toEndomorphism_ofComplexManifold_apply _ _)
  have h := LinearMap.det_restrictScalars_nonneg (A.complexOfMapISmul hI : ℂ →ₗ[ℂ] ℂ)
  rwa [← ContinuousLinearMap.coe_restrictScalars, A.restrictScalars_complexOfMapISmul hI] at h

/-- **Jacobians on a Riemann surface are read in charts.** Let `f` be a self-map of a Riemann
surface which, near a point `w` of the chart at `x₀`, reads through the chart as a plane map `φ`
taking the image of `w` into the chart target. If `φ` is differentiable there with nonnegative
Jacobian determinant, then the real derivative of `f` at `w`, read on the tangent planes `ℂ`, has
nonnegative determinant. -/
theorem det_mfderiv_nonneg_of_eventuallyEq_extChartAt_symm_comp {N : Type*} [TopologicalSpace N]
    [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) ∞ N] {f : N → N} {φ : ℂ → ℂ}
    {x₀ w : N} (hw : w ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).source)
    (hφw : φ (extChartAt 𝓘(ℝ, ℂ) x₀ w) ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).target)
    (hf : f =ᶠ[𝓝 w] (extChartAt 𝓘(ℝ, ℂ) x₀).symm ∘ φ ∘ extChartAt 𝓘(ℝ, ℂ) x₀)
    (hφ : DifferentiableAt ℝ φ (extChartAt 𝓘(ℝ, ℂ) x₀ w))
    (hdet : 0 ≤ (fderiv ℝ φ (extChartAt 𝓘(ℝ, ℂ) x₀ w)).det) :
    0 ≤ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f w : ℂ →L[ℝ] ℂ).det := by
  -- The chart for the real model is the chart for the complex model.
  have hκℂ : extChartAt 𝓘(ℝ, ℂ) x₀ = extChartAt 𝓘(ℂ) x₀ := by
    rw [← modelWithCornersSelf_restrictScalars ℝ (𝕜' := ℂ),
      ModelWithCorners.extChartAt_restrictScalars]
  set κ := extChartAt 𝓘(ℝ, ℂ) x₀
  have hw' : w ∈ (chartAt ℂ x₀).source := by rwa [← extChartAt_source 𝓘(ℝ, ℂ)]
  have hκd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) κ w := hκℂ ▸ mdifferentiableAt_extChartAt hw'
  have hκsd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) κ.symm (φ (κ w)) := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℂ)) (x := x₀) (hκℂ ▸ hφw)
    rwa [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at h
  have hκr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ w :=
    mdifferentiableAt_extChartAt (I := 𝓘(ℝ, ℂ)) hw'
  have hκsr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ.symm (φ (κ w)) := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, ℂ)) (x := x₀) hφw
    rwa [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at h
  -- By the chain rule, the derivative of `f` is that of `φ` between those of `κ` and `κ⁻¹`.
  have hder := (hκsr.hasMFDerivAt.comp w
    (hφ.hasFDerivAt.hasMFDerivAt.comp w hκr.hasMFDerivAt)).congr_of_eventuallyEq_abuse hf
  -- Read on the tangent planes, which are all `ℂ`, the three determinants multiply.
  let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ.symm (φ (κ w))
  let B : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ w
  have hcomp : (A ∘L fderiv ℝ φ (κ w) ∘L B).det = A.det * ((fderiv ℝ φ (κ w)).det * B.det) := by
    rw [ContinuousLinearMap.det_comp, ContinuousLinearMap.det_comp]
  rw [hder.mfderiv]
  exact le_of_le_of_eq (mul_nonneg hκsd.det_mfderiv_nonneg
    (mul_nonneg hdet hκd.det_mfderiv_nonneg)) hcomp.symm

end TauCeti
