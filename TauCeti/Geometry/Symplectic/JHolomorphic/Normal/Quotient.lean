/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Operator
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Sections
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback

/-!
# The normal Cauchy–Riemann operator is the quotient of the linearized operator

Let `f : S → X` be a smooth pseudoholomorphic embedding of a Riemann surface into a manifold with
a smooth almost complex structure `J`, and let `N = f^*TX ⧸ df(TS)` be its normal bundle, a complex
vector bundle for `J_N [w] = [J w]`. Two real Cauchy–Riemann operators are attached to `f`: the
linearized operator `D_f` on the sections of `f^*(TX, J)`
(`TauCeti.linearizedCauchyRiemannOperator`), and the normal operator `D_N` on the sections of `N`
(`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator`). This file proves that `D_N` is the
operator induced by `D_f` on the quotient: at a point `x` near which `f` is pseudoholomorphic, for
every section `ξ` of `f^*TX` differentiable at `x` whose normal class is `ν` near `x`,

`[D_f ξ] = D_N ν` at `x`

(`TauCeti.SmoothEmbedding.normalClass_fiberEquiv_linearizedCauchyRiemannOperator`, and
`TauCeti.SmoothEmbedding.normalClass_normalizedManifoldCauchyRiemannLinearization` for the chart
formula of `D_f` on sections of the real bundle `f^*TX`). In particular `[D_f ξ]` depends only on
`[ξ]`: a tangent section `df · a` is sent to a tangent form, which is the cancellation of the
tangent directions, the infinitesimal reparametrizations, in the passage from `D_f` to `D_N`. The
target `J` need not be integrable, and the lift `ξ` is arbitrary; `D_N` itself is built from the
orthogonal lift for a metric on `X`.

As a consequence `D_N` inherits the smoothness of `D_f`
(`TauCeti.contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator`): with a smooth metric on
`X`, it sends smooth sections of `N` to smooth `N`-valued one-forms
(`TauCeti.SmoothEmbedding.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator`). Indeed
`D_N ν = [D_f ξ]` for the orthogonal lift `ξ` of `ν`, which is smooth, and taking normal classes is
a smooth bundle map. The complex normal bundle is a smooth vector bundle
(`TauCeti.SmoothEmbedding.contMDiffVectorBundle_normalComplexStructure`), so on a closed Riemann
surface the Fredholm theory of smooth real Cauchy–Riemann operators applies to `D_N`: its Sobolev
realizations `W^{k+1,p} → W^{k,p}`, `1 < p < ∞`, are Fredholm
(`TauCeti.IsRealCauchyRiemannOperator.isFredholm_sobolevSuccL`), with an index independent of `k`
and `p` (`TauCeti.IsRealCauchyRiemannOperator.index_sobolevSuccL_eq`).

## Main definitions

* `TauCeti.SmoothEmbedding.toNormalFiber`: the projection of `f^*TX` to the complex normal bundle,
  a smooth bundle map (`TauCeti.SmoothEmbedding.contMDiff_toNormalFiber`) whose kernel is the
  tangent planes of `f` (`TauCeti.SmoothEmbedding.toNormalFiber_eq_zero_iff`).

## Main results

* `TauCeti.SmoothEmbedding.normalCauchyRiemannOperator_toNormalFiber`: `D_N (R ξ) = R ∘ D_f ξ` for
  this projection `R`.
* `TauCeti.SmoothEmbedding.normalClass_fiberEquiv_linearizedCauchyRiemannOperator`: the normal
  class of `D_f ξ` is `D_N` of the normal class of `ξ`.
* `TauCeti.SmoothEmbedding.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator`: the normal
  Cauchy–Riemann operator of a smooth pseudoholomorphic embedding is smooth.
* `TauCeti.SmoothEmbedding.normalCauchyRiemannSmoothL`: the normal operator on smooth sections,
  which does not depend on the metric
  (`TauCeti.SmoothEmbedding.normalCauchyRiemannSmoothL_congr_riemannianBundle`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 (the linearized operator and the normal bundle of an embedded curve).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818–893 (the normal operator of an embedded curve).
-/

public section

noncomputable section

open Bundle Set Module Filter
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti.SmoothEmbedding

variable {V P H' S X : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ V H'} [I'.Boundaryless]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ P = 2 * finrank ℂ G)]
  (f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ S X) (J : SmoothAlmostComplexStructure I' X)

/-- The complex structure `x ↦ J (f x)` on the pullback of the tangent bundle of `X` along `f`. -/
local notation "Jf" => (SmoothAlmostComplexStructure.pullbackComplexStructure J f.toContMDiffMap)

/-- The standard complex structure of a Riemann surface. -/
local notation "j" => (SmoothAlmostComplexStructure.ofComplexManifold ℂ S)

variable (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ ℂ)
  (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))

/-- The complex structure `J_N` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

section Projection

/-- The projection `f^*TX → N` of the pullback of the tangent bundle of `X` to the complex normal
bundle of `f`: the normal class of a vector, as an element of the complex normal bundle. -/
def toNormalFiber (y : S) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ((f : S → X) *ᵖ (TangentSpace I')) y →L[ℝ] (JN).Fiber y :=
  letI := f.normalSpaceFiberBundle hn hdim
  letI := f.normalSpaceVectorBundle hn hdim
  (((JN).fiberEquiv y).symm : f.isImmersion.NormalSpace y hn →L[ℝ] (JN).Fiber y).comp
    (f.isImmersion.normalClassL y hn)

omit [I'.Boundaryless] in
/-- Read in the normal space, the projection to the complex normal bundle is the normal class. -/
@[simp]
theorem fiberEquiv_toNormalFiber (y : S)
    (e : ((f : S → X) *ᵖ (TangentSpace I')) y) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    (JN).fiberEquiv y (f.toNormalFiber J hn hdim hJ y e) = f.isImmersion.normalClass y hn e := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  exact (((JN).fiberEquiv y).apply_symm_apply _).trans
    (Manifold.IsImmersion.normalClassL_apply _ _ _ _)

omit [I'.Boundaryless] in
/-- The kernel of the projection to the complex normal bundle is the tangent plane of `f`. -/
@[simp]
theorem toNormalFiber_eq_zero_iff (y : S)
    (e : ((f : S → X) *ᵖ (TangentSpace I')) y) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    f.toNormalFiber J hn hdim hJ y e = 0 ↔ e ∈ f.isImmersion.tangentRange y hn := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  rw [← ((JN).fiberEquiv y).map_eq_zero_iff, f.fiberEquiv_toNormalFiber J hn hdim hJ]
  exact f.isImmersion.normalClass_eq_zero_iff y hn e

omit [I'.Boundaryless] in
/-- The projection to the complex normal bundle vanishes on the differential of `f`. -/
@[simp]
theorem toNormalFiber_mfderiv (y : S) (v : TangentSpace 𝓘(ℝ, ℂ) y) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    f.toNormalFiber J hn hdim hJ y (mfderiv 𝓘(ℝ, ℂ) I' f y v) = 0 :=
  (f.toNormalFiber_eq_zero_iff J hn hdim hJ y _).2 ⟨v, rfl⟩

omit [I'.Boundaryless] in
/-- The projection to the complex normal bundle is a smooth field of linear maps. -/
theorem contMDiff_toNormalFiber :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, V →L[ℝ] G)) ∞ fun y ↦
      TotalSpace.mk' (V →L[ℝ] G) (E := fun y ↦
        ((f.toContMDiffMap : S → X) *ᵖ (TangentSpace I')) y →L[ℝ] (JN).Fiber y) y
        (f.toNormalFiber J hn hdim hJ y) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  have hm : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) := by simp
  have : IsManifold 𝓘(ℝ, ℂ) ((∞ : ℕ∞ω) + 1) S := .of_le hm
  have : IsManifold I' ((∞ : ℕ∞ω) + 1) X := .of_le hm
  let := f.normalSpaceContMDiffVectorBundle hn hm hdim
  have hJN := f.contMDiff_normalComplexStructure hn J hm hdim hJ
  have hQ := f.contMDiff_normalClassL hn hm hdim
  have hI := (JN).contMDiff_hom_fiberEquiv_symm G hJN
  exact fun y ↦ (hI y).clm_bundle_comp
    (V₁ := (f.toContMDiffMap : S → X) *ᵖ (TangentSpace I')) (hQ y)

end Projection

variable [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]

section Quotient

variable [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)]

/-- The chart step of the quotient identity: in the charts at `x` and `f x`, the linearization in
the direction of the chart reading of a lift `ξ` of `ν` has the normal class of the chart
linearization of `ν`. -/
private theorem normalClass_cauchyRiemannLinearization_sectionCoord
    {x : S} (hf : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt j J f y)
    {ξ : Π x, ((f.toContMDiffMap : S → X) *ᵖ (TangentSpace I')) x}
    {ν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      Π x, (JN).Fiber x}
    (hξ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, V))
      (fun y ↦ TotalSpace.mk' V (E := (f.toContMDiffMap : S → X) *ᵖ (TangentSpace I')) y (ξ y)) x)
    (hξν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ∀ᶠ y in 𝓝 x, (JN).fiberEquiv y (ν y) = f.isImmersion.normalClass y hn (ξ y))
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    f.isImmersion.normalClass x hn
        (cauchyRiemannLinearization ((j).inChart x (extChartAt 𝓘(ℝ, ℂ) x x)) (J.inChart (f x))
          (writtenInExtChartAt 𝓘(ℝ, ℂ) I' x f)
          (Manifold.sectionCoord ℝ (F := V) f.toContMDiffMap ξ (f x) ∘
            (extChartAt 𝓘(ℝ, ℂ) x).symm) (extChartAt 𝓘(ℝ, ℂ) x x) v) =
      f.isImmersion.normalClass x hn
        (f.normalChartLinearization hn j J (fun y ↦ (JN).fiberEquiv y (ν y)) x v) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  set c := extChartAt 𝓘(ℝ, ℂ) x x
  -- The base points of the chart at `x` that `f` maps into the trivialization at `f x`.
  have hsym : Tendsto (extChartAt 𝓘(ℝ, ℂ) x).symm (𝓝 c) (𝓝 x) := by
    simpa only [c, extChartAt_to_inv] using
      (continuousAt_extChartAt_symm (I := 𝓘(ℝ, ℂ)) x).tendsto
  have hbase : ∀ᶠ z in 𝓝 c, f ((extChartAt 𝓘(ℝ, ℂ) x).symm z) ∈
      (trivializationAt V (TangentSpace I') (f x)).baseSet :=
    hsym.eventually (f.contMDiff.continuous.continuousAt.preimage_mem_nhds
      ((trivializationAt V (TangentSpace I') (f x)).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' (f x))))
  have hη : DifferentiableAt ℝ (Manifold.sectionCoord ℝ (F := V) f.toContMDiffMap ξ (f x) ∘
      (extChartAt 𝓘(ℝ, ℂ) x).symm) c := by
    have hc : (extChartAt 𝓘(ℝ, ℂ) x).symm c = x := extChartAt_to_inv x
    refine
      Manifold.differentiableAt_sectionCoord_comp_extChartAt_symm_of_mdifferentiableAt_pullback
        (I := I') (B := TangentSpace I') f.toContMDiffMap (mem_extChartAt_target x) ?_ ?_ ?_
    · rw [hc]
      exact f.contMDiff.mdifferentiableAt (by simp)
    · rw [hc]
      exact hξ
    · rw [hc]
      exact FiberBundle.mem_baseSet_trivializationAt' (f x)
  have hν : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, P))
      (fun y ↦ TotalSpace.mk' P y ((JN).fiberEquiv y (ν y))) x := by
    have hq := f.contMDiff_normalQuotientMap (m := 1) hn (by simp) hdim
    refine ((hq.mdifferentiable one_ne_zero _).comp x hξ).congr_of_eventuallyEq ?_
    filter_upwards [hξν] with y hy
    simp only [Function.comp_apply, normalQuotientMap_apply, hy]
  refine normalClass_cauchyRiemannLinearization_eq_of_lift (by simp) hdim hf hν hη ?_ v
  filter_upwards [hbase, hsym.eventually hξν] with z hz hzν
  -- In the trivialization at `f x`, the chart reading of `ξ` returns `ξ` itself.
  refine (congrArg (f.isImmersion.normalClass _ hn) ?_).trans hzν.symm
  rw [← Trivialization.symmL_apply (R := ℝ) _ hz]
  exact (congrArg _ (Manifold.sectionCoord_apply ..)).trans
    (Trivialization.symmL_continuousLinearMapAt (R := ℝ) _ hz _)

/-- **The normal operator is the quotient of the linearization**, in the chart formula. Let `f` be
a smooth embedding of a Riemann surface, pseudoholomorphic near `x`, and `ξ` a section of `f^*TX`,
differentiable at `x`, whose normal class is the normal section `ν` near `x`. Then the normal class
of the linearization of `f` in the direction `ξ` at `x` is `D_N ν` at `x`. -/
theorem normalClass_normalizedManifoldCauchyRiemannLinearization
    {x : S} (hf : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt j J f y)
    {ξ : Π x, ((f.toContMDiffMap : S → X) *ᵖ (TangentSpace I')) x}
    {ν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      Π x, (JN).Fiber x}
    (hξ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, V))
      (fun y ↦ TotalSpace.mk' V (E := (f.toContMDiffMap : S → X) *ᵖ (TangentSpace I')) y (ξ y)) x)
    (hξν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ∀ᶠ y in 𝓝 x, (JN).fiberEquiv y (ν y) = f.isImmersion.normalClass y hn (ξ y))
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    f.isImmersion.normalClass x hn
        (normalizedManifoldCauchyRiemannLinearization f.toContMDiffMap J ξ x v) =
      (JN).fiberEquiv x (f.normalCauchyRiemannOperator P hn j J hdim hJ ν x v) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  set c := extChartAt 𝓘(ℝ, ℂ) x x
  set η := Manifold.sectionCoord ℝ (F := V) f.toContMDiffMap ξ (f x) ∘
    (extChartAt 𝓘(ℝ, ℂ) x).symm
  set u := writtenInExtChartAt 𝓘(ℝ, ℂ) I' x f
  set j₀ : ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  -- The linearization of `f` in the charts at `x` and `f x`.
  have h1 : (normalizedManifoldCauchyRiemannLinearization f.toContMDiffMap J ξ x v : V) =
      (2⁻¹ : ℝ) • J.inChart (f x) (u c) (cauchyRiemannLinearization j₀ (J.inChart (f x)) u η c v) :=
    (normalizedManifoldCauchyRiemannLinearization_apply _ _ _ _ _).trans
      (normalizedCauchyRiemannLinearization_apply j₀ (J.inChart (f x)) u η c v)
  -- The structure of the Riemann surface is multiplication by `i` in every chart.
  have hj₀ : (j).inChart x c = j₀ := by
    rw [SmoothAlmostComplexStructure.inChart_ofComplexManifold (mem_extChartAt_target x)]
    ext w
    simp [j₀]
  have huc : u c = extChartAt I' (f x) (f x) :=
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
  have h4 : J.inChart (f x) (u c) = J.toEndomorphism (f x) := by
    rw [huc, J.inChart_extChartAt_self]
  -- The main step: the two linearizations have the same normal class, since `ξ` lifts `ν`.
  have h3 : f.isImmersion.normalClass x hn
      (cauchyRiemannLinearization j₀ (J.inChart (f x)) u η c v) =
      f.isImmersion.normalClass x hn
        (f.normalChartLinearization hn j J (fun y ↦ (JN).fiberEquiv y (ν y)) x v) := by
    rw [← hj₀]
    exact normalClass_cauchyRiemannLinearization_sectionCoord f J hn hdim hJ hf hξ hξν v
  refine (congrArg (f.isImmersion.normalClass x hn) h1).trans ?_
  rw [fiberEquiv_normalCauchyRiemannOperator_apply, ← h3]
  -- Naming the ambient vector types it in `TangentSpace I' (f x)`, where `J_N` acts on its class.
  set w : TangentSpace I' (f x) := cauchyRiemannLinearization j₀ (J.inChart (f x)) u η c v
  rw [normalComplexStructureAt_normalClass, h4]
  exact map_smul _ _ _

/-- **The normal operator is the quotient of the linearized operator.** Let `f` be a smooth
embedding of a Riemann surface, pseudoholomorphic near `x`, and `ξ` a section of `f^*(TX, J)`,
differentiable at `x`, whose normal class is the normal section `ν` near `x`. Then
`[D_f ξ] = D_N ν` at `x`. -/
theorem normalClass_fiberEquiv_linearizedCauchyRiemannOperator
    {x : S} (hf : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt j J f y) {ξ : Π x, (Jf).Fiber x}
    {ν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      Π x, (JN).Fiber x}
    (hξ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, V))
      (fun y ↦ TotalSpace.mk' V (E := (f.toContMDiffMap : S → X) *ᵖ (TangentSpace I')) y
        ((Jf).fiberEquiv y (ξ y))) x)
    (hξν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ∀ᶠ y in 𝓝 x, (JN).fiberEquiv y (ν y) =
        f.isImmersion.normalClass y hn ((Jf).fiberEquiv y (ξ y)))
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    f.isImmersion.normalClass x hn
        ((Jf).fiberEquiv x (linearizedCauchyRiemannOperator f.toContMDiffMap J ξ x v)) =
      (JN).fiberEquiv x (f.normalCauchyRiemannOperator P hn j J hdim hJ ν x v) :=
  (congrArg (f.isImmersion.normalClass x hn)
    (fiberEquiv_linearizedCauchyRiemannOperator_apply _ _ _ _ _)).trans
    (normalClass_normalizedManifoldCauchyRiemannLinearization f J hn hdim hJ hf hξ hξν v)

/-- **The normal operator on the projection of an ambient section.** Let `f` be pseudoholomorphic
near `y`, and let `R` be the projection of `f^*TX` to the complex normal bundle. Then
`D_N (R ξ) = R ∘ D_f ξ` at `y` for every section `ξ` of `f^*TX` differentiable at `y`. -/
theorem normalCauchyRiemannOperator_toNormalFiber
    {y : S} (hf : ∀ᶠ z in 𝓝 y, IsPseudoholomorphicAt j J f z)
    {ξ : Π y, ((f.toContMDiffMap : S → X) *ᵖ (TangentSpace I')) y}
    (hξ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, V))
      (fun y ↦ TotalSpace.mk' V (E := (f.toContMDiffMap : S → X) *ᵖ (TangentSpace I')) y (ξ y))
        y) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    f.normalCauchyRiemannOperator P hn j J hdim hJ
        (fun y ↦ f.toNormalFiber J hn hdim hJ y (ξ y)) y =
      (f.toNormalFiber J hn hdim hJ y).comp
        (normalizedManifoldCauchyRiemannLinearization f.toContMDiffMap J ξ y) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  refine ContinuousLinearMap.ext fun v ↦ ((JN).fiberEquiv y).injective ?_
  refine (normalClass_normalizedManifoldCauchyRiemannLinearization f J hn hdim hJ hf hξ
    (Eventually.of_forall fun z ↦ f.fiberEquiv_toNormalFiber J hn hdim hJ z _) v).symm.trans ?_
  exact (f.fiberEquiv_toNormalFiber J hn hdim hJ y _).symm

/-- The normal operator, written through the orthogonal lift: `D_N ν` is the projection to the
complex normal bundle of the linearization of `f` in the direction of the orthogonal lift of `ν`. -/
private theorem normalCauchyRiemannOperator_eq_comp (hf : IsPseudoholomorphic j J f)
    {ν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      Π x, (JN).Fiber x} {y : S}
    (hξ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, V))
      (fun z ↦ TotalSpace.mk' V (E := (f.toContMDiffMap : S → X) *ᵖ (TangentSpace I')) z
        (f.normalRepresentative z hn ((JN).fiberEquiv z (ν z)))) y) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    f.normalCauchyRiemannOperator P hn j J hdim hJ ν y =
      (f.toNormalFiber J hn hdim hJ y).comp
        (normalizedManifoldCauchyRiemannLinearization f.toContMDiffMap J
          (fun z ↦ f.normalRepresentative z hn ((JN).fiberEquiv z (ν z))) y) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have hν : (fun z ↦ f.toNormalFiber J hn hdim hJ z
      (f.normalRepresentative z hn ((JN).fiberEquiv z (ν z)))) = ν :=
    funext fun z ↦ ((JN).fiberEquiv z).injective <|
      (f.fiberEquiv_toNormalFiber J hn hdim hJ z _).trans
        (normalClass_normalRepresentative f z hn _)
  exact (congrArg (fun ν ↦ f.normalCauchyRiemannOperator P hn j J hdim hJ ν y) hν).symm.trans
    (f.normalCauchyRiemannOperator_toNormalFiber J hn hdim hJ
      (Eventually.of_forall hf.isPseudoholomorphicAt) hξ)

end Quotient

section Smooth

variable [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]

/-- **The normal Cauchy–Riemann operator is smooth.** For a smooth pseudoholomorphic embedding `f`
of a Riemann surface into a boundaryless manifold with a smooth almost complex structure and a
smooth metric, the normal Cauchy–Riemann operator `D_N` sends smooth sections of the complex normal
bundle to smooth one-forms with values in it. Together with
`TauCeti.SmoothEmbedding.isRealCauchyRiemannOperator_normalCauchyRiemannOperator`, this is what the
Fredholm theory of smooth real Cauchy–Riemann operators on closed surfaces asks of `D_N`. -/
theorem contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator
    (hf : IsPseudoholomorphic j J f) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    ContMDiffCovariantDerivativeOn G ∞ (f.normalCauchyRiemannOperator P hn j J hdim hJ) univ := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  refine ⟨fun {ν} hν ↦ ?_⟩
  have hm : (∞ : ℕ∞ω) + 1 ≤ ∞ := by simp
  have : IsManifold 𝓘(ℝ, ℂ) (∞ + 1) S := .of_le hm
  have : IsManifold I' (∞ + 1) X := .of_le hm
  let := f.normalSpaceContMDiffVectorBundle hn hm hdim
  -- `J_N` is a smooth field of endomorphisms of the normal bundle.
  have hJN := f.contMDiff_normalComplexStructure hn J hm hdim hJ
  -- The section `ν`, read in the real normal bundle, is smooth, and so is its orthogonal lift.
  have hν' := (JN).contMDiff_section_fiberEquiv G hJN
    ((contMDiffOn_univ.1 hν).of_le le_self_add)
  set ξ : Π y, ((f.toContMDiffMap : S → X) *ᵖ (TangentSpace I')) y :=
    fun y ↦ f.normalRepresentative y hn ((JN).fiberEquiv y (ν y))
  have hξ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, V)) ∞
      (fun y ↦ TotalSpace.mk' V (E := (f.toContMDiffMap : S → X) *ᵖ (TangentSpace I')) y (ξ y)) :=
    (Bundle.Pullback.contMDiff_iff f.toContMDiffMap f.toContMDiffMap.contMDiff).2
      ⟨contMDiff_id, (f.contMDiff_normalRepresentative hn hm hdim).comp hν'⟩
  -- The linearization of `f` in the direction of the lift is smooth.
  have hL := contMDiff_normalizedManifoldCauchyRiemannLinearization f.toContMDiffMap J hf hξ
  -- By the quotient identity, `D_N ν` is the composite of the linearization with the projection to
  -- the complex normal bundle, a smooth bundle map.
  have heq (y : S) := normalCauchyRiemannOperator_eq_comp f J hn hdim hJ hf
    ((hξ y).mdifferentiableAt (by simp))
  refine fun x _ ↦ ContMDiffAt.contMDiffWithinAt ?_
  simp only [heq]
  exact (f.contMDiff_toNormalFiber J hn hdim hJ x).clm_bundle_comp (V₁ := TangentSpace 𝓘(ℝ, ℂ))
    (V₂ := (f.toContMDiffMap : S → X) *ᵖ (TangentSpace I')) (hL x)

variable (G) {J}

/-- The normal Cauchy–Riemann operator `D_N` of a pseudoholomorphic embedding on smooth sections:
the real linear map `ν ↦ D_N ν` from the smooth sections of the complex normal bundle to the smooth
`(0,1)`-forms with values in it. It does not depend on the metric
(`TauCeti.SmoothEmbedding.normalCauchyRiemannSmoothL_congr_riemannianBundle`). -/
def normalCauchyRiemannSmoothL (hf : IsPseudoholomorphic j J f) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    Cₛ^∞⟮𝓘(ℝ, ℂ); G, (JN).Fiber⟯ →ₗ[ℝ] smoothZeroOneSections G (JN).Fiber :=
  letI := f.normalSpaceFiberBundle hn hdim
  letI := f.normalSpaceVectorBundle hn hdim
  letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  IsRealCauchyRiemannOperator.smoothL
    (D := f.normalCauchyRiemannOperator P hn j J hdim hJ)
    (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P G
      (by simp) hdim hf)
    (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J hn hdim hJ hf)

/-- `TauCeti.SmoothEmbedding.normalCauchyRiemannSmoothL` is the action of the real Cauchy–Riemann
operator `TauCeti.SmoothEmbedding.normalCauchyRiemannOperator` on smooth sections. -/
theorem normalCauchyRiemannSmoothL_def (hf : IsPseudoholomorphic j J f) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    f.normalCauchyRiemannSmoothL G hn hdim hJ hf =
      IsRealCauchyRiemannOperator.smoothL
        (D := f.normalCauchyRiemannOperator P hn j J hdim hJ)
        (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P G
          (by simp) hdim hf)
        (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J hn hdim hJ hf) :=
  (rfl)

@[simp]
theorem normalCauchyRiemannSmoothL_apply (hf : IsPseudoholomorphic j J f) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    ∀ (ν : Cₛ^∞⟮𝓘(ℝ, ℂ); G, (JN).Fiber⟯) (x : S),
      (f.normalCauchyRiemannSmoothL G hn hdim hJ hf ν).val x =
        f.normalCauchyRiemannOperator P hn j J hdim hJ ν x := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  intro ν x
  rw [normalCauchyRiemannSmoothL_def]
  exact IsRealCauchyRiemannOperator.smoothL_apply _ _ ν x

/-- A smooth section `ν` of the normal bundle solves `D_N ν = 0` as an equation of smooth
`(0,1)`-forms if and only if it does so pointwise. -/
@[simp]
theorem normalCauchyRiemannSmoothL_eq_zero_iff (hf : IsPseudoholomorphic j J f) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    ∀ ν : Cₛ^∞⟮𝓘(ℝ, ℂ); G, (JN).Fiber⟯,
      f.normalCauchyRiemannSmoothL G hn hdim hJ hf ν = 0 ↔
        f.normalCauchyRiemannOperator P hn j J hdim hJ ν = 0 := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  intro ν
  rw [normalCauchyRiemannSmoothL_def]
  exact IsRealCauchyRiemannOperator.smoothL_eq_zero_iff _ _ ν

omit [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)] in
/-- **The normal operator on smooth sections does not depend on the metric.** For any two smooth
metrics `g` and `g'` on `X`, the normal Cauchy–Riemann operators on smooth sections built from
them are equal, since the operators agree on sections differentiable at a point
(`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator_congr_riemannianBundle`). -/
theorem normalCauchyRiemannSmoothL_congr_riemannianBundle
    (g g' : RiemannianBundle (fun y : X ↦ TangentSpace I' y))
    (hg : letI := g; IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y))
    (hg' : letI := g'; IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y))
    (hf : IsPseudoholomorphic j J f) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    (letI := g; letI := hg; f.normalCauchyRiemannSmoothL G hn hdim hJ hf) =
      (letI := g'; letI := hg'; f.normalCauchyRiemannSmoothL G hn hdim hJ hf) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  have hg₁ : letI := g; IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y) :=
    letI := g; letI := hg; inferInstance
  have hg'₁ : letI := g'; IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y) :=
    letI := g'; letI := hg'; inferInstance
  refine LinearMap.ext fun ν ↦ Subtype.ext (ContMDiffSection.ext fun x ↦ ?_)
  rw [(letI := g; letI := hg; normalCauchyRiemannSmoothL_apply G f hn hdim hJ hf ν x),
    (letI := g'; letI := hg'; normalCauchyRiemannSmoothL_apply G f hn hdim hJ hf ν x)]
  exact normalCauchyRiemannOperator_congr_riemannianBundle (by simp) hdim
    (.of_forall hf.isPseudoholomorphicAt) hJ g g' hg₁ hg'₁
    ((ν.contMDiff x).mdifferentiableAt (by simp))

end Smooth

end TauCeti.SmoothEmbedding
