/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Operator
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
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

## Main results

* `TauCeti.SmoothEmbedding.normalClass_fiberEquiv_linearizedCauchyRiemannOperator`: the normal
  class of `D_f ξ` is `D_N` of the normal class of `ξ`.
* `TauCeti.SmoothEmbedding.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator`: the normal
  Cauchy–Riemann operator of a smooth pseudoholomorphic embedding is smooth.
* `TauCeti.SmoothEmbedding.contMDiffVectorBundle_normalComplexStructure`: the complex normal bundle
  is a smooth vector bundle.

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
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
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

/-- The normal operator, written through the orthogonal lift: `D_N ν` is the normal class of the
linearization of `f` in the direction of the orthogonal lift of `ν`, read in the complex normal
bundle. -/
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
      (((JN).fiberEquiv y).symm : f.isImmersion.NormalSpace y hn →L[ℝ] (JN).Fiber y).comp
        ((f.isImmersion.normalClassL y hn).comp
          (normalizedManifoldCauchyRiemannLinearization f.toContMDiffMap J
            (fun z ↦ f.normalRepresentative z hn ((JN).fiberEquiv z (ν z))) y)) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  refine ContinuousLinearMap.ext fun v ↦ ((JN).fiberEquiv y).injective ?_
  refine (normalClass_normalizedManifoldCauchyRiemannLinearization f J hn hdim hJ
    (Eventually.of_forall hf.isPseudoholomorphicAt) hξ
    (Eventually.of_forall fun z ↦ (normalClass_normalRepresentative f z hn _).symm)
    v).symm.trans ?_
  exact (Manifold.IsImmersion.normalClassL_apply _ _ _ _).symm.trans
    (((JN).fiberEquiv y).apply_symm_apply _).symm

end Quotient

section Smooth

omit [I'.Boundaryless] [RiemannianBundle fun y : X ↦ TangentSpace I' y] in
/-- The structure `J_N` is a smooth field of endomorphisms of the normal bundle of `f`. -/
private theorem contMDiff_normalComplexStructure :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, P →L[ℝ] P)) ∞
      (fun b ↦ TotalSpace.mk' (P →L[ℝ] P)
        (E := fun b ↦ f.isImmersion.NormalSpace b hn →L[ℝ] f.isImmersion.NormalSpace b hn) b
        ((JN).toFun b)) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have hm : (∞ : ℕ∞ω) + 1 ≤ ∞ := by simp
  have : IsManifold 𝓘(ℝ, ℂ) (∞ + 1) S := by rw [show (∞ : ℕ∞ω) + 1 = ∞ by simp]; infer_instance
  exact (f.contMDiff_normalComplexStructureAt_hom_bundle (m := ∞) hn J hm hdim hJ).congr fun b ↦
    congrArg (TotalSpace.mk' _ b)
      (ContinuousLinearMap.ext fun w ↦ normalComplexStructure_apply f hn J hdim hJ b w)

omit [I'.Boundaryless] [RiemannianBundle fun y : X ↦ TangentSpace I' y] in
/-- The normal bundle of a smooth embedding whose tangent spaces are `J`-invariant, viewed with the
complex structure `J_N`, is a smooth vector bundle. -/
theorem contMDiffVectorBundle_normalComplexStructure :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    ContMDiffVectorBundle ∞ G (JN).Fiber 𝓘(ℝ, ℂ) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have hm : (∞ : ℕ∞ω) + 1 ≤ ∞ := by simp
  have : IsManifold 𝓘(ℝ, ℂ) (∞ + 1) S := by rw [show (∞ : ℕ∞ω) + 1 = ∞ by simp]; infer_instance
  have : IsManifold I' (∞ + 1) X := by rw [show (∞ : ℕ∞ω) + 1 = ∞ by simp]; infer_instance
  let := f.normalSpaceContMDiffVectorBundle hn hm hdim
  exact (JN).contMDiffVectorBundle_fiber G (f.contMDiff_normalComplexStructure J hn hdim hJ)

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
  have htop : (∞ : ℕ∞ω) + 1 = ∞ := by simp
  have hm : (∞ : ℕ∞ω) + 1 ≤ ∞ := htop.le
  have : IsManifold 𝓘(ℝ, ℂ) (∞ + 1) S := by rw [htop]; infer_instance
  have : IsManifold I' (∞ + 1) X := by rw [htop]; infer_instance
  let := f.normalSpaceContMDiffVectorBundle hn hm hdim
  -- `J_N` is a smooth field of endomorphisms of the normal bundle.
  have hJN := f.contMDiff_normalComplexStructure J hn hdim hJ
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
  -- Taking normal classes and passing to the complex normal bundle are smooth bundle maps.
  have hQ (x : S) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, V →L[ℝ] P)) ∞
      (fun y ↦ TotalSpace.mk' (V →L[ℝ] P)
        (E := fun y ↦ ((f.toContMDiffMap : S → X) *ᵖ (TangentSpace I')) y →L[ℝ]
          f.isImmersion.NormalSpace y hn) y (f.isImmersion.normalClassL y hn)) x :=
    (contMDiffAt_hom_bundle_iff (E₁ := (f.toContMDiffMap : S → X) *ᵖ (TangentSpace I'))
      (E₂ := fun y ↦ f.isImmersion.NormalSpace y hn) _ x).2 fun _ ↦
        (f.contMDiff_normalQuotientMap hn hm hdim _).congr_of_eventuallyEq
          (Eventually.of_forall fun p ↦ ((normalQuotientMap_apply f hn p).trans
            (congrArg (TotalSpace.mk' P p.proj)
              (Manifold.IsImmersion.normalClassL_apply _ _ _ _).symm)).symm)
  have hI (x : S) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, P →L[ℝ] G)) ∞
      (fun y ↦ TotalSpace.mk' (P →L[ℝ] G)
        (E := fun y ↦ f.isImmersion.NormalSpace y hn →L[ℝ] (JN).Fiber y) y
        (((JN).fiberEquiv y).symm : f.isImmersion.NormalSpace y hn →L[ℝ] (JN).Fiber y)) x :=
    (contMDiffAt_hom_bundle_iff _ x).2 fun _ ↦ (JN).contMDiff_totalSpace_fiberEquiv_symm G hJN _
  -- By the quotient identity, `D_N ν` is the composite of these maps with the linearization.
  have heq (y : S) := normalCauchyRiemannOperator_eq_comp f J hn hdim hJ hf
    ((hξ y).mdifferentiableAt (by simp))
  refine fun x _ ↦ ContMDiffAt.contMDiffWithinAt ?_
  simp only [heq]
  exact (hI x).clm_bundle_comp (V₁ := TangentSpace 𝓘(ℝ, ℂ))
    ((hQ x).clm_bundle_comp (V₁ := TangentSpace 𝓘(ℝ, ℂ))
      (V₂ := (f.toContMDiffMap : S → X) *ᵖ (TangentSpace I')) (hL x))

end Smooth

end TauCeti.SmoothEmbedding
