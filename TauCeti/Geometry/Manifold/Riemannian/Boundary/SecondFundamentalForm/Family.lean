/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Family
public import TauCeti.Geometry.Manifold.Riemannian.Section
public import TauCeti.Geometry.Manifold.Riemannian.Boundary.SecondFundamentalForm.Smooth
public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Convexity.Basic
public import TauCeti.Topology.VectorBundle.Bilinear
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Family
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Family
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.Boundary.Charts
import TauCeti.Geometry.Manifold.Boundary.Derivative
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv

/-!
# The boundary second fundamental form in a smooth metric family

A positive native smooth family of nondegenerate metrics determines a family of Riemannian
metrics with the same coefficients. The second fundamental form uses the native boundary
carrier and the Hessian of a fixed normal-coordinate function on each chart neighbourhood.

The local constructions use the joint Hessian and gradient-norm suppliers and evaluate
bilinear sections on fields along the boundary inclusion.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*.
-/

public noncomputable section

open Bundle Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

private theorem contMDiffOn_bilinearAlong_of_localFrame
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 0 F V I]
    {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
    {ι : Type*} {e : Trivialization F (π F V)} [MemTrivializationAtlas e]
    (b : Module.Basis ι ℝ F) {f : N → B} {u : Set N}
    (hf : ContMDiffOn J I 0 f u) (hu : MapsTo f u e.baseSet)
    {A : ∀ y : N, V (f y) →L[ℝ] V (f y) →L[ℝ] ℝ}
    (hA : ∀ i j, ContMDiffOn J 𝓘(ℝ) 0
      (fun y ↦ A y (e.localFrame b i (f y)) (e.localFrame b j (f y))) u) :
    ContMDiffOn J (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) 0
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun x ↦ V x →L[ℝ] V x →L[ℝ] ℝ) (f y) (A y)) u := by
  let eℝ := Trivial.trivialization B ℝ
  have : MemTrivializationAtlas eℝ := ⟨rfl⟩
  apply contMDiffOn_hom_of_localFrame (V' := fun x ↦ V x →L[ℝ] ℝ)
    (e' := e.continuousLinearMap (RingHom.id ℝ) eℝ) b hf
    (fun y hy ↦ ⟨hu hy, hu hy, mem_univ _⟩)
  intro i
  apply contMDiffOn_hom_of_localFrame (V' := Trivial B ℝ) (e' := eℝ) b hf
    (fun y hy ↦ ⟨hu hy, mem_univ _⟩)
  intro j y hy
  rw [Bundle.contMDiffWithinAt_totalSpace_iff]
  refine ⟨hf y hy, ?_⟩
  simpa [Trivial.fiberBundle_trivializationAt'] using hA i j y hy

private theorem contMDiffOn_hessianForm_family
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]
    (r : P → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {U : Set M} (hU : IsOpen U)
    (hr : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun z : P × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        z.2 ((r z.1).inner z.2)) (univ ×ˢ U))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) 2 f U) :
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
      (fun z : P × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) z.2
        (let : RiemannianBundle (TangentSpace I : M → Type _) :=
          ⟨(r z.1).toRiemannianMetric⟩
         I.hessianForm f z.2)) (univ ×ˢ U) := by
  intro z hz
  let e := trivializationAt E (TangentSpace I) z.2
  let b := Module.Basis.ofVectorSpace ℝ E
  let W := U ∩ e.baseSet
  have hW : IsOpen W := hU.inter e.open_baseSet
  have hlocal := contMDiffOn_bilinearAlong_of_localFrame (e := e) b
    (f := Prod.snd) (u := univ ×ˢ W) contMDiffOn_snd (fun _ hy ↦ hy.2.2)
    (A := fun y ↦ let : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨(r y.1).toRiemannianMetric⟩; I.hessianForm f y.2) (fun i j ↦ by
      simpa only [ModelWithCorners.hessianForm_apply] using
        contMDiffOn_hessian_family r (hr.mono (prod_mono subset_rfl inter_subset_left))
          hW (hf.mono inter_subset_left)
          ((e.contMDiffOn_localFrame_baseSet 1 b i).mono inter_subset_right)
          ((e.contMDiffOn_localFrame_baseSet 1 b j).mono inter_subset_right))
  exact (hlocal.contMDiffAt ((isOpen_univ.prod hW).mem_nhds
    ⟨mem_univ _, hz.2, FiberBundle.mem_baseSet_trivializationAt' z.2⟩)).contMDiffWithinAt

end TauCeti.Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  (g : ContMDiffNondegenerateMetricFamily (𝓡∂ (n + 1)) M IP P)
  (hpos : ∀ q : P × M, ∀ v : TangentSpace (𝓡∂ (n + 1)) q.2,
    v ≠ 0 → 0 < g q v v)

/-- The boundary carries its native smooth manifold structure. -/
local instance : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
    ((𝓡∂ (n + 1)).boundary M) := isManifold_boundary M

/-- A positive slice of the native metric family, as a native smooth Riemannian metric.
The model tangent space is finite-dimensional, supplying the bounded-unit-set condition. -/
def riemannianMetric (p : P) :
    ContMDiffRiemannianMetric (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
  ContMDiffRiemannianMetric.ofPositiveDefiniteSection (g.metric p).toContMDiffSection
    ((mem_positiveDefiniteBilinearSections _).2
    ⟨(mem_symmetricBilinearSections _).2 (by
      intro x v w
      change (g.metric p) x v w = (g.metric p) x w v
      rw [metric_apply]
      exact g.apply_comm (p, x) v w), by
      intro x v hv
      change 0 < (g.metric p) x v v
      simpa only [metric_apply] using hpos (p, x) v hv⟩)

/-- The Riemannian metric uses precisely the original family coefficients. -/
@[simp]
theorem riemannianMetric_inner (p : P) (x : M)
    (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    (g.riemannianMetric hpos p).inner x v w = g (p, x) v w := by
  change (ContMDiffRiemannianMetric.ofPositiveDefiniteSection
    (g.metric p).toContMDiffSection _).inner x v w = _
  rw [ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner]
  change (g.metric p) x v w = g (p, x) v w
  rw [metric_apply]

/-- The native Riemannian coefficients retain the family's joint smoothness. -/
theorem contMDiff_riemannianMetric_inner :
    ContMDiff (IP.prod (𝓡∂ (n + 1)))
      ((𝓡∂ (n + 1)).prod 𝓘(ℝ,
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) ∞
      (fun q : P × M ↦ TotalSpace.mk'
        (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x →L[ℝ]
          TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] ℝ) q.2
        ((g.riemannianMetric hpos q.1).inner q.2)) := by
  have hinner (p : P) (x : M) : (g.riemannianMetric hpos p).inner x = g (p, x) := by
    ext v w
    exact g.riemannianMetric_inner hpos p x v w
  simpa only [hinner] using g.contMDiff

/-- The canonical second fundamental form of the boundary for a slice of the family.
It is a bilinear form on the native tangent space of the boundary manifold. -/
def boundarySecondFundamentalForm (p : P) (q : (𝓡∂ (n + 1)).boundary M) :
    LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :=
  let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
    ⟨(g.riemannianMetric hpos p).toRiemannianMetric⟩
  TauCeti.boundarySecondFundamentalForm q

/-- The family form is the existing boundary form with precisely the slice metric installed. -/
theorem boundarySecondFundamentalForm_def (p : P) (q : (𝓡∂ (n + 1)).boundary M) :
    g.boundarySecondFundamentalForm hpos p q =
      (let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
        ⟨(g.riemannianMetric hpos p).toRiemannianMetric⟩
       TauCeti.boundarySecondFundamentalForm q) := by
  rfl

private def gradientNorm (p : P) (f : M → ℝ) (x : M) : ℝ :=
  let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
    ⟨(g.riemannianMetric hpos p).toRiemannianMetric⟩
  ‖Manifold.mgradient (𝓡∂ (n + 1)) f x‖

private theorem continuousAt_inv_gradientNorm_normal
    (p₀ : P) {α : M} {q₀ : (𝓡∂ (n + 1)).boundary M}
    (hq : (q₀ : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) α).source) :
    ContinuousAt (fun z : P × (𝓡∂ (n + 1)).boundary M ↦
      (g.gradientNorm hpos z.1
        (fun x ↦ -(chartAt (EuclideanHalfSpace (n + 1)) α x).val 0) z.2)⁻¹) (p₀, q₀) := by
  let c := chartAt (EuclideanHalfSpace (n + 1)) α
  let f : M → ℝ := fun x ↦ -(c x).val 0
  have hf : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) 1 f c.source :=
    fun x hx ↦ (contMDiffAt_neg_chartAt_normal (k := ∞) hx).of_le
      (by simp) |>.contMDiffWithinAt
  have hsq := continuousOn_norm_sq_mgradient_family
    (fun p ↦ (g.riemannianMetric hpos p).toContinuousRiemannianMetric)
    (g.contMDiff_riemannianMetric_inner hpos).continuous.continuousOn c.open_source hf
  have hΓ : Continuous (fun z : P × (𝓡∂ (n + 1)).boundary M ↦ (z.1, (z.2 : M))) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hn : ContinuousAt (fun z : P × (𝓡∂ (n + 1)).boundary M ↦
      g.gradientNorm hpos z.1 f z.2) (p₀, q₀) := by
    have hs := (hsq.continuousAt (x := (p₀, (q₀ : M))) ((isOpen_univ.prod c.open_source).mem_nhds
      ⟨mem_univ _, hq⟩)).comp_of_eq (hΓ.continuousAt (x := (p₀, q₀))) rfl
    refine (Real.continuous_sqrt.continuousAt.comp_of_eq hs rfl).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ ?_)
    let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
      ⟨(g.riemannianMetric hpos z.1).toRiemannianMetric⟩
    change ‖Manifold.mgradient (𝓡∂ (n + 1)) f (z.2 : M)‖ =
      Real.sqrt (‖Manifold.mgradient (𝓡∂ (n + 1)) f (z.2 : M)‖ ^ 2)
    exact (Real.sqrt_sq (norm_nonneg (Manifold.mgradient (𝓡∂ (n + 1)) f (z.2 : M)))).symm
  apply hn.inv₀
  let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
    ⟨(g.riemannianMetric hpos p₀).toRiemannianMetric⟩
  exact norm_ne_zero_iff.mpr (TauCeti.mgradient_neg_chartAt_normal_ne_zero q₀.property hq)

variable [IsManifold IP 1 P]

private theorem continuousAt_boundarySecondFundamentalForm_apply
    {U W : (q : (𝓡∂ (n + 1)).boundary M) →
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q}
    (p₀ : P) {q₀ : (𝓡∂ (n + 1)).boundary M}
    (hU : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent 0 (T% U) q₀)
    (hW : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent 0 (T% W) q₀) :
    ContinuousAt (fun z : P × (𝓡∂ (n + 1)).boundary M ↦
      g.boundarySecondFundamentalForm hpos z.1 z.2 (U z.2) (W z.2)) (p₀, q₀) := by
  let c := chartAt (EuclideanHalfSpace (n + 1)) (q₀ : M)
  let f : M → ℝ := fun x ↦ -(c x).val 0
  have hf : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) 2 f c.source :=
    fun x hx ↦ (contMDiffAt_neg_chartAt_normal (k := ∞) hx).of_le
      (by simp) |>.contMDiffWithinAt
  have hι := (isSmoothEmbedding_subtypeVal_boundary (n := n) (k := ∞) M).contMDiff
  have hΓ : ContMDiff (IP.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (IP.prod (𝓡∂ (n + 1))) 0
      (fun z : P × (𝓡∂ (n + 1)).boundary M ↦ (z.1, (z.2 : M))) :=
    contMDiff_fst.prodMk ((hι.of_le (by simp)).comp contMDiff_snd)
  have hH := (contMDiffOn_hessianForm_family (g.riemannianMetric hpos) c.open_source
    ((g.contMDiff_riemannianMetric_inner hpos).of_le (by simp)).contMDiffOn hf).contMDiffAt
    (x := (p₀, (q₀ : M)))
    ((isOpen_univ.prod c.open_source).mem_nhds ⟨mem_univ _, mem_chart_source _ _⟩)
  have hSnd : ContMDiffAt (IP.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 0 Prod.snd (p₀, q₀) := contMDiff_snd.contMDiffAt
  have hDU := ((hι q₀).mfderiv_apply_sectionAlong hU (by simp)).comp (p₀, q₀) hSnd
  have hDW := ((hι q₀).mfderiv_apply_sectionAlong hW (by simp)).comp (p₀, q₀) hSnd
  have hHWithin := (hH.comp (p₀, q₀) hΓ.contMDiffAt).contMDiffWithinAt (s := univ)
  have hpair := hHWithin.clm_bundle_apply₂_trivial
    hDU.contMDiffWithinAt hDW.contMDiffWithinAt
  have hpairAt := (contMDiffWithinAt_univ.mp hpair).continuousAt
  have hN := g.continuousAt_inv_gradientNorm_normal hpos p₀
    (mem_chart_source _ (q₀ : M))
  refine (hN.mul hpairAt).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_subtypeVal.comp continuous_snd).continuousAt.preimage_mem_nhds
    (c.open_source.mem_nhds (mem_chart_source _ (q₀ : M)))] with z hz
  let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
    ⟨(g.riemannianMetric hpos z.1).toRiemannianMetric⟩
  simpa only [boundarySecondFundamentalForm_def, gradientNorm, ModelWithCorners.hessianForm_apply,
    Pi.mul_apply, f]
    using (TauCeti.boundarySecondFundamentalForm_apply_of_mem_chart_source hz (U z.2) (W z.2))

/-- The canonical boundary second fundamental form is jointly continuous in the parameter
and boundary point, in the native bundle of continuous bilinear forms on `T∂M`. -/
theorem continuous_boundarySecondFundamentalForm :
    Continuous (fun z : P × (𝓡∂ (n + 1)).boundary M ↦ TotalSpace.mk'
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (E := fun q : (𝓡∂ (n + 1)).boundary M ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q →L[ℝ] ℝ) z.2
      (g.boundarySecondFundamentalForm hpos z.1 z.2).toContinuousBilinearMap) := by
  apply continuous_iff_continuousAt.2
  intro z₀
  let e := trivializationAt (EuclideanSpace ℝ (Fin n))
    (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) z₀.2
  let b := Module.Basis.ofVectorSpace ℝ (EuclideanSpace ℝ (Fin n))
  have hframe (i) {q} (hq : q ∈ e.baseSet) :
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent 0 (T% (e.localFrame b i)) q :=
    (e.contMDiffOn_localFrame_baseSet 0 b i).contMDiffAt (e.open_baseSet.mem_nhds hq)
  have hpair (i j) : ContinuousOn (fun z : P × (𝓡∂ (n + 1)).boundary M ↦
      g.boundarySecondFundamentalForm hpos z.1 z.2
        (e.localFrame b i z.2) (e.localFrame b j z.2)) (univ ×ˢ e.baseSet) :=
    fun z hz ↦ (g.continuousAt_boundarySecondFundamentalForm_apply hpos z.1
      (hframe i hz.2) (hframe j hz.2)).continuousWithinAt
  have hsection := contMDiffOn_bilinearAlong_of_localFrame (e := e) b
    (J := IP.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
    (f := Prod.snd) (u := univ ×ˢ e.baseSet) contMDiffOn_snd (fun _ hz ↦ hz.2)
    (A := fun z ↦ (g.boundarySecondFundamentalForm hpos z.1 z.2).toContinuousBilinearMap)
    (fun i j ↦ by simpa only [LinearMap.toContinuousBilinearMap_apply] using
      contMDiffOn_zero_iff.2 (hpair i j))
  exact (hsection.contMDiffAt ((isOpen_univ.prod e.open_baseSet).mem_nhds
    ⟨mem_univ _, FiberBundle.mem_baseSet_trivializationAt' z₀.2⟩)).continuousAt

/-- Strict convexity is an open condition jointly in the smooth metric parameter and the
boundary point. The predicate is the existing strict-convexity predicate of the slice metric. -/
theorem isOpen_setOf_isStrictlyConvexAt :
    IsOpen {z : P × (𝓡∂ (n + 1)).boundary M |
      let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
        ⟨(g.riemannianMetric hpos z.1).toRiemannianMetric⟩
      TauCeti.IsStrictlyConvexAt z.2} := by
  have h := TauCeti.isOpen_setOf_forall_bilinear_bundle_apply_self_pos.preimage
    (g.continuous_boundarySecondFundamentalForm hpos)
  convert h using 1
  ext z
  let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
    ⟨(g.riemannianMetric hpos z.1).toRiemannianMetric⟩
  simp only [mem_preimage, mem_ofPred_eq, TauCeti.isStrictlyConvexAt_iff,
    LinearMap.toContinuousBilinearMap_apply, boundarySecondFundamentalForm_def]

/-- Strict convexity on a compact subset of the boundary is an open condition on the
smooth metric parameter. No compactness or separation assumption is needed on the parameter. -/
theorem _root_.IsCompact.isOpen_setOf_metricFamily_isStrictlyConvexOn
    {K : Set ((𝓡∂ (n + 1)).boundary M)} (hK : IsCompact K) :
    IsOpen {p : P |
      let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
        ⟨(g.riemannianMetric hpos p).toRiemannianMetric⟩
      TauCeti.IsStrictlyConvexOn K} := by
  have h := hK.isOpen_setOf_forall_mem_forall_bilinear_apply_self_pos
    (fun p q ↦ (g.boundarySecondFundamentalForm hpos p q).toContinuousBilinearMap)
    (g.continuous_boundarySecondFundamentalForm hpos)
  convert h using 1
  ext p
  let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
    ⟨(g.riemannianMetric hpos p).toRiemannianMetric⟩
  simp only [mem_ofPred_eq, TauCeti.isStrictlyConvexOn_iff, TauCeti.isStrictlyConvexAt_iff,
    LinearMap.toContinuousBilinearMap_apply, boundarySecondFundamentalForm_def]

/-- A compact boundary that is strictly convex for one metric slice stays strictly convex
for all nearby parameters of a positive smooth native metric family. -/
theorem eventually_isStrictlyConvexBoundary
    [CompactSpace ((𝓡∂ (n + 1)).boundary M)] {p₀ : P}
    (hp₀ : let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
        ⟨(g.riemannianMetric hpos p₀).toRiemannianMetric⟩
      TauCeti.IsStrictlyConvexBoundary n M) :
    ∀ᶠ p in nhds p₀,
      let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
        ⟨(g.riemannianMetric hpos p).toRiemannianMetric⟩
      TauCeti.IsStrictlyConvexBoundary n M := by
  have hopen := IsCompact.isOpen_setOf_metricFamily_isStrictlyConvexOn g hpos
    (isCompact_univ : IsCompact (univ : Set ((𝓡∂ (n + 1)).boundary M)))
  rw [Filter.eventually_iff]
  simpa only [mem_ofPred_eq, TauCeti.isStrictlyConvexOn_univ_iff] using hopen.mem_nhds
    (by simpa only [mem_ofPred_eq, TauCeti.isStrictlyConvexOn_univ_iff] using hp₀)

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily
