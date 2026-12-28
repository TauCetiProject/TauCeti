/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.PreferredChartReading
public import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Linearization
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.Coordinates
import TauCeti.Geometry.Symplectic.JHolomorphic.InvariantGraph.Basic

/-!
# Sections whose graphs have invariant tangent planes

Let `f : S → X` be a pseudoholomorphic map from a Riemann surface to an almost complex manifold
`(X, J)`, let `N` be a real vector bundle over `S`, and let `Θ` be a smooth map from the total space
of `N` to `X` which is `f` on the zero section, such as the parametrization of a tubular
neighbourhood by the normal bundle. A section `s` of `N` defines the graph `y ↦ Θ (s y)`, a
variation of `f` whose first-order part is the field `ξ = dΘ s` along `f`, where `dΘ` is the
**vertical derivative** of `Θ` along the zero section (`TauCeti.verticalDeriv`).

If the graph is the image of a pseudoholomorphic map, for whatever complex structure on `S`, then
its tangent planes are `J`-invariant, but it does not solve the Cauchy–Riemann equation for the
complex structure of `S`. We show that `s` nevertheless solves the linearized equation in the
directions normal to `f`, to first order: if `R` is a field of linear maps `T_{f y} X → N y` which
vanishes on the tangent planes of `f`, then `R ∘ D_f ξ` is bounded by `ε` times the one-jet of
`R ξ`, where `D_f` is the linearized Cauchy–Riemann operator, wherever the one-jet of `s` is small
and the tangent plane of the graph is invariant
(`TauCeti.eventually_norm_inCoordinates_comp_linearization_le`). The bound is read in the charts of
`S` and `N` centred at a point `b`, and reduces to the estimate
`TauCeti.eventually_norm_comp_cauchyRiemannLinearization_le` for maps of normed spaces.

## Main definitions

* `TauCeti.verticalDeriv`: the vertical derivative along the zero section of a map from the total
  space of a vector bundle.

## Main results

* `TauCeti.contMDiff_verticalDeriv`: the vertical derivative sends smooth sections to smooth
  fields along `f`.
* `TauCeti.eventually_norm_inCoordinates_comp_linearization_le`: small sections whose graphs have
  invariant tangent planes almost solve the linearized equation in the normal directions.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.1.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
-/

public section

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {N : S → Type*} [TopologicalSpace (TotalSpace F N)] [∀ y, AddCommGroup (N y)]
  [∀ y, Module ℝ (N y)] [∀ y, TopologicalSpace (N y)] [FiberBundle F N] [VectorBundle ℝ F N]

/-- The **vertical derivative** at `y`, along the zero section, of a map `Θ` from the total space of
a vector bundle `N` to `X`: the restriction of the differential of `Θ` at the zero vector `0_y` to
the fibre `N y`. If `Θ` is `f` on the zero section, its values are tangent vectors of `X` at
`f y`. -/
def verticalDeriv (f : S → X) (Θ : TotalSpace F N → X) (y : S) :
    N y →L[ℝ] (f *ᵖ (TangentSpace I)) y :=
  ((mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) I Θ (zeroSection F N y)).comp
    (((TauCeti.Bundle.zeroSectionTangentEquiv (I := 𝓘(ℝ, ℂ)) (F := F) (V := N) y).symm :
      TangentSpace 𝓘(ℝ, ℂ) y × N y →L[ℝ] _).comp
      (ContinuousLinearMap.inr ℝ (TangentSpace 𝓘(ℝ, ℂ) y) (N y))) : N y →L[ℝ] E)

/-- The vertical derivative is the differential on the vertical tangent vectors `(0, v)`. -/
theorem verticalDeriv_apply (f : S → X) (Θ : TotalSpace F N → X) (y : S) (v : N y) :
    verticalDeriv (I := I) f Θ y v =
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) I Θ (zeroSection F N y)
        ((TauCeti.Bundle.zeroSectionTangentEquiv (I := 𝓘(ℝ, ℂ)) y).symm (0, v)) : E) :=
  (rfl)

variable {f : C^∞⟮𝓘(ℝ, ℂ), S; I, X⟯} {Θ : TotalSpace F N → X}

/-- Vectors of the model space over equal points define equal tangent vectors. -/
private theorem tangentBundle_mk_congr {p q : X} (h : p = q) (v : E) :
    (⟨p, v⟩ : TangentBundle I X) = ⟨q, v⟩ := by
  subst h
  rfl

variable (I f Θ) in
/-- The map `Θ` read in the chart of the total space at `0_b` and the chart of `X` at `f b`. -/
private def totalChartReading (b : S) (q : ℂ × F) : E :=
  extChartAt I (f b) (Θ ((extChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) (zeroSection F N b)).symm q))

variable (I f F N) in
/-- The points visible in the source chart, the bundle trivialization and the target chart
centred at `b`. -/
private def patch (b : S) : Set S :=
  {y | y ∈ (chartAt ℂ b).source ∧ y ∈ (trivializationAt F N b).baseSet ∧
    f y ∈ (extChartAt I (f b)).source}

omit [∀ y, Module ℝ (N y)] [VectorBundle ℝ F N] in
private theorem mem_source_extChartAt_zeroSection {b : S} {p : TotalSpace F N}
    (hp : p.proj ∈ (chartAt ℂ b).source) (hp' : p.proj ∈ (trivializationAt F N b).baseSet) :
    p ∈ (extChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) (zeroSection F N b)).source :=
  (Bundle.mem_extChartAt_source_iff _ _).2 ⟨hp', by rw [extChartAt_source]; exact hp⟩

omit [∀ y, Module ℝ (N y)] [VectorBundle ℝ F N] in
private theorem extChartAt_zeroSection_apply {b : S} {p : TotalSpace F N}
    (hp' : p.proj ∈ (trivializationAt F N b).baseSet) :
    extChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) (zeroSection F N b) p =
      (chartAt ℂ b p.proj, (trivializationAt F N b p).2) :=
  Bundle.extChartAt_apply_of_mem_baseSet _ hp'

omit [∀ y, Module ℝ (N y)] [VectorBundle ℝ F N] in
private theorem totalChartReading_apply {b : S} {p : TotalSpace F N}
    (hp : p.proj ∈ (chartAt ℂ b).source) (hp' : p.proj ∈ (trivializationAt F N b).baseSet) :
    totalChartReading I f Θ b (chartAt ℂ b p.proj, (trivializationAt F N b p).2) =
      extChartAt I (f b) (Θ p) := by
  rw [totalChartReading, ← extChartAt_zeroSection_apply hp',
    (extChartAt _ _).left_inv (mem_source_extChartAt_zeroSection hp hp')]

omit [ChartedSpace ℂ S] in
private theorem trivializationAt_zeroSection_snd {b y : S}
    (hy : y ∈ (trivializationAt F N b).baseSet) :
    (trivializationAt F N b (zeroSection F N y)).2 = 0 :=
  congrArg Prod.snd ((trivializationAt F N b).zeroSection ℝ hy)

private theorem totalChartReading_zero {b y : S} (h0 : ∀ y, Θ (zeroSection F N y) = f y)
    (hy : y ∈ patch I F N f b) :
    totalChartReading I f Θ b (chartAt ℂ b y, 0) = extChartAt I (f b) (f y) := by
  have h := totalChartReading_apply (I := I) (f := f) (Θ := Θ) (p := zeroSection F N y)
    hy.1 hy.2.1
  rwa [trivializationAt_zeroSection_snd hy.2.1, h0] at h

private theorem extChartAt_zeroSection_zeroSection {b y : S}
    (hy : y ∈ (trivializationAt F N b).baseSet) :
    extChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) (zeroSection F N b) (zeroSection F N y) =
      (chartAt ℂ b y, 0) :=
  Bundle.extChartAt_zeroSection_of_mem_baseSet b hy

omit [∀ y, Module ℝ (N y)] [VectorBundle ℝ F N] [NormedSpace ℝ F] [∀ y, AddCommGroup (N y)] in
private theorem isOpen_patch (b : S) : IsOpen (patch I F N f b) :=
  (chartAt ℂ b).open_source.inter ((trivializationAt F N b).open_baseSet.inter
    ((isOpen_extChartAt_source (I := I) (f b)).preimage f.contMDiff.continuous))

omit [∀ y, Module ℝ (N y)] [VectorBundle ℝ F N] [NormedSpace ℝ F] [∀ y, AddCommGroup (N y)] in
/-- The chart coordinate of a point of the patch is inside the image of the patch under the chart,
which is a neighbourhood. -/
private theorem eventually_symm_mem_patch {b y : S} (hy : y ∈ patch I F N f b) :
    ∀ᶠ z in 𝓝 (chartAt ℂ b y), z ∈ (chartAt ℂ b).target ∧
      (chartAt ℂ b).symm z ∈ patch I F N f b := by
  refine Filter.Eventually.and ((chartAt ℂ b).open_target.mem_nhds
    ((chartAt ℂ b).map_source hy.1)) ?_
  have hc := (chartAt ℂ b).continuousAt_symm ((chartAt ℂ b).map_source hy.1)
  refine hc.preimage_mem_nhds ((isOpen_patch b).mem_nhds ?_)
  rwa [(chartAt ℂ b).left_inv hy.1]

/-- Near a point of the zero section over the patch, the chart of the total space maps into the
chart of `X` under `Θ`. -/
private theorem eventually_mem_source (hΘ : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) I ∞ Θ)
    (h0 : ∀ y, Θ (zeroSection F N y) = f y) {b y : S} (hy : y ∈ patch I F N f b) :
    ∀ᶠ q in 𝓝 (chartAt ℂ b y, (0 : F)),
      q ∈ (extChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) (zeroSection F N b)).target ∧
        Θ ((extChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) (zeroSection F N b)).symm q) ∈
          (extChartAt I (f b)).source := by
  have hs := mem_source_extChartAt_zeroSection (p := zeroSection F N y) hy.1 hy.2.1
  have he := extChartAt_zeroSection_zeroSection (F := F) (N := N) hy.2.1
  have ht := (extChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) (zeroSection F N b)).map_source hs
  rw [he] at ht
  have hopen := isOpen_extChartAt_target (I := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) (zeroSection F N b)
  refine Filter.Eventually.and (hopen.mem_nhds ht) ?_
  have hc := (continuousOn_extChartAt_symm (I := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) (zeroSection F N b)
    _ ht).continuousAt (hopen.mem_nhds ht)
  refine (hΘ.continuous.continuousAt.comp hc).preimage_mem_nhds
    ((isOpen_extChartAt_source (I := I) (f b)).mem_nhds ?_)
  rw [Function.comp_apply, ← he, (extChartAt _ _).left_inv hs, h0]
  exact hy.2.2

/-- Along the zero section, the chart reading of `Θ` is the chart reading of `f`. -/
private theorem totalChartReading_zero_eventuallyEq {b y : S}
    (h0 : ∀ y, Θ (zeroSection F N y) = f y) (hy : y ∈ patch I F N f b) :
    (fun z ↦ totalChartReading I f Θ b (z, 0)) =ᶠ[𝓝 (chartAt ℂ b y)]
      writtenInExtChartAt 𝓘(ℝ, ℂ) I b f := by
  filter_upwards [eventually_symm_mem_patch hy] with z hz
  have h := totalChartReading_zero h0 hz.2
  rwa [(chartAt ℂ b).right_inv hz.1] at h

section Smooth

variable [IsManifold 𝓘(ℂ) ∞ S] [IsManifold I ∞ X] [ContMDiffVectorBundle ∞ F N 𝓘(ℝ, ℂ)]

/-- The vertical derivative of a smooth map `Θ` which is `f` on the zero section sends smooth
sections `s` to smooth fields `y ↦ dΘ (s y)` along `f`. -/
theorem contMDiff_verticalDeriv (hΘ : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) I ∞ Θ)
    (h0 : ∀ y, Θ (zeroSection F N y) = f y) {s : Π y, N y}
    (hs : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ fun y ↦ TotalSpace.mk' F y (s y)) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) ∞ fun y ↦
      TotalSpace.mk' E (E := (f : S → X) *ᵖ (TangentSpace I)) y
        (verticalDeriv (I := I) f Θ y (s y)) := by
  refine (Bundle.Pullback.contMDiff_iff f f.contMDiff).2 ⟨contMDiff_id, ?_⟩
  refine ((hΘ.contMDiff_tangentMap (m := ∞) (by simp)).comp
    (TauCeti.Bundle.contMDiff_zeroSectionTangentEquiv_symm_inr.comp hs)).congr fun y ↦ ?_
  exact tangentBundle_mk_congr (h0 y).symm _

private theorem contDiffAt_totalChartReading
    (hΘ : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) I ∞ Θ)
    {b : S} {q : ℂ × F}
    (hq : q ∈ (extChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) (zeroSection F N b)).target ∧
      Θ ((extChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) (zeroSection F N b)).symm q) ∈
        (extChartAt I (f b)).source) :
    ContDiffAt ℝ ∞ (totalChartReading I f Θ b) q := by
  have h1 := (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) (n := ∞)
    (zeroSection F N b)).contMDiffAt ((isOpen_extChartAt_target _).mem_nhds hq.1)
  have h2 := contMDiffAt_extChartAt' (I := I) (n := ∞) (x := f b)
    (by simpa only [extChartAt_source] using hq.2)
  exact (h2.comp q (hΘ.contMDiffAt.comp q h1)).contDiffAt

/-- In the charts at `b`, the vertical derivative of `Θ` at `y` is the derivative of the chart
reading of `Θ` in the fibre direction. -/
private theorem fderiv_totalChartReading_apply
    (hΘ : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) I ∞ Θ)
    (h0 : ∀ y, Θ (zeroSection F N y) = f y) {b y : S} (hy : y ∈ patch I F N f b) (v : N y) :
    fderiv ℝ (totalChartReading I f Θ b) (chartAt ℂ b y, 0) (0, (trivializationAt F N b ⟨y, v⟩).2) =
      (trivializationAt E (TangentSpace I) (f b)).continuousLinearMapAt ℝ (f y)
        (verticalDeriv (I := I) f Θ y v) := by
  have he := extChartAt_zeroSection_zeroSection (F := F) (N := N) hy.2.1
  have hw : writtenInExtChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) I (zeroSection F N b) Θ =
      totalChartReading I f Θ b := by
    ext q
    simp only [writtenInExtChartAt, Function.comp_apply, totalChartReading, h0]
  have hsrc : f y ∈ (chartAt H (f b)).source := by simpa only [extChartAt_source] using hy.2.2
  have h := (hΘ.mdifferentiable (by simp) (zeroSection F N y)
    ).fderiv_writtenInExtChartAt_trivializationAt_snd (x₀ := zeroSection F N b)
    (mem_source_extChartAt_zeroSection hy.1 hy.2.1) (by rw [h0, h0]; exact hsrc)
    (by
      rw [hw, he]
      exact (contDiffAt_totalChartReading hΘ
        (eventually_mem_source hΘ h0 hy).self_of_nhds).differentiableAt (by simp))
    ((TauCeti.Bundle.zeroSectionTangentEquiv (I := 𝓘(ℝ, ℂ)) y).symm (0, v))
  rw [hw, he] at h
  have h1 := TauCeti.Bundle.trivializationAt_zeroSectionTangentEquiv_symm_inr
    (I := 𝓘(ℝ, ℂ)) (b₀ := b) (⟨y, v⟩ : TotalSpace F N) ⟨hy.2.1, hy.1⟩
  rw [h0 b] at h
  refine (congrArg _ h1.symm).trans (h.trans ?_)
  refine Eq.trans ?_ (Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hsrc) _).symm
  exact congrArg (fun p ↦ (trivializationAt E (TangentSpace I) (f b) p).2)
    (tangentBundle_mk_congr (h0 y) _)

section Operator

variable {R : Π y, ((f : S → X) *ᵖ (TangentSpace I)) y →L[ℝ] N y}

variable (R) in
/-- A field of maps `T_{f y} X → N y` read in the charts at `b`. -/
private def homReading (b : S) (z : ℂ) : E →L[ℝ] F :=
  ContinuousLinearMap.inCoordinates E ((f : S → X) *ᵖ (TangentSpace I)) F N b
    ((chartAt ℂ b).symm z) b ((chartAt ℂ b).symm z) (R ((chartAt ℂ b).symm z))

omit [IsManifold 𝓘(ℂ) ∞ S] [ContMDiffVectorBundle ∞ F N 𝓘(ℝ, ℂ)] in
private theorem homReading_apply {b y : S} (hy : y ∈ patch I F N f b)
    (e : ((f : S → X) *ᵖ (TangentSpace I)) y) :
    homReading R b (chartAt ℂ b y)
        ((trivializationAt E (TangentSpace I) (f b)).continuousLinearMapAt ℝ (f y) e) =
      (trivializationAt F N b ⟨y, R y e⟩).2 := by
  have hy' : y ∈ (trivializationAt E ((f : S → X) *ᵖ (TangentSpace I)) b).baseSet := by
    change f y ∈ (trivializationAt E (TangentSpace I) (f b)).baseSet
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy.2.2
  have h1 : (trivializationAt E (TangentSpace I) (f b)).continuousLinearMapAt ℝ (f y) e =
      (trivializationAt E ((f : S → X) *ᵖ (TangentSpace I)) b).continuousLinearMapAt ℝ y e := by
    simp only [trivializationAt, FiberBundle.pullback_trivializationAt',
      Trivialization.continuousLinearMapAt_pullback]
    rfl
  rw [homReading, (chartAt ℂ b).left_inv hy.1, h1, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Trivialization.symmL_continuousLinearMapAt _ hy',
    Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hy.2.1]

/-- The reading at `b` of the section `y ↦ R y (dΘ (s y))` is a smooth family of linear maps
applied to the reading of `s`. -/
private theorem reading_comp_verticalDeriv
    (hΘ : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) I ∞ Θ) (h0 : ∀ y, Θ (zeroSection F N y) = f y)
    {b : S} {z : ℂ} (hz : z ∈ (chartAt ℂ b).target ∧ (chartAt ℂ b).symm z ∈ patch I F N f b)
    (s : Π y, N y) :
    preferredChartReading ℂ F (fun y ↦ R y (verticalDeriv (I := I) f Θ y (s y))) b z =
      ((homReading R b z).comp ((fderiv ℝ (totalChartReading I f Θ b) (z, 0)).comp
        (ContinuousLinearMap.inr ℝ ℂ F))) (preferredChartReading ℂ F s b z) := by
  obtain ⟨y, hy, rfl⟩ : ∃ y, y ∈ patch I F N f b ∧ chartAt ℂ b y = z :=
    ⟨_, hz.2, (chartAt ℂ b).right_inv hz.1⟩
  rw [preferredChartReading_chartAt ℂ F _ hy.1, preferredChartReading_chartAt ℂ F _ hy.1,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    fderiv_totalChartReading_apply hΘ h0 hy, homReading_apply hy]

/-- In the charts at `b`, the composite of `R` with the linearization in the direction of the
variation along `s` is the composite of the reading of `R` with the coordinate linearization. -/
private theorem inCoordinates_comp_linearization [I.Boundaryless]
    {J : SmoothAlmostComplexStructure I X}
    (hf : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f)
    (hΘ : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) I ∞ Θ) (h0 : ∀ y, Θ (zeroSection F N y) = f y)
    {b y : S} (hy : y ∈ patch I F N f b) {s : Π y, N y}
    (hs : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ fun y ↦ TotalSpace.mk' F y (s y)) :
    ContinuousLinearMap.inCoordinates ℂ (TangentSpace 𝓘(ℝ, ℂ)) F N b y b y
        ((R y).comp (normalizedManifoldCauchyRiemannLinearization f J
          (fun y ↦ verticalDeriv (I := I) f Θ y (s y)) y)) =
      (homReading R b (chartAt ℂ b y)).comp
        (normalizedCauchyRiemannLinearization (ContinuousLinearMap.lsmul ℝ ℂ Complex.I)
          (J.inChart (f b)) (fun z ↦ totalChartReading I f Θ b (z, 0))
          (fun z ↦ fderiv ℝ (totalChartReading I f Θ b) (z, 0)
            (0, preferredChartReading ℂ F s b z)) (chartAt ℂ b y)) := by
  have hy' : y ∈ (trivializationAt E ((f : S → X) *ᵖ (TangentSpace I)) b).baseSet := by
    change f y ∈ (trivializationAt E (TangentSpace I) (f b)).baseSet
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy.2.2
  have hev := eventually_symm_mem_patch hy
  have h0' := inCoordinates_normalizedManifoldCauchyRiemannLinearization f J
    ((contMDiff_verticalDeriv hΘ h0 hs y).mdifferentiableAt (by simp))
    (hf.isPseudoholomorphicAt y) (by simpa only [extChartAt_source] using hy.1) hy.2.2
  refine (ContinuousLinearMap.inCoordinates_comp (F := ℂ) (V := TangentSpace 𝓘(ℝ, ℂ)) (F' := E)
    (W := (f : S → X) *ᵖ (TangentSpace I)) (F'' := F) (U := N) (x₀ := b) (y₀ := b) (z₀ := b)
    (R y) _ hy').trans ?_
  have h1 : (Manifold.sectionCoord ℝ (F := E) f
      (fun y ↦ verticalDeriv (I := I) f Θ y (s y)) (f b) ∘ (extChartAt 𝓘(ℝ, ℂ) b).symm)
      =ᶠ[𝓝 (chartAt ℂ b y)] fun z ↦ fderiv ℝ (totalChartReading I f Θ b) (z, 0)
        (0, preferredChartReading ℂ F s b z) := by
    filter_upwards [hev] with z hz
    have h := fderiv_totalChartReading_apply hΘ h0 hz.2 (s ((chartAt ℂ b).symm z))
    rw [(chartAt ℂ b).right_inv hz.1] at h
    rw [preferredChartReading_apply]
    exact (Manifold.sectionCoord_apply (𝕜 := ℝ) (F := E) (f : S → X) _ (f b) _).trans h.symm
  have h2 := (totalChartReading_zero_eventuallyEq h0 hy).symm
  have h3 := h1.normalizedCauchyRiemannLinearization_eq
    (j := ContinuousLinearMap.lsmul ℝ ℂ Complex.I) (J := J.inChart (f b)) h2
  refine congrArg₂ ContinuousLinearMap.comp ?_ (h0'.trans h3)
  rw [homReading, (chartAt ℂ b).left_inv hy.1]

omit [∀ y, Module ℝ (N y)] [VectorBundle ℝ F N] [ContMDiffVectorBundle ∞ F N 𝓘(ℝ, ℂ)] in
/-- Where the graph of a section has a tangent plane invariant under `J`, its chart reading has a
tangent plane invariant under the chart reading of `J`. -/
private theorem mapsTo_range_fderiv_reading
    {J : SmoothAlmostComplexStructure I X}
    (hΘ : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) I ∞ Θ)
    {b : S} {z : ℂ} (hz : z ∈ (chartAt ℂ b).target ∧ (chartAt ℂ b).symm z ∈ patch I F N f b)
    {s : Π y, N y}
    (hs : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ fun y ↦ TotalSpace.mk' F y (s y))
    (hsz : Θ ⟨(chartAt ℂ b).symm z, s ((chartAt ℂ b).symm z)⟩ ∈ (extChartAt I (f b)).source)
    (hinv : MapsTo (J (Θ ⟨(chartAt ℂ b).symm z, s ((chartAt ℂ b).symm z)⟩))
      (range (mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ Θ ⟨y, s y⟩) ((chartAt ℂ b).symm z)))
      (range (mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ Θ ⟨y, s y⟩) ((chartAt ℂ b).symm z)))) :
    MapsTo (J.inChart (f b) (totalChartReading I f Θ b (z, preferredChartReading ℂ F s b z)))
      (range (fderiv ℝ (fun z ↦ totalChartReading I f Θ b
        (z, preferredChartReading ℂ F s b z)) z))
      (range (fderiv ℝ (fun z ↦ totalChartReading I f Θ b
        (z, preferredChartReading ℂ F s b z)) z)) := by
  set g : S → X := fun y ↦ Θ ⟨y, s y⟩
  have hg : ContMDiff 𝓘(ℝ, ℂ) I ∞ g := hΘ.comp hs
  -- The chart reading of the graph is `g`, read in the charts at `b` and `f b`.
  have hread : (fun z ↦ totalChartReading I f Θ b (z, preferredChartReading ℂ F s b z)) =ᶠ[𝓝 z]
      extChartAt I (f b) ∘ (g ∘ (extChartAt 𝓘(ℝ, ℂ) b).symm) := by
    have h := eventually_symm_mem_patch hz.2
    rw [(chartAt ℂ b).right_inv hz.1] at h
    filter_upwards [h] with w hw
    have h1 := totalChartReading_apply (I := I) (f := f) (Θ := Θ)
      (p := ⟨(chartAt ℂ b).symm w, s ((chartAt ℂ b).symm w)⟩) hw.2.1 hw.2.2.1
    rw [(chartAt ℂ b).right_inv hw.1] at h1
    rw [preferredChartReading_apply]
    exact h1
  have hzt : z ∈ (extChartAt 𝓘(ℝ, ℂ) b).target := by simpa [extChartAt] using hz.1
  have hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) b).symm z :=
    ((contMDiffOn_extChartAt_symm (n := ∞) b).contMDiffAt
      ((isOpen_extChartAt_target b).mem_nhds hzt)).mdifferentiableAt (by simp)
  have hgd := hg.mdifferentiable (by simp) ((extChartAt 𝓘(ℝ, ℂ) b).symm z)
  have hu : ContinuousAt (g ∘ (extChartAt 𝓘(ℝ, ℂ) b).symm) z :=
    hg.continuous.continuousAt.comp hφ.continuousAt
  have hrange : range (mfderiv 𝓘(ℝ, ℂ) I (g ∘ (extChartAt 𝓘(ℝ, ℂ) b).symm) z) =
      range (mfderiv 𝓘(ℝ, ℂ) I g ((extChartAt 𝓘(ℝ, ℂ) b).symm z)) := by
    have hsurj : Function.Surjective
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) b).symm z) := by
      have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, ℂ)) hzt
      rw [ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ] at h
      exact h.bijective.surjective
    rw [mfderiv_comp z hgd hφ]
    exact hsurj.range_comp _
  have hvalue := hread.self_of_nhds
  simp only at hvalue
  rw [hvalue, hread.fderiv_eq]
  rintro _ ⟨a, rfl⟩
  obtain ⟨c, hc⟩ : J (g ((extChartAt 𝓘(ℝ, ℂ) b).symm z))
      (mfderiv 𝓘(ℝ, ℂ) I (g ∘ (extChartAt 𝓘(ℝ, ℂ) b).symm) z a) ∈
        range (mfderiv 𝓘(ℝ, ℂ) I (g ∘ (extChartAt 𝓘(ℝ, ℂ) b).symm) z) := by
    rw [hrange]
    exact hinv (hrange ▸ mem_range_self a)
  exact ⟨c, J.fderiv_extChartAt_comp_apply_eq_inChart _ hu hsz hc⟩

omit [ContMDiffVectorBundle ∞ F N 𝓘(ℝ, ℂ)] in
/-- In the charts at `b`, the derivative of `f` takes values in the readings of the tangent
vectors `df v`, with `v ≠ 0` in nonzero directions. -/
private theorem exists_fderiv_reading_eq (h0 : ∀ y, Θ (zeroSection F N y) = f y)
    {b y : S} (hy : y ∈ patch I F N f b) (a : ℂ) :
    ∃ v : TangentSpace 𝓘(ℝ, ℂ) y, (v = 0 → a = 0) ∧
      fderiv ℝ (fun z ↦ totalChartReading I f Θ b (z, 0)) (chartAt ℂ b y) a =
        (trivializationAt E (TangentSpace I) (f b)).continuousLinearMapAt ℝ (f y)
          (mfderiv 𝓘(ℝ, ℂ) I f y v) := by
  have hyb : y ∈ (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) b).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy.1
  have hsrc : f y ∈ (chartAt H (f b)).source := by simpa only [extChartAt_source] using hy.2.2
  refine ⟨(trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) b).symmL ℝ y a, fun h ↦ ?_, ?_⟩
  · have := congrArg ((trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) b).continuousLinearMapAt ℝ y) h
    rwa [Trivialization.continuousLinearMapAt_symmL _ hyb, map_zero] at this
  have hread := totalChartReading_zero_eventuallyEq h0 hy
  obtain ⟨hU, -, hw, -⟩ := isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt
    (I := 𝓘(ℝ, ℂ)) (I' := I) f.contMDiff b
  have hyU : extChartAt 𝓘(ℝ, ℂ) b y ∈ (extChartAt 𝓘(ℝ, ℂ) b).target ∩
      (extChartAt 𝓘(ℝ, ℂ) b).symm ⁻¹' (f ⁻¹' (extChartAt I (f b)).source) := by
    have hys : y ∈ (extChartAt 𝓘(ℝ, ℂ) b).source := by simpa only [extChartAt_source] using hy.1
    refine ⟨(extChartAt 𝓘(ℝ, ℂ) b).map_source hys, ?_⟩
    rw [mem_preimage, (extChartAt 𝓘(ℝ, ℂ) b).left_inv hys]
    exact hy.2.2
  have h := (f.contMDiff.mdifferentiable (by simp) y
    ).fderiv_writtenInExtChartAt_trivializationAt_snd (x₀ := b)
    (by simpa only [extChartAt_source] using hy.1) hsrc
    ((hw.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp))
    ((trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) b).symmL ℝ y a)
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hyb,
    Trivialization.continuousLinearMapAt_symmL _ hyb] at h
  rw [hread.fderiv_eq]
  refine h.trans (Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hsrc) _).symm

omit [ContMDiffVectorBundle ∞ F N 𝓘(ℝ, ℂ)] in
/-- The reading of `R` annihilates the derivative of the reading of `f`. -/
private theorem homReading_comp_fderiv (h0 : ∀ y, Θ (zeroSection F N y) = f y)
    (hRf : ∀ y v, R y (mfderiv 𝓘(ℝ, ℂ) I f y v) = 0)
    {b y : S} (hy : y ∈ patch I F N f b) (a : ℂ) :
    homReading (F := F) R b (chartAt ℂ b y)
      (fderiv ℝ (fun z ↦ totalChartReading I f Θ b (z, 0)) (chartAt ℂ b y) a) = 0 := by
  obtain ⟨v, -, hv⟩ := exists_fderiv_reading_eq h0 hy a
  rw [hv]
  refine (homReading_apply hy _).trans ?_
  rw [hRf]
  exact trivializationAt_zeroSection_snd hy.2.1

omit [ContMDiffVectorBundle ∞ F N 𝓘(ℝ, ℂ)] in
/-- The chart reading of `f` satisfies the Cauchy–Riemann equation for the chart reading of `J`. -/
private theorem cauchyRiemannOperator_reading_eq_zero
    {J : SmoothAlmostComplexStructure I X}
    (hf : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f)
    (h0 : ∀ y, Θ (zeroSection F N y) = f y) {b y : S} (hy : y ∈ patch I F N f b) :
    cauchyRiemannOperator (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) (J.inChart (f b))
      (fun z ↦ totalChartReading I f Θ b (z, 0)) (chartAt ℂ b y) = 0 := by
  have hread := totalChartReading_zero_eventuallyEq h0 hy
  have hz : chartAt ℂ b y ∈ (extChartAt 𝓘(ℝ, ℂ) b).target := by
    simpa [extChartAt] using (chartAt ℂ b).map_source hy.1
  have hsymm : (extChartAt 𝓘(ℝ, ℂ) b).symm (chartAt ℂ b y) = y := (chartAt ℂ b).left_inv hy.1
  have h := (hf.isPseudoholomorphicAt ((extChartAt 𝓘(ℝ, ℂ) b).symm (chartAt ℂ b y))
    ).cauchyRiemannOperator_writtenInExtChartAt_eq_zero_of_mem hz (by rw [hsymm]; exact hy.2.2)
  rw [SmoothAlmostComplexStructure.inChart_ofComplexManifold hz] at h
  ext v
  have hv := congrArg (fun L : ℂ →L[ℝ] E ↦ L v) h
  simp only [cauchyRiemannOperator_apply, hread.fderiv_eq, hread.self_of_nhds] at hv ⊢
  exact hv

omit [ContMDiffVectorBundle ∞ F N 𝓘(ℝ, ℂ)] in
/-- The chart reading of `f` is an immersion where `f` is. -/
private theorem injective_fderiv_reading
    (h0 : ∀ y, Θ (zeroSection F N y) = f y) {b y : S} (hy : y ∈ patch I F N f b)
    (hfinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) I f y)) :
    Function.Injective
      (fderiv ℝ (fun z ↦ totalChartReading I f Θ b (z, 0)) (chartAt ℂ b y)) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
  obtain ⟨v, hv0, hv⟩ := exists_fderiv_reading_eq h0 hy a
  refine hv0 (hfinj ?_)
  have hb : f y ∈ (trivializationAt E (TangentSpace I) (f b)).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy.2.2
  refine Eq.trans ?_ (map_zero _).symm
  rw [← Trivialization.symmL_continuousLinearMapAt (R := ℝ) _ hb (mfderiv 𝓘(ℝ, ℂ) I f y v),
    ← hv, ha, map_zero]

omit [IsManifold I ∞ X] in
/-- The chart reading of a smooth section is smooth on the image of the patch. -/
private theorem contDiffAt_preferredChartReading {s : Π y, N y}
    (hs : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ fun y ↦ TotalSpace.mk' F y (s y))
    {b : S} {z : ℂ} (hz : z ∈ (chartAt ℂ b).target ∧ (chartAt ℂ b).symm z ∈ patch I F N f b) :
    ContDiffAt ℝ ∞ (preferredChartReading ℂ F s b) z :=
  (contDiffOn_trivialization_comp_chart_symm_of_contMDiff hs
    (IsManifold.chart_mem_maximalAtlas b) (trivializationAt F N b)).contDiffAt
    (((chartAt ℂ b).isOpen_inter_preimage_symm (trivializationAt F N b).open_baseSet).mem_nhds
      ⟨hz.1, hz.2.2.1⟩)

omit [IsManifold 𝓘(ℂ) ∞ S] [IsManifold I ∞ X] [ContMDiffVectorBundle ∞ F N 𝓘(ℝ, ℂ)]
  [∀ y, Module ℝ (N y)] [VectorBundle ℝ F N] in
/-- The chart of the total space at `0_b` sends the value `s y` to the chart coordinate of `y` and
the reading of `s`. -/
private theorem extChartAt_symm_reading (s : Π y, N y) {b : S} {z : ℂ}
    (hz : z ∈ (chartAt ℂ b).target ∧ (chartAt ℂ b).symm z ∈ patch I F N f b) :
    (extChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) (zeroSection F N b)).symm
        (z, preferredChartReading ℂ F s b z) =
      ⟨(chartAt ℂ b).symm z, s ((chartAt ℂ b).symm z)⟩ := by
  have hp := extChartAt_zeroSection_apply
    (p := (⟨(chartAt ℂ b).symm z, s ((chartAt ℂ b).symm z)⟩ : TotalSpace F N)) hz.2.2.1
  rw [(chartAt ℂ b).right_inv hz.1] at hp
  rw [preferredChartReading_apply, ← hp, (extChartAt _ _).left_inv
    (mem_source_extChartAt_zeroSection hz.2.1 hz.2.2.1)]

section Estimate

variable {J : SmoothAlmostComplexStructure I X}
  (hf : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f)
  (hΘ : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) I ∞ Θ) (h0 : ∀ y, Θ (zeroSection F N y) = f y)
  (hRf : ∀ y v, R y (mfderiv 𝓘(ℝ, ℂ) I f y v) = 0)

include hf h0 hRf in
omit [ContMDiffVectorBundle ∞ F N 𝓘(ℝ, ℂ)] in
/-- The reading of `R`, composed with the reading of `J`, annihilates the derivative of the reading
of `f`, whose range is `J`-invariant. -/
private theorem homReading_comp_inChart_comp_fderiv {b y : S} (hy : y ∈ patch I F N f b) :
    ((homReading (F := F) R b (chartAt ℂ b y)).comp ((2⁻¹ : ℝ) • J.inChart (f b)
        (totalChartReading I f Θ b (chartAt ℂ b y, 0)))).comp
      (fderiv ℝ (fun z ↦ totalChartReading I f Θ b (z, 0)) (chartAt ℂ b y)) = 0 := by
  ext a
  have h1 := congrArg (fun L : ℂ →L[ℝ] E ↦ L a) (cauchyRiemannOperator_reading_eq_zero hf h0 hy)
  simp only [cauchyRiemannOperator_apply, zero_apply, sub_eq_zero] at h1
  simp only [ContinuousLinearMap.comp_apply, smul_apply, zero_apply, map_smul, ← h1]
  exact smul_eq_zero_of_right _ (homReading_comp_fderiv h0 hRf hy _)

include hf hΘ h0 hRf in
/-- The estimate of `TauCeti.eventually_norm_inCoordinates_comp_linearization_le` with the one-jet
of `s` in place of the one-jet of `y ↦ R y (dΘ (s y))`. -/
private theorem eventually_norm_homReading_comp_le [I.Boundaryless] {b y₀ : S}
    (hy₀ : y₀ ∈ patch I F N f b)
    (hR : ContDiffAt ℝ ∞ (homReading (F := F) R b) (chartAt ℂ b y₀))
    (hfinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) I f y₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℂ × F × (ℂ →L[ℝ] F) in 𝓝 (chartAt ℂ b y₀, 0, 0), ∀ s : Π y, N y,
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (s y)) →
      preferredChartReading ℂ F s b q.1 = q.2.1 →
      fderiv ℝ (preferredChartReading ℂ F s b) q.1 = q.2.2 →
      MapsTo (J (Θ ⟨(chartAt ℂ b).symm q.1, s ((chartAt ℂ b).symm q.1)⟩))
        (range (mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ Θ ⟨y, s y⟩) ((chartAt ℂ b).symm q.1)))
        (range (mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ Θ ⟨y, s y⟩) ((chartAt ℂ b).symm q.1))) →
      ‖(homReading (F := F) R b q.1).comp
        (normalizedCauchyRiemannLinearization (ContinuousLinearMap.lsmul ℝ ℂ Complex.I)
          (J.inChart (f b)) (fun z ↦ totalChartReading I f Θ b (z, 0))
          (fun z ↦ fderiv ℝ (totalChartReading I f Θ b) (z, 0)
            (0, preferredChartReading ℂ F s b z)) q.1)‖ ≤
        ε * (‖preferredChartReading ℂ F s b q.1‖ +
          ‖fderiv ℝ (preferredChartReading ℂ F s b) q.1‖) := by
  set z₀ := chartAt ℂ b y₀
  set Ψ := totalChartReading I f Θ b
  have hsrc := eventually_mem_source hΘ h0 hy₀
  have hΨ : ContDiffAt ℝ ∞ Ψ (z₀, 0) := contDiffAt_totalChartReading hΘ hsrc.self_of_nhds
  have hΨ0 : Ψ (z₀, 0) = extChartAt I (f b) (f y₀) := totalChartReading_zero h0 hy₀
  have hJ : ContDiffAt ℝ ∞ (J.inChart (f b)) (Ψ (z₀, 0)) := by
    rw [hΨ0]
    exact J.contDiffAt_inChart _ ((extChartAt I (f b)).map_source hy₀.2.2)
  have hzero : Continuous fun z : ℂ ↦ (z, (0 : F)) := by fun_prop
  have hpatch := eventually_symm_mem_patch hy₀
  have hhol : ∀ᶠ z in 𝓝 z₀, cauchyRiemannOperator (ContinuousLinearMap.lsmul ℝ ℂ Complex.I)
      (J.inChart (f b)) (fun z ↦ Ψ (z, 0)) z = 0 := by
    filter_upwards [hpatch] with z hz
    have h := cauchyRiemannOperator_reading_eq_zero hf h0 hz.2
    rwa [(chartAt ℂ b).right_inv hz.1] at h
  -- The coefficient of the coordinate linearization.
  let Q : ℂ → E →L[ℝ] F := fun z ↦
    (homReading (F := F) R b z).comp ((2⁻¹ : ℝ) • J.inChart (f b) (Ψ (z, 0)))
  have hQ : ContinuousAt Q z₀ := by
    have h1 : ContinuousAt (fun z ↦ Ψ (z, 0)) z₀ :=
      hΨ.continuousAt.comp (f := fun z : ℂ ↦ (z, (0 : F))) hzero.continuousAt
    have h2 : ContinuousAt (fun z ↦ J.inChart (f b) (Ψ (z, 0))) z₀ :=
      ContinuousAt.comp (f := fun z ↦ Ψ (z, 0)) hJ.continuousAt h1
    exact hR.continuousAt.clm_comp (h2.const_smul (2⁻¹ : ℝ))
  have hQ0 : ∀ᶠ z in 𝓝 z₀, (Q z).comp (fderiv ℝ (fun z ↦ Ψ (z, 0)) z) = 0 := by
    filter_upwards [hpatch] with z hz
    have h := homReading_comp_inChart_comp_fderiv hf h0 hRf hz.2
    rwa [(chartAt ℂ b).right_inv hz.1] at h
  have hmain := eventually_norm_comp_cauchyRiemannLinearization_le
    (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) (hΨ.of_le (by simp)) (hJ.of_le (by simp))
    (injective_fderiv_reading h0 hy₀ hfinj) hhol hQ hQ0 hε
  have hfst : Tendsto (fun q : ℂ × F × (ℂ →L[ℝ] F) ↦ (q.1, q.2.1)) (𝓝 (z₀, 0, 0))
      (𝓝 (z₀, 0)) :=
    (by fun_prop : Continuous fun q : ℂ × F × (ℂ →L[ℝ] F) ↦ (q.1, q.2.1)).tendsto (z₀, 0, 0)
  filter_upwards [hmain, hfst.eventually hsrc,
    (continuous_fst.tendsto (z₀, (0 : F), (0 : ℂ →L[ℝ] F))).eventually hpatch]
    with q hq hqs hqp s hs hs0 hs1 hinv
  -- The graph of the reading passes through the chart of `X`.
  have hsz := hqs.2
  rw [← hs0, extChartAt_symm_reading s hqp] at hsz
  have h := hq _ ((contDiffAt_preferredChartReading hs hqp).of_le (by simp)) hs0 hs1
    (mapsTo_range_fderiv_reading hΘ hqp hs hsz hinv)
  refine le_of_eq_of_le (congrArg norm ?_) h
  ext a
  simp only [Q, normalizedCauchyRiemannLinearization_apply, ContinuousLinearMap.comp_apply,
    smul_apply]

include hΘ h0 in
/-- The readings at `b` of the maps `v ↦ R y (dΘ v)` are injective where these maps are. -/
private theorem injective_homReading_comp_fderiv {b y : S} (hy : y ∈ patch I F N f b)
    (hRinj : Function.Injective fun v ↦ R y (verticalDeriv (I := I) f Θ y v)) :
    Function.Injective ((homReading (F := F) R b (chartAt ℂ b y)).comp
      ((fderiv ℝ (totalChartReading I f Θ b) (chartAt ℂ b y, 0)).comp
        (ContinuousLinearMap.inr ℝ ℂ F))) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
  set v : N y := (trivializationAt F N b).symmL ℝ y u
  have huv : (trivializationAt F N b ⟨y, v⟩).2 = u := by
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hy.2.1,
      Trivialization.continuousLinearMapAt_symmL _ hy.2.1]
  have h1 : (trivializationAt F N b ⟨y, R y (verticalDeriv (I := I) f Θ y v)⟩).2 = 0 := by
    rw [← hu, ← homReading_apply hy, ← fderiv_totalChartReading_apply hΘ h0 hy, huv]
    rfl
  have h2 : R y (verticalDeriv (I := I) f Θ y v) = 0 := by
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hy.2.1] at h1
    rw [← Trivialization.symmL_continuousLinearMapAt (R := ℝ) _ hy.2.1
      (R y (verticalDeriv (I := I) f Θ y v)), h1, map_zero]
  have h3 : v = 0 := hRinj (by simp only [h2, map_zero])
  rw [← huv, h3]
  exact trivializationAt_zeroSection_snd hy.2.1

variable [∀ y, IsTopologicalAddGroup (N y)]
  [∀ y, ContinuousSMul ℝ (N y)]

/-- The reading of a smooth field of maps `T_{f y} X → N y` is smooth on the image of the patch. -/
private theorem contDiffAt_homReading
    (hR : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E →L[ℝ] F)) ∞ fun y ↦
      TotalSpace.mk' (E →L[ℝ] F) (E := fun y ↦ ((f : S → X) *ᵖ (TangentSpace I)) y →L[ℝ] N y)
        y (R y)) {b y : S} (hy : y ∈ patch I F N f b) :
    ContDiffAt ℝ ∞ (homReading (F := F) R b) (chartAt ℂ b y) := by
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : X → Type _) I :=
    TangentBundle.contMDiffVectorBundle (n := ∞)
  have : ContMDiffVectorBundle ∞ E ((f : S → X) *ᵖ (TangentSpace I)) 𝓘(ℝ, ℂ) :=
    Bundle.Pullback.contMDiffVectorBundle f.contMDiff
  let e := trivializationAt (E →L[ℝ] F)
    (fun y ↦ ((f : S → X) *ᵖ (TangentSpace I)) y →L[ℝ] N y) b
  refine (contDiffOn_trivialization_comp_chart_symm_of_contMDiff hR
    (IsManifold.chart_mem_maximalAtlas b) e).contDiffAt
    (((chartAt ℂ b).isOpen_inter_preimage_symm e.open_baseSet).mem_nhds
      ⟨(chartAt ℂ b).map_source hy.1, ?_⟩)
  rw [mem_preimage, (chartAt ℂ b).left_inv hy.1]
  refine ⟨?_, hy.2.1⟩
  change f y ∈ (trivializationAt E (TangentSpace I) (f b)).baseSet
  simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy.2.2

variable [FiniteDimensional ℝ F]

include hf hΘ h0 hRf in
/-- **Sections whose graphs have invariant tangent planes almost solve the linearized equation.**
Let `f : S → X` be an immersion at `y₀` and a pseudoholomorphic map on a Riemann surface, let `N` be
a real vector bundle over `S`, let `Θ` be a smooth map from the total space of `N` to `X` which is
`f` on the zero section, and let `R y : T_{f y} X → N y` be a smooth field of linear maps which
vanishes on the tangent planes of `f`, such that `v ↦ R y₀ (dΘ v)` is injective on the fibre over
`y₀`. For every `ε > 0`, if the one-jet of the chart reading at `b` of a smooth section `s` is close
enough to the one-jet `0` over `y₀`, and the tangent plane of `y ↦ Θ (s y)` is `J`-invariant at the
corresponding point, then there `R` applied to the linearized Cauchy–Riemann operator of `f` in the
direction `dΘ s` is bounded by `ε` times the one-jet of the section `R (dΘ s)`. -/
theorem eventually_norm_inCoordinates_comp_linearization_le [I.Boundaryless]
    (hR : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E →L[ℝ] F)) ∞ fun y ↦
      TotalSpace.mk' (E →L[ℝ] F) (E := fun y ↦ ((f : S → X) *ᵖ (TangentSpace I)) y →L[ℝ] N y)
        y (R y)) {b y₀ : S} (hb : y₀ ∈ (chartAt ℂ b).source)
    (hbN : y₀ ∈ (trivializationAt F N b).baseSet) (hfb : f y₀ ∈ (extChartAt I (f b)).source)
    (hfinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) I f y₀))
    (hRinj : Function.Injective fun v ↦ R y₀ (verticalDeriv (I := I) f Θ y₀ v))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℂ × F × (ℂ →L[ℝ] F) in 𝓝 (chartAt ℂ b y₀, 0, 0), ∀ s : Π y, N y,
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (s y)) →
      preferredChartReading ℂ F s b q.1 = q.2.1 →
      fderiv ℝ (preferredChartReading ℂ F s b) q.1 = q.2.2 →
      MapsTo (J (Θ ⟨(chartAt ℂ b).symm q.1, s ((chartAt ℂ b).symm q.1)⟩))
        (range (mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ Θ ⟨y, s y⟩) ((chartAt ℂ b).symm q.1)))
        (range (mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ Θ ⟨y, s y⟩) ((chartAt ℂ b).symm q.1))) →
      ‖ContinuousLinearMap.inCoordinates ℂ (TangentSpace 𝓘(ℝ, ℂ)) F N b ((chartAt ℂ b).symm q.1)
          b ((chartAt ℂ b).symm q.1)
          ((R ((chartAt ℂ b).symm q.1)).comp (normalizedManifoldCauchyRiemannLinearization f J
            (fun y ↦ verticalDeriv (I := I) f Θ y (s y)) ((chartAt ℂ b).symm q.1)))‖ ≤
        ε * (‖preferredChartReading ℂ F
              (fun y ↦ R y (verticalDeriv (I := I) f Θ y (s y))) b q.1‖ +
          ‖fderiv ℝ (preferredChartReading ℂ F
              (fun y ↦ R y (verticalDeriv (I := I) f Θ y (s y))) b) q.1‖) := by
  have hy₀ : y₀ ∈ patch I F N f b := ⟨hb, hbN, hfb⟩
  set z₀ := chartAt ℂ b y₀
  have hR' := contDiffAt_homReading hR hy₀
  -- The section `R (dΘ s)` is read as a family of injective linear maps applied to `s`.
  let A : ℂ → F →L[ℝ] F := fun z ↦ (homReading (F := F) R b z).comp
    ((fderiv ℝ (totalChartReading I f Θ b) (z, 0)).comp (ContinuousLinearMap.inr ℝ ℂ F))
  have hsrc := eventually_mem_source hΘ h0 hy₀
  have hA : ContDiffAt ℝ 1 A z₀ := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ (totalChartReading I f Θ b)) (z₀, 0) :=
      (contDiffAt_totalChartReading hΘ hsrc.self_of_nhds).fderiv_right (by simp)
    have h2 : ContDiffAt ℝ 1 (fun z ↦ fderiv ℝ (totalChartReading I f Θ b) (z, 0)) z₀ :=
      ContDiffAt.comp (f := fun z : ℂ ↦ (z, (0 : F))) z₀ h1 (contDiffAt_id.prodMk contDiffAt_const)
    exact (hR'.of_le (by simp)).clm_comp (h2.clm_comp contDiffAt_const)
  obtain ⟨C, hC, hCA⟩ := exists_pos_eventually_norm_add_norm_fderiv_le hA
    (injective_homReading_comp_fderiv hΘ h0 hy₀ hRinj)
  have hfst := continuous_fst.tendsto (z₀, (0 : F), (0 : ℂ →L[ℝ] F))
  filter_upwards [eventually_norm_homReading_comp_le hf hΘ h0 hRf hy₀ hR' hfinj (div_pos hε hC),
    hfst.eventually hCA, hfst.eventually (eventually_symm_mem_patch hy₀)]
    with q hq hqA hqp s hs hs0 hs1 hinv
  have hev : preferredChartReading ℂ F (fun y ↦ R y (verticalDeriv (I := I) f Θ y (s y))) b
      =ᶠ[𝓝 q.1] fun z ↦ A z (preferredChartReading ℂ F s b z) := by
    have h := eventually_symm_mem_patch hqp.2
    rw [(chartAt ℂ b).right_inv hqp.1] at h
    filter_upwards [h] with z hz using reading_comp_verticalDeriv (R := R) hΘ h0 hz s
  have hlin := inCoordinates_comp_linearization (R := R) hf hΘ h0 hqp.2 hs
  rw [(chartAt ℂ b).right_inv hqp.1] at hlin
  have h1 := hq s hs hs0 hs1 hinv
  have h2 := hqA _ ((contDiffAt_preferredChartReading hs hqp).differentiableAt (by simp))
  rw [hev.fderiv_eq, hev.self_of_nhds]
  refine (le_of_eq (congrArg norm hlin)).trans (h1.trans ?_)
  calc ε / C * _ ≤ ε / C * (C * _) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by field_simp

end Estimate

end Operator

end Smooth

end TauCeti
