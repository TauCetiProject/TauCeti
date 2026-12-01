/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Pullback.Comp
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ChartFamily
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic

/-!
# Pulling scalar distributions back along smooth maps of manifolds

Let `f : X → Y` be a smooth map of manifolds without boundary modelled on finite-dimensional real
inner product spaces, and let `T` be a scalar distribution on `Y`
(`TauCeti.BundleDistribution J Y ℝ (Bundle.Trivial Y ℝ)`), a continuous linear functional on the
test densities of `Y`. The **normal set** of `f` consists of the nonzero covectors `η` at points
`f x` with `η ∘ D f(x) = 0`. If no covector of the wave front set of `T`
(`TauCeti.BundleTest.waveFrontSet`) lies in the normal set of `f`, then `T` has a pullback `f^* T`
to `X` (`TauCeti.BundleDistribution.IsPullbackAdmissible`, `TauCeti.BundleDistribution.pullback`,
Hörmander I, Theorem 8.2.4 and the discussion after it), whose wave front set lies in the pullback
of that of `T`
(`TauCeti.BundleDistribution.waveFrontSet_pullback_subset`):

`WF(f^* T) ⊆ {(x, η ∘ D f(x)) | (f x, η) ∈ WF(T)}`.

## The construction

A scalar distribution is described by its readings `T_β` in the preferred charts `c_β` at the points
`β` of `Y` (`TauCeti.BundleDistribution.chartReading`), which transform like functions under the
chart transitions, and every compatible family of real chart distributions comes from a unique
scalar distribution (`TauCeti.BundleDistribution.ofChartReadings`). So `f^* T` is defined by its
readings: at `α ∈ X`, on the open set of the target of the preferred chart `c_α` that the reading
`Φ_α = c'_{f α} ∘ f ∘ c_α⁻¹` of `f` maps into the target of the preferred chart `c'_{f α}` at `f α`
(`TauCeti.pullbackChartDomain`), the reading of `f^* T` is the Euclidean pullback
`Φ_α^* T_{f α}` (`Distribution.pullback`). The derivative of `Φ_α` sends a covector `η` at `f x`
read in `c'_{f α}` to `η ∘ D f(x)` read in `c_α`
(`OpenPartialHomeomorph.adjoint_fderiv_toDual_symm_comp_mfderiv_symm`), so the hypothesis on `T`
is Hörmander's hypothesis for `Φ_α` and `T_{f α}`.

The Euclidean pullbacks of real distributions are real (`Distribution.mapCLM_conj_pullback`), and
they are compatible. For two points `α`, `β` of `X`, with chart transitions `κ = c_α ∘ c_β⁻¹` and
`κ' = c'_{f α} ∘ c'_{f β}⁻¹`, we have `κ' ∘ Φ_β = Φ_α ∘ κ` where both are defined, and

`(Φ_β^* T_{f β}) = Φ_β^* κ'^* T_{f α} = (κ' ∘ Φ_β)^* T_{f α} = (Φ_α ∘ κ)^* T_{f α}
  = κ^* (Φ_α^* T_{f α})`,

by the transformation rule of the readings of `T`, the composition of a pullback with the pullback
along a change of variables in the target (`Distribution.pullback_eq_pullback_compCLMOfSubmersion`)
and in the source (`Distribution.pullback_comp_of_surjective`), and the locality of the pullback.

## Main declarations

* `TauCeti.pullbackChartDomain`: the domain in the chart `c_α` of the reading `Φ_α` of `f`.
* `TauCeti.BundleDistribution.IsPullbackAdmissible`: the wave front set of `T` does not meet the
  normal set of `f`; it holds for every `T` when `f` is a submersion
  (`TauCeti.BundleDistribution.isPullbackAdmissible_of_surjective`), and in the charts it is
  Hörmander's condition for the readings
  (`TauCeti.BundleDistribution.IsPullbackAdmissible.chartReading`).
* `TauCeti.BundleDistribution.pullback`: the pullback `f^* T` under the wave front hypothesis.
* `TauCeti.BundleDistribution.restrictCLM_chartReading_pullback`,
  `TauCeti.BundleDistribution.eq_pullback_iff`: the readings of `f^* T` are the Euclidean pullbacks
  of the readings of `T`, and this characterizes `f^* T`.
* `TauCeti.BundleDistribution.pullback_add`, `TauCeti.BundleDistribution.pullback_smul`,
  `TauCeti.BundleDistribution.pullback_zero`, `TauCeti.BundleDistribution.pullback_neg`,
  `TauCeti.BundleDistribution.pullback_sub`: linearity in `T`.
* `TauCeti.BundleDistribution.isMicrolocallySmoothAt_pullback`,
  `TauCeti.BundleDistribution.waveFrontSet_pullback_subset`: the wave front set of `f^* T` lies in
  `{(x, η ∘ D f(x)) | (f x, η) ∈ WF(T)}`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.4 and §8.2 (the pullback of distributions on manifolds), §6.3
  (distributions on manifolds as compatible families of chart distributions).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, arXiv:1409.7662v2, Proposition 5.1.
-/

public section

noncomputable section

open Bundle Set Function TopologicalSpace Distribution ContinuousLinearMap InnerProductSpace
  MeasureTheory
open scoped Manifold ContDiff Distributions Topology

namespace TauCeti

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]

/-! ### A smooth map read in the preferred charts -/

section Chart

variable (f : C^∞⟮I, X; J, Y⟯)

/-- The open set of the points of the target of the preferred chart `c_α` at `α`
(`TauCeti.scalarDensityChart`) that `f ∘ c_α⁻¹` maps into the source of the preferred chart
`c'_{f α}` at `f α`: the domain of the reading `c'_{f α} ∘ f ∘ c_α⁻¹` of `f` in these charts. -/
def pullbackChartDomain (α : X) : Opens E :=
  ⟨(scalarDensityChart I α).target ∩
      (scalarDensityChart I α).symm ⁻¹' (f ⁻¹' (scalarDensityChart J (f α)).source),
    (scalarDensityChart I α).isOpen_inter_preimage_symm
      ((scalarDensityChart J (f α)).open_source.preimage f.contMDiff.continuous)⟩

/-- A point `w` lies in the domain of the reading of `f` when it lies in the target of `c_α` and
`f (c_α⁻¹ w)` lies in the source of `c'_{f α}`. -/
theorem mem_pullbackChartDomain {α : X} {w : E} :
    w ∈ pullbackChartDomain f α ↔ w ∈ (scalarDensityChart I α).target ∧
      f ((scalarDensityChart I α).symm w) ∈ (scalarDensityChart J (f α)).source :=
  Iff.rfl

/-- The domain of the reading of `f` lies in the target of the chart `c_α`. -/
theorem pullbackChartDomain_le (α : X) :
    pullbackChartDomain f α ≤
      ⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩ :=
  fun _ hw ↦ hw.1

/-- The chart `c_α` maps `α` into the domain of the reading of `f`. -/
theorem extChartAt_mem_pullbackChartDomain (α : X) :
    extChartAt I α α ∈ pullbackChartDomain f α := by
  have hα : α ∈ (scalarDensityChart I α).source :=
    mem_baseSetChart_source (fun x ↦ Trivial X ℝ x →L[ℝ] DensityBundle I X x) α
  rw [← coe_baseSetChart (F := ℝ →L[ℝ] ℝ) (fun x ↦ Trivial X ℝ x →L[ℝ] DensityBundle I X x) α]
  refine ⟨(scalarDensityChart I α).map_source hα, ?_⟩
  rw [mem_preimage, (scalarDensityChart I α).left_inv hα]
  exact mem_baseSetChart_source (fun y ↦ Trivial Y ℝ y →L[ℝ] DensityBundle J Y y) (f α)

/-- The reading `c'_{f α} ∘ f ∘ c_α⁻¹` of `f` is smooth on its domain. -/
theorem contDiffOn_pullbackChartDomain (α : X) :
    ContDiffOn ℝ ∞ (scalarDensityChart J (f α) ∘ f ∘ (scalarDensityChart I α).symm)
      (pullbackChartDomain f α) := by
  rw [← contMDiffOn_iff_contDiffOn]
  have hf : ContMDiffOn 𝓘(ℝ, E) J ∞ (f ∘ (scalarDensityChart I α).symm)
      (pullbackChartDomain f α) :=
    f.contMDiff.comp_contMDiffOn ((contMDiffOn_baseSetChart_symm _ α).mono fun _ hw ↦ hw.1)
  exact (contMDiffOn_baseSetChart _ (f α)).comp hf fun _ hw ↦ hw.2

/-- The reading of `f` maps its domain into the target of the chart `c'_{f α}`. -/
theorem mapsTo_pullbackChartDomain (α : X) :
    MapsTo (scalarDensityChart J (f α) ∘ f ∘ (scalarDensityChart I α).symm)
      (pullbackChartDomain f α)
      (⟨(scalarDensityChart J (f α)).target, (scalarDensityChart J (f α)).open_target⟩ :
        Opens E') :=
  fun _ hw ↦ (scalarDensityChart J (f α)).map_source hw.2

/-- At a point `x` of the source of the preferred chart `c_α`, the derivative of the reading `Φ_α`
of `f` sends a covector `η` at `f x` read in `c'_{f α}` to `η ∘ D f(x)` read in `c_α`. -/
private theorem adjoint_fderiv_pullbackChart {α x : X} (hx : x ∈ (scalarDensityChart I α).source)
    (hfx : f x ∈ (scalarDensityChart J (f α)).source) (η : TangentSpace J (f x) →L[ℝ] ℝ) :
    (fderiv ℝ (scalarDensityChart J (f α) ∘ f ∘ (scalarDensityChart I α).symm)
        (scalarDensityChart I α x)).adjoint ((toDual ℝ E').symm (η ∘L mfderiv 𝓘(ℝ, E') J
          (scalarDensityChart J (f α)).symm (scalarDensityChart J (f α) (f x)))) =
      (toDual ℝ E).symm ((η ∘L mfderiv I J f x) ∘L
        mfderiv 𝓘(ℝ, E) I (scalarDensityChart I α).symm (scalarDensityChart I α x)) :=
  OpenPartialHomeomorph.adjoint_fderiv_toDual_symm_comp_mfderiv_symm hx hfx
    ((mdifferentiable_scalarDensityChart α).symm.mdifferentiableAt
      ((scalarDensityChart I α).map_source hx))
    (f.contMDiff.mdifferentiableAt (by simp))
    ((mdifferentiable_scalarDensityChart (f α)).mdifferentiableAt hfx)
    ((mdifferentiable_scalarDensityChart (f α)).symm.mdifferentiableAt
      ((scalarDensityChart J (f α)).map_source hfx)) η

end Chart

/-! ### The pullback -/

namespace BundleDistribution

variable [T2Space Y] {T : BundleDistribution J Y ℝ (Trivial Y ℝ)} {f : C^∞⟮I, X; J, Y⟯}

variable (T f) in
/-- A scalar distribution `T` on `Y` is **admissible for the pullback** along a smooth map
`f : X → Y` when its wave front set does not meet the normal set of `f`: no covector `η` of the
wave front set of `T` at a point `f x` satisfies `η ∘ D f(x) = 0`. Then `T` pulls back along `f`
(`TauCeti.BundleDistribution.pullback`). -/
def IsPullbackAdmissible : Prop :=
  ∀ x (η : TangentSpace J (f x) →L[ℝ] ℝ),
    TotalSpace.mk (f x) η ∈ BundleTest.waveFrontSet J T → η ∘L mfderiv I J f x ≠ 0

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ X] [J.Boundaryless] in
/-- The defining property of admissibility for the pullback. -/
theorem isPullbackAdmissible_iff :
    IsPullbackAdmissible T f ↔ ∀ x (η : TangentSpace J (f x) →L[ℝ] ℝ),
      TotalSpace.mk (f x) η ∈ BundleTest.waveFrontSet J T → η ∘L mfderiv I J f x ≠ 0 :=
  Iff.rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ X] in
variable (f) in
/-- The zero distribution is admissible for the pullback along every smooth map. -/
theorem isPullbackAdmissible_zero : IsPullbackAdmissible (0 : BundleDistribution J Y ℝ _) f :=
  fun _ _ hη ↦ absurd (BundleTest.waveFrontSet_zero.subset hη) (notMem_empty _)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ X] [J.Boundaryless] in
/-- **Submersions.** If the differential of `f` is surjective everywhere, every scalar distribution
is admissible for the pullback along `f`: a nonzero covector `η` at `f x` has `η ∘ D f(x) ≠ 0`. -/
theorem isPullbackAdmissible_of_surjective (hf : ∀ x, Surjective (mfderiv I J f x))
    (T : BundleDistribution J Y ℝ (Trivial Y ℝ)) : IsPullbackAdmissible T f := fun x η hη h0 ↦
  (BundleTest.mem_waveFrontSet_iff.1 hη).1 <| ContinuousLinearMap.ext fun v ↦ by
    obtain ⟨u, rfl⟩ := hf x v
    exact congr($h0 u)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ X] [J.Boundaryless] in
/-- A sum of distributions admissible for the pullback along `f` is admissible. -/
theorem IsPullbackAdmissible.add {S : BundleDistribution J Y ℝ (Trivial Y ℝ)}
    (hS : IsPullbackAdmissible S f) (hT : IsPullbackAdmissible T f) :
    IsPullbackAdmissible (S + T) f := fun x η hη ↦
  (BundleTest.waveFrontSet_add_subset S T hη).elim (hS x η) (hT x η)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ X] [J.Boundaryless] in
/-- A real multiple of a distribution admissible for the pullback along `f` is admissible. -/
theorem IsPullbackAdmissible.smul (hT : IsPullbackAdmissible T f) (a : ℝ) :
    IsPullbackAdmissible (a • T) f := fun x η hη ↦
  hT x η (BundleTest.waveFrontSet_smul_subset a T hη)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ X] [J.Boundaryless] in
/-- The negative of a distribution admissible for the pullback along `f` is admissible. -/
theorem IsPullbackAdmissible.neg (hT : IsPullbackAdmissible T f) :
    IsPullbackAdmissible (-T) f := fun x η hη ↦
  hT x η ((BundleTest.waveFrontSet_neg T).subset hη)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ X] [J.Boundaryless] in
/-- A difference of distributions admissible for the pullback along `f` is admissible. -/
theorem IsPullbackAdmissible.sub {S : BundleDistribution J Y ℝ (Trivial Y ℝ)}
    (hS : IsPullbackAdmissible S f) (hT : IsPullbackAdmissible T f) :
    IsPullbackAdmissible (S - T) f := fun x η hη ↦
  (BundleTest.waveFrontSet_sub_subset S T hη).elim (hS x η) (hT x η)

/-- **Admissibility in the charts.** If `T` is admissible for the pullback along `f`, the reading
of `T` in the preferred chart at `f α` satisfies Hörmander's condition for the reading
`Φ_α = c'_{f α} ∘ f ∘ c_α⁻¹` of `f`. -/
theorem IsPullbackAdmissible.chartReading (hT : IsPullbackAdmissible T f) (α : X) :
    ∀ w ∈ pullbackChartDomain f α, ∀ ζ,
      ((scalarDensityChart J (f α) ∘ f ∘ (scalarDensityChart I α).symm) w, ζ) ∈
          (T.chartReading (f α)).waveFrontSet →
        (fderiv ℝ (scalarDensityChart J (f α) ∘ f ∘ (scalarDensityChart I α).symm) w).adjoint ζ ≠
          0 := by
  intro w hw ζ hζ
  set c := scalarDensityChart I α
  set c' := scalarDensityChart J (f α)
  have hxc : c.symm w ∈ c.source := c.map_target hw.1
  have hfx : f (c.symm w) ∈ c'.source := hw.2
  -- Read `ζ` as a covector `η` at `f x`, for `x = c⁻¹ w`.
  obtain ⟨η, hη⟩ :=
    ((mdifferentiable_scalarDensityChart (f α)).comp_mfderiv_symm_bijective hfx).2 (toDual ℝ E' ζ)
  have hζη : (toDual ℝ E').symm (η ∘L mfderiv 𝓘(ℝ, E') J c'.symm (c' (f (c.symm w)))) = ζ :=
    (congrArg (toDual ℝ E').symm hη).trans ((toDual ℝ E').symm_apply_apply ζ)
  have hmem : TotalSpace.mk (f (c.symm w)) η ∈ BundleTest.waveFrontSet J T := by
    have h : (c' (f (c.symm w)), (toDual ℝ E').symm (η ∘L mfderiv 𝓘(ℝ, E') J c'.symm
        (c' (f (c.symm w))))) ∈ (T.chartReading (f α)).waveFrontSet ∪
          Distribution.dsupport (T.chartReading (f α)) ×ˢ {0} := Or.inl (by rwa [hζη])
    rw [chartReading_eq_chartComponent] at h
    rcases BundleTest.mem_waveFrontSet_or_of_mem_chartComponent (T := T) (ξ := η)
      (v := ContinuousLinearMap.id ℝ ℝ) (contMDiffOn_baseSetChart _ (f α))
      (contMDiffOn_baseSetChart_symm _ (f α)) (baseSetChart_source_subset _ (f α)) hfx h with
      h | ⟨rfl, -⟩
    · exact h
    · exact absurd ((toDual ℝ E').map_eq_zero_iff.1 (hη.symm.trans
        (ContinuousLinearMap.zero_comp _))) (Distribution.mem_waveFrontSet_iff.1 hζ).2.1
  have hw' : c (c.symm w) = w := c.right_inv hw.1
  -- The derivative of `Φ_α` sends `ζ`, which reads `η`, to `η ∘ D f(x)` read in `c`.
  have key : (fderiv ℝ (c' ∘ f ∘ c.symm) w).adjoint ζ = (toDual ℝ E).symm
      ((η ∘L mfderiv I J f (c.symm w)) ∘L mfderiv 𝓘(ℝ, E) I c.symm (c (c.symm w))) :=
    calc (fderiv ℝ (c' ∘ f ∘ c.symm) w).adjoint ζ
        = (fderiv ℝ (c' ∘ f ∘ c.symm) (c (c.symm w))).adjoint ζ := by rw [hw']
      _ = (fderiv ℝ (c' ∘ f ∘ c.symm) (c (c.symm w))).adjoint ((toDual ℝ E').symm
            (η ∘L mfderiv 𝓘(ℝ, E') J c'.symm (c' (f (c.symm w))))) := by rw [hζη]
      _ = _ := adjoint_fderiv_pullbackChart f hxc hfx η
  rw [key]
  exact mt (c.toDual_symm_comp_mfderiv_symm_eq_zero_iff (contMDiffOn_baseSetChart _ α)
    (contMDiffOn_baseSetChart_symm _ α) hxc).1 (hT _ η hmem)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']

variable (T) in
/-- **Changing the chart of `Y`.** Let `g` be smooth on an open set `B` of `E`, mapping `B` into the
overlap of the preferred charts at `β'` and `α'` of `Y`, read in the chart at `β'`, and let
`κ' = c_{α'} ∘ c_{β'}⁻¹` be the chart transition. Then the pullback along `g` of the reading of `T`
at `β'` is the pullback along `κ' ∘ g` of its reading at `α'`. -/
private theorem pullback_chartReading_eq_pullback_chartReading {α' β' : Y} {B : Opens E}
    {g g' : E → E'} (hg : ContDiffOn ℝ ∞ g B)
    (hgt : MapsTo g B
      (⟨(scalarDensityChart J β').target, (scalarDensityChart J β').open_target⟩ : Opens E'))
    (hgB : MapsTo g B
      (⟨((scalarDensityChart J β').symm.trans (scalarDensityChart J α')).source,
        ((scalarDensityChart J β').symm.trans (scalarDensityChart J α')).open_source⟩ : Opens E'))
    (hg' : ContDiffOn ℝ ∞ g' B)
    (hg't : MapsTo g' B
      (⟨(scalarDensityChart J α').target, (scalarDensityChart J α').open_target⟩ : Opens E'))
    (hgg' : EqOn g' ((scalarDensityChart J β').symm.trans (scalarDensityChart J α') ∘ g) B)
    (h : ∀ x ∈ B, ∀ η, (g x, η) ∈ (T.chartReading β').waveFrontSet →
      (fderiv ℝ g x).adjoint η ≠ 0)
    (h' : ∀ x ∈ B, ∀ η, (g' x, η) ∈ (T.chartReading α').waveFrontSet →
      (fderiv ℝ g' x).adjoint η ≠ 0) :
    (T.chartReading β').pullback g hg hgt h = (T.chartReading α').pullback g' hg' hg't h' := by
  have hκ' := contDiffOn_scalarDensityChart_symm_trans_and_symm (I := J) α' β'
  have hκ's : ∀ z ∈ ((scalarDensityChart J β').symm.trans (scalarDensityChart J α')).source,
      Surjective (fderiv ℝ ((scalarDensityChart J β').symm.trans (scalarDensityChart J α')) z) :=
    fun _ hz ↦ (OpenPartialHomeomorph.isInvertible_fderiv_of_contDiffOn _ hκ'.1 hκ'.2 (by simp)
      hz).surjective
  -- On the overlap, the reading at `β'` is the pullback of the reading at `α'` along `κ'`.
  have hread : (Distribution.restrictCLM (T.chartReading β') :
      𝓓'(⟨_, ((scalarDensityChart J β').symm.trans (scalarDensityChart J α')).open_source⟩, ℂ)) =
        compCLMOfSubmersion volume volume _ hκ'.1 (mapsTo_scalarDensityChart_symm_trans _ _) hκ's
          (T.chartReading α') := by
    rw [compCLMOfSubmersion_eq_compCLMOfOpenPartialHomeomorph volume hκ'.1 hκ'.2 subset_rfl
      (hsurj := hκ's)]
    exact restrictCLM_chartReading_eq_compCLMOfOpenPartialHomeomorph T α' β' subset_rfl
  have hle : (⟨_, ((scalarDensityChart J β').symm.trans (scalarDensityChart J α')).open_source⟩ :
      Opens E') ≤ ⟨(scalarDensityChart J β').target, (scalarDensityChart J β').open_target⟩ :=
    fun _ hz ↦ hz.1
  refine (Distribution.pullback_restrictCLM hg hle hgB _).symm.trans ?_
  refine (pullback_eq_pullback_of_eq hg hgB hread _
    (adjoint_fderiv_apply_ne_zero_compCLMOfSubmersion (hg.differentiableOn (by simp)) hgB hκ'.1
      (mapsTo_scalarDensityChart_symm_trans _ _) hκ's hgg' h')).trans ?_
  exact (pullback_eq_pullback_compCLMOfSubmersion hg hgB hκ'.1
    (mapsTo_scalarDensityChart_symm_trans _ _) hκ's hg' hg't hgg' h').symm

variable (T) in
/-- The Euclidean pullbacks `Φ_α^* T_{f α}` of the readings of `T` along the readings of `f` in the
preferred charts form a compatible family. -/
private theorem isCompatibleChartFamily_pullback (hT : IsPullbackAdmissible T f) :
    IsCompatibleChartFamily I (pullbackChartDomain f) fun α ↦
      (T.chartReading (f α)).pullback _ (contDiffOn_pullbackChartDomain f α)
        (mapsTo_pullbackChartDomain f α) (hT.chartReading α) := by
  refine isCompatibleChartFamily_iff.2 fun α β B hB hBβ hBα ↦ ?_
  set c := scalarDensityChart I α
  set d := scalarDensityChart I β
  set c' := scalarDensityChart J (f α)
  set d' := scalarDensityChart J (f β)
  set κ := d.symm.trans c
  have hκ := contDiffOn_scalarDensityChart_symm_trans_and_symm (I := I) α β
  have hκs : ∀ w ∈ B, Surjective (fderiv ℝ κ w) := fun _ hw ↦
    (κ.isInvertible_fderiv_of_contDiffOn hκ.1 hκ.2 (by simp) (hB hw)).surjective
  -- On `B`, `d⁻¹ = c⁻¹ ∘ κ`.
  have hdc {w : E} (hw : w ∈ B) : c.symm (κ w) = d.symm w := c.left_inv (hB hw).2
  -- `Φ_β` maps `B` into the overlap of the charts at `f β` and `f α`. The membership is restated
  -- with the composite unfolded, since `set` displays the overlap through `d'.symm.symm`.
  have hFB : MapsTo (d' ∘ f ∘ d.symm) B
      (⟨(d'.symm.trans c').source, (d'.symm.trans c').open_source⟩ : Opens E') := fun w hw ↦ by
    have h1 : d'.symm (d' (f (d.symm w))) = f (d.symm w) := d'.left_inv (hBβ hw).2
    have h2 : f (c.symm (κ w)) ∈ c'.source := (hBα hw).2
    refine ⟨d'.map_source (hBβ hw).2, ?_⟩
    change d'.symm (d' (f (d.symm w))) ∈ c'.source
    rw [h1, ← hdc hw]
    exact h2
  -- `Φ_α ∘ κ = κ' ∘ Φ_β` on `B`, unfolding the composites to apply the inverse laws of the charts.
  have hG : EqOn ((c' ∘ f ∘ c.symm) ∘ κ) (d'.symm.trans c' ∘ (d' ∘ f ∘ d.symm)) B := fun w hw ↦ by
    have h1 : c.symm (c (d.symm w)) = d.symm w := c.left_inv (hB hw).2
    have h2 : d'.symm (d' (f (d.symm w))) = f (d.symm w) := d'.left_inv (hBβ hw).2
    change c' (f (c.symm (c (d.symm w)))) = c' (d'.symm (d' (f (d.symm w))))
    rw [h1, h2]
  have hFβ := (contDiffOn_pullbackChartDomain f β).mono hBβ
  -- `Φ_β^* T_{f β} = (Φ_α ∘ κ)^* T_{f α} = κ^* (Φ_α^* T_{f α})` on `B`.
  refine (Distribution.restrictCLM_pullback _ _ hBβ _).trans ?_
  refine (pullback_chartReading_eq_pullback_chartReading T hFβ
    ((mapsTo_pullbackChartDomain f β).mono_left hBβ) hFB
    ((contDiffOn_pullbackChartDomain f α).comp (hκ.1.mono hB) hBα)
    ((mapsTo_pullbackChartDomain f α).comp hBα) hG _
    (adjoint_fderiv_apply_ne_zero_comp_of_surjective
      ((contDiffOn_pullbackChartDomain f α).differentiableOn (by simp))
      ((hκ.1.mono hB).differentiableOn (by simp)) hBα hκs (hT.chartReading α))).trans ?_
  refine (pullback_comp_of_surjective (contDiffOn_pullbackChartDomain f α)
    (mapsTo_pullbackChartDomain f α) (hκ.1.mono hB) hBα hκs (hT.chartReading α)).trans ?_
  rw [pullback_eq_compCLMOfSubmersion _ _ hκs,
    compCLMOfSubmersion_eq_compCLMOfOpenPartialHomeomorph volume hκ.1 hκ.2 hB hBα (hsurj := hκs)]

variable [T2Space X]

variable (T f) in
/-- **The pullback of a scalar distribution along a smooth map** (Hörmander I, Theorem 8.2.4 and
§8.2). If no covector of the wave front set of `T` lies in the normal set of `f`, then `f^* T` is
the scalar distribution on `X` whose reading in the preferred chart `c_α` at each `α ∈ X` is, on
the domain `TauCeti.pullbackChartDomain f α` of the reading `Φ_α = c'_{f α} ∘ f ∘ c_α⁻¹` of `f`,
the Euclidean pullback `Φ_α^* T_{f α}` of the reading of `T` in the preferred chart `c'_{f α}` at
`f α` (`TauCeti.BundleDistribution.restrictCLM_chartReading_pullback`). -/
def pullback (hT : IsPullbackAdmissible T f) : BundleDistribution I X ℝ (Trivial X ℝ) :=
  ofChartReadings (pullbackChartDomain_le f) (extChartAt_mem_pullbackChartDomain f)
    (fun α ↦ mapCLM_conj_pullback _ _ _ (mapCLM_conj_chartReading T (f α)))
    (isCompatibleChartFamily_pullback T hT)

/-- **The readings of the pullback.** On the domain of the reading `Φ_α = c'_{f α} ∘ f ∘ c_α⁻¹` of
`f`, the reading of `f^* T` in the preferred chart at `α` is the Euclidean pullback
`Φ_α^* T_{f α}` of the reading of `T` in the preferred chart at `f α`. -/
@[simp]
theorem restrictCLM_chartReading_pullback (hT : IsPullbackAdmissible T f) (α : X) :
    (Distribution.restrictCLM ((T.pullback f hT).chartReading α) :
        𝓓'(pullbackChartDomain f α, ℂ)) =
      (T.chartReading (f α)).pullback _ (contDiffOn_pullbackChartDomain f α)
        (mapsTo_pullbackChartDomain f α) (hT.chartReading α) :=
  restrictCLM_chartReading_ofChartReadings _ _ _ _ α

/-- **The pullback is characterized by its readings**: a scalar distribution on `X` is `f^* T`
exactly when its readings are the Euclidean pullbacks `Φ_α^* T_{f α}` of the readings of `T` along
the readings `Φ_α` of `f`. -/
theorem eq_pullback_iff (hT : IsPullbackAdmissible T f)
    {S : BundleDistribution I X ℝ (Trivial X ℝ)} :
    S = T.pullback f hT ↔ ∀ α, (Distribution.restrictCLM (S.chartReading α) :
        𝓓'(pullbackChartDomain f α, ℂ)) =
      (T.chartReading (f α)).pullback _ (contDiffOn_pullbackChartDomain f α)
        (mapsTo_pullbackChartDomain f α) (hT.chartReading α) :=
  eq_ofChartReadings_iff _ _ _ _

/-! ### Linearity -/

/-- `f^*` is additive. -/
theorem pullback_add {S T : BundleDistribution J Y ℝ (Trivial Y ℝ)}
    (hS : IsPullbackAdmissible S f) (hT : IsPullbackAdmissible T f) :
    (S + T).pullback f (hS.add hT) = S.pullback f hS + T.pullback f hT := by
  refine ((eq_pullback_iff _).2 fun α ↦ ?_).symm
  refine (Eq.trans ?_ (Distribution.pullback_add _ _ (hS.chartReading α)
    (hT.chartReading α)).symm).trans
      (pullback_eq_pullback_of_eq _ _ (chartReading_add S T (f α)).symm _ _)
  rw [chartReading_add, map_add, restrictCLM_chartReading_pullback,
    restrictCLM_chartReading_pullback]

/-- `f^*` is homogeneous. -/
theorem pullback_smul (a : ℝ) (hT : IsPullbackAdmissible T f) :
    (a • T).pullback f (hT.smul a) = a • T.pullback f hT := by
  refine ((eq_pullback_iff _).2 fun α ↦ ?_).symm
  refine (Eq.trans ?_ (Distribution.pullback_smul _ _ (a : ℂ) (hT.chartReading α)).symm).trans
    (pullback_eq_pullback_of_eq _ _ (chartReading_smul a T (f α)).symm _ _)
  have h : (Distribution.restrictCLM ((a : ℂ) • (T.pullback f hT).chartReading α) :
      𝓓'(pullbackChartDomain f α, ℂ)) =
        (a : ℂ) • Distribution.restrictCLM ((T.pullback f hT).chartReading α) := by
    ext φ
    rw [Distribution.restrictCLM_apply, _root_.smul_apply,
      _root_.smul_apply, Distribution.restrictCLM_apply]
  rw [chartReading_smul, h, restrictCLM_chartReading_pullback]

/-- The pullback of the zero distribution is zero. -/
@[simp]
theorem pullback_zero : (0 : BundleDistribution J Y ℝ (Trivial Y ℝ)).pullback f
    (isPullbackAdmissible_zero f) = 0 := by
  refine ((eq_pullback_iff _).2 fun α ↦ ?_).symm
  refine (Eq.trans ?_ (Distribution.pullback_zero _ _).symm).trans
    (pullback_eq_pullback_of_eq _ _ (chartReading_zero (f α)).symm _ _)
  rw [chartReading_zero, map_zero]

/-- `f^*` commutes with negation. -/
theorem pullback_neg (hT : IsPullbackAdmissible T f) :
    (-T).pullback f hT.neg = -T.pullback f hT := by
  refine ((eq_pullback_iff _).2 fun α ↦ ?_).symm
  refine (Eq.trans ?_ (Distribution.pullback_neg _ _ fun x hx η hη ↦
    hT.chartReading α x hx η ((Distribution.waveFrontSet_neg _).subset hη)).symm).trans
    (pullback_eq_pullback_of_eq _ _ (chartReading_neg T (f α)).symm _ _)
  rw [chartReading_neg, map_neg, restrictCLM_chartReading_pullback]

/-- `f^*` commutes with subtraction. -/
theorem pullback_sub {S T : BundleDistribution J Y ℝ (Trivial Y ℝ)}
    (hS : IsPullbackAdmissible S f) (hT : IsPullbackAdmissible T f) :
    (S - T).pullback f (hS.sub hT) = S.pullback f hS - T.pullback f hT := by
  refine ((eq_pullback_iff _).2 fun α ↦ ?_).symm
  refine (Eq.trans ?_ (Distribution.pullback_sub _ _ (hS.chartReading α)
    (hT.chartReading α)).symm).trans
      (pullback_eq_pullback_of_eq _ _ (chartReading_sub S T (f α)).symm _ _)
  rw [chartReading_sub, map_sub, restrictCLM_chartReading_pullback,
    restrictCLM_chartReading_pullback]

/-! ### The wave front set of the pullback -/

/-- **The wave front set of the pullback, pointwise** (Hörmander I, Theorem 8.2.4). Let `ξ ≠ 0` be
a covector at `x ∈ X`. If `T` is microlocally smooth at every covector `η` at `f x` with
`η ∘ D f(x) = ξ`, then `f^* T` is microlocally smooth at `ξ`. -/
theorem isMicrolocallySmoothAt_pullback (hT : IsPullbackAdmissible T f) {x : X}
    {ξ : TangentSpace I x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (h : ∀ η : TangentSpace J (f x) →L[ℝ] ℝ, η ∘L mfderiv I J f x = ξ →
      BundleTest.IsMicrolocallySmoothAt T (f x) η) :
    BundleTest.IsMicrolocallySmoothAt (T.pullback f hT) x ξ := by
  have hx : x ∈ (scalarDensityChart I x).source :=
    mem_baseSetChart_source (fun x ↦ Trivial X ℝ x →L[ℝ] DensityBundle I X x) x
  have hfx : f x ∈ (scalarDensityChart J (f x)).source :=
    mem_baseSetChart_source (fun y ↦ Trivial Y ℝ y →L[ℝ] DensityBundle J Y y) (f x)
  have hcx : scalarDensityChart I x x ∈ pullbackChartDomain f x :=
    ⟨(scalarDensityChart I x).map_source hx, by
      rw [mem_preimage, (scalarDensityChart I x).left_inv hx]
      exact hfx⟩
  -- It suffices to show that the reading of `f^* T` in the chart at `x` is microlocally smooth.
  refine (BundleTest.isMicrolocallySmoothAt_iff _ (contMDiffOn_baseSetChart _ x)
    (contMDiffOn_baseSetChart_symm _ x) (baseSetChart_source_subset _ x) hx ξ).2 fun v ↦ ?_
  rw [chartComponent_eq_smul_chartReading]
  refine Distribution.IsMicrolocallySmoothAt.smul ?_ _
  rw [← Distribution.isMicrolocallySmoothAt_restrictCLM_iff (pullbackChartDomain_le f x) hcx,
    restrictCLM_chartReading_pullback]
  refine Distribution.isMicrolocallySmoothAt_pullback _ _ _ hcx
    (mt ((scalarDensityChart I x).toDual_symm_comp_mfderiv_symm_eq_zero_iff
      (contMDiffOn_baseSetChart _ x) (contMDiffOn_baseSetChart_symm _ x) hx).1 hξ) fun ζ hζ ↦ ?_
  -- The covector `ζ` reads a covector `η` at `f x`, with `η ∘ D f(x) = ξ`.
  obtain ⟨η, hη⟩ := ((mdifferentiable_scalarDensityChart (f x)).comp_mfderiv_symm_bijective
    hfx).2 (toDual ℝ E' ζ)
  have hζη : (toDual ℝ E').symm (η ∘L mfderiv 𝓘(ℝ, E') J (scalarDensityChart J (f x)).symm
      (scalarDensityChart J (f x) (f x))) = ζ :=
    (congrArg (toDual ℝ E').symm hη).trans ((toDual ℝ E').symm_apply_apply ζ)
  have hηξ : η ∘L mfderiv I J f x = ξ := by
    have key := adjoint_fderiv_pullbackChart f hx hfx η
    rw [hζη, hζ] at key
    exact ((mdifferentiable_scalarDensityChart x).comp_mfderiv_symm_bijective hx).1
      ((toDual ℝ E).symm.injective key).symm
  have hT' := (BundleTest.isMicrolocallySmoothAt_iff T (contMDiffOn_baseSetChart _ (f x))
    (contMDiffOn_baseSetChart_symm _ (f x)) (baseSetChart_source_subset _ (f x)) hfx η).1
      (h η hηξ) (.id ℝ ℝ)
  rw [← chartReading_eq_chartComponent, hζη] at hT'
  have hΦ : (scalarDensityChart J (f x) ∘ f ∘ (scalarDensityChart I x).symm)
      (scalarDensityChart I x x) = scalarDensityChart J (f x) (f x) := by
    rw [Function.comp_apply, Function.comp_apply, (scalarDensityChart I x).left_inv hx]
  rwa [hΦ]

/-- **The wave front set of the pullback** (Hörmander I, Theorem 8.2.4). Every covector `ξ` at `x`
in the wave front set of `f^* T` is `η ∘ D f(x)` for a covector `η` at `f x` in the wave front set
of `T`:

`WF(f^* T) ⊆ {(x, η ∘ D f(x)) | (f x, η) ∈ WF(T)}`. -/
theorem waveFrontSet_pullback_subset (hT : IsPullbackAdmissible T f) :
    BundleTest.waveFrontSet I (T.pullback f hT) ⊆
      {p | ∃ η : TangentSpace J (f p.proj) →L[ℝ] ℝ,
        TotalSpace.mk (f p.proj) η ∈ BundleTest.waveFrontSet J T ∧
          η ∘L mfderiv I J f p.proj = p.snd} := by
  intro p hp
  obtain ⟨hne, hns⟩ := BundleTest.mem_waveFrontSet_iff.1 hp
  by_contra hcon
  refine hns (isMicrolocallySmoothAt_pullback hT hne fun η hη ↦ ?_)
  by_contra hη'
  refine hcon ⟨η, BundleTest.mem_waveFrontSet_iff.2 ⟨fun h0 ↦ hne ?_, hη'⟩, hη⟩
  have h0' : η = 0 := h0
  rw [← hη, h0', ContinuousLinearMap.zero_comp]

end BundleDistribution

end TauCeti
