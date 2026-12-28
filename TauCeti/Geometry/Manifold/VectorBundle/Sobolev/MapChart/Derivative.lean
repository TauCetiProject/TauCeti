/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.FiberwiseChart
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Superposition
import TauCeti.Geometry.Manifold.Measure.Atlas
import TauCeti.Geometry.Manifold.Sobolev.Map.ChainRule
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.SobolevMap
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.WeakDifferential

/-!
# The derivative of a Sobolev map in a chart of the space of maps

Let `V → M` be a vector bundle over a closed manifold, with a connection, and let `Φ` be a partial
diffeomorphism from the total space of `V` to `M × N` covering the identity of `M`. Suppose that the
elements of `W^{1,p}(V)` have continuous representatives, for instance because `p` is above the
dimension of `M`, and write `ξ x` for the value at `x` of the continuous representative
`TauCeti.SobolevSection.toSection ξ`. A section `ξ` of class `W^{1,p}` with values in the source of
`Φ` gives the Sobolev map `f x = (Φ (x, ξ x)).2`, which has a weak differential `Df`. This file
constructs an element of `L^p(Hom(TM, V))` that determines `Df` and depends smoothly on `ξ`.

With the horizontal and vertical parts `H` and `P` of the connection in the chart `Φ`
(`CovariantDerivative.fiberwiseChartHorizontal`, `CovariantDerivative.fiberwiseChartVertical`),
the element is `∇ ξ - H(ξ)`. It is smooth in `ξ` because `∇` is a bounded linear operator and
`ξ ↦ H(ξ)` is a superposition operator with smooth coefficients. It is represented by the field
`x ↦ P ∘ Df x`, and `P` is invertible at each point.

## Main definitions

* `TauCeti.SobolevSection.mapChartDeriv`: the element `∇ ξ - H(ξ)`
  (`TauCeti.SobolevSection.mapChartDeriv_def`).

## Main results

* `TauCeti.SobolevSection.contDiffOn_mapChartDeriv`: it is a smooth function of `ξ`.
* `SobolevSection.represents_sobolevL_fiberwiseChartHorizontal_add_fiberwiseChartVertical_comp`:
  the formula `∇ ξ = H(ξ) + P ∘ Df` for the weak differential.
* `TauCeti.SobolevSection.represents_mapChartDeriv`: the element is represented by `P ∘ Df`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology

universe u

namespace TauCeti

namespace SobolevSection

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  (cov : CovariantDerivative 𝓘(ℝ, E) F V) [cov.ContMDiffCovariantDerivative ∞]
  {A : FiniteBundleAtlas E M F V} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The derivative of the map defined by `ξ ∈ W^{1,p}(V)` in the chart `Φ`, transported to `V`: the
element `∇ ξ - H(ξ)` of `L^p(Hom(TM, V))`, where `H` is the horizontal part of the connection in the
chart `Φ`. When the elements of `W^{1,p}(V)` have continuous representatives and the continuous
representative `toSection ξ` takes values in the source of `Φ`, it is represented by `P ∘ Df`, for
the weak differential `Df` of `x ↦ (Φ (x, toSection ξ x)).2` and the vertical part `P`
(`represents_mapChartDeriv`). -/
def mapChartDeriv
    (Φ : PartialDiffeomorph (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod J) (TotalSpace F V) (M × N) ∞)
    (ξ : SobolevSection A μ p 1) : SobolevSection A.tangentHom μ p 0 :=
  have := A.t2Space
  cov.isCovariantDerivativeOnUniv.sobolevL
      CovariantDerivative.ContMDiffCovariantDerivative.contMDiff A μ p ξ -
    A.tangentHom.sectionChartData.lowerOrderL μ p 0
      (superposition A.tangentHom (fun x v ↦ cov.fiberwiseChartHorizontal J Φ ⟨x, v⟩) ξ)

/-- The transported derivative is `∇ ξ - H(ξ)`, the covariant derivative minus the superposition
operator of the horizontal part. -/
theorem mapChartDeriv_def
    (Φ : PartialDiffeomorph (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod J) (TotalSpace F V) (M × N) ∞)
    (ξ : SobolevSection A μ p 1) :
    haveI := A.t2Space
    mapChartDeriv cov Φ ξ = cov.isCovariantDerivativeOnUniv.sobolevL
        CovariantDerivative.ContMDiffCovariantDerivative.contMDiff A μ p ξ -
      A.tangentHom.sectionChartData.lowerOrderL μ p 0
        (superposition A.tangentHom (fun x v ↦ cov.fiberwiseChartHorizontal J Φ ⟨x, v⟩) ξ) :=
  (rfl)

variable {Φ : PartialDiffeomorph (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod J) (TotalSpace F V)
  (M × N) ∞}

/-- The transported derivative `∇ ξ - H(ξ)` is a smooth function of `ξ`, on the set of elements of
`W^{1,p}(V)` whose continuous representatives take values in the source of the chart, when the
elements of `W^{1,p}(V)` have continuous representatives. -/
theorem contDiffOn_mapChartDeriv [IsManifold J ∞ N] (h : HasContinuousRepresentatives A μ p 1)
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) :
    ContDiffOn ℝ ∞ (mapChartDeriv cov Φ : SobolevSection A μ p 1 → _)
      {ξ | ∀ x, TotalSpace.mk' F x (toSection ξ x) ∈ Φ.source} :=
  have := A.t2Space
  (ContinuousLinearMap.contDiff _).contDiffOn.sub ((ContinuousLinearMap.contDiff _).comp_contDiffOn
    (contDiffOn_superposition A.tangentHom h ⊤ Φ.open_source
      (cov.contMDiffOn_fiberwiseChartHorizontal hproj)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [cov.ContMDiffCovariantDerivative ∞] in
/-- The sum of the horizontal and vertical parts depends only on the point of the total space and
on the underlying vectors. -/
private theorem horizontal_add_vertical_congr {x : M} {a b : V x} (h : a = b)
    (v : TangentSpace 𝓘(ℝ, E) x) {e : TangentSpace J (Φ (TotalSpace.mk' F x a)).2}
    {e' : TangentSpace J (Φ (TotalSpace.mk' F x b)).2} (he : (e : E') = e') :
    cov.fiberwiseChartHorizontal J Φ (TotalSpace.mk' F x a) v +
        cov.fiberwiseChartVertical J Φ (TotalSpace.mk' F x a) e =
      cov.fiberwiseChartHorizontal J Φ (TotalSpace.mk' F x b) v +
        cov.fiberwiseChartVertical J Φ (TotalSpace.mk' F x b) e' := by
  subst h
  subst he
  rfl

end SobolevSection

section Weak

namespace SobolevSection

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  (cov : CovariantDerivative 𝓘(ℝ, E) F V) [cov.ContMDiffCovariantDerivative ∞]
  {A : FiniteBundleAtlas E M F V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : PartialDiffeomorph (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod J) (TotalSpace F V)
    (M × N) ∞}

omit [cov.ContMDiffCovariantDerivative ∞] [Fact (1 ≤ p)] in
/-- For a Sobolev section `s` with values in the source of the chart, almost every point `y` of a
chart image has a section `t`, differentiable at the corresponding point of `M` with the same value
as `s`, whose reading has the weak derivative of the reading of `s` as its derivative, and with
`∇ t = H + P ∘ Df` there. -/
private theorem ae_exists_section_covariantDerivative_eq
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {s : ∀ x, V x}
    (hs : IsSobolevMap 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) p fun x ↦ TotalSpace.mk' F x (s x))
    (hsΦ : ∀ x, TotalSpace.mk' F x (s x) ∈ Φ.source)
    {Df : ∀ x, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace J (Φ (TotalSpace.mk' F x (s x))).2}
    (hDf : HasWeakMFDerivMap 𝓘(ℝ, E) J (fun x ↦ (Φ (TotalSpace.mk' F x (s x))).2) Df)
    (i : Fin A.n) {Du : E → E →L[ℝ] F}
    (hDu : HasWeakFDerivOn volume (A.image i) (A.coord i s) Du) :
    ∀ᵐ y ∂volume.restrict (A.image i : Set E), ∃ t : ∀ x, V x,
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (t x))
        ((A.chart i).symm y) ∧
      t ((A.chart i).symm y) = s ((A.chart i).symm y) ∧ fderiv ℝ (A.coord i t) y = Du y ∧
      cov t ((A.chart i).symm y) =
        cov.fiberwiseChartHorizontal J Φ ⟨(A.chart i).symm y, s ((A.chart i).symm y)⟩ +
          (cov.fiberwiseChartVertical J Φ ⟨(A.chart i).symm y, s ((A.chart i).symm y)⟩).comp
            (Df ((A.chart i).symm y)) := by
  have := A.compactSpace
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have : IsManifold (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 1 (TotalSpace F V) :=
    Bundle.TotalSpace.isManifold (IB := 𝓘(ℝ, E)) F V
  obtain ⟨Ds, hDs⟩ := hs.exists_hasWeakMFDerivMap
  have hg : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, F)) J ∞ (fun z ↦ (Φ z).2) Φ.source :=
    contMDiff_snd.comp_contMDiffOn Φ.contMDiffOn
  -- By the chain rule and uniqueness, `Df` is `d(Φ ·).2 ∘ Ds` almost everywhere.
  have hae := Manifold.ae_extend_of_ae (HasWeakMFDerivMap.ae_eq
      (hg.continuousOn.comp_continuous hs.continuous hsΦ) hDf
        (hDs.contMDiffOn_comp hs.continuous hg (by simp) Φ.open_source hsΦ))
    (IsManifold.chart_mem_maximalAtlas (A.center i)) (volume : Measure E)
  filter_upwards [ae_exists_section_mfderiv_eq A hs.continuous hDs i hDu, ae_restrict_of_ae hae,
    ae_restrict_mem (A.image i).isOpen.measurableSet] with y ⟨t, ht, htv, htD, htu⟩ hy hyi
  refine ⟨t, ht, htv, htu, ?_⟩
  have hy' := hy (by simpa only [mfld_simps] using
    (A.image_subset_target_inter_preimage_baseSet i hyi).1)
  simp only [mfld_simps] at hy'
  have hw : TotalSpace.mk' F ((A.chart i).symm y) (t ((A.chart i).symm y)) =
      TotalSpace.mk' F ((A.chart i).symm y) (s ((A.chart i).symm y)) :=
    congrArg (TotalSpace.mk' F _) htv
  have htΦ := hw ▸ hsΦ ((A.chart i).symm y)
  rw [cov.apply_eq_fiberwiseChartHorizontal_add_fiberwiseChartVertical_comp_mfderiv (by simp) hproj
    ht htΦ, hy']
  ext v
  refine horizontal_add_vertical_congr cov htv v ?_
  -- The tangent spaces of the total space at the values of `t` and `s` are both the model space
  -- `E × F` by definition, where `htD` compares the vectors.
  exact (mfderiv_comp_apply_of_eq ((A.chart i).symm y) (g := fun z ↦ (Φ z).2)
    ((hg.contMDiffAt (Φ.open_source.mem_nhds (hsΦ _))).mdifferentiableAt (by simp)) ht hw v).trans
      (congrArg _ (htD v))

/-- **The covariant derivative of a Sobolev section in a fibrewise chart.** Suppose that the
elements of `W^{1,p}(V)` have continuous representatives. If the continuous representative
`toSection ξ` of `ξ ∈ W^{1,p}(V)` has values in the source of the chart `Φ`, and `Df` is a weak
differential of the map `x ↦ (Φ (x, toSection ξ x)).2`, then `∇ ξ` is represented by
`H(ξ) + P ∘ Df`. -/
theorem represents_sobolevL_fiberwiseChartHorizontal_add_fiberwiseChartVertical_comp
    (h : HasContinuousRepresentatives A volume p 1)
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {ξ : SobolevSection A volume p 1}
    (hξ : ∀ x, TotalSpace.mk' F x (toSection ξ x) ∈ Φ.source)
    {Df : ∀ x, TangentSpace 𝓘(ℝ, E) x →L[ℝ]
      TangentSpace J (Φ (TotalSpace.mk' F x (toSection ξ x))).2}
    (hDf : HasWeakMFDerivMap 𝓘(ℝ, E) J (fun x ↦ (Φ (TotalSpace.mk' F x (toSection ξ x))).2) Df) :
    haveI := A.t2Space
    Represents (cov.isCovariantDerivativeOnUniv.sobolevL
      CovariantDerivative.ContMDiffCovariantDerivative.contMDiff A volume p ξ) fun x ↦
        cov.fiberwiseChartHorizontal J Φ ⟨x, toSection ξ x⟩ +
          (cov.fiberwiseChartVertical J Φ ⟨x, toSection ξ x⟩).comp (Df x) := by
  have := A.t2Space
  intro (i : Fin A.n)
  have hξr : ξ.Represents (toSection ξ) := chartValueL_ae_eq_coord_toSection h ξ
  have hDu := A.sectionChartData.hasWeakFDerivOn_chartValueL volume p i ξ
  have hS := cov.isCovariantDerivativeOnUniv.chartValueL_sobolevL_ae
    CovariantDerivative.ContMDiffCovariantDerivative.contMDiff A volume p ξ hDu
  have hjet := ae_exists_section_covariantDerivative_eq cov hproj
    ((isSobolevMap_mk_iff_exists_represents A).2 ⟨continuous_toSection h ξ, ξ, hξr⟩) hξ hDf i
      (hDu.congr_ae (hξr i))
  rw [FiniteBundleAtlas.image_tangentHom A i]
  filter_upwards [hS, hξr i, hjet, ae_restrict_mem (A.image i).isOpen.measurableSet]
    with y h₁ h₂ ⟨t, ht, htv, htu, hcov⟩ hy
  have hu : A.coord i (toSection ξ) y = A.coord i t y := by
    rw [A.coord_def, A.coord_def, htv]
  rw [h₁, h₂, hu, ← htu, ← (cov.isCovariantDerivativeOnUniv.mono
    (subset_univ _)).coord_tangentHom_eq_fderiv_add_chartZeroOrder hy ht,
    A.coord_tangentHom, A.coord_tangentHom, hcov]

/-- Suppose that the elements of `W^{1,p}(V)` have continuous representatives. If the continuous
representative `toSection ξ` of `ξ ∈ W^{1,p}(V)` has values in the source of the chart `Φ`, and `Df`
is a weak differential of the map `x ↦ (Φ (x, toSection ξ x)).2`, then the transported derivative is
represented by `P ∘ Df`. -/
theorem represents_mapChartDeriv (h : HasContinuousRepresentatives A volume p 1)
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {ξ : SobolevSection A volume p 1}
    (hξ : ∀ x, TotalSpace.mk' F x (toSection ξ x) ∈ Φ.source)
    {Df : ∀ x, TangentSpace 𝓘(ℝ, E) x →L[ℝ]
      TangentSpace J (Φ (TotalSpace.mk' F x (toSection ξ x))).2}
    (hDf : HasWeakMFDerivMap 𝓘(ℝ, E) J (fun x ↦ (Φ (TotalSpace.mk' F x (toSection ξ x))).2) Df) :
    (mapChartDeriv cov Φ ξ).Represents fun x ↦
      (cov.fiberwiseChartVertical J Φ ⟨x, toSection ξ x⟩).comp (Df x) := by
  have := A.t2Space
  have hH := (represents_superposition A.tangentHom h (w := ξ)
    (Φ := fun x v ↦ cov.fiberwiseChartHorizontal J Φ ⟨x, v⟩) fun x ↦
      ((cov.contMDiffOn_fiberwiseChartHorizontal hproj).contMDiffAt
        (Φ.open_source.mem_nhds (hξ x))).of_le (by simp)).lowerOrderL
  have hsum := (represents_sobolevL_fiberwiseChartHorizontal_add_fiberwiseChartVertical_comp cov h
    hproj hξ hDf).add (hH.smul (-1))
  rw [mapChartDeriv_def, sub_eq_add_neg, ← neg_one_smul ℝ
    (A.tangentHom.sectionChartData.lowerOrderL volume p 0 _)]
  convert hsum using 1
  funext x
  simp only [Pi.add_apply, neg_one_smul]
  exact (add_neg_cancel_comm _ _).symm

end SobolevSection

end Weak

end TauCeti
