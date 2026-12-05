/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.FirstOrder
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.SectionChartData.FiberMap
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# First-order operators with smooth zeroth-order term on higher-order Sobolev sections

Let `V → M` be a smooth real vector bundle with finite-dimensional model fibre `F` and a finite
bundle atlas `A`, over a manifold modelled on a finite-dimensional real inner product space `E`.
Let `D` be an operator from sections of `V` to `V`-valued one-forms with leading part
`L : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F` and zeroth-order terms `Zᵢ = A.chartZeroOrder D i`, smooth near
the chart images and compatible with the change of charts, as in
`TauCeti.FiniteBundleAtlas.firstOrderSobolevL`. The formula `L (d uᵢ) + Zᵢ uᵢ` then realizes `D` as
a bounded operator

`W^{k+1,p}(V) → W^{k,p}(T*M ⊗ V)`

for every natural number `k` and every `1 ≤ p ≤ ∞`
(`TauCeti.FiniteBundleAtlas.firstOrderSobolevSuccL`). The case `k = 0` is the realization
`TauCeti.FiniteBundleAtlas.firstOrderSobolevL`
(`TauCeti.FiniteBundleAtlas.firstOrderSobolevSuccL_zero`).

The components of the weak derivative of the chart data `uᵢ` of a section of order `k + 1` are
Sobolev functions of order `k` (`TauCeti.SectionChartData.chartDerivDataL`), on which `L` acts by a
constant matrix (`TauCeti.SectionChartData.fiberMap`). Multiplication by the smooth zeroth-order
term is bounded on order-`k` Sobolev functions (`TauCeti.FiniteBundleAtlas.zeroOrderL`). The chart
data obtained in this way are, almost everywhere, those of the order-one realization of the same
section, so they are the chart data of a one-form.

## Main definitions

* `TauCeti.FiniteBundleAtlas.firstOrderSobolevSuccL`: the bounded realization of
  `L (d uᵢ) + Zᵢ uᵢ` from `W^{k+1,p}` sections to `W^{k,p}` one-forms.

## Main results

* `TauCeti.FiniteBundleAtlas.chartValueL_firstOrderSobolevSuccL_ae`: in chart `i` the realization
  is `L (Duᵢ) + Zᵢ uᵢ`, for any weak derivative `Duᵢ` of the chart data `uᵢ`.
* `TauCeti.FiniteBundleAtlas.restrictL_firstOrderSobolevSuccL_apply`: its order-`k` components in
  chart `i` are those of `L` applied to the components of the weak derivative of `uᵢ`, plus those of
  the zeroth-order term.
* `TauCeti.FiniteBundleAtlas.firstOrderSobolevSuccL_zero`: at `k = 0` it is
  `TauCeti.FiniteBundleAtlas.firstOrderSobolevL`.
* `TauCeti.FiniteBundleAtlas.lowerOrdersL_firstOrderSobolevSuccL_add`,
  `TauCeti.FiniteBundleAtlas.lowerOrderL_firstOrderSobolevSuccL`: the realizations at different
  orders commute with forgetting weak derivatives.
* `TauCeti.FiniteBundleAtlas.chartValueL_firstOrderSobolevSuccL_ofContMDiffSection_ae`,
  `TauCeti.FiniteBundleAtlas.firstOrderSobolevSuccL_ofContMDiffSection`: on `C^{k+1}` sections the
  realization is `D`.

## References

* E. Hebey, *Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities*, Courant Lecture
  Notes **5**, AMS, 1999, Chapter 2 (Sobolev spaces of sections of a compact manifold described in
  charts).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set
open scoped Manifold ContDiff ENNReal

universe u

namespace TauCeti

namespace FiniteBundleAtlas

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (A : FiniteBundleAtlas E M F V) (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x}
  (L : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F)
  (hZ : ∀ i, ContDiffOn ℝ ∞ (A.chartZeroOrder D i)
    ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet))
  (hL : ∀ ⦃i i' : Fin A.n⦄ ⦃y : E⦄, y ∈ A.overlap i i' → ∀ X : E →L[ℝ] F,
    L (((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) : F →L[ℝ] F).comp
        (X.comp (fderiv ℝ (A.transition i i') y))) =
      ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) : F →L[ℝ] F).comp
        ((L X).comp (fderiv ℝ (A.transition i i') y)))
  (hZ' : ∀ ⦃i i' : Fin A.n⦄ ⦃y : E⦄, y ∈ A.overlap i i' → ∀ v : F,
    L (fderiv ℝ (fun z ↦ (A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm z) v) y) +
      A.chartZeroOrder D i' y ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) v) =
    ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) : F →L[ℝ] F).comp
      ((A.chartZeroOrder D i (A.transition i i' y) v).comp (fderiv ℝ (A.transition i i') y)))
  (k : ℕ)

/-- The `c`th component in chart `i` of the realization, on the image of chart `i`: the `c`th
component of `L` applied to the components of the weak derivative of `uᵢ`, plus that of the
zeroth-order term applied to `uᵢ`. -/
private def chartSuccL (i : Fin A.n) (c : Fin (finrank ℝ (E →L[ℝ] F))) :
    A.sectionChartData.SobolevData μ p (k + 1) →L[ℝ] Wkp μ (A.sectionChartData.image i) p k :=
  (ContinuousLinearMap.proj c).comp
    ((SectionChartData.fiberMap μ p k L le_rfl).comp
      (A.sectionChartData.chartDerivDataL μ p k i)) +
    (ContinuousLinearMap.proj c).comp (A.zeroOrderL μ p k (hZ i))

private theorem chartSuccL_apply (i : Fin A.n) (c : Fin (finrank ℝ (E →L[ℝ] F)))
    (w : A.sectionChartData.SobolevData μ p (k + 1)) :
    chartSuccL A μ p L hZ k i c w =
      SectionChartData.fiberMap μ p k L le_rfl (A.sectionChartData.chartDerivDataL μ p k i w) c +
        A.zeroOrderL μ p k (hZ i) w c :=
  rfl

/-- The components of the realization, before restricting to Sobolev sections. -/
private def dataSuccL :
    A.sectionChartData.SobolevData μ p (k + 1) →L[ℝ]
      A.tangentHom.sectionChartData.SobolevData μ p k :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun c ↦
    (Wkp.restrictL (sectionChartData_image_tangentHom A i).le k).comp
      (chartSuccL A μ p L hZ k i c)

private theorem dataSuccL_apply (w : A.sectionChartData.SobolevData μ p (k + 1)) (i : Fin A.n)
    (c : Fin (finrank ℝ (E →L[ℝ] F))) :
    dataSuccL A μ p L hZ k w i c =
      Wkp.restrictL (sectionChartData_image_tangentHom A i).le k
        (chartSuccL A μ p L hZ k i c w) :=
  rfl

/-- The weak derivative of the chart data in chart `i`, assembled from its components. -/
private def chartDeriv (i : Fin A.n) (w : A.sectionChartData.SobolevData μ p (k + 1)) (y : E) :
    E →L[ℝ] F :=
  ∑ a, Wkp.value k (A.sectionChartData.chartDerivDataL μ p k i w a) y •
    finBasis ℝ (E →L[ℝ] F) a

/-- In chart `i`, the chart data of the realization of a tuple `w` of order `k + 1` are
`L (Duᵢ) + Zᵢ uᵢ` almost everywhere, where `uᵢ` are the chart data of `w` and `Duᵢ` is their weak
derivative assembled from its components. -/
private theorem chartValueL_dataSuccL_ae (w : A.sectionChartData.SobolevData μ p (k + 1))
    (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ p k i (dataSuccL A μ p L hZ k w)
      =ᵐ[μ.restrict (A.image i)] fun y ↦
        L (chartDeriv A μ p k i w y) +
          A.chartZeroOrder D i y (A.sectionChartData.chartValueL μ p (k + 1) i w y) := by
  have h₀ := (ae_image_tangentHom_iff A μ i).1
    (A.tangentHom.sectionChartData.chartValueL_apply_ae μ p k i (dataSuccL A μ p L hZ k w))
  have hres := (ae_image_tangentHom_iff A μ i).1 <| ae_all_iff.2 fun c ↦
    Wkp.value_restrictL_ae (sectionChartData_image_tangentHom A i).le k
      (chartSuccL A μ p L hZ k i c w)
  have hadd (c : Fin (finrank ℝ (E →L[ℝ] F))) := Wkp.value_add_ae k
    (SectionChartData.fiberMap μ p k L le_rfl (A.sectionChartData.chartDerivDataL μ p k i w) c)
    (A.zeroOrderL μ p k (hZ i) w c)
  filter_upwards [h₀, hres, ae_all_iff.2 hadd,
    SectionChartData.value_fiberMap_ae μ p k L le_rfl
      (A.sectionChartData.chartDerivDataL μ p k i w),
    A.zeroOrderL_apply_ae μ p k (hZ i) w] with y h₁ h₂ h₃ h₄ h₅
  rw [h₁]
  have hc (c : Fin (finrank ℝ (E →L[ℝ] F))) :
      Wkp.value k ((dataSuccL A μ p L hZ k w) i c) y =
        (LinearMap.toMatrix (finBasis ℝ (E →L[ℝ] F)) (finBasis ℝ (E →L[ℝ] F)) L.toLinearMap).mulVec
            (fun a ↦ Wkp.value k (A.sectionChartData.chartDerivDataL μ p k i w a) y) c +
        (finBasis ℝ (E →L[ℝ] F)).repr (A.chartZeroOrder D i y
          (A.sectionChartData.chartValueL μ p (k + 1) i w y)) c := by
    rw [dataSuccL_apply, h₂ c, chartSuccL_apply]
    refine (h₃ c).trans ?_
    rw [Pi.add_apply, h₄ c, h₅ c]
  simp_rw [hc, add_smul, Finset.sum_add_distrib, Basis.sum_repr,
    LinearMap.sum_toMatrix_mulVec_smul, ContinuousLinearMap.coe_coe, chartDeriv]

/-- The order-one Sobolev section underlying a Sobolev section of order `k + 1`. -/
private def toOrderOne (w : SobolevSection A μ p (k + 1)) : SobolevSection A μ p 1 :=
  A.sectionChartData.lowerOrdersL μ p 1 k ((Nat.add_comm k 1) ▸ w)

omit [IsManifold 𝓘(ℝ, E) ∞ M] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] in
private theorem chartValueL_toOrderOne (w : SobolevSection A μ p (k + 1)) (i : Fin A.n) :
    A.sectionChartData.chartValueL μ p 1 i (toOrderOne A μ p k w) =
      A.sectionChartData.chartValueL μ p (k + 1) i w :=
  (A.sectionChartData.chartValueL_lowerOrdersL μ p 1 k _ i).trans
    (A.sectionChartData.chartValueL_eqRec μ p (Nat.add_comm k 1) w i)

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]

/-- The chart data of the realization of `w` are, almost everywhere, those of the order-one
realization of `w`. -/
private theorem chartValueL_dataSuccL_ae_firstOrderSobolevL (w : SobolevSection A μ p (k + 1))
    (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ p k i (dataSuccL A μ p L hZ k w)
      =ᵐ[μ.restrict (A.image i)] A.tangentHom.sectionChartData.chartValueL μ p 0 i
        (A.firstOrderSobolevL μ p L hZ hL hZ' (toOrderOne A μ p k w) :
          A.tangentHom.sectionChartData.SobolevData μ p 0) := by
  have hDu : HasWeakFDerivOn μ (A.image i)
      (A.sectionChartData.chartValueL μ p 1 i (toOrderOne A μ p k w))
      (chartDeriv A μ p k i w) := by
    rw [chartValueL_toOrderOne]
    exact A.sectionChartData.hasWeakFDerivOn_chartValueL_chartDerivDataL μ p k i w
  filter_upwards [chartValueL_dataSuccL_ae A μ p L hZ k w i,
    A.chartValueL_firstOrderSobolevL_ae μ p L hZ hL hZ' (toOrderOne A μ p k w) hDu]
    with y h₁ h₂
  rw [h₁, h₂, chartValueL_toOrderOne]

include hL hZ' in
/-- The components of the realization of a Sobolev section of order `k + 1` are those of a
`V`-valued one-form of order `k`. -/
private theorem dataSuccL_mem (w : SobolevSection A μ p (k + 1)) :
    dataSuccL A μ p L hZ k w ∈ A.tangentHom.sectionChartData.sobolevSections μ p k := by
  obtain ⟨s, hs⟩ := A.tangentHom.sectionChartData.exists_section μ p 0
    (A.firstOrderSobolevL μ p L hZ hL hZ' (toOrderOne A μ p k w))
  exact (A.tangentHom.sectionChartData.mem_sobolevSections_iff μ p k).2
    ⟨s, fun i ↦ Filter.EventuallyEq.trans ((ae_image_tangentHom_iff A μ i).2
      (chartValueL_dataSuccL_ae_firstOrderSobolevL A μ p L hZ hL hZ' k w i)) (hs i)⟩

/-- **The realization of a first-order operator at order `k + 1`** with leading part `L` and
smooth zeroth-order terms `Zᵢ`, as a bounded operator `W^{k+1,p}(V) → W^{k,p}(T*M ⊗ V)`, for
`1 ≤ p ≤ ∞`. In chart `i` it sends a Sobolev section with chart data `uᵢ` to `L (Duᵢ) + Zᵢ uᵢ`, for
the weak derivative `Duᵢ` of `uᵢ`
(`TauCeti.FiniteBundleAtlas.chartValueL_firstOrderSobolevSuccL_ae`). The hypotheses `hL` and `hZ'`
make this formula compatible with the change of charts. -/
def firstOrderSobolevSuccL : SobolevSection A μ p (k + 1) →L[ℝ] SobolevSection A.tangentHom μ p k :=
  ((dataSuccL A μ p L hZ k).comp
    (A.sectionChartData.sobolevSections μ p (k + 1)).subtypeL).codRestrict
      (A.tangentHom.sectionChartData.sobolevSections μ p k) (dataSuccL_mem A μ p L hZ hL hZ' k)

private theorem coe_firstOrderSobolevSuccL (w : SobolevSection A μ p (k + 1)) :
    (A.firstOrderSobolevSuccL μ p L hZ hL hZ' k w :
      A.tangentHom.sectionChartData.SobolevData μ p k) = dataSuccL A μ p L hZ k w :=
  rfl

/-- **The components of the realization.** In chart `i`, the order-`k` components of the
realization of a Sobolev section `w` of order `k + 1`, read on the image of chart `i` of `A`, are
those of `L` applied to the components `TauCeti.SectionChartData.chartDerivDataL` of the weak
derivative of the chart data of `w`, plus those of the zeroth-order term. -/
theorem restrictL_firstOrderSobolevSuccL_apply (w : SobolevSection A μ p (k + 1)) (i : Fin A.n)
    (c : Fin (finrank ℝ (E →L[ℝ] F))) :
    Wkp.restrictL (U := A.sectionChartData.image i) (sectionChartData_image_tangentHom A i).ge k
        ((A.firstOrderSobolevSuccL μ p L hZ hL hZ' k w :
          A.tangentHom.sectionChartData.SobolevData μ p k) i c) =
      SectionChartData.fiberMap μ p k L le_rfl (A.sectionChartData.chartDerivDataL μ p k i w) c +
        A.zeroOrderL μ p k (hZ i) w c := by
  rw [coe_firstOrderSobolevSuccL, dataSuccL_apply, ← chartSuccL_apply]
  exact (Wkp.restrictL_restrictL _ _ k _).trans (Wkp.restrictL_self k _)

/-- **The chart formula of the realization.** In chart `i`, the realization of a Sobolev section
of order `k + 1` with chart data `uᵢ` is `L (Duᵢ) + Zᵢ uᵢ` almost everywhere on the image of the
chart, where `Duᵢ` is any weak derivative of `uᵢ`. -/
theorem chartValueL_firstOrderSobolevSuccL_ae (w : SobolevSection A μ p (k + 1)) {i : Fin A.n}
    {Du : E → E →L[ℝ] F}
    (hDu : HasWeakFDerivOn μ (A.image i) (A.sectionChartData.chartValueL μ p (k + 1) i w) Du) :
    A.tangentHom.sectionChartData.chartValueL μ p k i
        (A.firstOrderSobolevSuccL μ p L hZ hL hZ' k w :
          A.tangentHom.sectionChartData.SobolevData μ p k)
      =ᵐ[μ.restrict (A.image i)] fun y ↦
        L (Du y) + A.chartZeroOrder D i y (A.sectionChartData.chartValueL μ p (k + 1) i w y) := by
  rw [coe_firstOrderSobolevSuccL]
  filter_upwards [chartValueL_dataSuccL_ae A μ p L hZ k w i,
    (A.sectionChartData.hasWeakFDerivOn_chartValueL_chartDerivDataL μ p k i w).ae_eq hDu]
    with y h hy
  rw [← hy]
  exact h

/-- **Agreement at order one.** The realization from `W^{1,p}` (the case `k = 0`) is
`TauCeti.FiniteBundleAtlas.firstOrderSobolevL`. -/
@[simp]
theorem firstOrderSobolevSuccL_zero :
    A.firstOrderSobolevSuccL μ p L hZ hL hZ' 0 = A.firstOrderSobolevL μ p L hZ hL hZ' := by
  refine ContinuousLinearMap.ext fun w ↦ SectionChartData.eq_of_chartValueL_ae_eq fun i ↦
    (ae_image_tangentHom_iff A μ i).2 ?_
  have hDu := A.sectionChartData.hasWeakFDerivOn_chartValueL μ p i w
  filter_upwards [A.chartValueL_firstOrderSobolevSuccL_ae μ p L hZ hL hZ' 0 w hDu,
    A.chartValueL_firstOrderSobolevL_ae μ p L hZ hL hZ' w hDu] with y h₁ h₂
  rw [h₁, h₂]

/-- **Compatibility with the order.** Forgetting the `d` highest weak derivatives of the
realization of a Sobolev section of order `k + d + 1` gives the realization of the section regarded
as one of order `k + 1`. -/
theorem lowerOrdersL_firstOrderSobolevSuccL_add (d : ℕ) (w : SobolevSection A μ p (k + d + 1)) :
    A.tangentHom.sectionChartData.lowerOrdersL μ p k d
        (A.firstOrderSobolevSuccL μ p L hZ hL hZ' (k + d) w) =
      A.firstOrderSobolevSuccL μ p L hZ hL hZ' k
        (A.sectionChartData.lowerOrdersL μ p (k + 1) d ((Nat.add_right_comm k d 1) ▸ w)) := by
  refine SectionChartData.eq_of_chartValueL_ae_eq fun i ↦ (ae_image_tangentHom_iff A μ i).2 ?_
  have hDu := A.sectionChartData.hasWeakFDerivOn_chartValueL_chartDerivDataL μ p (k + d) i w
  have hlow : A.sectionChartData.chartValueL μ p (k + 1) i
      (A.sectionChartData.lowerOrdersL μ p (k + 1) d ((Nat.add_right_comm k d 1) ▸ w)) =
        A.sectionChartData.chartValueL μ p (k + d + 1) i w :=
    (A.sectionChartData.chartValueL_lowerOrdersL μ p (k + 1) d _ i).trans
      (A.sectionChartData.chartValueL_eqRec μ p (Nat.add_right_comm k d 1) w i)
  have hDu' : HasWeakFDerivOn μ (A.image i) (A.sectionChartData.chartValueL μ p (k + 1) i
      (A.sectionChartData.lowerOrdersL μ p (k + 1) d ((Nat.add_right_comm k d 1) ▸ w))) _ :=
    hlow ▸ hDu
  rw [A.tangentHom.sectionChartData.chartValueL_lowerOrdersL μ p k d _ i]
  filter_upwards [A.chartValueL_firstOrderSobolevSuccL_ae μ p L hZ hL hZ' (k + d) w hDu,
    A.chartValueL_firstOrderSobolevSuccL_ae μ p L hZ hL hZ' k _ hDu'] with y h₁ h₂
  rw [h₁, h₂, hlow]

/-- **Compatibility with the order.** Forgetting the highest weak derivative of the realization of
a Sobolev section of order `k + 2` gives the realization of the section regarded as one of order
`k + 1`. -/
@[simp]
theorem lowerOrderL_firstOrderSobolevSuccL (w : SobolevSection A μ p (k + 1 + 1)) :
    A.tangentHom.sectionChartData.lowerOrderL μ p k
        (A.firstOrderSobolevSuccL μ p L hZ hL hZ' (k + 1) w) =
      A.firstOrderSobolevSuccL μ p L hZ hL hZ' k
        (A.sectionChartData.lowerOrderL μ p (k + 1) w) := by
  simpa only [SectionChartData.lowerOrdersL_one] using
    A.lowerOrdersL_firstOrderSobolevSuccL_add μ p L hZ hL hZ' k 1 w

variable {A μ p L hZ hL hZ'}

/-- **Agreement on smooth sections.** If `D` reads in every chart as `L (d sᵢ) + Zᵢ sᵢ` on `C¹`
sections `s`, the realization at order `k + 1` sends the Sobolev section of a `C^{k+1}` section `s`
to the one-form whose chart data are the readings of `D s`. -/
theorem chartValueL_firstOrderSobolevSuccL_ofContMDiffSection_ae
    (hD : ∀ (s : Cₛ^1⟮𝓘(ℝ, E); F, V⟯) (i : Fin A.n) {z : E}, z ∈ A.image i →
      A.tangentHom.coord i (D s) z =
        L (fderiv ℝ (A.coord i s) z) + A.chartZeroOrder D i z (A.coord i s z))
    (s : Cₛ^((k + 1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, E); F, V⟯) (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ p k i
        (A.firstOrderSobolevSuccL μ p L hZ hL hZ' k
          (SobolevSection.ofContMDiffSection A μ p (k + 1) s) :
          A.tangentHom.sectionChartData.SobolevData μ p k)
      =ᵐ[μ.restrict (A.image i)] A.tangentHom.coord i (D s) := by
  have hcoord := SobolevSection.chartValueL_ofContMDiffSection_ae A μ p (k + 1) s i
  have hc : ContDiffOn ℝ 1 (A.coord i s) (A.image i) :=
    ((A.contDiffOn_coord s.contMDiff i).of_le (by exact_mod_cast Nat.le_add_left 1 k)).mono
      (A.image_subset_target_inter_preimage_baseSet i)
  filter_upwards [A.chartValueL_firstOrderSobolevSuccL_ae μ p L hZ hL hZ' k _
      ((hc.hasWeakFDerivOn_fderiv (μ := μ) (Ω := A.image i)).congr_ae hcoord.symm),
    hcoord, ae_restrict_mem (A.image i).isOpen.measurableSet] with y h hc' hy
  rw [h, hc']
  exact (hD ⟨s, s.contMDiff.of_le (by exact_mod_cast Nat.le_add_left 1 k)⟩ i hy).symm

/-- **The realization on smooth sections.** If `D` reads in every chart as `L (d sᵢ) + Zᵢ sᵢ` on
`C¹` sections `s`, and `D s` is a `Cᵏ` one-form `η` for a `C^{k+1}` section `s`, then the
realization at order `k + 1` sends the Sobolev section of `s` to the Sobolev section of `η`. -/
theorem firstOrderSobolevSuccL_ofContMDiffSection
    (hD : ∀ (s : Cₛ^1⟮𝓘(ℝ, E); F, V⟯) (i : Fin A.n) {z : E}, z ∈ A.image i →
      A.tangentHom.coord i (D s) z =
        L (fderiv ℝ (A.coord i s) z) + A.chartZeroOrder D i z (A.coord i s z))
    {s : Cₛ^((k + 1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, E); F, V⟯}
    {η : Cₛ^((k : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, E); E →L[ℝ] F,
      fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x⟯}
    (h : ∀ x, D s x = η x) :
    A.firstOrderSobolevSuccL μ p L hZ hL hZ' k (SobolevSection.ofContMDiffSection A μ p (k + 1) s) =
      SobolevSection.ofContMDiffSection A.tangentHom μ p k η := by
  refine SectionChartData.eq_of_chartValueL_ae_eq fun i ↦ (ae_image_tangentHom_iff A μ i).2 ?_
  filter_upwards
    [chartValueL_firstOrderSobolevSuccL_ofContMDiffSection_ae (μ := μ) (p := p) k hD s i,
    (SobolevSection.chartValueL_ofContMDiffSection_ae A.tangentHom μ p k η i).filter_mono
      (ae_mono (Measure.restrict_mono (by rw [A.image_tangentHom i]) le_rfl))]
    with y h₁ h₂
  rw [h₁, h₂]
  exact congrArg (fun σ ↦ A.tangentHom.coord i σ y) (funext h)

end FiniteBundleAtlas

end TauCeti
