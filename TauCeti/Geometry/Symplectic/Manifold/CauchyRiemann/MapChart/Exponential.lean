/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.MapChart.Exponential
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.Basic

/-!
# The Cauchy–Riemann section in the exponential chart

Let `u : M → N` be a smooth map from a closed almost complex manifold to a Riemannian manifold with
an almost complex structure `J`. The exponential chart `ξ ↦ (x ↦ exp_{u x} (ξ x))`
(`TauCeti.SobolevSection.expChart`) identifies small sections of `u^* TN` of class `W^{1,p}` with
Sobolev maps close to `u`. This file specializes the Cauchy–Riemann section in a chart of the space
of maps (`TauCeti.SobolevSection.cauchyRiemannMapChart`) to this chart. For a closed Riemann surface
and `p > 2`, the result is that the pseudoholomorphic curves near a smooth map `u` are, in the
exponential chart, the zeros of a smooth map from an open subset of the Banach space
`W^{1,p}(u^* TN)` to the Banach space `L^p(Hom(TM, u^* TN))`.

The connection on `u^* TN` is an arbitrary smooth connection, and `J` need not be compatible with
the metric. On the source of the chart the map does not depend on the connection
(`TauCeti.SobolevSection.cauchyRiemannExpChart_eq`): its value at `ξ` is represented by
`P ∘ ½ (Df + J(f) ∘ Df ∘ j)` for the weak differential `Df` of `f = exp_u ξ`, and the vertical part
`P` is there the inverse of the fibre derivative of the chart
(`CovariantDerivative.fiberwiseChartVertical_eq`). The connection only enters how the map is
written: as the coefficient `TauCeti.cauchyRiemannMapChartCoeff` along `ξ`, the endomorphism
`α ↦ ½ (α + P J L ∘ α ∘ j)` for the fibre derivative `L` of the chart, applied to `∇ξ − H(ξ)`. This
is what makes its smoothness visible.

As explained in the module `TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.Basic`, the
values of this map lie in the image under `P` of the `(0, 1)`-forms along `f`, so it is not the map
`F_u` of McDuff and Salamon, and at a zero its derivative is not onto `L^p(Hom(TM, u^* TN))`.

## Main definitions

* `TauCeti.SobolevSection.cauchyRiemannExpChart`: the Cauchy–Riemann section in the exponential
  chart at `u`, which is `TauCeti.SobolevSection.cauchyRiemannMapChart` for the fibrewise
  exponential map (`TauCeti.SobolevSection.cauchyRiemannExpChart_eq_cauchyRiemannMapChart`).

## Main results

* `TauCeti.SobolevSection.contDiffOn_cauchyRiemannExpChart`: it is smooth on the source of the
  exponential chart.
* `TauCeti.SobolevSection.represents_cauchyRiemannExpChart`,
  `TauCeti.SobolevSection.represents_cauchyRiemannExpChart_cauchyRiemannSection`: its value at `ξ`
  is represented by `P ∘ ½ (Df + J(f) ∘ Df ∘ j)` for a weak differential `Df` of `f = exp_u ξ`,
  which is `P ∘ ∂bar f` when `f` is of class `C¹`.
* `TauCeti.SobolevSection.cauchyRiemannExpChart_eq`: on the source of the exponential chart it does
  not depend on the connection.
* `TauCeti.SobolevSection.cauchyRiemannExpChart_ofExponentLEL`: on the source of the exponential
  chart it commutes with lowering the exponent `p`.
* `TauCeti.SobolevSection.cauchyRiemannExpChart_eq_zero_iff`: it vanishes at `ξ` in the source of
  the exponential chart exactly when `Df + J(f) ∘ Df ∘ j = 0` almost everywhere.
* `TauCeti.SobolevSection.cauchyRiemannExpChart_eq_zero_iff_isPseudoholomorphic_of_contMDiff`: when
  `f` is of class `C¹`, it vanishes at `ξ` exactly when `f` is pseudoholomorphic.
* `TauCeti.SobolevSection.cauchyRiemannExpChart_zero_eq_zero_iff_isPseudoholomorphic`: if
  `u(M) ⊆ U`, it vanishes at the zero section exactly when `u` is pseudoholomorphic.
* `TauCeti.SobolevSection.cauchyRiemannExpChart_eq_zero_iff_contMDiff_and_isPseudoholomorphic`,
  `TauCeti.SobolevSection.bijOn_expChart_cauchyRiemannExpChart_eq_zero`: on a closed Riemann
  surface and for `p > 2`, the exponential chart is a bijection from its zeros in the source onto
  the smooth pseudoholomorphic curves in the target of the chart.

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

section General

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y)]
  {u : C(M, N)} (hu : ContMDiff 𝓘(ℝ, E) I' ∞ u)
  (j : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) (J : SmoothAlmostComplexStructure I' N)
  (cov : CovariantDerivative 𝓘(ℝ, E) E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)))
  [cov.ContMDiffCovariantDerivative ∞]
  {A : FiniteBundleAtlas E M E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _))}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (finrank ℝ E : ℝ≥0∞) < p)
  {U : Set N} {r : ℝ} (hU : IsOpen U)
  (hr : ∀ q ∈ U, Manifold.IsNormalDomain I' N q (Metric.ball 0 r))

/-- **The Cauchy–Riemann section in the exponential chart at `u`**: the map from `W^{1,p}(u^* TN)`
to `L^p(Hom(TM, u^* TN))` obtained from `cauchyRiemannMapChart` for the fibrewise exponential map
along `u`. -/
def cauchyRiemannExpChart (ξ : SobolevSection A volume p 1) :
    SobolevSection A.tangentHom volume p 0 :=
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) 𝓘(ℝ, E) :=
    Bundle.Pullback.contMDiffVectorBundle hu
  cauchyRiemannMapChart j J cov hp (Manifold.riemannianExpGraphTube hu hU hr) ξ

/-- The Cauchy–Riemann section in the exponential chart at `u` is the Cauchy–Riemann section in the
chart of the space of maps defined by the fibrewise exponential map along `u`. -/
theorem cauchyRiemannExpChart_eq_cauchyRiemannMapChart (ξ : SobolevSection A volume p 1) :
    haveI : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) 𝓘(ℝ, E) :=
      Bundle.Pullback.contMDiffVectorBundle hu
    cauchyRiemannExpChart hu j J cov hp hU hr ξ =
      cauchyRiemannMapChart j J cov hp (Manifold.riemannianExpGraphTube hu hU hr) ξ :=
  (rfl)

/-- The Cauchy–Riemann section in the exponential chart is smooth on the source of the chart, which
is open by `isOpen_expChart_source`. -/
theorem contDiffOn_cauchyRiemannExpChart :
    ContDiffOn ℝ ∞ (cauchyRiemannExpChart (A := A) hu j J cov hp hU hr)
      (expChart (A := A) hu (.of_finrank_lt hp) hU hr).source := by
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) 𝓘(ℝ, E) :=
    Bundle.Pullback.contMDiffVectorBundle hu
  have : IsManifold I' 1 N := .of_le (n := ∞) (by simp)
  rw [expChart_eq_mapChart, mapChart_source]
  exact contDiffOn_cauchyRiemannMapChart j J cov hp fun _ _ ↦ by
    rw [Manifold.riemannianExpGraphTube_apply]

/-- **The value of the Cauchy–Riemann section in the exponential chart.** Let `ξ` lie in the source
of the exponential chart. If `Df` is a weak differential of the map `f x = exp_{u x} (ξ x)`, then
the Cauchy–Riemann section in the exponential chart is represented at `ξ` by
`P ∘ ½ (Df + J(f) ∘ Df ∘ j)`, where `P` is the vertical part of the connection in the chart. -/
theorem represents_cauchyRiemannExpChart {ξ : SobolevSection A volume p 1}
    (hξ : ξ ∈ (expChart (A := A) hu (.of_finrank_lt hp) hU hr).source)
    {Df : ∀ x, TangentSpace 𝓘(ℝ, E) x →L[ℝ]
      TangentSpace I' (expChart (A := A) hu (.of_finrank_lt hp) hU hr ξ x)}
    (hDf : HasWeakMFDerivMap 𝓘(ℝ, E) I' (expChart (A := A) hu (.of_finrank_lt hp) hU hr ξ) Df) :
    haveI : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) 𝓘(ℝ, E) :=
      Bundle.Pullback.contMDiffVectorBundle hu
    (cauchyRiemannExpChart hu j J cov hp hU hr ξ).Represents fun x ↦
      (cov.fiberwiseChartVertical I' (Manifold.riemannianExpGraphTube hu hU hr)
        ⟨x, toSection ξ x⟩).comp ((2⁻¹ : ℝ) • (Df x +
          (J.toEndomorphism (expChart (A := A) hu (.of_finrank_lt hp) hU hr ξ x)).comp
            ((Df x).comp (j.toEndomorphism x)))) := by
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) 𝓘(ℝ, E) :=
    Bundle.Pullback.contMDiffVectorBundle hu
  have : IsManifold I' 1 N := .of_le (n := ∞) (by simp)
  rw [expChart_eq_mapChart] at hξ hDf ⊢
  rw [funext (mapChart_apply _ _ _ ξ)] at hDf ⊢
  exact represents_cauchyRiemannMapChart j J cov hp
    (fun _ _ ↦ by rw [Manifold.riemannianExpGraphTube_apply])
    (by simpa only [mapChart_source, mem_ofPred_eq] using hξ) hDf

/-- If the map `f x = exp_{u x} (ξ x)` is of class `C¹`, then the Cauchy–Riemann section in the
exponential chart is represented at `ξ` by `P ∘ ∂bar f`, where `P` is the vertical part of the
connection in the chart and `∂bar f` is the classical Cauchy–Riemann section of `f`. -/
theorem represents_cauchyRiemannExpChart_cauchyRiemannSection {ξ : SobolevSection A volume p 1}
    (hξ : ξ ∈ (expChart (A := A) hu (.of_finrank_lt hp) hU hr).source)
    (hf : ContMDiff 𝓘(ℝ, E) I' 1 (expChart (A := A) hu (.of_finrank_lt hp) hU hr ξ)) :
    haveI : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) 𝓘(ℝ, E) :=
      Bundle.Pullback.contMDiffVectorBundle hu
    (cauchyRiemannExpChart hu j J cov hp hU hr ξ).Represents fun x ↦
      (cov.fiberwiseChartVertical I' (Manifold.riemannianExpGraphTube hu hU hr)
        ⟨x, toSection ξ x⟩).comp
          (cauchyRiemannSection j J (expChart (A := A) hu (.of_finrank_lt hp) hU hr ξ) x) := by
  have : IsManifold I' 1 N := .of_le (n := ∞) (by simp)
  simpa only [cauchyRiemannSection_def] using
    represents_cauchyRiemannExpChart hu j J cov hp hU hr hξ hf.hasWeakMFDerivMap_mfderiv

/-- **The Cauchy–Riemann section in the exponential chart does not depend on the connection.** Two
smooth connections on `u^* TN` give the same section on the source of the chart. -/
theorem cauchyRiemannExpChart_eq
    (cov' : CovariantDerivative 𝓘(ℝ, E) E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)))
    [cov'.ContMDiffCovariantDerivative ∞] {ξ : SobolevSection A volume p 1}
    (hξ : ξ ∈ (expChart (A := A) hu (.of_finrank_lt hp) hU hr).source) :
    cauchyRiemannExpChart hu j J cov hp hU hr ξ = cauchyRiemannExpChart hu j J cov' hp hU hr ξ := by
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) 𝓘(ℝ, E) :=
    Bundle.Pullback.contMDiffVectorBundle hu
  have : IsManifold I' 1 N := .of_le (n := ∞) (by simp)
  rw [expChart_eq_mapChart] at hξ
  exact cauchyRiemannMapChart_eq j J cov hp
    (fun _ _ ↦ by rw [Manifold.riemannianExpGraphTube_apply])
    (by simpa only [mapChart_source, mem_ofPred_eq] using hξ) cov'

/-- **The Cauchy–Riemann section in the exponential chart does not depend on the exponent.** For
`dim M < p ≤ q` and `ξ ∈ W^{1,q}(u^* TN)` in the source of the exponential chart, its value on
`W^{1,p}(u^* TN)` at the image of `ξ` is the image in `L^p(Hom(TM, u^* TN))` of its value on
`W^{1,q}(u^* TN)` at `ξ`. -/
theorem cauchyRiemannExpChart_ofExponentLEL {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q)
    {ξ : SobolevSection A volume q 1}
    (hξ : ξ ∈ (expChart hu (.of_finrank_lt (hp.trans_le hpq)) hU hr).source) :
    cauchyRiemannExpChart hu j J cov hp hU hr (A.sectionChartData.ofExponentLEL volume 1 hpq ξ) =
      A.tangentHom.sectionChartData.ofExponentLEL volume 0 hpq
        (cauchyRiemannExpChart hu j J cov (hp.trans_le hpq) hU hr ξ) := by
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) 𝓘(ℝ, E) :=
    Bundle.Pullback.contMDiffVectorBundle hu
  have : IsManifold I' 1 N := .of_le (n := ∞) (by simp)
  rw [expChart_eq_mapChart] at hξ
  exact cauchyRiemannMapChart_ofExponentLEL j J cov hp
    (Φ := Manifold.riemannianExpGraphTube hu hU hr)
    (fun _ _ ↦ by rw [Manifold.riemannianExpGraphTube_apply]) hpq
    (by simpa only [mapChart_source, mem_ofPred_eq] using hξ)

/-- Let `ξ` lie in the source of the exponential chart. The Cauchy–Riemann section in the
exponential chart vanishes at `ξ` exactly when a weak differential `Df` of the map
`f x = exp_{u x} (ξ x)` satisfies `Df + J(f) ∘ Df ∘ j = 0` almost everywhere. -/
theorem cauchyRiemannExpChart_eq_zero_iff {ξ : SobolevSection A volume p 1}
    (hξ : ξ ∈ (expChart (A := A) hu (.of_finrank_lt hp) hU hr).source)
    {Df : ∀ x, TangentSpace 𝓘(ℝ, E) x →L[ℝ]
      TangentSpace I' (expChart (A := A) hu (.of_finrank_lt hp) hU hr ξ x)}
    (hDf : HasWeakMFDerivMap 𝓘(ℝ, E) I' (expChart (A := A) hu (.of_finrank_lt hp) hU hr ξ) Df) :
    cauchyRiemannExpChart hu j J cov hp hU hr ξ = 0 ↔
      ∀ᶠ x in Manifold.ae 𝓘(ℝ, E) M, Df x +
        (J.toEndomorphism (expChart (A := A) hu (.of_finrank_lt hp) hU hr ξ x)).comp
          ((Df x).comp (j.toEndomorphism x)) = 0 := by
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) 𝓘(ℝ, E) :=
    Bundle.Pullback.contMDiffVectorBundle hu
  have : IsManifold I' 1 N := .of_le (n := ∞) (by simp)
  rw [expChart_eq_mapChart] at hξ hDf ⊢
  rw [funext (mapChart_apply _ _ _ ξ)] at hDf ⊢
  exact cauchyRiemannMapChart_eq_zero_iff j J cov hp
    (fun _ _ ↦ by rw [Manifold.riemannianExpGraphTube_apply])
    (by simpa only [mapChart_source, mem_ofPred_eq] using hξ) hDf

/-- If the map `f x = exp_{u x} (ξ x)` is of class `C¹`, then the Cauchy–Riemann section in the
exponential chart vanishes at `ξ` exactly when `f` is pseudoholomorphic. -/
theorem cauchyRiemannExpChart_eq_zero_iff_isPseudoholomorphic_of_contMDiff
    {ξ : SobolevSection A volume p 1}
    (hξ : ξ ∈ (expChart (A := A) hu (.of_finrank_lt hp) hU hr).source)
    (hf : ContMDiff 𝓘(ℝ, E) I' 1 (expChart (A := A) hu (.of_finrank_lt hp) hU hr ξ)) :
    cauchyRiemannExpChart hu j J cov hp hU hr ξ = 0 ↔
      IsPseudoholomorphic j J (expChart (A := A) hu (.of_finrank_lt hp) hU hr ξ) := by
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) 𝓘(ℝ, E) :=
    Bundle.Pullback.contMDiffVectorBundle hu
  have : IsManifold I' 1 N := .of_le (n := ∞) (by simp)
  rw [expChart_eq_mapChart] at hξ hf ⊢
  rw [funext (mapChart_apply _ _ _ ξ)] at hf ⊢
  exact cauchyRiemannMapChart_eq_zero_iff_isPseudoholomorphic_of_contMDiff j J cov hp
    (fun _ _ ↦ by rw [Manifold.riemannianExpGraphTube_apply])
    (by simpa only [mapChart_source, mem_ofPred_eq] using hξ) hf

/-- Let `u(M) ⊆ U`. Then the Cauchy–Riemann section in the exponential chart at the smooth map `u`
vanishes at the zero section exactly when `u` is pseudoholomorphic. -/
theorem cauchyRiemannExpChart_zero_eq_zero_iff_isPseudoholomorphic (huU : ∀ x, u x ∈ U) :
    cauchyRiemannExpChart (A := A) hu j J cov hp hU hr 0 = 0 ↔ IsPseudoholomorphic j J u := by
  have hu0 := expChart_zero (A := A) hu (.of_finrank_lt hp) hU hr
  rw [cauchyRiemannExpChart_eq_zero_iff_isPseudoholomorphic_of_contMDiff hu j J cov hp hU hr
    (zero_mem_expChart_source hu (.of_finrank_lt hp) hU hr huU)
    (by rw [hu0]; exact hu.of_le (by simp)), hu0]

end General

section RiemannSurface

open scoped TauCeti.ComplexManifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y)]
  {u : C(S, N)} (hu : ContMDiff 𝓘(ℝ, ℂ) I' ∞ u) (J : SmoothAlmostComplexStructure I' N)
  (cov : CovariantDerivative 𝓘(ℝ, ℂ) E' ((u : S → N) *ᵖ (TangentSpace I' : N → Type _)))
  [cov.ContMDiffCovariantDerivative ∞]
  {A : FiniteBundleAtlas ℂ S E' ((u : S → N) *ᵖ (TangentSpace I' : N → Type _))}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (finrank ℝ ℂ : ℝ≥0∞) < p)
  {U : Set N} {r : ℝ} (hU : IsOpen U)
  (hr : ∀ q ∈ U, Manifold.IsNormalDomain I' N q (Metric.ball 0 r))

/-- On a closed Riemann surface and for `p > 2`, the Cauchy–Riemann section in the exponential chart
vanishes at `ξ` in the source of the chart exactly when the map `f x = exp_{u x} (ξ x)` is a smooth
pseudoholomorphic curve. The smoothness is elliptic regularity. -/
theorem cauchyRiemannExpChart_eq_zero_iff_contMDiff_and_isPseudoholomorphic
    {ξ : SobolevSection A volume p 1}
    (hξ : ξ ∈ (expChart (A := A) hu (.of_finrank_lt hp) hU hr).source) :
    cauchyRiemannExpChart hu (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J cov hp hU hr ξ =
        0 ↔
      ContMDiff 𝓘(ℝ, ℂ) I' ∞ (expChart (A := A) hu (.of_finrank_lt hp) hU hr ξ) ∧
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J
          (expChart (A := A) hu (.of_finrank_lt hp) hU hr ξ) := by
  have : ContMDiffVectorBundle ∞ E' ((u : S → N) *ᵖ (TangentSpace I' : N → Type _)) 𝓘(ℝ, ℂ) :=
    Bundle.Pullback.contMDiffVectorBundle hu
  have : IsManifold I' 1 N := .of_le (n := ∞) (by simp)
  rw [expChart_eq_mapChart] at hξ ⊢
  rw [funext (mapChart_apply _ _ _ ξ)]
  exact cauchyRiemannMapChart_eq_zero_iff_contMDiff_and_isPseudoholomorphic J cov hp
    (fun _ _ ↦ by rw [Manifold.riemannianExpGraphTube_apply])
    (by simpa only [mapChart_source, mem_ofPred_eq] using hξ)

/-- **Pseudoholomorphic curves near a smooth map.** For a smooth map `u` from a closed Riemann
surface and `p > 2`, the exponential chart at `u` is a bijection from the zeros of the
Cauchy–Riemann section in its source onto the smooth pseudoholomorphic curves in its target. -/
theorem bijOn_expChart_cauchyRiemannExpChart_eq_zero :
    letI e := expChart (A := A) hu (.of_finrank_lt hp) hU hr
    BijOn e
      {ξ ∈ e.source | cauchyRiemannExpChart hu
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J cov hp hU hr ξ = 0}
      {f ∈ e.target | ContMDiff 𝓘(ℝ, ℂ) I' ∞ f ∧
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f} := by
  have hI : (expChart (A := A) hu (.of_finrank_lt hp) hU hr).IsImage
      {ξ | cauchyRiemannExpChart hu
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J cov hp hU hr ξ = 0}
      {f | ContMDiff 𝓘(ℝ, ℂ) I' ∞ f ∧
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f} :=
    fun _ hξ ↦ (cauchyRiemannExpChart_eq_zero_iff_contMDiff_and_isPseudoholomorphic hu J cov hp hU
      hr hξ).symm
  exact hI.restr.bijOn

end RiemannSurface

end SobolevSection

end TauCeti
