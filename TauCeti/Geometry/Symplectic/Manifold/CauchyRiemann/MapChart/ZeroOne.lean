/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Basic
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.Basic
import TauCeti.Analysis.Normed.Operator.FixedVector

/-!
# The Cauchy–Riemann section with values in the `(0,1)`-forms

Let `S` be a closed Riemann surface, `V → S` a complex vector bundle and `Φ (x, v) = (x, φ_x v)` a
fibrewise chart from `V` to `S × N`, where `(N, J)` is an almost complex manifold. The
Cauchy–Riemann section in the chart `Φ` (`TauCeti.SobolevSection.cauchyRiemannMapChart`) sends a
section `ξ ∈ W^{1,p}(V)` to `P_ξ ∘ ∂bar f_ξ`, where `f_ξ x = φ_x (ξ x)` and `P_ξ` is the inverse of
the fibre derivative of `Φ` at `ξ`. Its values are antilinear for the complex structure
`P_ξ J(f_ξ) P_ξ⁻¹` of `V`, which depends on `ξ`, so they do not lie in one fixed space of
`(0,1)`-forms. This file composes it with the projection `α ↦ ½ (α + i ∘ α ∘ j)` onto the
`(0,1)`-forms with values in `V`. The result is a smooth map from an open subset of `W^{1,p}(V)` to
`L^p(S, Λ^{0,1} ⊗ V)`.

The projection creates no new zeros near `ξ = 0` if the derivatives of the `φ_x` at `0` are complex
linear. Indeed, let `C_ξ` be the projection `α ↦ ½ (α + P_ξ J(f_ξ) P_ξ⁻¹ ∘ α ∘ j)`. It fixes the
value `G ξ` of the unprojected section at `ξ`, and `C_0` is the projection onto the `(0,1)`-forms.
If `C_0 (G ξ) = 0`, then `‖G ξ‖ = ‖(C_ξ - C_0) (G ξ)‖ ≤ ‖C_ξ - C_0‖ ‖G ξ‖`, and the operator norm of
`C_ξ - C_0` on `L^p` is less than `1` for `ξ` near `0`.

McDuff and Salamon obtain a map with values in the `(0,1)`-forms by replacing `P_ξ` with parallel
transport for a connection which preserves `J`. The projection used here requires no such
connection.

## Main definitions

* `TauCeti.SobolevSection.cauchyRiemannZeroOneMapChart`: the Cauchy–Riemann section in the chart `Φ`
  with values in the `(0,1)`-forms.

## Main results

* `TauCeti.cauchyRiemannMapChartCoeff_eq_zeroOnePart`: where the fibre derivative of `Φ` is complex
  linear, the coefficient of the Cauchy–Riemann operator is the projection onto the `(0,1)`-forms.
* `TauCeti.SobolevSection.contDiffOn_cauchyRiemannZeroOneMapChart`: the section with values in the
  `(0,1)`-forms is smooth.
* `TauCeti.SobolevSection.contDiffAt_cauchyRiemannZeroOneMapChart_freezeSmooth`: for a smooth family
  of almost complex structures on `N` it is smooth in the section and the parameter, jointly.
* `TauCeti.SobolevSection.eventually_cauchyRiemannZeroOneMapChart_eq_zero_iff`: near `0` it has the
  same zeros as the unprojected section. More generally, let `(ξ q, K q)` be a family of sections
  and almost complex structures with value `(0, J)` at `q₀`, whose coefficient operators are
  continuous at `q₀` and such that `ξ q` takes values in the source of `Φ` for `q` near `q₀`. If
  the fibre derivative of `Φ` along the zero section is complex linear for
  `J`, then the two sections of `K q` vanish at `ξ q` simultaneously for `q` near `q₀`
  (`TauCeti.SobolevSection.eventually_cauchyRiemannZeroOneMapChart_eq_zero_iff_of_continuousAt`).
* `TauCeti.SobolevSection.eventually_cauchyRiemannZeroOneMapChart_eq_zero_iff_isPseudoholomorphic`:
  for `p > 2`, its zeros near `0` are the sections `ξ` for which `f_ξ` is a smooth pseudoholomorphic
  curve.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology TauCeti.ComplexManifold

namespace TauCeti

open TauCeti.Manifold SmoothAlmostComplexStructure

section Coefficient

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- If the fibre derivative of the chart at `w` is complex linear, then the coefficient of the
Cauchy–Riemann operator in the chart at `w` is the `(0,1)`-projection. Here `(M, j)` is any almost
complex manifold and the chart is `C^n` with `n ≠ 0`. -/
theorem cauchyRiemannMapChartCoeff_eq_zeroOnePart (j : SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure I' N) (cov : CovariantDerivative I F V) {n : ℕ∞ω} (hn : n ≠ 0)
    {Φ : PartialDiffeomorph (I.prod 𝓘(ℝ, F)) (I.prod I') (TotalSpace F V) (M × N) n}
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {w : TotalSpace F V} (hw : w ∈ Φ.source)
    (hL : ∀ v : V w.proj, fiberwiseDeriv I I' Φ w (Complex.I • v) =
      J.toEndomorphism (Φ w).2 (fiberwiseDeriv I I' Φ w v))
    (α : TangentSpace I w.proj →L[ℝ] V w.proj) :
    cauchyRiemannMapChartCoeff j J cov Φ w α = j.zeroOnePart α := by
  ext v
  rw [cauchyRiemannMapChartCoeff_apply, zeroOnePart_apply]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, add_apply]
  rw [← hL, cov.fiberwiseChartVertical_fiberwiseDeriv hn hproj hw]

end Coefficient

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  (J : SmoothAlmostComplexStructure I' N)

/-- `V` as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealCauchyRiemannZeroOneMapChart : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)]
  (cov : CovariantDerivative 𝓘(ℝ, ℂ) F V)
  {Φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) (𝓘(ℝ, ℂ).prod I') (TotalSpace F V) (M × N) ∞}

namespace SobolevSection

variable [cov.ContMDiffCovariantDerivative ∞] {A : FiniteBundleAtlas ℂ M F V}
  {μ : Measure ℂ} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hp : (finrank ℝ ℂ : ℝ≥0∞) < p)

/-- **The Cauchy–Riemann section with values in the `(0,1)`-forms.** This is the map
`W^{1,p}(V) → L^p(M, Λ^{0,1} ⊗ V)` which sends `ξ` to the `(0,1)`-part of the Cauchy–Riemann section
in the chart `Φ` at `ξ`. It is meaningful for `ξ` with values in the source of `Φ`. -/
def cauchyRiemannZeroOneMapChart
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) (𝓘(ℝ, ℂ).prod I') (TotalSpace F V) (M × N) ∞)
    (ξ : SobolevSection A μ p 1) : zeroOneSobolevSections A μ p 0 :=
  zeroOnePartSobolevL A μ p 0 (cauchyRiemannMapChart (ofComplexManifold ℂ M) J cov hp Φ ξ)

/-- The value at `ξ` is the `(0,1)`-part of the Cauchy–Riemann section in the chart `Φ` at `ξ`. -/
theorem cauchyRiemannZeroOneMapChart_def
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) (𝓘(ℝ, ℂ).prod I') (TotalSpace F V) (M × N) ∞)
    (ξ : SobolevSection A μ p 1) :
    cauchyRiemannZeroOneMapChart J cov hp Φ ξ =
      zeroOnePartSobolevL A μ p 0
        (cauchyRiemannMapChart (ofComplexManifold ℂ M) J cov hp Φ ξ) :=
  (rfl)

/-- The Cauchy–Riemann section with values in the `(0,1)`-forms, for the structures of a smooth
family with parameters in a Banach space, is smooth in the section and the parameter, jointly. -/
theorem contDiffAt_cauchyRiemannZeroOneMapChart_freezeSmooth
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    (J : ContMDiffAlmostComplexStructureFamily I' N 𝓘(ℝ, P) P ⊤)
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {ξ₀ : SobolevSection A μ p 1}
    (hξ₀ : ∀ x, TotalSpace.mk' F x (toSection ξ₀ x) ∈ Φ.source) (a₀ : P) :
    ContDiffAt ℝ ∞ (fun q : SobolevSection A μ p 1 × P ↦
      cauchyRiemannZeroOneMapChart (J.freezeSmooth q.2) cov hp Φ q.1) (ξ₀, a₀) := by
  simp only [cauchyRiemannZeroOneMapChart_def]
  exact (zeroOnePartSobolevL A μ p 0).contDiff.contDiffAt.comp (ξ₀, a₀)
    (contDiffAt_cauchyRiemannMapChart_freezeSmooth _ cov hp J hproj hξ₀ a₀)

/-- The Cauchy–Riemann section with values in the `(0,1)`-forms is smooth on the sections with
values in the source of the chart. -/
theorem contDiffOn_cauchyRiemannZeroOneMapChart (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) :
    ContDiffOn ℝ ∞ (cauchyRiemannZeroOneMapChart (A := A) (μ := μ) J cov hp Φ)
      {ξ | ∀ x, TotalSpace.mk' F x (toSection ξ x) ∈ Φ.source} :=
  (zeroOnePartSobolevL A μ p 0).contDiff.comp_contDiffOn
    (contDiffOn_cauchyRiemannMapChart (ofComplexManifold ℂ M) J cov hp hproj)

/-- If the zero section takes values in the source of `Φ`, then the Cauchy–Riemann section with
values in the `(0,1)`-forms is smooth at all `ξ` near `0`. -/
theorem eventually_contDiffAt_cauchyRiemannZeroOneMapChart
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj)
    (h0 : ∀ x, TotalSpace.mk' F x (0 : V x) ∈ Φ.source) :
    ∀ᶠ ξ in 𝓝 (0 : SobolevSection A μ p 1),
      ContDiffAt ℝ ∞ (cauchyRiemannZeroOneMapChart (A := A) (μ := μ) J cov hp Φ) ξ := by
  have hC := contDiffOn_cauchyRiemannZeroOneMapChart (A := A) (μ := μ) J cov hp hproj
  exact (eventually_mem_nhds_iff.2 (setOfPred_forall_mk_toSection_mem_mem_nhds_zero
    (.of_finrank_lt hp) Φ.open_source h0)).mono fun ξ hξ ↦ hC.contDiffAt hξ

/-- If the fibre derivative of `Φ` along the zero section is complex linear, then the coefficient
operator along the zero section is the `(0,1)`-projection. -/
theorem cauchyRiemannMapChartCoeffL_zero
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj)
    (h0 : ∀ x, TotalSpace.mk' F x (0 : V x) ∈ Φ.source)
    (hL : ∀ x, ∀ v : V x, fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ (TotalSpace.mk' F x 0) (Complex.I • v) =
      J.toEndomorphism (Φ (TotalSpace.mk' F x 0)).2
        (fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ (TotalSpace.mk' F x 0) v))
    (η : SobolevSection A.tangentHom μ p 0) :
    cauchyRiemannMapChartCoeffL (ofComplexManifold ℂ M) J cov hp Φ 0 η =
      (zeroOnePartSobolevL A μ p 0 η : SobolevSection A.tangentHom μ p 0) := by
  have : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
  have h₁ := represents_cauchyRiemannMapChartCoeffL (ofComplexManifold ℂ M) J cov hp hproj
    (mem_of_mem_nhds (setOfPred_forall_mk_toSection_mem_mem_nhds_zero (A := A) (μ := μ)
      (.of_finrank_lt hp) Φ.open_source h0))
    η.represents_representative
  have hfun : (fun x ↦ cauchyRiemannMapChartCoeff (ofComplexManifold ℂ M) J cov Φ
      ⟨x, toSection (0 : SobolevSection A μ p 1) x⟩ (η.representative x)) =
      fun x ↦ (ofComplexManifold ℂ M).zeroOnePart (η.representative x) := by
    rw [toSection_zero (.of_finrank_lt hp)]
    exact funext fun x ↦ cauchyRiemannMapChartCoeff_eq_zeroOnePart _ J cov (by simp) hproj (h0 x)
      (hL x) _
  rw [hfun] at h₁
  exact SobolevSection.eq_of_ae_eq_coord h₁ fun i ↦
    chartValueL_zeroOnePartSobolevL_ae_coord (A := A) (i := i) (η.represents_representative i)

/-- **The projection creates no new zeros, along a family.** Let `q ↦ (ξ q, K q)` be a family of
sections and almost complex structures on `N`, parametrized by a topological space, with
`(ξ q₀, K q₀) = (0, J)`, whose coefficient operators are continuous at `q₀` and such that `ξ q`
takes values in the source of `Φ` for `q` near `q₀`. If the fibre derivative of `Φ` along the zero
section is complex linear for `J`, then for `q` near `q₀` the projected section of `K q` vanishes
at `ξ q` exactly when the Cauchy–Riemann section in the chart `Φ` does. -/
theorem eventually_cauchyRiemannZeroOneMapChart_eq_zero_iff_of_continuousAt
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj)
    (h0 : ∀ x, TotalSpace.mk' F x (0 : V x) ∈ Φ.source)
    (hL : ∀ x, ∀ v : V x, fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ (TotalSpace.mk' F x 0) (Complex.I • v) =
      J.toEndomorphism (Φ (TotalSpace.mk' F x 0)).2
        (fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ (TotalSpace.mk' F x 0) v))
    {X : Type*} [TopologicalSpace X] {ξ : X → SobolevSection A μ p 1}
    {K : X → SmoothAlmostComplexStructure I' N} {q₀ : X} (hξ₀ : ξ q₀ = 0) (hK₀ : K q₀ = J)
    (hC : ContinuousAt (fun q ↦
      cauchyRiemannMapChartCoeffL (ofComplexManifold ℂ M) (K q) cov hp Φ (ξ q)) q₀)
    (hO : ∀ᶠ q in 𝓝 q₀, ∀ x, TotalSpace.mk' F x (toSection (ξ q) x) ∈ Φ.source) :
    ∀ᶠ q in 𝓝 q₀,
      cauchyRiemannZeroOneMapChart (K q) cov hp Φ (ξ q) = 0 ↔
        cauchyRiemannMapChart (ofComplexManifold ℂ M) (K q) cov hp Φ (ξ q) = 0 := by
  filter_upwards [hC.eventually_eq_zero_of_apply_eq_self
    (G := fun q ↦ cauchyRiemannMapChart (ofComplexManifold ℂ M) (K q) cov hp Φ (ξ q))
    (hO.mono fun q hq ↦ cauchyRiemannMapChartCoeffL_cauchyRiemannMapChart _ _ cov hp hproj hq)]
    with q hq
  rw [cauchyRiemannZeroOneMapChart_def]
  refine ⟨fun hz ↦ hq ?_, fun hz ↦ by rw [hz, map_zero]⟩
  rw [hξ₀, hK₀, cauchyRiemannMapChartCoeffL_zero J cov hp hproj h0 hL, hz, ZeroMemClass.coe_zero]

/-- **The projection creates no new zeros.** If the fibre derivative of `Φ` along the zero section
is complex linear, then near `0 ∈ W^{1,p}(V)` the projected section has the same zeros as the
Cauchy–Riemann section in the chart `Φ`. -/
theorem eventually_cauchyRiemannZeroOneMapChart_eq_zero_iff
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj)
    (h0 : ∀ x, TotalSpace.mk' F x (0 : V x) ∈ Φ.source)
    (hL : ∀ x, ∀ v : V x, fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ (TotalSpace.mk' F x 0) (Complex.I • v) =
      J.toEndomorphism (Φ (TotalSpace.mk' F x 0)).2
        (fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ (TotalSpace.mk' F x 0) v)) :
    ∀ᶠ ξ in 𝓝 (0 : SobolevSection A μ p 1),
      cauchyRiemannZeroOneMapChart J cov hp Φ ξ = 0 ↔
        cauchyRiemannMapChart (ofComplexManifold ℂ M) J cov hp Φ ξ = 0 := by
  have hO := setOfPred_forall_mk_toSection_mem_mem_nhds_zero (A := A) (μ := μ)
    (.of_finrank_lt hp) Φ.open_source h0
  exact eventually_cauchyRiemannZeroOneMapChart_eq_zero_iff_of_continuousAt J cov hp hproj h0 hL
    (ξ := id) (K := fun _ ↦ J) rfl rfl
    ((contDiffOn_cauchyRiemannMapChartCoeffL (A := A) (μ := μ) (ofComplexManifold ℂ M) J
      cov hp hproj).contDiffAt hO).continuousAt hO

/-- **The zeros near `0` are pseudoholomorphic curves.** Let `p > 2` and let the fibre derivative of
`Φ` along the zero section be complex linear. For `ξ` near `0 ∈ W^{1,p}(V)`, the Cauchy–Riemann
section with values in the `(0,1)`-forms vanishes at `ξ` exactly when the map `x ↦ (Φ (x, ξ x)).2`
is a smooth pseudoholomorphic curve. The smoothness is elliptic regularity. -/
theorem eventually_cauchyRiemannZeroOneMapChart_eq_zero_iff_isPseudoholomorphic
    [FiniteDimensional ℝ E'] [I'.Boundaryless]
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj)
    (h0 : ∀ x, TotalSpace.mk' F x (0 : V x) ∈ Φ.source)
    (hL : ∀ x, ∀ v : V x, fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ (TotalSpace.mk' F x 0) (Complex.I • v) =
      J.toEndomorphism (Φ (TotalSpace.mk' F x 0)).2
        (fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ (TotalSpace.mk' F x 0) v)) :
    ∀ᶠ ξ in 𝓝 (0 : SobolevSection A volume p 1),
      cauchyRiemannZeroOneMapChart J cov hp Φ ξ = 0 ↔
        ContMDiff 𝓘(ℝ, ℂ) I' ∞ (fun x ↦ (Φ (TotalSpace.mk' F x (toSection ξ x))).2) ∧
          IsPseudoholomorphic (ofComplexManifold ℂ M) J
            fun x ↦ (Φ (TotalSpace.mk' F x (toSection ξ x))).2 := by
  filter_upwards [setOfPred_forall_mk_toSection_mem_mem_nhds_zero (A := A) (μ := volume)
      (.of_finrank_lt hp) Φ.open_source h0,
    eventually_cauchyRiemannZeroOneMapChart_eq_zero_iff J cov hp hproj h0 hL] with ξ hξ hz
  exact hz.trans
    (cauchyRiemannMapChart_eq_zero_iff_contMDiff_and_isPseudoholomorphic J cov hp hproj hξ)

end SobolevSection

end TauCeti
