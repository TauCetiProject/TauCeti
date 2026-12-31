/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BoundedRepresentative
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.HomMultiplication.Infinity
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.MapChart.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.MapChart.Derivative
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
import TauCeti.Geometry.Manifold.Sobolev.Pseudoholomorphic.Intrinsic.WeakDifferential
import TauCeti.Geometry.Manifold.VectorBundle.Hom.AlongMap
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.AlmostEverywhere
import TauCeti.Topology.FiberBundle.Separation

/-!
# The Cauchy–Riemann section in a chart of the space of maps

Let `(M, j)` be a closed almost complex manifold and `(N, J)` an almost complex manifold. The
nonlinear Cauchy–Riemann operator sends a map `f : M → N` to the section
`∂bar f = ½ (df + J(f) ∘ df ∘ j)` of `Hom(TM, f^* TN)`. On Sobolev maps of class `W^{1,p}`, with `p`
above the dimension of `M`, it is a section of a bundle of Banach spaces over the space of maps.
This file writes this section in the charts of the space of maps (`TauCeti.SobolevSection.mapChart`)
and proves that it is smooth.

Let `V → M` be a vector bundle with a connection, and `Φ` a partial diffeomorphism from the total
space of `V` to `M × N` covering the identity of `M`. A section `ξ ∈ W^{1,p}(V)` with values in the
source of `Φ` gives the map `f x = (Φ (x, ξ x)).2`. The vertical part `P` of the connection in the
chart `Φ` (`CovariantDerivative.fiberwiseChartVertical`) is an isomorphism from `T_{f x} N` to
`V_x`. It trivializes the bundle of targets, and the Cauchy–Riemann section becomes the map
`ξ ↦ P ∘ ∂bar f` from an open subset of the Banach space `W^{1,p}(V)` to the Banach space
`L^p(Hom(TM, V))`.

The values of this map lie in the image under `P` of the `(j, J(f))`-antilinear maps, a subbundle
of half the rank of `Hom(TM, V)` which depends on `ξ`. So this map is not the map `F_u` of McDuff
and Salamon, Section 3.1, which uses a `J`-preserving trivialization and takes values in the
`(0, 1)`-forms, and at a zero its derivative is not onto `L^p(Hom(TM, V))`.

On a closed Riemann surface and for `2 < p < ∞`, let `V = u^*(TN, J)` for a pseudoholomorphic curve
`u`, and let `Φ` be a chart with `(Φ (x, 0)).2 = u x` whose fibre derivative along the zero section
is the identity. Then the composition with the projection onto the `(0, 1)`-forms
(`TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.ZeroOne`) has a Fredholm derivative at
`0`, the linearized operator `D_u`
(`TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.Linearization`).

The definition of this map uses no weak differential of `f`. It is the product of a coefficient,
which is a superposition operator in `ξ` with values in `L^∞`, and the transported derivative
`TauCeti.SobolevSection.mapChartDeriv`. Both factors are smooth in `ξ`.

## Main definitions

* `TauCeti.cauchyRiemannMapChartCoeff`: the coefficient `α ↦ ½ (α + P J L ∘ α ∘ j)`, where `L` is
  the fibre derivative of `Φ`, inverse to `P`.
* `TauCeti.SobolevSection.cauchyRiemannMapChartCoeffL`: the coefficient along a Sobolev section, as
  an operator on `L^p(Hom(TM, V))` (`TauCeti.SobolevSection.cauchyRiemannMapChartCoeffL_def`).
* `TauCeti.SobolevSection.cauchyRiemannMapChart`: the Cauchy–Riemann section in the chart `Φ`
  (`TauCeti.SobolevSection.cauchyRiemannMapChart_def`).

## Main results

* `TauCeti.SobolevSection.contDiffOn_cauchyRiemannMapChartCoeffL`,
  `TauCeti.SobolevSection.contDiffOn_cauchyRiemannMapChart`: the coefficient operator and the
  Cauchy–Riemann section are smooth.
* `TauCeti.SobolevSection.contDiffAt_cauchyRiemannMapChartCoeffL_freezeSmooth`,
  `TauCeti.SobolevSection.contDiffAt_cauchyRiemannMapChart_freezeSmooth`: for a smooth family of
  almost complex structures on `N` they are smooth in the section and the parameter, jointly.
* `TauCeti.SobolevSection.cauchyRiemannMapChartCoeffL_cauchyRiemannMapChart`: the coefficient
  operator at `ξ` fixes the value of the Cauchy–Riemann section at `ξ`.
* `TauCeti.SobolevSection.represents_cauchyRiemannMapChart`,
  `TauCeti.SobolevSection.represents_cauchyRiemannMapChart_cauchyRiemannSection`: it is represented
  by `P ∘ ½ (Df + J(f) ∘ Df ∘ j)` for a weak differential `Df` of `f`, which for `f` of class `C¹`
  is `P ∘ ∂bar f` for the section `TauCeti.cauchyRiemannSection`.
* `TauCeti.SobolevSection.cauchyRiemannMapChart_eq_zero_iff`: it vanishes at `ξ` exactly when
  `Df + J(f) ∘ Df ∘ j = 0` almost everywhere.
* `TauCeti.SobolevSection.cauchyRiemannMapChart_eq_zero_iff_isPseudoholomorphic_of_contMDiff`: when
  `f` is of class `C¹`, it vanishes at `ξ` exactly when `f` is pseudoholomorphic.
* `TauCeti.SobolevSection.cauchyRiemannMapChart_eq`: for `ξ` with values in the source of `Φ`, it
  does not depend on the connection.
* `TauCeti.SobolevSection.cauchyRiemannMapChart_ofExponentLEL`: for `ξ` with values in the source
  of `Φ`, it commutes with lowering the exponent `p`.
* `TauCeti.SobolevSection.cauchyRiemannMapChart_eq_zero_iff_contMDiff_and_isPseudoholomorphic`,
  `TauCeti.SobolevSection.bijOn_mapChart_cauchyRiemannMapChart_eq_zero`: on a closed Riemann
  surface and for `p > 2`, the chart is a bijection from its zeros in the source onto the smooth
  pseudoholomorphic curves in the target of the chart.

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

section Coefficient

open TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  (j : SmoothAlmostComplexStructure I M) (J : SmoothAlmostComplexStructure I' N)
  (cov : CovariantDerivative I F V)

/-- The coefficient of the Cauchy–Riemann operator in the chart `Φ` at a point `w` of the total
space: the endomorphism `α ↦ ½ (α + P J L ∘ α ∘ j)` of `Hom(TM, V)`, where `L` is the derivative of
`(Φ ·).2` along the fibre at `w` and `P` is the vertical part of the connection. It corresponds
under `P` to `β ↦ ½ (β + J ∘ β ∘ j)`
(`cauchyRiemannMapChartCoeff_fiberwiseChartVertical_comp`). -/
def cauchyRiemannMapChartCoeff (Φ : TotalSpace F V → M × N) (w : TotalSpace F V) :
    (TangentSpace I w.proj →L[ℝ] V w.proj) →L[ℝ] TangentSpace I w.proj →L[ℝ] V w.proj :=
  (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ _ +
    (ContinuousLinearMap.postcomp (TangentSpace I w.proj)
      ((cov.fiberwiseChartVertical I' Φ w).comp
        ((J.toEndomorphism (Φ w).2).comp (fiberwiseDeriv I I' Φ w)))).comp
      (ContinuousLinearMap.precomp (V w.proj) (j.toEndomorphism w.proj)))

/-- The value of the coefficient of the Cauchy–Riemann operator in the chart `Φ`. -/
theorem cauchyRiemannMapChartCoeff_apply (Φ : TotalSpace F V → M × N) (w : TotalSpace F V)
    (α : TangentSpace I w.proj →L[ℝ] V w.proj) :
    cauchyRiemannMapChartCoeff j J cov Φ w α = (2⁻¹ : ℝ) • (α +
      ((cov.fiberwiseChartVertical I' Φ w).comp
        ((J.toEndomorphism (Φ w).2).comp (fiberwiseDeriv I I' Φ w))).comp
          (α.comp (j.toEndomorphism w.proj))) :=
  (rfl)

/-- The vertical part `P` intertwines the coefficient in the chart with
`β ↦ ½ (β + J ∘ β ∘ j)`. -/
theorem cauchyRiemannMapChartCoeff_fiberwiseChartVertical_comp {n : ℕ∞ω} (hn : n ≠ 0)
    {Φ : PartialDiffeomorph (I.prod 𝓘(ℝ, F)) (I.prod I') (TotalSpace F V) (M × N) n}
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj)
    {w : TotalSpace F V} (hw : w ∈ Φ.source)
    (β : TangentSpace I w.proj →L[ℝ] TangentSpace I' (Φ w).2) :
    cauchyRiemannMapChartCoeff j J cov Φ w ((cov.fiberwiseChartVertical I' Φ w).comp β) =
      (cov.fiberwiseChartVertical I' Φ w).comp ((2⁻¹ : ℝ) • (β +
        (J.toEndomorphism (Φ w).2).comp (β.comp (j.toEndomorphism w.proj)))) := by
  ext v
  simp only [cauchyRiemannMapChartCoeff_apply, ContinuousLinearMap.comp_apply, smul_apply,
    add_apply, map_smul, map_add, cov.fiberwiseDeriv_fiberwiseChartVertical hn hproj hw]

/-- The coefficient of the Cauchy–Riemann operator in the chart `Φ` is idempotent on the source of
`Φ`: it corresponds under `P` to the projection of `Hom(TM, TN)` onto the antilinear maps. -/
theorem cauchyRiemannMapChartCoeff_cauchyRiemannMapChartCoeff {n : ℕ∞ω} (hn : n ≠ 0)
    {Φ : PartialDiffeomorph (I.prod 𝓘(ℝ, F)) (I.prod I') (TotalSpace F V) (M × N) n}
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {w : TotalSpace F V} (hw : w ∈ Φ.source)
    (α : TangentSpace I w.proj →L[ℝ] V w.proj) :
    cauchyRiemannMapChartCoeff j J cov Φ w (cauchyRiemannMapChartCoeff j J cov Φ w α) =
      cauchyRiemannMapChartCoeff j J cov Φ w α := by
  have hα : α = (cov.fiberwiseChartVertical I' Φ w).comp ((fiberwiseDeriv I I' Φ w).comp α) := by
    ext v
    exact (cov.fiberwiseChartVertical_fiberwiseDeriv hn hproj hw _).symm
  rw [hα, cauchyRiemannMapChartCoeff_fiberwiseChartVertical_comp j J cov hn hproj hw,
    cauchyRiemannMapChartCoeff_fiberwiseChartVertical_comp j J cov hn hproj hw]
  congr 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, add_apply, map_smul, map_add,
    J.apply_apply, j.apply_apply, map_neg, neg_neg]
  module

/-- The coefficient of the Cauchy–Riemann operator in the chart `Φ`, for the structures of a smooth
family with parameters in a normed space, depends smoothly on the parameter and the point of the
total space, jointly. -/
theorem contMDiffAt_cauchyRiemannMapChartCoeff_freezeSmooth [FiniteDimensional ℝ E] [T2Space M]
    [cov.ContMDiffCovariantDerivative ∞] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (J : ContMDiffAlmostComplexStructureFamily I' N 𝓘(ℝ, P) P ⊤)
    {Φ : PartialDiffeomorph (I.prod 𝓘(ℝ, F)) (I.prod I') (TotalSpace F V) (M × N) ∞}
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {q₀ : P × TotalSpace F V} (hq₀ : q₀.2 ∈ Φ.source) :
    ContMDiffAt (𝓘(ℝ, P).prod (I.prod 𝓘(ℝ, F))) (I.prod 𝓘(ℝ, (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F)) ∞
      (fun q : P × TotalSpace F V ↦ TotalSpace.mk' ((E →L[ℝ] F) →L[ℝ] E →L[ℝ] F)
        (E := fun x ↦ (TangentSpace I x →L[ℝ] V x) →L[ℝ] TangentSpace I x →L[ℝ] V x) q.2.proj
        (cauchyRiemannMapChartCoeff j (J.freezeSmooth q.1) cov Φ q.2)) q₀ := by
  have hπ : ContMDiffAt (𝓘(ℝ, P).prod (I.prod 𝓘(ℝ, F))) I ∞
      (fun q : P × TotalSpace F V ↦ q.2.proj) q₀ :=
    (contMDiff_proj V _).comp q₀ contMDiffAt_snd
  have hQ := cov.contMDiffAt_fiberwiseChartVertical_comp_comp_fiberwiseDeriv_prodMk hproj hq₀
    (B := fun a y ↦ J.tangentEndomorphism (a, y)) (J.contMDiff_tangentEndomorphism _)
  refine contMDiffAt_hom_along_of_forall_contMDiffAt (F₁ := E →L[ℝ] F) (F₂ := E →L[ℝ] F)
    (E₁ := fun x ↦ TangentSpace I x →L[ℝ] V x) (W := fun x ↦ TangentSpace I x →L[ℝ] V x)
    fun s hs ↦ ?_
  have hs' := hs.comp q₀ hπ
  have hj := (j.toEndomorphism.contMDiff _).comp q₀ hπ
  have hc := hQ.clm_bundle_comp (hs'.clm_bundle_comp hj)
  refine ((contMDiffAt_const (c := (2⁻¹ : ℝ))).smul_totalSpace
    (hs'.add_sectionAlong hc)).congr_of_eventuallyEq (.of_forall fun q ↦ ?_)
  simp only [cauchyRiemannMapChartCoeff_apply]
  have hJ : (J.freezeSmooth q.1).toEndomorphism (Φ q.2).2 =
      J.tangentEndomorphism (q.1, (Φ q.2).2) := by
    ext v
    rw [J.freezeSmooth_toEndomorphism, ← J.freeze_apply]
  rw [hJ]

/-- The coefficient of the Cauchy–Riemann operator in the chart `Φ` depends smoothly on the point of
the total space. -/
theorem contMDiffOn_cauchyRiemannMapChartCoeff [FiniteDimensional ℝ E] [T2Space M]
    [cov.ContMDiffCovariantDerivative ∞]
    {Φ : PartialDiffeomorph (I.prod 𝓘(ℝ, F)) (I.prod I') (TotalSpace F V) (M × N) ∞}
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) :
    ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F)) ∞
      (fun w ↦ TotalSpace.mk' ((E →L[ℝ] F) →L[ℝ] E →L[ℝ] F)
        (E := fun x ↦ (TangentSpace I x →L[ℝ] V x) →L[ℝ] TangentSpace I x →L[ℝ] V x) w.proj
        (cauchyRiemannMapChartCoeff j J cov Φ w)) Φ.source := fun w hw ↦ by
  have h := (contMDiffAt_cauchyRiemannMapChartCoeff_freezeSmooth j cov
    (.const (IP := 𝓘(ℝ, ℝ)) (P := ℝ) (J.toContMDiff ⊤)) hproj (q₀ := (0, w)) hw).comp w
      (contMDiffAt_const.prodMk contMDiffAt_id)
  simp only [ContMDiffAlmostComplexStructureFamily.freezeSmooth_const] at h
  exact h.contMDiffWithinAt

end Coefficient

namespace SobolevSection

section Smooth

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  (j : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) (J : SmoothAlmostComplexStructure I' N)
  (cov : CovariantDerivative 𝓘(ℝ, E) F V) [cov.ContMDiffCovariantDerivative ∞]
  {A : FiniteBundleAtlas E M F V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hp : (finrank ℝ E : ℝ≥0∞) < p)

/-- The coefficient `cauchyRiemannMapChartCoeff` along a section `ξ ∈ W^{1,p}(V)`, for `p` above the
dimension of `M`, as a bounded operator on `L^p(Hom(TM, V))`: multiplication by the superposition of
the coefficient with `ξ`, a section of class `L^∞` (`represents_cauchyRiemannMapChartCoeffL`). -/
def cauchyRiemannMapChartCoeffL
    (Φ : PartialDiffeomorph (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod I') (TotalSpace F V) (M × N) ∞)
    (ξ : SobolevSection A μ p 1) :
    SobolevSection A.tangentHom μ p 0 →L[ℝ] SobolevSection A.tangentHom μ p 0 :=
  homMulTopL A.tangentHom A.tangentHom.closure_dom_subset_baseSet
    (toLinftyL (HasContinuousRepresentatives.of_finrank_lt hp)
      (superposition (A.tangentHom.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet)
        (fun x v ↦ cauchyRiemannMapChartCoeff j J cov Φ ⟨x, v⟩) ξ))

omit [cov.ContMDiffCovariantDerivative ∞] in
/-- The coefficient operator along `ξ` is multiplication by the `L^∞` section obtained from the
superposition of `cauchyRiemannMapChartCoeff` with `ξ`. -/
theorem cauchyRiemannMapChartCoeffL_def
    (Φ : PartialDiffeomorph (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod I') (TotalSpace F V) (M × N) ∞)
    (ξ : SobolevSection A μ p 1) :
    cauchyRiemannMapChartCoeffL j J cov hp Φ ξ =
      homMulTopL A.tangentHom A.tangentHom.closure_dom_subset_baseSet
        (toLinftyL (HasContinuousRepresentatives.of_finrank_lt hp)
          (superposition (A.tangentHom.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet)
            (fun x v ↦ cauchyRiemannMapChartCoeff j J cov Φ ⟨x, v⟩) ξ)) :=
  (rfl)

/-- **The Cauchy–Riemann section in a chart of the space of maps.** For `p` above the dimension of
the closed manifold `M`, this is the map from `W^{1,p}(V)` to `L^p(Hom(TM, V))` which sends a
section `ξ` with values in the source of `Φ` to `P ∘ ½ (Df + J(f) ∘ Df ∘ j)`, for the map
`f x = (Φ (x, ξ x)).2` with weak differential `Df` (`represents_cauchyRiemannMapChart`). It is
defined as the coefficient `cauchyRiemannMapChartCoeffL` along `ξ`, applied to the transported
derivative `mapChartDeriv`.

Its values lie in the image under `P` of the `(j, J(f))`-antilinear maps, a subbundle of half the
rank of `Hom(TM, V)`, so at a zero its derivative is not onto `L^p(Hom(TM, V))`. It is not the
map `F_u` of McDuff and Salamon, which takes values in the `(0, 1)`-forms. -/
def cauchyRiemannMapChart
    (Φ : PartialDiffeomorph (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod I') (TotalSpace F V) (M × N) ∞)
    (ξ : SobolevSection A μ p 1) : SobolevSection A.tangentHom μ p 0 :=
  cauchyRiemannMapChartCoeffL j J cov hp Φ ξ (mapChartDeriv cov Φ ξ)

/-- The Cauchy–Riemann section in the chart `Φ` is the coefficient operator
`cauchyRiemannMapChartCoeffL` along `ξ`, applied to the transported derivative `mapChartDeriv`. -/
theorem cauchyRiemannMapChart_def
    (Φ : PartialDiffeomorph (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod I') (TotalSpace F V) (M × N) ∞)
    (ξ : SobolevSection A μ p 1) :
    cauchyRiemannMapChart j J cov hp Φ ξ =
      cauchyRiemannMapChartCoeffL j J cov hp Φ ξ (mapChartDeriv cov Φ ξ) :=
  (rfl)

variable {Φ : PartialDiffeomorph (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod I') (TotalSpace F V)
  (M × N) ∞}

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  (J : ContMDiffAlmostComplexStructureFamily I' N 𝓘(ℝ, P) P ⊤)
  (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {ξ₀ : SobolevSection A μ p 1}
  (hξ₀ : ∀ x, TotalSpace.mk' F x (toSection ξ₀ x) ∈ Φ.source) (a₀ : P)

include hproj hξ₀

include hp in
/-- The superposition of the coefficients for the structures of a smooth family is smooth in the
parameter and the section, jointly. -/
theorem contDiffAt_superposition_cauchyRiemannMapChartCoeff_freezeSmooth :
    ContDiffAt ℝ ∞ (fun q : P × SobolevSection A μ p 1 ↦
      superposition (A.tangentHom.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet)
        (fun x v ↦ cauchyRiemannMapChartCoeff j (J.freezeSmooth q.1) cov Φ ⟨x, v⟩) q.2)
      (a₀, ξ₀) := by
  have := A.t2Space
  exact contDiffAt_superposition_prodMk (μ := μ) (p := p) (A := A) (w := ξ₀) (a := a₀)
    (Ψ := fun a x v ↦ cauchyRiemannMapChartCoeff j (J.freezeSmooth a) cov Φ ⟨x, v⟩)
    (A.tangentHom.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) (.of_finrank_lt hp) ⊤
    fun x ↦ contMDiffAt_cauchyRiemannMapChartCoeff_freezeSmooth j cov J hproj (hξ₀ x)

/-- The coefficient operators for the structures of a smooth family are smooth in the section and
the parameter, jointly, in the operator norm. -/
theorem contDiffAt_cauchyRiemannMapChartCoeffL_freezeSmooth :
    ContDiffAt ℝ ∞ (fun q : SobolevSection A μ p 1 × P ↦
      cauchyRiemannMapChartCoeffL j (J.freezeSmooth q.2) cov hp Φ q.1) (ξ₀, a₀) :=
  (ContinuousLinearMap.contDiff (𝕜 := ℝ)
    (F := SobolevSection A.tangentHom μ p 0 →L[ℝ] SobolevSection A.tangentHom μ p 0)
    ((homMulTopL (μ := μ) (p := p) (k := 0) A.tangentHom
      A.tangentHom.closure_dom_subset_baseSet).comp
        (toLinftyL (.of_finrank_lt hp)))).contDiffAt.comp (ξ₀, a₀)
    ((contDiffAt_superposition_cauchyRiemannMapChartCoeff_freezeSmooth j cov hp J hproj hξ₀
      a₀).comp (ξ₀, a₀) (contDiffAt_snd.prodMk contDiffAt_fst))

/-- **The Cauchy–Riemann section is smooth in the map and the almost complex structure.** For a
smooth family `J_a` of almost complex structures on `N` with parameters in a Banach space, the
Cauchy–Riemann section in a chart of the space of maps is a smooth function of `(ξ, a)`. -/
theorem contDiffAt_cauchyRiemannMapChart_freezeSmooth :
    ContDiffAt ℝ ∞ (fun q : SobolevSection A μ p 1 × P ↦
      cauchyRiemannMapChart j (J.freezeSmooth q.2) cov hp Φ q.1) (ξ₀, a₀) := by
  have := A.t2Space
  simp only [cauchyRiemannMapChart_def]
  exact (contDiffAt_cauchyRiemannMapChartCoeffL_freezeSmooth j cov hp J hproj hξ₀ a₀).clm_apply
    (((contDiffOn_mapChartDeriv cov (.of_finrank_lt hp) hproj).contDiffAt
      ((isOpen_setOfPred_forall_mk_toSection_mem (.of_finrank_lt hp) Φ.open_source).mem_nhds
        hξ₀)).comp (ξ₀, a₀) contDiffAt_fst)

end Family

/-- The coefficient operator along `ξ` is smooth in `ξ`, in the operator norm. -/
theorem contDiffOn_cauchyRiemannMapChartCoeffL (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) :
    ContDiffOn ℝ ∞ (cauchyRiemannMapChartCoeffL j J cov hp Φ : SobolevSection A μ p 1 → _)
      {ξ | ∀ x, TotalSpace.mk' F x (toSection ξ x) ∈ Φ.source} := fun ξ hξ ↦ by
  have h := (contDiffAt_cauchyRiemannMapChartCoeffL_freezeSmooth j cov hp
    (.const (IP := 𝓘(ℝ, ℝ)) (P := ℝ) (J.toContMDiff ⊤)) hproj hξ 0).comp ξ
      (contDiffAt_id.prodMk contDiffAt_const)
  simp only [Function.comp_def, ContMDiffAlmostComplexStructureFamily.freezeSmooth_const] at h
  exact h.contDiffWithinAt

/-- The coefficient operator along `ξ` acts on representatives by the coefficient at the points
`(x, ξ x)`. -/
theorem represents_cauchyRiemannMapChartCoeffL (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj)
    {ξ : SobolevSection A μ p 1} (hξ : ∀ x, TotalSpace.mk' F x (toSection ξ x) ∈ Φ.source)
    {η : SobolevSection A.tangentHom μ p 0} {s : ∀ x, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x}
    (hs : η.Represents s) :
    (cauchyRiemannMapChartCoeffL j J cov hp Φ ξ η).Represents fun x ↦
      cauchyRiemannMapChartCoeff j J cov Φ ⟨x, toSection ξ x⟩ (s x) := by
  have := A.t2Space
  have h : HasContinuousRepresentatives A μ p 1 := .of_finrank_lt hp
  exact represents_homMulTopL A.tangentHom A.tangentHom.closure_dom_subset_baseSet
    ((represents_toLinftyL_iff (.of_finrank_lt hp)).2 (represents_superposition
      (A.tangentHom.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) h
      (w := ξ) (Φ := fun x v ↦ cauchyRiemannMapChartCoeff j J cov Φ ⟨x, v⟩) fun x ↦
        ((contMDiffOn_cauchyRiemannMapChartCoeff j J cov hproj).contMDiffAt
          (Φ.open_source.mem_nhds (hξ x))).of_le (by simp))) hs

/-- **The Cauchy–Riemann section is smooth.** In a chart of the space of maps, the Cauchy–Riemann
section is a smooth map from an open subset of the Banach space `W^{1,p}(V)` to the Banach space
`L^p(Hom(TM, V))`. The domain is open by
`TauCeti.SobolevSection.isOpen_setOfPred_forall_mk_toSection_mem`, applied to `Φ.open_source`. -/
theorem contDiffOn_cauchyRiemannMapChart (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) :
    ContDiffOn ℝ ∞ (cauchyRiemannMapChart j J cov hp Φ : SobolevSection A μ p 1 → _)
      {ξ | ∀ x, TotalSpace.mk' F x (toSection ξ x) ∈ Φ.source} := fun ξ hξ ↦ by
  have h := (contDiffAt_cauchyRiemannMapChart_freezeSmooth j cov hp
    (.const (IP := 𝓘(ℝ, ℝ)) (P := ℝ) (J.toContMDiff ⊤)) hproj hξ 0).comp ξ
      (contDiffAt_id.prodMk contDiffAt_const)
  simp only [Function.comp_def, ContMDiffAlmostComplexStructureFamily.freezeSmooth_const] at h
  exact h.contDiffWithinAt

/-- The coefficient operator along `ξ` fixes the Cauchy–Riemann section at `ξ`: it is idempotent,
and the Cauchy–Riemann section lies in its range. -/
theorem cauchyRiemannMapChartCoeffL_cauchyRiemannMapChart
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {ξ : SobolevSection A μ p 1}
    (hξ : ∀ x, TotalSpace.mk' F x (toSection ξ x) ∈ Φ.source) :
    cauchyRiemannMapChartCoeffL j J cov hp Φ ξ (cauchyRiemannMapChart j J cov hp Φ ξ) =
      cauchyRiemannMapChart j J cov hp Φ ξ := by
  have h₁ := represents_cauchyRiemannMapChartCoeffL j J cov hp hproj hξ
    (mapChartDeriv cov Φ ξ).represents_representative
  have h₂ := represents_cauchyRiemannMapChartCoeffL j J cov hp hproj hξ h₁
  simp only [cauchyRiemannMapChartCoeff_cauchyRiemannMapChartCoeff j J cov
    (by simp : (∞ : ℕ∞ω) ≠ 0) hproj (hξ _)] at h₂
  rw [cauchyRiemannMapChart_def]
  exact SobolevSection.eq_of_ae_eq_coord h₂ h₁

/-- If the transported derivative at `ξ` is represented by `P ∘ Df`, then the Cauchy–Riemann section
at `ξ` is represented by `P ∘ ½ (Df + J(f) ∘ Df ∘ j)`. -/
theorem represents_cauchyRiemannMapChart_of_represents
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {ξ : SobolevSection A μ p 1}
    (hξ : ∀ x, TotalSpace.mk' F x (toSection ξ x) ∈ Φ.source)
    {Df : ∀ x, TangentSpace 𝓘(ℝ, E) x →L[ℝ]
      TangentSpace I' (Φ (TotalSpace.mk' F x (toSection ξ x))).2}
    (hDf : (mapChartDeriv cov Φ ξ).Represents fun x ↦
      (cov.fiberwiseChartVertical I' Φ ⟨x, toSection ξ x⟩).comp (Df x)) :
    (cauchyRiemannMapChart j J cov hp Φ ξ).Represents fun x ↦
      (cov.fiberwiseChartVertical I' Φ ⟨x, toSection ξ x⟩).comp ((2⁻¹ : ℝ) • (Df x +
        (J.toEndomorphism (Φ (TotalSpace.mk' F x (toSection ξ x))).2).comp
          ((Df x).comp (j.toEndomorphism x)))) := by
  have hF := represents_cauchyRiemannMapChartCoeffL j J cov hp hproj hξ hDf
  rw [← cauchyRiemannMapChart_def] at hF
  convert hF using 1
  exact funext fun x ↦
    (cauchyRiemannMapChartCoeff_fiberwiseChartVertical_comp j J cov (by simp) hproj (hξ x) _).symm

end Smooth

section Zero

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  (j : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) (J : SmoothAlmostComplexStructure I' N)
  (cov : CovariantDerivative 𝓘(ℝ, E) F V) [cov.ContMDiffCovariantDerivative ∞]
  {A : FiniteBundleAtlas E M F V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hp : (finrank ℝ E : ℝ≥0∞) < p)
  {Φ : PartialDiffeomorph (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod I') (TotalSpace F V) (M × N) ∞}
  (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {ξ : SobolevSection A volume p 1}
  (hξ : ∀ x, TotalSpace.mk' F x (toSection ξ x) ∈ Φ.source)

include hproj hξ

/-- **The value of the Cauchy–Riemann section in a chart.** If `Df` is a weak differential of the
map `f x = (Φ (x, ξ x)).2`, then the Cauchy–Riemann section at `ξ` is represented by
`P ∘ ½ (Df + J(f) ∘ Df ∘ j)`. -/
theorem represents_cauchyRiemannMapChart
    {Df : ∀ x, TangentSpace 𝓘(ℝ, E) x →L[ℝ]
      TangentSpace I' (Φ (TotalSpace.mk' F x (toSection ξ x))).2}
    (hDf : HasWeakMFDerivMap 𝓘(ℝ, E) I' (fun x ↦ (Φ (TotalSpace.mk' F x (toSection ξ x))).2) Df) :
    (cauchyRiemannMapChart j J cov hp Φ ξ).Represents fun x ↦
      (cov.fiberwiseChartVertical I' Φ ⟨x, toSection ξ x⟩).comp ((2⁻¹ : ℝ) • (Df x +
        (J.toEndomorphism (Φ (TotalSpace.mk' F x (toSection ξ x))).2).comp
          ((Df x).comp (j.toEndomorphism x)))) :=
  represents_cauchyRiemannMapChart_of_represents j J cov hp hproj hξ
    (represents_mapChartDeriv cov (.of_finrank_lt hp) hproj hξ hDf)

/-- If the map `f x = (Φ (x, ξ x)).2` is of class `C¹`, then the Cauchy–Riemann section at `ξ` is
represented by `P ∘ ∂bar f`, for the classical Cauchy–Riemann section `∂bar f` of `f`. -/
theorem represents_cauchyRiemannMapChart_cauchyRiemannSection
    (hf : ContMDiff 𝓘(ℝ, E) I' 1 fun x ↦ (Φ (TotalSpace.mk' F x (toSection ξ x))).2) :
    (cauchyRiemannMapChart j J cov hp Φ ξ).Represents fun x ↦
      (cov.fiberwiseChartVertical I' Φ ⟨x, toSection ξ x⟩).comp
        (cauchyRiemannSection j J (fun x ↦ (Φ (TotalSpace.mk' F x (toSection ξ x))).2) x) := by
  have : IsManifold I' 1 N := .of_le (n := ∞) (by simp)
  simpa only [cauchyRiemannSection_def] using
    represents_cauchyRiemannMapChart j J cov hp hproj hξ hf.hasWeakMFDerivMap_mfderiv

/-- The Cauchy–Riemann section vanishes at `ξ` exactly when a weak differential `Df` of the map
`f x = (Φ (x, ξ x)).2` satisfies `Df + J(f) ∘ Df ∘ j = 0` almost everywhere. -/
theorem cauchyRiemannMapChart_eq_zero_iff
    {Df : ∀ x, TangentSpace 𝓘(ℝ, E) x →L[ℝ]
      TangentSpace I' (Φ (TotalSpace.mk' F x (toSection ξ x))).2}
    (hDf : HasWeakMFDerivMap 𝓘(ℝ, E) I' (fun x ↦ (Φ (TotalSpace.mk' F x (toSection ξ x))).2) Df) :
    cauchyRiemannMapChart j J cov hp Φ ξ = 0 ↔
      ∀ᶠ x in Manifold.ae 𝓘(ℝ, E) M, Df x +
        (J.toEndomorphism (Φ (TotalSpace.mk' F x (toSection ξ x))).2).comp
          ((Df x).comp (j.toEndomorphism x)) = 0 := by
  rw [(represents_cauchyRiemannMapChart j J cov hp hproj hξ hDf).eq_zero_iff]
  refine Filter.eventually_congr (.of_forall fun x ↦ ?_)
  -- `P` is injective, since the fibre derivative is a left inverse of it.
  have hP : Function.Injective (cov.fiberwiseChartVertical I' Φ ⟨x, toSection ξ x⟩) :=
    Function.LeftInverse.injective
      (cov.fiberwiseDeriv_fiberwiseChartVertical (by simp) hproj (hξ x))
  refine Iff.trans ?_ ((ContinuousLinearMap.cancel_left' hP (f₂ := 0)).trans
    (smul_eq_zero_iff_right (inv_ne_zero (two_ne_zero' ℝ))))
  rw [ContinuousLinearMap.comp_zero]

/-- If the map `f x = (Φ (x, ξ x)).2` is of class `C¹`, then the Cauchy–Riemann section vanishes at
`ξ` exactly when `f` is pseudoholomorphic. -/
theorem cauchyRiemannMapChart_eq_zero_iff_isPseudoholomorphic_of_contMDiff
    (hf : ContMDiff 𝓘(ℝ, E) I' 1 fun x ↦ (Φ (TotalSpace.mk' F x (toSection ξ x))).2) :
    cauchyRiemannMapChart j J cov hp Φ ξ = 0 ↔
      IsPseudoholomorphic j J fun x ↦ (Φ (TotalSpace.mk' F x (toSection ξ x))).2 := by
  have : IsManifold I' 1 N := .of_le (n := ∞) (by simp)
  rw [cauchyRiemannMapChart_eq_zero_iff j J cov hp hproj hξ hf.hasWeakMFDerivMap_mfderiv,
    isPseudoholomorphic_iff_ae_cauchyRiemannSection_eq_zero hf]
  refine Filter.eventually_congr (.of_forall fun x ↦ ?_)
  rw [cauchyRiemannSection_def, smul_eq_zero_iff_right (inv_ne_zero (two_ne_zero' ℝ))]

/-- **The Cauchy–Riemann section does not depend on the connection.** Two smooth connections on `V`
give the same Cauchy–Riemann section at every `ξ` with values in the source of the chart. -/
theorem cauchyRiemannMapChart_eq (cov' : CovariantDerivative 𝓘(ℝ, E) F V)
    [cov'.ContMDiffCovariantDerivative ∞] :
    cauchyRiemannMapChart j J cov hp Φ ξ = cauchyRiemannMapChart j J cov' hp Φ ξ := by
  have := A.compactSpace
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  have : IsManifold I' 1 N := .of_le (n := ∞) (by simp)
  obtain ⟨Df, hDf⟩ :=
    (isSobolevMap_snd_comp_toSection (.of_finrank_lt hp) (by simp) hξ).exists_hasWeakMFDerivMap
  refine ((represents_cauchyRiemannMapChart j J cov hp hproj hξ hDf).eq_iff_ae_eq
    (represents_cauchyRiemannMapChart j J cov' hp hproj hξ hDf)).2 (.of_forall fun x ↦ ?_)
  rw [cov.fiberwiseChartVertical_eq cov' (by simp) hproj (hξ x)]

omit hξ in
/-- **The Cauchy–Riemann section does not depend on the exponent.** For `dim M < p ≤ q`, the
Cauchy–Riemann section on `W^{1,p}(V)` at the image of `ξ ∈ W^{1,q}(V)` with values in the source of
`Φ` is the image in `L^p(Hom(TM, V))` of the Cauchy–Riemann section on `W^{1,q}(V)` at `ξ`. -/
theorem cauchyRiemannMapChart_ofExponentLEL {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q)
    {ξ : SobolevSection A volume q 1}
    (hξ : ∀ x, TotalSpace.mk' F x (toSection ξ x) ∈ Φ.source) :
    cauchyRiemannMapChart j J cov hp Φ (A.sectionChartData.ofExponentLEL volume 1 hpq ξ) =
      A.tangentHom.sectionChartData.ofExponentLEL volume 0 hpq
        (cauchyRiemannMapChart j J cov (hp.trans_le hpq) Φ ξ) := by
  have := A.compactSpace
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  have : IsManifold I' 1 N := .of_le (n := ∞) (by simp)
  have hq := hp.trans_le hpq
  obtain ⟨Df, hDf⟩ :=
    (isSobolevMap_snd_comp_toSection (.of_finrank_lt hq) (by simp) hξ).exists_hasWeakMFDerivMap
  have hrep := represents_cauchyRiemannMapChart j J cov hq hproj hξ hDf
  have hs := toSection_ofExponentLEL hpq (.of_finrank_lt hq) ξ
  -- The two sections have the same continuous representative, hence the same weak differential.
  generalize toSection ξ = s at hξ Df hDf hrep hs
  subst hs
  exact eq_of_ae_eq_coord (represents_cauchyRiemannMapChart j J cov hp hproj hξ hDf)
    fun i ↦ (chartValueL_ofExponentLEL_ae_eq hpq _ i).trans (hrep i)

end Zero

section RiemannSurface

open scoped TauCeti.ComplexManifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : S → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  (J : SmoothAlmostComplexStructure I' N)
  (cov : CovariantDerivative 𝓘(ℝ, ℂ) F V) [cov.ContMDiffCovariantDerivative ∞]
  {A : FiniteBundleAtlas ℂ S F V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hp : (finrank ℝ ℂ : ℝ≥0∞) < p)
  {Φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) (𝓘(ℝ, ℂ).prod I') (TotalSpace F V) (S × N) ∞}
  (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {ξ : SobolevSection A volume p 1}
  (hξ : ∀ x, TotalSpace.mk' F x (toSection ξ x) ∈ Φ.source)

include hproj hξ in
/-- **Zeros of the Cauchy–Riemann section are pseudoholomorphic curves.** On a closed Riemann
surface and for `p > 2`, the Cauchy–Riemann section vanishes at `ξ` exactly when the map
`f x = (Φ (x, ξ x)).2` is a smooth pseudoholomorphic curve. The smoothness is elliptic
regularity. -/
theorem cauchyRiemannMapChart_eq_zero_iff_contMDiff_and_isPseudoholomorphic :
    cauchyRiemannMapChart (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J cov hp Φ ξ = 0 ↔
      ContMDiff 𝓘(ℝ, ℂ) I' ∞ (fun x ↦ (Φ (TotalSpace.mk' F x (toSection ξ x))).2) ∧
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J
          fun x ↦ (Φ (TotalSpace.mk' F x (toSection ξ x))).2 := by
  have := A.compactSpace
  have : SecondCountableTopology S := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  have : IsManifold I' 1 N := .of_le (n := ∞) (by simp)
  have hu := isSobolevMap_snd_comp_toSection (.of_finrank_lt hp) (by simp) hξ
  obtain ⟨Df, hDf⟩ := hu.exists_hasWeakMFDerivMap
  rw [cauchyRiemannMapChart_eq_zero_iff _ J cov hp hproj hξ hDf]
  exact hu.ae_add_comp_eq_zero_iff_contMDiff_and_isPseudoholomorphic J (by simpa using hp) hDf

/-- On a closed Riemann surface and for `p > 2`, the chart of the space of maps defined by `Φ` is a
bijection from the zeros of the Cauchy–Riemann section in its source onto the smooth
pseudoholomorphic curves in its target. -/
theorem bijOn_mapChart_cauchyRiemannMapChart_eq_zero :
    letI e := mapChart Φ (HasContinuousRepresentatives.of_finrank_lt (A := A) hp) (by simp) hproj
    BijOn e
      {ξ ∈ e.source |
        cauchyRiemannMapChart (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J cov hp Φ ξ = 0}
      {f ∈ e.target | ContMDiff 𝓘(ℝ, ℂ) I' ∞ f ∧
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f} := by
  have : IsManifold I' 1 N := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, ℂ) 1 S := .of_le (n := ∞) (by simp)
  have h : HasContinuousRepresentatives A volume p 1 := .of_finrank_lt hp
  have hiff {ξ : SobolevSection A volume p 1} (hξ : ξ ∈ (mapChart Φ h (by simp) hproj).source) :
      cauchyRiemannMapChart (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J cov hp Φ ξ = 0 ↔
        ContMDiff 𝓘(ℝ, ℂ) I' ∞ (mapChart Φ h (by simp) hproj ξ) ∧ IsPseudoholomorphic
          (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J
            (mapChart Φ h (by simp) hproj ξ) := by
    rw [funext (mapChart_apply h _ hproj ξ)]
    exact cauchyRiemannMapChart_eq_zero_iff_contMDiff_and_isPseudoholomorphic J cov hp hproj
      (by simpa only [mapChart_source, mem_ofPred_eq] using hξ)
  have hI : (mapChart Φ h (by simp) hproj).IsImage
      {ξ | cauchyRiemannMapChart (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J cov hp Φ ξ =
        0}
      {f | ContMDiff 𝓘(ℝ, ℂ) I' ∞ f ∧
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f} :=
    fun _ hξ ↦ (hiff hξ).symm
  exact hI.restr.bijOn

end RiemannSurface

end SobolevSection

end TauCeti
