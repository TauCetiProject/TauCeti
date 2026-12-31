/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Basic
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Connection
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.Exponential
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.ZeroOne
import TauCeti.Analysis.Normed.Operator.FiniteDimensional
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Chart
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.AlmostEverywhere
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density

/-!
# The derivative of the Cauchy–Riemann section at a pseudoholomorphic curve

Let `u : (M, j) → (N, J)` be pseudoholomorphic and let `Φ (x, v) = (x, φ_x v)` be a fibrewise chart
from a vector bundle `V → M` to `M × N` with `φ_x 0 = u x`. A `W^{1,p}` section `ξ` of `V` with
`p > dim M` represents the map `f_ξ x = φ_x (ξ x)`, and the Cauchy–Riemann section of `f_ξ`, carried
back to `V` by the vertical part `P` of the connection along the fibres of `Φ`, is a smooth function
of `ξ` (`TauCeti.SobolevSection.cauchyRiemannMapChart`). This file computes its derivative at
`ξ = 0`.

Let `L_x : V_x → T_{u x} N` be the derivative of `φ_x` at `0`. For a `C²` section `ξ`, the
derivative at `0` in the direction `ξ` is `P (D (L ξ))`, where `D` is the linearization of the
Cauchy–Riemann operator at `u` written with any torsion-free connection on `N`. The section vanishes
at `u`, so only the value of `P` at the zero section enters.

Now let `M = S` be a Riemann surface, `V = u^*(TN, J)` and `L_x = id`, which holds for the
exponential map along `u`. Then `P` is the inverse of `L` along the zero section, and the derivative
of the Cauchy–Riemann section with values in the `(0,1)`-forms is the operator
`D_u : W^{1,p}(S, u^*TN) → L^p(S, Λ^{0,1} ⊗ u^*TN)`. Both sides are continuous in `ξ`, so it is
enough to compare them on smooth sections, which are dense for `p < ∞`.

For the exponential map along `u` on the real bundle `u^*TN`, both `L_x` and `P` along the zero
section are the identity. So the derivative at `0` of the Cauchy–Riemann section in the exponential
chart (`TauCeti.SobolevSection.cauchyRiemannExpChart`) sends a `C²` section `s` to the one-form
`D s = ½ (∇s + J(u) ∘ ∇s ∘ j) + ½ (∇_s J)(u) ∘ du ∘ j`
(`TauCeti.covariantCauchyRiemannLinearization`).

## Main results

* `TauCeti.tendsto_inv_smul_fiberwiseChartVertical_cauchyRiemannSection`: the pointwise derivative
  along a `C²` section.
* `TauCeti.SobolevSection.represents_fderiv_cauchyRiemannMapChart_zero`: the derivative at `0` of
  the Cauchy–Riemann section in the direction of a `C²` section.
* `TauCeti.fiberwiseDeriv_I_smul_of_eq_fiberEquiv`: for a fibrewise chart with `dφ_x(0) = id`, the
  fibre derivative along the zero section is complex linear.
* `TauCeti.SobolevSection.hasFDerivAt_cauchyRiemannZeroOneMapChart_zero`: along `u^*(TN, J)`, the
  derivative at `0` of the Cauchy–Riemann section with values in the `(0,1)`-forms is `D_u`.
* `TauCeti.tendsto_inv_smul_cauchyRiemannSection_riemannianExp`: the pointwise derivative along
  `t ↦ exp_u (t s)`.
* `TauCeti.SobolevSection.represents_fderiv_cauchyRiemannExpChart_zero`: the derivative at the zero
  section in the exponential chart, on sections of class `C²`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Proposition 3.1.1.
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology

universe u

namespace TauCeti

/-! ### Fibrewise charts -/

section FiberwiseChart

open TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

section Family

variable {cov' : CovariantDerivative I' E' (TangentSpace I' : N → Type _)}
  (j : SmoothAlmostComplexStructure I M) (J : SmoothAlmostComplexStructure I' N)
  {f : ℝ → M → N} {t₀ : ℝ} {x : M}

private theorem hasDerivAt_sectionCoord_cauchyRiemannSection_of_eq (ht : cov'.IsTorsionFree)
    (hf : ContMDiffAt (𝓘(ℝ).prod I) I' 2 (uncurry f) (t₀, x)) (hx : I.IsInteriorPoint x)
    {u : M → N} (hfu : f t₀ = u) {η : ∀ y, TangentSpace I' (u y)}
    (hη : ∀ y, (familyVariationField I' f t₀ y : E') = η y)
    (hu : IsPseudoholomorphicAt j J u x) (v : TangentSpace I x) :
    HasDerivAt (sectionCoord ℝ (F := E') (fun t ↦ f t x)
        (fun t ↦ cauchyRiemannSection j J (f t) x v) (u x))
      (covariantCauchyRiemannLinearization cov' j J u η x v) t₀ := by
  subst hfu
  obtain rfl : η = familyVariationField I' f t₀ := funext fun y ↦ (hη y).symm
  exact hasDerivAt_sectionCoord_cauchyRiemannSection j J ht hf hx hu v

end Family

section Fiberwise

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  (j : SmoothAlmostComplexStructure I M) (J : SmoothAlmostComplexStructure I' N)
  (cov : CovariantDerivative I F V)
  {Φ : PartialDiffeomorph (I.prod 𝓘(ℝ, F)) (I.prod I') (TotalSpace F V) (M × N) ∞}

/-- **The pointwise derivative of the Cauchy–Riemann section.** Let `u x = (Φ (x, 0)).2` be
pseudoholomorphic at `x`, let `ξ` be a section of `V` which is `C²` at `x`, and let
`f_t y = (Φ (y, t • ξ y)).2`. The Cauchy–Riemann section of `f_t` at `x`, carried back to `V_x` by
the vertical part of the connection along the fibres of `Φ`, has derivative
`P (D (L ξ))` at `t = 0`: here `L` is the fibre derivative of `Φ` along the zero section, `D` is the
linearization at `u` written with a torsion-free connection on `N`, and `P` is the vertical part at
`(x, 0)`. -/
theorem tendsto_inv_smul_fiberwiseChartVertical_cauchyRiemannSection [FiniteDimensional ℝ E]
    [T2Space M] [cov.ContMDiffCovariantDerivative ∞]
    {cov' : CovariantDerivative I' E' (TangentSpace I' : N → Type _)} (ht : cov'.IsTorsionFree)
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj)
    (h0 : ∀ x, TotalSpace.mk' F x (0 : V x) ∈ Φ.source) {ξ : ∀ y, V y} {x : M}
    (hξ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (fun y ↦ TotalSpace.mk' F y (ξ y)) x)
    (hx : I.IsInteriorPoint x)
    (hu : IsPseudoholomorphicAt j J (fun y ↦ (Φ (TotalSpace.mk' F y (0 : V y))).2) x)
    (v : TangentSpace I x) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • cov.fiberwiseChartVertical I' Φ (TotalSpace.mk' F x (t • ξ x))
        (cauchyRiemannSection j J (fun y ↦ (Φ (TotalSpace.mk' F y (t • ξ y))).2) x v)) (𝓝[≠] 0)
      (𝓝 (cov.fiberwiseChartVertical I' Φ (TotalSpace.mk' F x (0 : V x))
        (covariantCauchyRiemannLinearization cov' j J
          (fun y ↦ (Φ (TotalSpace.mk' F y (0 : V y))).2)
          (fun y ↦ fiberwiseDeriv I I' Φ (TotalSpace.mk' F y 0) (ξ y)) x v))) := by
  set u : M → N := fun y ↦ (Φ (TotalSpace.mk' F y (0 : V y))).2
  let f : ℝ → M → N := fun t y ↦ (Φ (TotalSpace.mk' F y (t • ξ y))).2
  have hfu : f 0 = u := funext fun y ↦ by simp only [f, u, zero_smul]
  have h0' : TotalSpace.mk' F x ((0 : ℝ) • ξ x) ∈ Φ.source := by simpa only [zero_smul] using h0 x
  have hf : ContMDiffAt (𝓘(ℝ).prod I) I' 2 (uncurry f) (0, x) :=
    contMDiffAt_snd_totalSpaceMk_smul ((Φ.contMDiffOn.contMDiffAt
      (Φ.open_source.mem_nhds h0')).of_le (by simp)) hξ
  set σ : E' := covariantCauchyRiemannLinearization cov' j J u
    (fun y ↦ fiberwiseDeriv I I' Φ (TotalSpace.mk' F y 0) (ξ y)) x v
  have hc : HasDerivAt (sectionCoord ℝ (F := E') (fun t ↦ f t x)
      (fun t ↦ cauchyRiemannSection j J (f t) x v) (f 0 x)) σ 0 := by
    rw [congrFun hfu x]
    refine hasDerivAt_sectionCoord_cauchyRiemannSection_of_eq j J ht hf hx hfu (fun y ↦ ?_) hu v
    rw [familyVariationField_apply]
    exact curveVelocity_snd_smul_eq_fiberwiseDeriv (Φ.mdifferentiableAt (by simp) (h0 y)) (ξ y)
  have hb0 : cauchyRiemannSection j J (f 0) x v = 0 := by
    rw [hfu, hu.cauchyRiemannSection_eq_zero, _root_.zero_apply]
  -- The base point of the vertical part at `t = 0` is `(x, 0 • ξ x)`, that is `(x, 0)`.
  let P (b : V x) : V x := cov.fiberwiseChartVertical I' Φ (TotalSpace.mk' F x b) σ
  have hP : P ((0 : ℝ) • ξ x) = P 0 := by rw [zero_smul]
  exact (cov.tendsto_inv_smul_fiberwiseChartVertical_apply hproj (v := fun t : ℝ ↦ t • ξ x)
    (by fun_prop) h0' (b := fun t ↦ cauchyRiemannSection j J (f t) x v) hb0 hc).trans_eq
      (congrArg 𝓝 hP)

end Fiberwise

namespace SobolevSection

section Derivative

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  (j : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) (J : SmoothAlmostComplexStructure I' N)
  (cov : CovariantDerivative 𝓘(ℝ, E) F V) [cov.ContMDiffCovariantDerivative ∞]
  {A : FiniteBundleAtlas E M F V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hp : (finrank ℝ E : ℝ≥0∞) < p)
  {Φ : PartialDiffeomorph (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod I') (TotalSpace F V) (M × N) ∞}
  (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj)
  (h0 : ∀ x, TotalSpace.mk' F x (0 : V x) ∈ Φ.source)

include hproj h0 in
/-- **The derivative of the Cauchy–Riemann section at a pseudoholomorphic curve.** If
`u x = (Φ (x, 0)).2` is pseudoholomorphic, then the derivative at `0` of
`TauCeti.SobolevSection.cauchyRiemannMapChart`, in the direction of the `W^{1,p}` section given by a
`C²` section `s` of `V`, is represented by `P (D (L s))`, where `L` is the fibre derivative of `Φ`
along the zero section, `D` is the linearization of the Cauchy–Riemann operator at `u` written with
a torsion-free connection on `N`, and `P` is the vertical part of the connection along the zero
section. -/
theorem represents_fderiv_cauchyRiemannMapChart_zero
    {cov' : CovariantDerivative I' E' (TangentSpace I' : N → Type _)} (ht : cov'.IsTorsionFree)
    (hu : IsPseudoholomorphic j J fun y ↦ (Φ (TotalSpace.mk' F y (0 : V y))).2)
    {s : Cₛ^((1 : ℕ) : ℕ∞ω)⟮𝓘(ℝ, E); F, V⟯}
    (hs : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 2 fun x ↦ TotalSpace.mk' F x (s x)) :
    (fderiv ℝ (cauchyRiemannMapChart j J cov hp Φ) 0
      (ofContMDiffSection A volume p 1 s)).Represents fun x ↦
        (cov.fiberwiseChartVertical I' Φ (TotalSpace.mk' F x 0)).comp
          (covariantCauchyRiemannLinearization cov' j J
            (fun y ↦ (Φ (TotalSpace.mk' F y (0 : V y))).2)
            (fun y ↦ fiberwiseDeriv 𝓘(ℝ, E) I' Φ (TotalSpace.mk' F y 0) (s y)) x) := by
  have := A.t2Space
  have : IsManifold 𝓘(ℝ, E) 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold I' 1 N := .of_le (n := ∞) (by simp)
  have h : HasContinuousRepresentatives A volume p 1 := .of_finrank_lt hp
  have hO := setOfPred_forall_mk_toSection_mem_mem_nhds_zero (A := A) (μ := volume) h
    Φ.open_source h0
  set G : SobolevSection A volume p 1 → _ := cauchyRiemannMapChart j J cov hp Φ
  set w := ofContMDiffSection A volume p 1 s
  have hw (t : ℝ) : toSection (t • w) = t • ⇑s := by
    rw [toSection_smul h, toSection_ofContMDiffSection]
  have hG0 : G 0 = 0 := by
    refine (cauchyRiemannMapChart_eq_zero_iff_isPseudoholomorphic_of_contMDiff j J cov hp hproj
      (mem_of_mem_nhds hO) ?_).2 ?_
    all_goals rw [toSection_zero h]
    · intro x
      exact (contMDiffAt_snd.comp x ((Φ.contMDiffOn.contMDiffAt
        (Φ.open_source.mem_nhds (h0 x))).comp x (Bundle.contMDiff_zeroSection ℝ V x))).of_le
          (by simp)
    · exact hu
  have hline : Tendsto (fun t : ℝ ↦ t⁻¹ • G (t • w)) (𝓝[≠] 0) (𝓝 (fderiv ℝ G 0 w)) := by
    have hd : DifferentiableAt ℝ G 0 := ((contDiffOn_cauchyRiemannMapChart j J cov hp
      hproj).contDiffAt hO).differentiableAt (by simp)
    refine (hd.hasFDerivAt.hasLineDerivAt w).tendsto_slope.congr fun t ↦ ?_
    rw [slope_def_module, zero_smul, add_zero, zero_add, hG0, sub_zero, sub_zero]
  have hmem : ∀ᶠ t : ℝ in 𝓝[≠] 0, t • w ∈ {ξ : SobolevSection A volume p 1 |
      ∀ x, TotalSpace.mk' F x (toSection ξ x) ∈ Φ.source} := by
    have hc : ContinuousAt (fun t : ℝ ↦ t • w) 0 := by fun_prop
    exact (hc.eventually_mem (by rwa [zero_smul])).filter_mono nhdsWithin_le_nhds
  refine Represents.of_tendsto (σ := fun t x ↦ t⁻¹ •
    (cov.fiberwiseChartVertical I' Φ (TotalSpace.mk' F x (t • s x))).comp
      (cauchyRiemannSection j J (fun y ↦ (Φ (TotalSpace.mk' F y (t • s y))).2) x)) ?_ hline
    (.of_forall fun x ↦ ?_)
  · filter_upwards [hmem] with t ht
    have hf : ContMDiff 𝓘(ℝ, E) I' 1
        fun x ↦ (Φ (TotalSpace.mk' F x (toSection (t • w) x))).2 := fun x ↦ by
      simp only [hw, Pi.smul_apply]
      exact contMDiffAt_snd.comp x (((Φ.contMDiffOn.contMDiffAt
        (Φ.open_source.mem_nhds (by simpa only [hw, Pi.smul_apply] using ht x))).of_le
          (by simp)).comp x ((contMDiff_const (c := t)).smul_totalSpace (hs.of_le (by simp)) x))
    have hr := (represents_cauchyRiemannMapChart_cauchyRiemannSection j J cov hp hproj ht hf).smul
      t⁻¹
    rwa [hw] at hr
  · -- Operators on the finite-dimensional `T_x M` converge when they converge at every vector.
    exact ContinuousLinearEquiv.tendsto_pointwise_iff_tendsto_of_finiteDimensional (E := E)
      ((trivializationAt F V x).continuousLinearEquivAt ℝ x
        (FiberBundle.mem_baseSet_trivializationAt F V x)) |>.1 fun v ↦
        tendsto_inv_smul_fiberwiseChartVertical_cauchyRiemannSection j J cov ht hproj h0 (hs x)
          BoundarylessManifold.isInteriorPoint (hu.isPseudoholomorphicAt x) v

end Derivative

end SobolevSection

/-- The linearization through a connection depends only on the map and on the field along it, also
when two equal maps are given by different expressions. -/
private theorem covariantCauchyRiemannLinearization_eq_of_eq
    (cov' : CovariantDerivative I' E' (TangentSpace I' : N → Type _))
    (j : SmoothAlmostComplexStructure I M) (J : SmoothAlmostComplexStructure I' N) {f g : M → N}
    (hfg : f = g) {ξ : ∀ y, TangentSpace I' (f y)} {η : ∀ y, TangentSpace I' (g y)}
    (hξ : ∀ y, (ξ y : E') = η y) (x : M) (v : TangentSpace I x) :
    (covariantCauchyRiemannLinearization cov' j J f ξ x v : E') =
      covariantCauchyRiemannLinearization cov' j J g η x v := by
  subst hfg
  obtain rfl : ξ = η := funext hξ
  rfl

section PseudoholomorphicCurve

open SmoothAlmostComplexStructure
open scoped TauCeti.ComplexManifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [I'.Boundaryless] {u : C^∞⟮𝓘(ℝ, ℂ), S; I', N⟯} {J : SmoothAlmostComplexStructure I' N}
  (hu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E' = 2 * finrank ℂ G)]

/-- `u^*(TN, J)` as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealMapChartLinearization :
    VectorBundle ℝ G (J.pullbackComplexStructure u).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G _

omit [I'.Boundaryless] [IsManifold 𝓘(ℂ) ∞ S] in
/-- Let `Φ (x, v) = (x, φ_x v)` be a map from `u^*(TN, J)` to `S × N` with `φ_x 0 = u x` and
`dφ_x(0) = id`. Then the derivative of `φ_x` at `0` is complex linear for `J`. -/
theorem fiberwiseDeriv_I_smul_of_eq_fiberEquiv
    {Φ : TotalSpace G (J.pullbackComplexStructure u).Fiber → S × N}
    (hΦu : ∀ x, (Φ (TotalSpace.mk' G x (0 : (J.pullbackComplexStructure u).Fiber x))).2 = u x)
    (hΦL : ∀ x (v : (J.pullbackComplexStructure u).Fiber x),
      (fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ (TotalSpace.mk' G x 0) v : E') =
        (J.pullbackComplexStructure u).fiberEquiv x v)
    (x : S) (v : (J.pullbackComplexStructure u).Fiber x) :
    fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ (TotalSpace.mk' G x 0) (Complex.I • v) =
      J.toEndomorphism (Φ (TotalSpace.mk' G x 0)).2
        (fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ (TotalSpace.mk' G x 0) v) := by
  -- The tangent spaces of `N` at `(Φ (x, 0)).2` and at `u x` are both `E'` by definition.
  have hJ {y y' : N} (hy : y = y') {a a' : E'} (ha : a = a') :
      (J.toEndomorphism y a : E') = J.toEndomorphism y' a' := by rw [hy, ha]
  exact (hΦL x _).trans (((J.pullbackComplexStructure u).fiberEquiv_I_smul x v).trans
    ((J.pullbackComplexStructure_apply_apply u x _).trans (hJ (hΦu x) (hΦL x v)).symm))

namespace SobolevSection

variable (cov : CovariantDerivative 𝓘(ℝ, ℂ) G (J.pullbackComplexStructure u).Fiber)
  {Φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) (𝓘(ℝ, ℂ).prod I')
    (TotalSpace G (J.pullbackComplexStructure u).Fiber) (S × N) ∞}
  (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj)
  (h0 : ∀ x, TotalSpace.mk' G x (0 : (J.pullbackComplexStructure u).Fiber x) ∈ Φ.source)
  (hΦu : ∀ x, (Φ (TotalSpace.mk' G x (0 : (J.pullbackComplexStructure u).Fiber x))).2 = u x)
  (hΦL : ∀ x (v : (J.pullbackComplexStructure u).Fiber x),
    (fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ (TotalSpace.mk' G x 0) v : E') =
      (J.pullbackComplexStructure u).fiberEquiv x v)

include hu hproj h0 hΦu hΦL in
private theorem fiberwiseChartVertical_comp_covariantCauchyRiemannLinearization
    {cov' : CovariantDerivative I' E' (TangentSpace I' : N → Type _)} (ht : cov'.IsTorsionFree)
    (ξ : ∀ x, (J.pullbackComplexStructure u).Fiber x) (x : S) :
    (cov.fiberwiseChartVertical I' Φ (TotalSpace.mk' G x 0)).comp
        (covariantCauchyRiemannLinearization cov' (ofComplexManifold ℂ S) J
          (fun y ↦ (Φ (TotalSpace.mk' G y (0 : (J.pullbackComplexStructure u).Fiber y))).2)
          (fun y ↦ fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ (TotalSpace.mk' G y 0) (ξ y)) x) =
      linearizedCauchyRiemannOperator u J ξ x := by
  ext v
  have h := (covariantCauchyRiemannLinearization_eq_of_eq cov' (ofComplexManifold ℂ S) J
    (funext hΦu)
    (η := fun y ↦ (J.pullbackComplexStructure u).fiberEquiv y (ξ y))
    (fun y ↦ hΦL y (ξ y)) x v).trans
      ((fiberEquiv_linearizedCauchyRiemannOperator_eq_covariantCauchyRiemannLinearization u J ht
        (hu.isPseudoholomorphicAt x) ξ v).symm.trans
          (hΦL x (linearizedCauchyRiemannOperator u J ξ x v)).symm)
  -- The tangent spaces of `N` at `(Φ (x, 0)).2` and at `u x` are both `E'` by definition, so `h`
  -- can be read in the first one.
  exact (congrArg (cov.fiberwiseChartVertical I' Φ (TotalSpace.mk' G x 0)) h).trans
    (cov.fiberwiseChartVertical_fiberwiseDeriv (by simp) hproj (h0 x) _)

variable [T2Space S] [cov.ContMDiffCovariantDerivative ∞]
  {A : FiniteBundleAtlas ℂ S G (J.pullbackComplexStructure u).Fiber} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hp : (finrank ℝ ℂ : ℝ≥0∞) < p)

include hproj h0 hΦu hΦL in
/-- **The derivative of the Cauchy–Riemann section along `u^*(TN, J)` is `D_u`.** Let `u` be a
pseudoholomorphic curve and let `Φ (x, v) = (x, φ_x v)` be a fibrewise chart from `u^*(TN, J)` to
`S × N` such that `φ_x 0 = u x` and the derivative of `φ_x` at `0` is the identity. For
`2 < p < ∞`, the derivative at `0` of the Cauchy–Riemann section with values in the `(0,1)`-forms is
the linearized Cauchy–Riemann operator
`D_u : W^{1,p}(S, u^*TN) → L^p(S, Λ^{0,1} ⊗ u^*TN)`. -/
theorem hasFDerivAt_cauchyRiemannZeroOneMapChart_zero (hp_top : p ≠ ⊤) :
    letI : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
    HasFDerivAt (cauchyRiemannZeroOneMapChart J cov hp Φ : SobolevSection A volume p 1 → _)
      ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G hu).sobolevL A
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J G hu) volume p) 0 := by
  let : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
  have : IsManifold 𝓘(ℝ, ℂ) 1 S := .of_le (n := ∞) (by simp)
  have : IsManifold I' 1 N := .of_le (n := ∞) (by simp)
  -- The computation of the derivative goes through a torsion-free connection on `N`.
  have ht := isTorsionFree_chartCovariantDerivative (I := I') (M := N)
  set D := (isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G hu).sobolevL A
    (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J G hu) volume p
  set K : SobolevSection A volume p 1 → _ :=
    cauchyRiemannMapChart (ofComplexManifold ℂ S) J cov hp Φ
  have hu' : IsPseudoholomorphic (ofComplexManifold ℂ S) J
      fun y ↦ (Φ (TotalSpace.mk' G y (0 : (J.pullbackComplexStructure u).Fiber y))).2 := by
    rwa [funext hΦu]
  -- The derivative of the unprojected section agrees with `D_u` on the dense smooth sections.
  have hK (w : SobolevSection A volume p 1) :
      fderiv ℝ K 0 w = (D w : SobolevSection A.tangentHom volume p 0) := by
    refine congrFun (Continuous.ext_on (dense_ofContMDiffSection_contMDiff A volume p 1 hp_top)
      (fderiv ℝ K 0).continuous (continuous_subtypeVal.comp D.continuous) ?_) w
    rintro _ ⟨s, hs, rfl⟩
    have h₁ := represents_fderiv_cauchyRiemannMapChart_zero (ofComplexManifold ℂ S) J cov hp hproj
      h0 (A := A) ht hu' (hs.of_le (by simp))
    simp only [fiberwiseChartVertical_comp_covariantCauchyRiemannLinearization hu cov hproj h0 hΦu
      hΦL ht] at h₁
    exact SobolevSection.eq_of_ae_eq_coord h₁ fun i ↦
      (FiniteBundleAtlas.ae_image_tangentHom_iff A volume i).2
        (IsRealCauchyRiemannOperator.chartValueL_sobolevL_ofContMDiffSection_ae A _ _ volume p s i)
  have hd : HasFDerivAt K (fderiv ℝ K 0) 0 := (((contDiffOn_cauchyRiemannMapChart
    (ofComplexManifold ℂ S) J cov hp hproj).contDiffAt
      (setOfPred_forall_mk_toSection_mem_mem_nhds_zero (A := A) (μ := volume)
        (.of_finrank_lt hp) Φ.open_source h0)).differentiableAt (by simp)).hasFDerivAt
  rw [show cauchyRiemannZeroOneMapChart J cov hp Φ = zeroOnePartSobolevL A volume p 0 ∘ K from
    funext (cauchyRiemannZeroOneMapChart_def J cov hp Φ)]
  refine ((zeroOnePartSobolevL A volume p 0).hasFDerivAt.comp 0 hd).congr_fderiv ?_
  ext1 w
  rw [ContinuousLinearMap.comp_apply, hK, zeroOnePartSobolevL_coe]

end SobolevSection

end PseudoholomorphicCurve

end FiberwiseChart

/-! ### The exponential chart -/

section Pointwise

open TauCeti.Manifold

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y)]
  {u : C(M, N)} (hu : ContMDiff I I' ∞ u)
  (j : SmoothAlmostComplexStructure I M) (J : SmoothAlmostComplexStructure I' N)
  (cov : CovariantDerivative I E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)))
  [cov.ContMDiffCovariantDerivative ∞]
  {cov' : CovariantDerivative I' E' (TangentSpace I' : N → Type _)}
  {U : Set N} {r : ℝ} (hU : IsOpen U)
  (hr : ∀ q ∈ U, Manifold.IsNormalDomain I' N q (Metric.ball 0 r))

/-- **The derivative of the Cauchy–Riemann section along the exponential map.** Let `u` be
pseudoholomorphic at `x` and let `s` be a section of `u^* TN` of class `C²` at `x`. Then the curve
`t ↦ P_{(x, t s x)} (∂bar_J (exp_u (t s)) x v)` in the fibre of `u^* TN` at `x`, which vanishes at
`t = 0`, has derivative `D_u s x v` there, for the linearization `D_u` written with any torsion-free
connection on `TN`. -/
theorem tendsto_inv_smul_cauchyRiemannSection_riemannianExp (ht : cov'.IsTorsionFree)
    {s : ∀ x, ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) x} {x : M} (hxU : u x ∈ U)
    (hr0 : 0 < r)
    (hs : ContMDiffAt I (I.prod 𝓘(ℝ, E')) 2 (fun y ↦ TotalSpace.mk' E' y (s y)) x)
    (hx : I.IsInteriorPoint x) (hJ : IsPseudoholomorphicAt j J u x) (v : TangentSpace I x) :
    haveI : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) I :=
      Bundle.Pullback.contMDiffVectorBundle hu
    Tendsto (fun t : ℝ ↦ t⁻¹ • cov.fiberwiseChartVertical I'
        (Manifold.riemannianExpGraphTube hu hU hr) ⟨x, t • s x⟩
        (cauchyRiemannSection j J (fun y ↦ Manifold.riemannianExp I' N (u y) (t • s y)) x v))
      (𝓝[≠] 0) (𝓝 (covariantCauchyRiemannLinearization cov' j J u s x v)) := by
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) I :=
    Bundle.Pullback.contMDiffVectorBundle hu
  have : IsManifold I' 1 N := .of_le (n := ∞) (by simp)
  have hΦs : TotalSpace.mk' E' (E := (u : M → N) *ᵖ (TangentSpace I' : N → Type _)) x
      ((0 : ℝ) • s x) ∈ (Manifold.riemannianExpGraphTube hu hU hr).source := by
    rw [zero_smul]
    exact (Manifold.mem_riemannianExpGraphTube_source hr hu hU).2 ⟨hxU, by simpa using hr0⟩
  let f : ℝ → M → N := fun t y ↦ Manifold.riemannianExp I' N (u y) (t • s y)
  have hf0 : f 0 = u := funext fun y ↦ by
    simp only [f, zero_smul]
    exact Manifold.riemannianExp_zero (I := I') (u y)
  have hf : ContMDiffAt (𝓘(ℝ).prod I) I' 2 (Function.uncurry f) (0, x) :=
    Manifold.contMDiffAt_uncurry_riemannianExp_smul hr hu hU (by simp) hs hΦs
  have hvar : ∀ y, familyVariationField I' f 0 y = s y := fun y ↦ by
    rw [familyVariationField_apply]
    exact Manifold.curveVelocity_riemannianExp_smul_zero (u y) (s y)
  have hd := hasDerivAt_sectionCoord_cauchyRiemannSection j J ht hf hx (by rwa [hf0]) v
  have hb0 : cauchyRiemannSection j J (f 0) x v = 0 := by
    rw [hf0, hJ.cauchyRiemannSection_eq_zero, _root_.zero_apply]
  -- The curve `t ↦ exp_{u x} (t • s x)`, read off the exponential map along `u`.
  have hγ (γ : ℝ → N) (h : γ = fun t ↦ f t x) :
      HasDerivAt (sectionCoord ℝ (F := E') (V := (TangentSpace I' : N → Type _)) γ
        (fun t ↦ cauchyRiemannSection j J (f t) x v) (γ 0))
        (covariantCauchyRiemannLinearization cov' j J (f 0) (familyVariationField I' f 0) x v)
        0 := by
    subst h
    exact hd
  have h := cov.tendsto_inv_smul_fiberwiseChartVertical_apply
    (Φ := Manifold.riemannianExpGraphTube hu hU hr)
    (fun _ _ ↦ by rw [Manifold.riemannianExpGraphTube_apply]) (x := x) (v := fun t : ℝ ↦ t • s x)
    (by fun_prop) hΦs (b := fun t ↦ cauchyRiemannSection j J (f t) x v) hb0
    (hγ _ (funext fun t ↦ by rw [Manifold.riemannianExpGraphTube_apply]))
  refine h.trans_eq (congrArg 𝓝 ?_)
  have hD : covariantCauchyRiemannLinearization cov' j J (f 0) (familyVariationField I' f 0) x v =
      covariantCauchyRiemannLinearization cov' j J u s x v := by
    rw [show familyVariationField I' f 0 = s from funext hvar, hf0]
  have hz : TotalSpace.mk' E' (E := (u : M → N) *ᵖ (TangentSpace I' : N → Type _)) x
      ((0 : ℝ) • s x) = ⟨x, 0⟩ := by rw [zero_smul]
  exact (congrArg₂ (fun (w : TotalSpace E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)))
    (c : E') ↦ (cov.fiberwiseChartVertical I' (Manifold.riemannianExpGraphTube hu hU hr) w c : E'))
      hz hD).trans
    (Manifold.fiberwiseChartVertical_riemannianExpGraphTube_zero hr hu hU cov hr0 hxU _)

end Pointwise

namespace SobolevSection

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
  {cov' : CovariantDerivative I' E' (TangentSpace I' : N → Type _)}
  {A : FiniteBundleAtlas E M E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _))}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (finrank ℝ E : ℝ≥0∞) < p)
  {U : Set N} {r : ℝ} (hU : IsOpen U)
  (hr : ∀ q ∈ U, Manifold.IsNormalDomain I' N q (Metric.ball 0 r))

/-- **The derivative of the Cauchy–Riemann section at a pseudoholomorphic map.** Let `u` be a smooth
pseudoholomorphic map from a closed manifold, with `u(M) ⊆ U`. If `w` in `W^{1,p}(u^* TN)`,
`p > dim M`, is represented by a section `s` of class `C²`, then the derivative at the zero section
of the Cauchy–Riemann section in the exponential chart sends `w` to the element of
`L^p(Hom(TM, u^* TN))` represented by `D_u s`, for the linearization `D_u` written with any
torsion-free connection on `TN`. -/
theorem represents_fderiv_cauchyRiemannExpChart_zero (ht' : cov'.IsTorsionFree)
    (huU : ∀ x, u x ∈ U) (hJ : IsPseudoholomorphic j J u) {w : SobolevSection A volume p 1}
    {s : ∀ x, ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) x}
    (hs : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E')) 2 (fun y ↦ TotalSpace.mk' E' y (s y)))
    (hw : w.Represents s) :
    (fderiv ℝ (cauchyRiemannExpChart (A := A) hu j J cov hp hU hr) 0 w).Represents fun x ↦
      covariantCauchyRiemannLinearization cov' j J u s x := by
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) 𝓘(ℝ, E) :=
    Bundle.Pullback.contMDiffVectorBundle hu
  have : IsManifold I' 1 N := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, E) 1 M := .of_le (n := ∞) (by simp)
  have : CompactSpace M := A.compactSpace
  have : T2Space M := A.t2Space
  have hc : HasContinuousRepresentatives A volume p 1 := .of_finrank_lt hp
  set F := cauchyRiemannExpChart (A := A) hu j J cov hp hU hr
  have hopen := isOpen_expChart_source (A := A) hu hc hU hr
  have h0 := zero_mem_expChart_source (A := A) hu hc hU hr huU
  have hF0 : F 0 = 0 :=
    (cauchyRiemannExpChart_zero_eq_zero_iff_isPseudoholomorphic hu j J cov hp hU hr huU).2 hJ
  have hd : HasFDerivAt F (fderiv ℝ F 0) 0 :=
    (((contDiffOn_cauchyRiemannExpChart hu j J cov hp hU hr).contDiffAt
      (hopen.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
  have hline := (hd.hasLineDerivAt w).tendsto_slope_zero
  simp only [zero_add, hF0, sub_zero] at hline
  have hts (t : ℝ) : toSection (t • w) = t • s := by
    rw [toSection_smul hc]
    congr 1
    exact (eq_toSection hs.continuous hw).symm
  have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] 0, t • w ∈ (expChart (A := A) hu hc hU hr).source :=
    nhdsWithin_le_nhds <| (by fun_prop : Continuous fun t : ℝ ↦ t • w).continuousAt
      |>.preimage_mem_nhds (hopen.mem_nhds (by simpa using h0))
  -- For small `t` the map `exp_u (t • s)` is as smooth as `s`.
  have hsm (t : ℝ) (ht : t • w ∈ (expChart (A := A) hu hc hU hr).source) :
      ContMDiff 𝓘(ℝ, E) I' 1 fun y ↦ Manifold.riemannianExp I' N (u y) (t • s y) := fun y ↦ by
    rw [expChart_source, mem_ofPred_eq, hts] at ht
    exact (Manifold.contMDiffAt_uncurry_riemannianExp_smul hr hu hU (by simp)
      ((hs y).of_le (by norm_num))
        ((Manifold.mem_riemannianExpGraphTube_source hr hu hU).2 (ht y))).comp y
          (contMDiffAt_const.prodMk contMDiffAt_id)
  refine Represents.of_tendsto (σ := fun t x ↦ t⁻¹ • (cov.fiberwiseChartVertical I'
    (Manifold.riemannianExpGraphTube hu hU hr) ⟨x, t • s x⟩).comp (cauchyRiemannSection j J
      (fun y ↦ Manifold.riemannianExp I' N (u y) (t • s y)) x)) ?_ hline
    (.of_forall fun x ↦ ?_)
  · filter_upwards [hsmall] with t ht
    have he : (expChart (A := A) hu hc hU hr (t • w) : M → N) =
        fun y ↦ Manifold.riemannianExp I' N (u y) (t • s y) := funext fun y ↦ by
      rw [expChart_apply, hts]
      rfl
    have h := represents_cauchyRiemannExpChart_cauchyRiemannSection hu j J cov hp hU hr ht
      (he ▸ hsm t ht)
    rw [he, hts] at h
    exact h.smul t⁻¹
  · have hx := fun v ↦ tendsto_inv_smul_cauchyRiemannSection_riemannianExp hu j J cov hU hr ht'
      (s := s) (huU x) (Metric.pos_of_mem_ball (hr (u x) (huU x)).zero_mem) (hs x)
      (BoundarylessManifold.isInteriorPoint) (hJ.isPseudoholomorphicAt x) v
    -- The fibres of `TM` and `u^* TN` are the model spaces `E` and `E'` by definition.
    exact (ContinuousLinearMap.tendsto_pointwise_iff_tendsto_of_finiteDimensional (E := E)
      (F := E')).1 hx

end SobolevSection

end TauCeti
