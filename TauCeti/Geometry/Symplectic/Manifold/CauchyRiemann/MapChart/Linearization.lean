/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Connection
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.ZeroOne
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.AlmostEverywhere
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density
import TauCeti.Analysis.Normed.Operator.FiniteDimensional
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Chart
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# The derivative of the Cauchy–Riemann section at a pseudoholomorphic curve

Let `u : (M, j) → (N, J)` be pseudoholomorphic and let `Φ (x, v) = (x, φ_x v)` be a fibrewise chart
from a vector bundle `V → M` to `M × N` with `φ_x 0 = u x`. A `W^{1,p}` section `ξ` of `V` with
`p > dim M` represents the map `f_ξ x = φ_x (ξ x)`, and the Cauchy–Riemann section of `f_ξ`, carried
back to `V` by the vertical part `P` of the connection along the fibres of `Φ`, is a smooth function
of `ξ` (`TauCeti.SobolevSection.cauchyRiemannMapChart`). This file computes its derivative at
`ξ = 0`.

Let `L_x : V_x → T_{u x} N` be the derivative of `φ_x` at `0`. For a smooth section `ξ`, the
derivative at `0` in the direction `ξ` is `P (D (L ξ))`, where `D` is the linearization of the
Cauchy–Riemann operator at `u` written with any torsion-free connection on `N`. The section vanishes
at `u`, so only the value of `P` at the zero section enters.

Now let `M = S` be a Riemann surface, `V = u^*(TN, J)` and `L_x = id`, which holds for the
exponential map along `u`. Then `P` is the inverse of `L` along the zero section, and the derivative
of the Cauchy–Riemann section with values in the `(0,1)`-forms is the operator
`D_u : W^{1,p}(S, u^*TN) → L^p(S, Λ^{0,1} ⊗ u^*TN)`. Both sides are continuous in `ξ`, so it is
enough to compare them on smooth sections, which are dense for `p < ∞`.

## Main results

* `TauCeti.tendsto_inv_smul_fiberwiseChartVertical_cauchyRiemannSection`: the pointwise derivative
  along a smooth section.
* `TauCeti.SobolevSection.represents_fderiv_cauchyRiemannMapChart_zero`: the derivative at `0` of
  the Cauchy–Riemann section in the direction of a smooth section.
* `TauCeti.SobolevSection.hasFDerivAt_cauchyRiemannZeroOneMapChart_zero`: along `u^*(TN, J)`, the
  derivative at `0` of the Cauchy–Riemann section with values in the `(0,1)`-forms is `D_u`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Proposition 3.1.1.
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Module Set
open scoped Manifold ContDiff ENNReal Topology

universe u

namespace TauCeti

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

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] [FiniteDimensional ℝ F]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [ContMDiffVectorBundle ∞ F V I]
  [FiniteDimensional ℝ E'] in
private theorem contMDiffAt_smul_family {ξ : ∀ y, V y} {x : M}
    (h0 : TotalSpace.mk' F x (0 : V x) ∈ Φ.source)
    (hξ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (ξ y)) x) :
    ContMDiffAt (𝓘(ℝ).prod I) I' ∞
      (uncurry fun (t : ℝ) y ↦ (Φ (TotalSpace.mk' F y (t • ξ y))).2) (0, x) := by
  have h1 : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' F q.2 (q.1 • ξ q.2)) (0, x) :=
    contMDiffAt_fst.smul_totalSpace (hξ.comp ((0 : ℝ), x) contMDiffAt_snd)
  exact contMDiffAt_snd.comp ((0 : ℝ), x) (ContMDiffAt.comp_of_eq
    (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds h0)) h1 (by simp))

/-- **The pointwise derivative of the Cauchy–Riemann section.** Let `u x = (Φ (x, 0)).2` be
pseudoholomorphic at `x`, let `ξ` be a section of `V` which is smooth at `x`, and let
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
    (hξ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (ξ y)) x)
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
  let w : ℝ → TotalSpace F V := fun t ↦ TotalSpace.mk' F x (t • ξ x)
  let e := trivializationAt F V x
  let T := trivializationAt E' (TangentSpace I' : N → Type _) (u x)
  let R (z : TotalSpace F V) : E' →L[ℝ] F := (e.continuousLinearMapAt ℝ z.proj).comp
    ((cov.fiberwiseChartVertical I' Φ z).comp (T.symmL ℝ (Φ z).2))
  have hxe : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V x
  -- Over `x`, `R` is the vertical part read in the trivializations `e` and `T`.
  have hR_apply (b : V x) (a : E') : e.symmL ℝ x (R ⟨x, b⟩ a) = cov.fiberwiseChartVertical I' Φ
      ⟨x, b⟩ (T.symmL ℝ (Φ ⟨x, b⟩).2 a) := e.symmL_continuousLinearMapAt hxe _
  have hfu : f 0 = u := funext fun y ↦ by simp only [f, u, zero_smul]
  have hf : ContMDiffAt (𝓘(ℝ).prod I) I' ∞ (uncurry f) (0, x) := contMDiffAt_smul_family (h0 x) hξ
  -- The vertical part of the connection is continuous at the zero section.
  have hR : ContinuousAt R (TotalSpace.mk' F x 0) :=
    cov.continuousAt_fiberwiseChartVertical_comp_symmL hproj (h0 x)
  have hw : Tendsto w (𝓝[≠] 0) (𝓝 (TotalSpace.mk' F x 0)) := by
    have : Continuous w := (FiberBundle.continuous_totalSpaceMk F V x).comp
      (continuous_id.smul continuous_const)
    simpa only [w, zero_smul] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  -- The Cauchy–Riemann section, read in the tangent trivialization at `u x`.
  set c := sectionCoord ℝ (F := E') (fun t ↦ f t x)
    (fun t ↦ cauchyRiemannSection j J (f t) x v) (u x) with hc_def
  have hc := hasDerivAt_sectionCoord_cauchyRiemannSection_of_eq j J ht (hf.of_le (by simp)) hx hfu
    (hu := hu) (v := v) fun y ↦ by
      rw [familyVariationField_apply]
      exact curveVelocity_snd_smul_eq_fiberwiseDeriv (Φ.mdifferentiableAt (by simp) (h0 y)) (ξ y)
  have hc0 : c 0 = 0 := by
    have hu' : IsPseudoholomorphicAt j J (f 0) x := by rwa [hfu]
    rw [hc_def, sectionCoord_apply, hu'.cauchyRiemannSection_eq_zero, zero_apply, map_zero]
  have hlim := ((e.symmL ℝ x).continuous.tendsto _).comp
    ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E') (F := F)).continuous.tendsto
      (R (TotalSpace.mk' F x 0), _) |>.comp ((hR.tendsto.comp hw).prodMk_nhds hc.tendsto_slope))
  have hbase : ∀ᶠ t in 𝓝[≠] (0 : ℝ), f t x ∈ T.baseSet := by
    have h1 : ContinuousAt (fun t ↦ f t x) 0 :=
      hf.continuousAt.comp (f := fun t : ℝ ↦ (t, x)) (by fun_prop)
    refine (h1.eventually_mem (T.open_baseSet.mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    simpa only [hfu] using FiberBundle.mem_baseSet_trivializationAt E' (TangentSpace I') (u x)
  convert hlim.congr' ?_ using 2
  · -- At `t = 0` the base point `(Φ (x, 0)).2` is `u x`, where `T` is the identity of `E'`.
    exact (congrArg (cov.fiberwiseChartVertical I' Φ (TotalSpace.mk' F x 0))
      (symmL_trivializationAt_self (u x) _).symm).trans (hR_apply 0 _).symm
  · filter_upwards [hbase] with t ht
    have hs : slope c 0 t = t⁻¹ • c t := by rw [slope_def_module, hc0, sub_zero, sub_zero]
    -- `w t` is `(x, t • ξ x)` and `(Φ (w t)).2` is `f t x`, by definition.
    refine (hR_apply (t • ξ x) (slope c 0 t)).trans ?_
    rw [hs, map_smul, map_smul]
    exact congrArg (fun z ↦ t⁻¹ • cov.fiberwiseChartVertical I' Φ (w t) z)
      (symmL_sectionCoord (𝕜 := ℝ) (F := E') (fun t ↦ f t x)
        (fun t ↦ cauchyRiemannSection j J (f t) x v) (u x) t ht)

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
smooth section `s` of `V`, is represented by `P (D (L s))`, where `L` is the fibre derivative of `Φ`
along the zero section, `D` is the linearization of the Cauchy–Riemann operator at `u` written with
a torsion-free connection on `N`, and `P` is the vertical part of the connection along the zero
section. -/
theorem represents_fderiv_cauchyRiemannMapChart_zero
    {cov' : CovariantDerivative I' E' (TangentSpace I' : N → Type _)} (ht : cov'.IsTorsionFree)
    (hu : IsPseudoholomorphic j J fun y ↦ (Φ (TotalSpace.mk' F y (0 : V y))).2)
    {s : Cₛ^((1 : ℕ) : ℕ∞ω)⟮𝓘(ℝ, E); F, V⟯}
    (hs : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x)) :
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
      have hx := contMDiffAt_smul_family (ξ := fun y ↦ (0 : V y)) (h0 x)
        (Bundle.contMDiff_zeroSection ℝ V x)
      have hx' := (hx.of_le (m := 1) (by simp)).comp (f := fun y ↦ ((0 : ℝ), y)) x
        (contMDiffAt_const.prodMk contMDiffAt_id)
      simpa only [Function.comp_def, uncurry, smul_zero, Pi.zero_apply] using hx'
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
      exact contMDiffAt_snd.comp x ((Φ.contMDiffOn.contMDiffAt
        (Φ.open_source.mem_nhds (by simpa only [hw, Pi.smul_apply] using ht x))).comp x
          ((contMDiff_const (c := t)).smul_totalSpace hs x)) |>.of_le (by simp)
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

namespace SobolevSection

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
      h0 (A := A) ht hu' hs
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

end PseudoholomorphicCurve

end SobolevSection

end TauCeti
