/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.SobolevFiber
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.MapChart.Exponential
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.RightInverse
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothCokernel
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.MapChart.Convergence
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.Convergence
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.LocalModuli

/-!
# The evaluation map at a regular pseudoholomorphic curve

Let `u : S → N` be a smooth pseudoholomorphic curve from a closed Riemann surface to a manifold with
an almost complex structure `J`, let `y ∈ S`, and suppose that the linearized operator `D_u` is
onto. If the solutions `ξ` of `D_u ξ = 0` take every value in `T_{u y} N` at `y`, then the points of
`N` near `u y` are the values at `y` of the smooth `J`-holomorphic maps `v : S → N` near `u` in the
topology of uniform convergence. More precisely, the evaluation `v ↦ v y` on these maps sends the
neighbourhoods of `u` onto the neighbourhoods of `u y`
(`TauCeti.map_apply_nhdsWithin_setOf_isPseudoholomorphic_eq`).

The curves near `u` are `exp_u (φ k)` for `k` in a neighbourhood of `0` in `ker D_u`, for a map `φ`
to `W^{1,p}(u^* TN)`, `p > 2`, with `φ 0 = 0` and `dφ_0 k = k`
(`TauCeti.SobolevSection.exists_parametrization_expChart_isPseudoholomorphic`). So
`k ↦ exp_{u y} (φ k y)` has the derivative `k ↦ k y` at `0`, which is onto, and the inverse function
theorem applies. The complex structure and the marked point of the domain are fixed.

If only the vectors `dh (ξ y)` fill the target `P` of a `C¹` function `h` near `u y`, then every `τ`
near `h (u y)` is the value `h (v y)` of a pseudoholomorphic curve `v`, and `v` can be chosen to
converge to `u` in `C¹` as `τ` tends to `h (u y)`
(`TauCeti.exists_tendsto_isPseudoholomorphic_apply_eq`). Here `k ↦ h (exp_{u y} (φ k y))` has a
local right inverse (`HasStrictFDerivAt.exists_tendsto_eventually_apply_eq`), and convergence in
`W^{1,p}` of pseudoholomorphic curves is convergence in `C¹`
(`TauCeti.SobolevSection.tendsto_fderiv_expChart_of_isPseudoholomorphic`).

## Main results

* `TauCeti.map_apply_nhdsWithin_setOf_isPseudoholomorphic_eq`: the evaluation map at a point is open
  at a regular pseudoholomorphic curve, if its linearization is onto.
* `TauCeti.exists_tendsto_isPseudoholomorphic_apply_eq`: near a regular curve there are curves with
  prescribed values of a function at a point, converging to it in `C¹`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Theorem 3.1.6 and Section 3.4 (evaluation maps).
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology TauCeti.ComplexManifold

namespace TauCeti

open SobolevSection

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [T2Space S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E' = 2 * finrank ℂ G)]
  {u : C^∞⟮𝓘(ℝ, ℂ), S; I', N⟯} {J : SmoothAlmostComplexStructure I' N}

/-- `u^*(TN, J)` as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealMapChartEvaluation :
    VectorBundle ℝ G (J.pullbackComplexStructure u).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G (J.pullbackComplexStructure u).Fiber

omit [T2Space N] in
/-- The value at `y` of a smooth solution of `D_u ξ = 0` is the value of an element of the kernel of
the realization of `D_u` on `W^{1,p}`. -/
private theorem exists_ker_toSection_pullbackFiberEquivL_symm_eq
    (A : FiniteBundleAtlas ℂ S E' ((ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ
      (TangentSpace I' : N → Type _)))
    (B : FiniteBundleAtlas ℂ S G (J.pullbackComplexStructure u).Fiber) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J u) {y : S}
    {ξ : Cₛ^∞⟮𝓘(ℝ, ℂ); G, (J.pullbackComplexStructure u).Fiber⟯}
    (hξ : linearizedCauchyRiemannSmoothL G hJ ξ = 0) :
    ∃ k : ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G hJ).sobolevL B
      (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J G hJ) volume p).ker,
      toSection ((pullbackFiberEquivL u J A B p).symm k) y =
        (J.pullbackComplexStructure u).fiberEquiv y (ξ y) := by
  have : ContMDiffVectorBundle ∞ E' ((ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ
    (TangentSpace I' : N → Type _)) 𝓘(ℝ, ℂ) := Bundle.Pullback.contMDiffVectorBundle u.contMDiff
  refine ⟨⟨ofContMDiffSection B volume p 1 ⟨ξ, ξ.contMDiff.of_le (by simp)⟩, ?_⟩, ?_⟩
  · rw [LinearMap.mem_ker]
    refine (IsRealCauchyRiemannOperator.sobolevL_ofContMDiffSection B
      (isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G hJ)
      (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J G hJ) ξ).trans ?_
    rw [← linearizedCauchyRiemannSmoothL_def G hJ, hξ, map_zero]
  · have hr := Represents.pullbackFiberEquivL_symm u J (A := A) (B := B)
      (chartValueL_ofContMDiffSection_ae B volume p 1 ⟨ξ, ξ.contMDiff.of_le (by simp)⟩)
    have hs : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E')) ∞ fun x ↦
        TotalSpace.mk' E' (E := (ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ
          (TangentSpace I' : N → Type _)) x ((J.pullbackComplexStructure u).fiberEquiv x (ξ x)) :=
      (J.pullbackComplexStructure u).contMDiff_section_fiberEquiv G
        (fun x ↦ J.contMDiffAt_pullbackComplexStructure (u.contMDiff x)) ξ.contMDiff
    exact (congrFun (eq_toSection hs.continuous hr) y).symm

section PrescribedValue

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {A : FiniteBundleAtlas ℂ S E' ((ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ
    (TangentSpace I' : N → Type _))}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y)]
  (hp : (finrank ℝ ℂ : ℝ≥0∞) < p) {U : Set N} {r : ℝ} (hU : IsOpen U)

/-- In the exponential chart at a regular curve `u`, if the values `dh (ξ y₀)` of the solutions of
the linearized equation fill `P`, then there are pseudoholomorphic curves near `u` on which
`h ∘ ev_{y₀}` takes any prescribed value near `h (u y₀)`. -/
private theorem exists_tendsto_expChart_apply_eq
    (hr : ∀ q ∈ U, Manifold.IsNormalDomain I' N q (Metric.ball 0 r)) (hp_top : p ≠ ⊤)
    (huU : ∀ x, u x ∈ U)
    (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J u)
    (hsurj : Surjective (linearizedCauchyRiemannSmoothL G hJ)) {y₀ : S} {h : N → P}
    (hh : ContMDiffAt I' 𝓘(ℝ, P) 1 h (u y₀))
    (hev : ∀ c : P, ∃ ξ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL G hJ),
      mvfderiv I' h (u y₀) ((J.pullbackComplexStructure u).fiberEquiv y₀ (ξ y₀)) = c) :
    letI e := expChart (A := A) (p := p) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
      (.of_finrank_lt hp) hU hr
    ∃ g : P → SobolevSection A volume p 1,
      Tendsto g (𝓝 (h (u y₀))) (𝓝[{ξ | ContMDiff 𝓘(ℝ, ℂ) I' ∞ (e ξ) ∧
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J (e ξ)}] 0) ∧
      ∀ᶠ τ in 𝓝 (h (u y₀)), h (e (g τ) y₀) = τ := by
  have := A.compactSpace
  obtain ⟨B⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := S) (F := G)
    (V := (J.pullbackComplexStructure u).Fiber)
  obtain ⟨φ, _, W, -, -, hφ0, hφ, hφ', -, -, hev'⟩ :=
    exists_parametrization_expChart_isPseudoholomorphic A B hp hU hr hp_top huU hJ hsurj
  have hc := HasContinuousRepresentatives.of_finrank_lt (A := A) (μ := volume) hp
  let L : TangentSpace I' (u y₀) →L[ℝ] P := mvfderiv I' h (u y₀)
  set T' : SobolevSection A volume p 1 →L[ℝ] P := L.comp (evalL hc y₀)
  have hT' := hasStrictFDerivAt_comp_expChart_apply (A := A) (u := ⟨u, u.contMDiff.continuous⟩)
    u.contMDiff hc hU hr (x := y₀) hh
  have hT'ev (ξ : SobolevSection A volume p 1) :
      T' ξ = mvfderiv I' h (u y₀) (toSection ξ y₀) := congrArg L (evalL_apply hc y₀ ξ)
  rw [← hφ0] at hT'
  -- The composite of the parametrization with `h ∘ ev_{y₀}` has a surjective derivative onto the
  -- finite-dimensional space `P`, so it has a local right inverse `g` tending to `0`.
  have hTs : Surjective (T'.comp (fderiv ℝ φ 0)) := fun c ↦ by
    obtain ⟨ξ, hξ, hξc⟩ := hev c
    obtain ⟨k, hk⟩ := exists_ker_toSection_pullbackFiberEquivL_symm_eq A B (p := p) hJ hξ (y := y₀)
    exact ⟨k, (congrArg T' (hφ' k)).trans <|
      (hT'ev _).trans <| (congrArg (mvfderiv I' h (u y₀)) hk).trans hξc⟩
  obtain ⟨g, hg, hg'⟩ := (hT'.comp 0 (hφ.hasStrictFDerivAt_fderiv (by simp)))
    |>.exists_tendsto_eventually_apply_eq (.of_surjective_of_finiteDimensional hTs)
  simp only [hφ0, expChart_zero, ContinuousMap.coe_mk] at hg hg'
  refine ⟨φ ∘ g, tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩, hg'⟩
  · simpa only [hφ0] using hφ.continuousAt.tendsto.comp hg
  · exact (hg.eventually hev').mono fun τ hτ ↦ hτ.2.2

end PrescribedValue

variable [CompactSpace S] [SigmaCompactSpace N]

variable (G) in
/-- **The evaluation map is open at a regular curve.** Let `u` be a smooth pseudoholomorphic curve
from a closed Riemann surface `S` to `N` whose linearized operator `D_u` is onto on smooth sections,
and let `y ∈ S` be a point at which the smooth solutions of `D_u ξ = 0` take every value. On the
smooth pseudoholomorphic maps `S → N` with the compact-open topology, the evaluation `v ↦ v y` maps
the neighbourhoods of `u` onto the neighbourhoods of `u y`. -/
theorem map_apply_nhdsWithin_setOf_isPseudoholomorphic_eq
    (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J u)
    (hsurj : Surjective (linearizedCauchyRiemannSmoothL G hJ)) (y : S)
    (hy : ∀ w, ∃ ξ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL G hJ), ξ y = w) :
    map (fun v : C(S, N) ↦ v y) (𝓝[{v | ContMDiff 𝓘(ℝ, ℂ) I' ∞ v ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J v}]
        ⟨u, u.contMDiff.continuous⟩) = 𝓝 (u y) := by
  refine le_antisymm ((continuous_eval_const y).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds) ?_
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I') (n := ⊤) (F := E')
    (E := fun y : N ↦ TangentSpace I' y)
  let : RiemannianBundle (fun y : N ↦ TangentSpace I' y) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let u₀ : C(S, N) := ⟨u, u.contMDiff.continuous⟩
  have : ContMDiffVectorBundle ∞ E' ((u₀ : S → N) *ᵖ (TangentSpace I' : N → Type _)) 𝓘(ℝ, ℂ) :=
    Bundle.Pullback.contMDiffVectorBundle u.contMDiff
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (finrank ℝ ℂ : ℝ≥0∞) < 4 := by rw [Complex.finrank_real_complex]; norm_num
  let A : FiniteBundleAtlas ℂ S E' ((u₀ : S → N) *ᵖ (TangentSpace I' : N → Type _)) :=
    Classical.choice FiniteBundleAtlas.nonempty
  let B : FiniteBundleAtlas ℂ S G (J.pullbackComplexStructure u).Fiber :=
    Classical.choice FiniteBundleAtlas.nonempty
  obtain ⟨r, -, U, hU, hKU, hr⟩ := (isCompact_range
    u₀.continuous).exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball (I := I')
  have huU (x : S) : u x ∈ U := hKU (mem_range_self x)
  let D := (isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G hJ).sobolevL B
    (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J G hJ) volume 4
  obtain ⟨φ, ψ, W, -, -, hφ0, hφ, hφ', -, -, hev⟩ :=
    exists_parametrization_expChart_isPseudoholomorphic A B hp hU hr (by simp) huU hJ hsurj
  have hc : HasContinuousRepresentatives A volume 4 1 := .of_finrank_lt hp
  have := D.isClosed_ker.completeSpace_coe
  have hmap := map_expChart_apply_nhds_zero (A := A) (u := u₀) u.contMDiff hc hU hr
    (hφ.hasStrictFDerivAt_fderiv (by simp)) hφ0 (huU y) fun w ↦ by
      obtain ⟨ξ, hξ, hξy⟩ := hy (((J.pullbackComplexStructure u).fiberEquiv y).symm w)
      obtain ⟨k, hk⟩ := exists_ker_toSection_pullbackFiberEquivL_symm_eq A B (p := 4) hJ hξ (y := y)
      exact ⟨k, by
        rw [hφ', hk, hξy]
        exact ((J.pullbackComplexStructure u).fiberEquiv y).apply_symm_apply w⟩
  classical
  let F (k : D.ker) : C(S, N) := if h : Continuous (expChart (A := A) (u := u₀) u.contMDiff hc hU hr
    (φ k)) then ⟨_, h⟩ else u₀
  have hF : ∀ᶠ k in 𝓝 0, ⇑(F k) = expChart (A := A) (u := u₀) u.contMDiff hc hU hr (φ k) := by
    filter_upwards [hev] with k hk
    simp only [F, dite_eq_left hk.2.2.1.continuous, ContinuousMap.coe_mk]
  have hFu : Tendsto F (𝓝 0) (𝓝[{v | ContMDiff 𝓘(ℝ, ℂ) I' ∞ v ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J v}] u₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhds_of_eventually_coe_eq_expChart u.contMDiff hc hU hr
      huU (hφ0 ▸ hφ.continuousAt.tendsto) hF, ?_⟩
    refine (hev.and hF).mono fun k hk ↦ ?_
    rw [mem_ofPred_eq, hk.2]
    exact hk.1.2.2
  refine le_trans (le_of_eq ?_) (map_mono hFu)
  rw [map_map]
  exact hmap.symm.trans (map_congr (hF.mono fun k hk ↦ (congrFun hk y).symm))

variable (G) in
/-- **Curves near a regular curve with prescribed values.** Let `u` be a pseudoholomorphic curve
from a closed Riemann surface, with linearized operator `D_u` onto. Let `h` be a `C¹` map from a
neighbourhood of `u y₀` to a finite-dimensional vector space `P` such that the vectors `dh (ξ y₀)`,
for `ξ` in the kernel of `D_u`, fill `P`. Then there are pseudoholomorphic curves `V τ`, for `τ` in
`P` near `h (u y₀)`, with `h (V τ y₀) = τ`, which converge to `u` in `C¹` as `τ → h (u y₀)`: the
values converge locally uniformly, and around every point `x`, in a chart of `S` at some point `c`
and the chart of `N` at `u x`, so do the derivatives. -/
theorem exists_tendsto_isPseudoholomorphic_apply_eq
    (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J u)
    (hsurj : Surjective (linearizedCauchyRiemannSmoothL G hJ)) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {y₀ : S} {h : N → P}
    (hh : ContMDiffAt I' 𝓘(ℝ, P) 1 h (u y₀))
    (hev : ∀ c : P, ∃ ξ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL G hJ),
      mvfderiv I' h (u y₀) ((J.pullbackComplexStructure u).fiberEquiv y₀ (ξ y₀)) = c) :
    ∃ V : P → C^∞⟮𝓘(ℝ, ℂ), S; I', N⟯,
      (∀ᶠ τ in 𝓝 (h (u y₀)),
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J (V τ) ∧
          h (V τ y₀) = τ) ∧
      (∀ x, Tendsto (fun q : P × S ↦ V q.1 q.2) (𝓝 (h (u y₀)) ×ˢ 𝓝 x) (𝓝 (u x))) ∧
      ∀ x, ∃ c, x ∈ (chartAt ℂ c).source ∧ Tendsto (fun q : P × ℂ ↦
          fderiv ℝ (extChartAt I' (u x) ∘ V q.1 ∘ (extChartAt 𝓘(ℝ, ℂ) c).symm) q.2)
        (𝓝 (h (u y₀)) ×ˢ 𝓝 (extChartAt 𝓘(ℝ, ℂ) c x))
        (𝓝 (fderiv ℝ (extChartAt I' (u x) ∘ u ∘ (extChartAt 𝓘(ℝ, ℂ) c).symm)
          (extChartAt 𝓘(ℝ, ℂ) c x))) := by
  classical
  -- The exponential chart at `u` is taken for an auxiliary metric on `N`, and for `p = 3`.
  obtain ⟨m⟩ := nonempty_contMDiffRiemannianMetric (IB := I') (n := ⊤) (F := E')
    (E := fun y : N ↦ TangentSpace I' y)
  let : RiemannianBundle (fun y : N ↦ TangentSpace I' y) := ⟨m.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y) :=
    Bundle.instIsContMDiffRiemannianBundle m
  have : ContMDiffVectorBundle ∞ E' ((ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ
    (TangentSpace I' : N → Type _)) 𝓘(ℝ, ℂ) := Bundle.Pullback.contMDiffVectorBundle u.contMDiff
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := S) (F := E')
    (V := (ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ (TangentSpace I' : N → Type _))
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (finrank ℝ ℂ : ℝ≥0∞) < 3 := by rw [Complex.finrank_real_complex]; norm_num
  obtain ⟨r, -, U, hU, hKU, hr⟩ := (isCompact_range
    u.contMDiff.continuous).exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball (I := I')
  have huU (x : S) : u x ∈ U := hKU (mem_range_self x)
  obtain ⟨g, hg, hgT⟩ := exists_tendsto_expChart_apply_eq (A := A) hp hU hr (by norm_num) huU hJ
    hsurj hh hev
  let e := expChart (A := A) (p := 3) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
    (.of_finrank_lt hp) hU hr
  let V : P → C^∞⟮𝓘(ℝ, ℂ), S; I', N⟯ := fun τ ↦
    if hτ : ContMDiff 𝓘(ℝ, ℂ) I' ∞ (e (g τ)) then ⟨e (g τ), hτ⟩ else u
  have hV : ∀ᶠ τ in 𝓝 (h (u y₀)), ⇑(V τ) = e (g τ) :=
    (hg.eventually self_mem_nhdsWithin).mono fun τ hτ ↦
      congrArg DFunLike.coe (dite_eq_left (show ContMDiff 𝓘(ℝ, ℂ) I' ∞ (e (g τ)) from hτ.1))
  refine ⟨V, ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · filter_upwards [hV, hg.eventually self_mem_nhdsWithin, hgT] with τ hτ hτ' hτT
    rw [hτ]
    exact ⟨hτ'.2, hτT⟩
  · refine ((tendsto_expChart (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff hU hr hp huU x).comp
      ((hg.mono_right nhdsWithin_le_nhds).prodMap tendsto_id)).congr' ?_
    filter_upwards [tendsto_fst.eventually hV] with q hq
    exact (congrFun hq q.2).symm
  · obtain ⟨i, hi⟩ := A.exists_mem_dom x
    refine ⟨A.center i, A.dom_subset_chart_source i hi, ?_⟩
    refine ((tendsto_fderiv_expChart_of_isPseudoholomorphic (u := ⟨u, u.contMDiff.continuous⟩)
      u.contMDiff hU hr hp (by norm_num) huU J hi).comp (hg.prodMap tendsto_id)).congr' ?_
    filter_upwards [tendsto_fst.eventually hV] with q hq
    simp only [comp_apply, Prod.map_fst, Prod.map_snd, id_eq, ContinuousMap.coe_mk]
    rw [hq]

end TauCeti
