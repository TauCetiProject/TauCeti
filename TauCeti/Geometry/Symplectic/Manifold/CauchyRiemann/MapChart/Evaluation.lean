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
import TauCeti.Topology.Compactness.Compact

/-!
# The evaluation map at a regular pseudoholomorphic curve

Let `u : S → N` be a smooth pseudoholomorphic curve from a closed Riemann surface to a manifold with
an almost complex structure `J`, let `y ∈ S`, and suppose that the linearized operator `D_u` is
onto. Let `h` be a `C¹` function near `u y` with values in a finite-dimensional vector space `P`.
If the vectors `dh (ξ y)`, for the solutions `ξ` of `D_u ξ = 0`, fill `P`, then every `τ` near
`h (u y)` is the value `h (v y)` of a pseudoholomorphic curve `v`, and `v` can be chosen to converge
to `u` in `C¹` as `τ` tends to `h (u y)`
(`TauCeti.exists_tendsto_isPseudoholomorphic_apply_eq`).

More generally, functions `h` near `u y` and `k` near `u z` can be prescribed at two points `y` and
`z`, if the pairs `(dh (ξ y), dk (ξ z))` fill `P × Q`. If `h` and `k` are `C^n`, then `v` can be
chosen such that each of its values `v x` is a `C^n` function of the prescribed values at
`(h (u y), k (u z))` (`TauCeti.exists_contMDiffAt_isPseudoholomorphic_apply_eq_apply_eq`).

The curves near `u` are `exp_u (φ k)` for `k` in a neighbourhood of `0` in `ker D_u`, for a map `φ`
to `W^{1,p}(u^* TN)`, `p > 2`, with `φ 0 = 0` and `dφ_0 k = k`
(`TauCeti.SobolevSection.exists_parametrization_expChart_isPseudoholomorphic`). So
`k ↦ h (exp_{u y} (φ k y))` has the derivative `k ↦ dh (k y)` at `0`, which is onto, and has a local
right inverse (`ContDiffAt.exists_contDiffAt_eventually_apply_eq`). Convergence in `W^{1,p}` of
pseudoholomorphic curves is convergence in `C¹`
(`TauCeti.SobolevSection.tendsto_fderiv_expChart_of_isPseudoholomorphic`). The complex structure and
the marked point of the domain are fixed.

In particular, if the solutions `ξ` take every value in `T_{u y} N` at `y`, then `h` can be the
chart of `N` at `u y`. So the points of `N` near `u y` are the values at `y` of the smooth
`J`-holomorphic maps `v : S → N` near `u` in the topology of uniform convergence. More precisely,
the evaluation `v ↦ v y` on these maps sends the neighbourhoods of `u` onto the neighbourhoods of
`u y` (`TauCeti.map_apply_nhdsWithin_setOf_isPseudoholomorphic_eq`).

## Main results

* `TauCeti.exists_tendsto_isPseudoholomorphic_apply_eq`: near a regular curve there are curves with
  prescribed values of a function at a point, converging to it in `C¹`.
* `TauCeti.exists_contMDiffAt_isPseudoholomorphic_apply_eq_apply_eq`: the same at two points, with
  curves that depend smoothly on the prescribed values.
* `TauCeti.map_apply_nhdsWithin_setOf_isPseudoholomorphic_eq`: the evaluation map at a point is open
  at a regular pseudoholomorphic curve, if its linearization is onto.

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
/-- The values of a smooth solution of `D_u ξ = 0` are the values of an element of the kernel of the
realization of `D_u` on `W^{1,p}`. -/
private theorem exists_ker_toSection_pullbackFiberEquivL_symm_eq
    (A : FiniteBundleAtlas ℂ S E' ((ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ
      (TangentSpace I' : N → Type _)))
    (B : FiniteBundleAtlas ℂ S G (J.pullbackComplexStructure u).Fiber) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J u)
    {ξ : Cₛ^∞⟮𝓘(ℝ, ℂ); G, (J.pullbackComplexStructure u).Fiber⟯}
    (hξ : linearizedCauchyRiemannSmoothL G hJ ξ = 0) :
    ∃ k : ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G hJ).sobolevL B
      (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J G hJ) volume p).ker, ∀ y,
      toSection ((pullbackFiberEquivL u J A B p).symm k) y =
        (J.pullbackComplexStructure u).fiberEquiv y (ξ y) := by
  have : ContMDiffVectorBundle ∞ E' ((ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ
    (TangentSpace I' : N → Type _)) 𝓘(ℝ, ℂ) := Bundle.Pullback.contMDiffVectorBundle u.contMDiff
  refine ⟨⟨ofContMDiffSection B volume p 1 ⟨ξ, ξ.contMDiff.of_le (by simp)⟩, ?_⟩, fun y ↦ ?_⟩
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

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {A : FiniteBundleAtlas ℂ S E' ((ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ
    (TangentSpace I' : N → Type _))}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y)]
  (hp : (finrank ℝ ℂ : ℝ≥0∞) < p) {U : Set N} {r : ℝ} (hU : IsOpen U)

omit [IsManifold 𝓘(ℂ) ∞ S] [T2Space S] [FiniteDimensional ℝ P] in
/-- For a `C^n` function `h` near `u x`, the function `h ∘ ev_x` is `C^n` at the origin of the
exponential chart, with derivative `ξ ↦ dh (ξ x)` there. -/
private theorem contDiffAt_and_fderiv_comp_expChart_apply [IsManifold 𝓘(ℝ, ℂ) 1 S]
    (hr : ∀ q ∈ U, Manifold.IsNormalDomain I' N q (Metric.ball 0 r)) {n : ℕ∞}
    (hn : (1 : ℕ∞ω) ≤ n) {h : N → P} {x : S} (hh : ContMDiffAt I' 𝓘(ℝ, P) n h (u x)) :
    letI e := expChart (A := A) (p := p) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
      (.of_finrank_lt hp) hU hr
    ContDiffAt ℝ n (fun ξ : SobolevSection A volume p 1 ↦ h (e ξ x)) 0 ∧
      ∀ ξ, fderiv ℝ (fun ξ : SobolevSection A volume p 1 ↦ h (e ξ x)) 0 ξ =
        mvfderiv I' h (u x) (toSection ξ x) := by
  have hc := HasContinuousRepresentatives.of_finrank_lt (A := A) (μ := volume) hp
  let e := expChart (A := A) (p := p) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff hc hU hr
  have he0 : e 0 x = u x := congrFun (expChart_zero u.contMDiff hc hU hr) x
  refine ⟨contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := I') (g := h)
    (f := fun ξ ↦ e ξ x) 0 (by rwa [he0])
    ((contMDiffAt_expChart_apply u.contMDiff hc hU hr x (by
      rw [toSection_zero hc, Pi.zero_apply]
      exact Manifold.zero_mem_expDomain (I := I') _)).of_le (by simp))), fun ξ ↦ ?_⟩
  have hd := hasStrictFDerivAt_comp_expChart_apply (A := A)
    (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff hc hU hr (x := x) (hh.of_le hn)
  rw [hd.hasFDerivAt.fderiv]
  exact congrArg (mvfderiv I' h (u x)) (evalL_apply hc x ξ)

/-- In the exponential chart at a regular curve `u`, if the values `(dh (ξ y₀), dk (ξ z₀))` of the
solutions of the linearized equation fill `P × Q`, then there are pseudoholomorphic curves near `u`
on which `h ∘ ev_{y₀}` and `k ∘ ev_{z₀}` take any prescribed values near `h (u y₀)` and `k (u z₀)`.
Their sections depend on the values as smoothly as `h` and `k` do on the point. -/
private theorem exists_contDiffAt_expChart_apply_eq
    (hr : ∀ q ∈ U, Manifold.IsNormalDomain I' N q (Metric.ball 0 r)) (hp_top : p ≠ ⊤)
    (huU : ∀ x, u x ∈ U)
    (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J u)
    (hsurj : Surjective (linearizedCauchyRiemannSmoothL G hJ)) {n : ℕ∞} (hn : 1 ≤ n) {y₀ z₀ : S}
    {h : N → P} {k : N → Q} (hh : ContMDiffAt I' 𝓘(ℝ, P) n h (u y₀))
    (hk : ContMDiffAt I' 𝓘(ℝ, Q) n k (u z₀))
    (hev : ∀ c d, ∃ ξ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL G hJ),
      mvfderiv I' h (u y₀) ((J.pullbackComplexStructure u).fiberEquiv y₀ (ξ y₀)) = c ∧
        mvfderiv I' k (u z₀) ((J.pullbackComplexStructure u).fiberEquiv z₀ (ξ z₀)) = d) :
    letI e := expChart (A := A) (p := p) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
      (.of_finrank_lt hp) hU hr
    ∃ g : P × Q → SobolevSection A volume p 1,
      ContDiffAt ℝ n g (h (u y₀), k (u z₀)) ∧ g (h (u y₀), k (u z₀)) = 0 ∧
      ∀ᶠ τ in 𝓝 (h (u y₀), k (u z₀)), (ContMDiff 𝓘(ℝ, ℂ) I' ∞ (e (g τ)) ∧
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J (e (g τ))) ∧
          h (e (g τ) y₀) = τ.1 ∧ k (e (g τ) z₀) = τ.2 := by
  have := A.compactSpace
  obtain ⟨B⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := S) (F := G)
    (V := (J.pullbackComplexStructure u).Fiber)
  obtain ⟨φ, _, W, -, -, hφ0, hφ, hφ', -, -, hev'⟩ :=
    exists_parametrization_expChart_isPseudoholomorphic A B hp hU hr hp_top huU hJ hsurj
  have hc := HasContinuousRepresentatives.of_finrank_lt (A := A) (μ := volume) hp
  let e := expChart (A := A) (p := p) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff hc hU hr
  have hn0 : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hn).ne'
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  obtain ⟨hh₁, hh₂⟩ := contDiffAt_and_fderiv_comp_expChart_apply (A := A) hp hU hr hn1 hh
  obtain ⟨hk₁, hk₂⟩ := contDiffAt_and_fderiv_comp_expChart_apply (A := A) hp hU hr hn1 hk
  let F := fun ξ : SobolevSection A volume p 1 ↦ (h (e ξ y₀), k (e ξ z₀))
  have hF : ContDiffAt ℝ n F (φ 0) := by rw [hφ0]; exact hh₁.prodMk hk₁
  have hFφ : ContDiffAt ℝ n (F ∘ φ) 0 := hF.comp 0 (hφ.of_le (by simp))
  have hF0 : (F ∘ φ) 0 = (h (u y₀), k (u z₀)) := by
    simp only [F, e, comp_apply, hφ0, expChart_zero, ContinuousMap.coe_mk]
  -- The composite of the parametrization with `(h ∘ ev_{y₀}, k ∘ ev_{z₀})` has a surjective
  -- derivative onto the finite-dimensional space `P × Q`, so it has a smooth local right inverse.
  have hTs : Surjective (fderiv ℝ (F ∘ φ) 0) := fun c ↦ by
    obtain ⟨ξ, hξ, hξc, hξd⟩ := hev c.1 c.2
    obtain ⟨κ, hκ⟩ := exists_ker_toSection_pullbackFiberEquivL_symm_eq A B (p := p) hJ hξ
    refine ⟨κ, ?_⟩
    rw [fderiv_comp 0 (hF.differentiableAt hn0) (hφ.differentiableAt (by simp)), hφ0,
      ContinuousLinearMap.comp_apply, hφ' κ]
    refine (DFunLike.congr_fun ((hh₁.differentiableAt hn0).fderiv_prodMk
      (hk₁.differentiableAt hn0)) _).trans (Prod.ext ?_ ?_)
    · exact (hh₂ _).trans ((congrArg (mvfderiv I' h (u y₀)) (hκ y₀)).trans hξc)
    · exact (hk₂ _).trans ((congrArg (mvfderiv I' k (u z₀)) (hκ z₀)).trans hξd)
  obtain ⟨g, hg, hg0, hg'⟩ := hFφ.exists_contDiffAt_eventually_apply_eq hn0
    (.of_surjective_of_finiteDimensional hTs)
  rw [hF0] at hg hg0 hg'
  refine ⟨φ ∘ g, ContDiffAt.comp _ (hg0.symm ▸ hφ.of_le (by simp)) hg, by
    rw [comp_apply, hg0, hφ0], ?_⟩
  filter_upwards [(hg0 ▸ hg.continuousAt.tendsto).eventually hev', hg'] with τ hτ hτ'
  exact ⟨hτ.2.2, congrArg Prod.fst hτ', congrArg Prod.snd hτ'⟩

end PrescribedValue

variable [CompactSpace S] [SigmaCompactSpace N]

variable (G) in
/-- **Curves near a regular curve with prescribed values at two points.** Let `u` be a
pseudoholomorphic curve from a closed Riemann surface, with linearized operator `D_u` onto. Let `h`
and `k` be `C^n` maps, `1 ≤ n ≤ ∞`, from neighbourhoods of `u y₀` and `u z₀` to finite-dimensional
vector spaces `P` and `Q` such that the pairs `(dh (ξ y₀), dk (ξ z₀))`, for `ξ` in the kernel of
`D_u`, fill `P × Q`. Then there are pseudoholomorphic curves `V τ`, for `τ` in `P × Q` near
`(h (u y₀), k (u z₀))`, with `h (V τ y₀) = τ.1` and `k (V τ z₀) = τ.2`, such that for every `x` the
point `V τ x` is a `C^n` function of `τ` at `(h (u y₀), k (u z₀))`. They converge to `u` in `C¹` as
`τ → (h (u y₀), k (u z₀))`: the values converge locally uniformly, and around every point `x`, in a
chart of `S` at some point `c` and the chart of `N` at `u x`, so do the derivatives. -/
theorem exists_contMDiffAt_isPseudoholomorphic_apply_eq_apply_eq
    (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J u)
    (hsurj : Surjective (linearizedCauchyRiemannSmoothL G hJ)) {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {n : ℕ∞} (hn : 1 ≤ n) {y₀ z₀ : S} {h : N → P}
    {k : N → Q} (hh : ContMDiffAt I' 𝓘(ℝ, P) n h (u y₀)) (hk : ContMDiffAt I' 𝓘(ℝ, Q) n k (u z₀))
    (hev : ∀ c d, ∃ ξ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL G hJ),
      mvfderiv I' h (u y₀) ((J.pullbackComplexStructure u).fiberEquiv y₀ (ξ y₀)) = c ∧
        mvfderiv I' k (u z₀) ((J.pullbackComplexStructure u).fiberEquiv z₀ (ξ z₀)) = d) :
    ∃ V : P × Q → C^∞⟮𝓘(ℝ, ℂ), S; I', N⟯,
      (∀ᶠ τ in 𝓝 (h (u y₀), k (u z₀)),
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J (V τ) ∧
          h (V τ y₀) = τ.1 ∧ k (V τ z₀) = τ.2) ∧
      (∀ x, ContMDiffAt 𝓘(ℝ, P × Q) I' n (fun τ ↦ V τ x) (h (u y₀), k (u z₀))) ∧
      (∀ x, Tendsto (fun q : (P × Q) × S ↦ V q.1 q.2) (𝓝 (h (u y₀), k (u z₀)) ×ˢ 𝓝 x)
        (𝓝 (u x))) ∧
      ∀ x, ∃ c, x ∈ (chartAt ℂ c).source ∧ Tendsto (fun q : (P × Q) × ℂ ↦
          fderiv ℝ (extChartAt I' (u x) ∘ V q.1 ∘ (extChartAt 𝓘(ℝ, ℂ) c).symm) q.2)
        (𝓝 (h (u y₀), k (u z₀)) ×ˢ 𝓝 (extChartAt 𝓘(ℝ, ℂ) c x))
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
  obtain ⟨g, hg, hg0, hgT⟩ := exists_contDiffAt_expChart_apply_eq (A := A) hp hU hr (by norm_num)
    huU hJ hsurj hn hh hk hev
  let e := expChart (A := A) (p := 3) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
    (.of_finrank_lt hp) hU hr
  let V : P × Q → C^∞⟮𝓘(ℝ, ℂ), S; I', N⟯ := fun τ ↦
    if hτ : ContMDiff 𝓘(ℝ, ℂ) I' ∞ (e (g τ)) then ⟨e (g τ), hτ⟩ else u
  have hV : ∀ᶠ τ in 𝓝 (h (u y₀), k (u z₀)), ⇑(V τ) = e (g τ) := hgT.mono fun τ hτ ↦
    congrArg DFunLike.coe (dite_eq_left (show ContMDiff 𝓘(ℝ, ℂ) I' ∞ (e (g τ)) from hτ.1.1))
  have hgt : Tendsto g (𝓝 (h (u y₀), k (u z₀))) (𝓝[{ξ | ContMDiff 𝓘(ℝ, ℂ) I' ∞ (e ξ) ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J (e ξ)}] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hg0 ▸ hg.continuousAt.tendsto, hgT.mono fun _ hτ ↦ hτ.1⟩
  refine ⟨V, ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · filter_upwards [hV, hgT] with τ hτ hτT
    rw [hτ]
    exact ⟨hτT.1.2, hτT.2⟩
  · refine ContMDiffAt.congr_of_eventuallyEq (ContMDiffAt.comp (I' := 𝓘(ℝ, _))
      (g := fun ξ ↦ e ξ x) (f := g) _ ?_ hg.contMDiffAt) (hV.mono fun τ hτ ↦ congrFun hτ x)
    rw [hg0]
    exact (contMDiffAt_expChart_apply (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
      (.of_finrank_lt hp) hU hr x (by
        rw [toSection_zero (A := A) (.of_finrank_lt hp), Pi.zero_apply]
        exact Manifold.zero_mem_expDomain (I := I') _)).of_le (by simp)
  · refine ((tendsto_expChart (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff hU hr hp huU x).comp
      ((hgt.mono_right nhdsWithin_le_nhds).prodMap tendsto_id)).congr' ?_
    filter_upwards [tendsto_fst.eventually hV] with q hq
    exact (congrFun hq q.2).symm
  · obtain ⟨i, hi⟩ := A.exists_mem_dom x
    refine ⟨A.center i, A.dom_subset_chart_source i hi, ?_⟩
    refine ((tendsto_fderiv_expChart_of_isPseudoholomorphic (u := ⟨u, u.contMDiff.continuous⟩)
      u.contMDiff hU hr hp (by norm_num) huU J hi).comp (hgt.prodMap tendsto_id)).congr' ?_
    filter_upwards [tendsto_fst.eventually hV] with q hq
    simp only [comp_apply, Prod.map_fst, Prod.map_snd, id_eq, ContinuousMap.coe_mk]
    rw [hq]

variable (G) in
/-- **Curves near a regular curve with prescribed values.** Let `u` be a pseudoholomorphic curve
from a closed Riemann surface, with linearized operator `D_u` onto. Let `h` be a `C¹` map from a
neighbourhood of `u y₀` to a finite-dimensional vector space `P` such that the vectors `dh (ξ y₀)`,
for `ξ` in the kernel of `D_u`, fill `P`. Then there are pseudoholomorphic curves `V τ`, for `τ` in
`P` near `h (u y₀)`, with `h (V τ y₀) = τ`, which converge to `u` in `C¹` as `τ → h (u y₀)`: the
values converge locally uniformly, and around every point `x`, in a chart of `S` at some point `c`
and the chart of `N` at `u x`, so do the derivatives. This is
`TauCeti.exists_contMDiffAt_isPseudoholomorphic_apply_eq_apply_eq` with no condition at the second
point. -/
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
  obtain ⟨V, hV, -, hVu, hVd⟩ := exists_contMDiffAt_isPseudoholomorphic_apply_eq_apply_eq G hJ hsurj
    (n := 1) le_rfl (z₀ := y₀) (k := fun _ ↦ PUnit.unit.{1}) hh contMDiffAt_const fun c d ↦ by
      obtain ⟨ξ, hξ, hξc⟩ := hev c
      exact ⟨ξ, hξ, hξc, Subsingleton.elim _ _⟩
  have ht : Tendsto (fun τ : P ↦ (τ, PUnit.unit.{1})) (𝓝 (h (u y₀)))
      (𝓝 (h (u y₀), PUnit.unit)) := (Continuous.prodMk_left _).tendsto _
  refine ⟨fun τ ↦ V (τ, PUnit.unit), (ht.eventually hV).mono fun τ hτ ↦ ⟨hτ.1, hτ.2.1⟩,
    fun x ↦ (hVu x).comp (ht.prodMap tendsto_id), fun x ↦ ?_⟩
  obtain ⟨c, hc, hx⟩ := hVd x
  exact ⟨c, hc, hx.comp (ht.prodMap tendsto_id)⟩

variable (G) in
/-- **The evaluation map is open at a regular curve.** Let `u` be a smooth pseudoholomorphic curve
from a closed Riemann surface `S` to `N` whose linearized operator `D_u` is onto on smooth sections,
and let `y ∈ S` be a point at which the smooth solutions of `D_u ξ = 0` take every value. On the
smooth pseudoholomorphic maps `S → N` with the compact-open topology, the evaluation `v ↦ v y` maps
the neighbourhoods of `u` onto the neighbourhoods of `u y`. This is
`TauCeti.exists_tendsto_isPseudoholomorphic_apply_eq` for the chart of `N` at `u y`. -/
theorem map_apply_nhdsWithin_setOf_isPseudoholomorphic_eq
    (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J u)
    (hsurj : Surjective (linearizedCauchyRiemannSmoothL G hJ)) (y : S)
    (hy : ∀ w, ∃ ξ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL G hJ), ξ y = w) :
    map (fun v : C(S, N) ↦ v y) (𝓝[{v | ContMDiff 𝓘(ℝ, ℂ) I' ∞ v ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J v}]
        ⟨u, u.contMDiff.continuous⟩) = 𝓝 (u y) := by
  refine le_antisymm ((continuous_eval_const y).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds) ?_
  obtain ⟨V, hV, hVu, -⟩ := exists_tendsto_isPseudoholomorphic_apply_eq G hJ hsurj (y₀ := y)
    (h := extChartAt I' (u y)) contMDiffAt_extChartAt fun c ↦ by
      obtain ⟨w, hw⟩ := (isInvertible_mfderiv_extChartAt
        (mem_extChartAt_source (I := I') (u y))).bijective.surjective c
      obtain ⟨ξ, hξ, hξy⟩ := hy (((J.pullbackComplexStructure u).fiberEquiv y).symm w)
      have hw' : (J.pullbackComplexStructure u).fiberEquiv y (ξ y) = w := by
        rw [hξy]
        exact ((J.pullbackComplexStructure u).fiberEquiv y).apply_symm_apply w
      exact ⟨ξ, hξ, (congrArg (mvfderiv I' (extChartAt I' (u y)) (u y)) hw').trans hw⟩
  have hlim : Tendsto (fun τ ↦ (⟨V τ, (V τ).contMDiff.continuous⟩ : C(S, N)))
      (𝓝 (extChartAt I' (u y) (u y))) (𝓝[{v | ContMDiff 𝓘(ℝ, ℂ) I' ∞ v ∧
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J v}]
          ⟨u, u.contMDiff.continuous⟩) :=
    tendsto_nhdsWithin_iff.2 ⟨ContinuousMap.tendsto_nhds_compactOpen.2 fun K hK O hO hKO ↦
      hK.eventually_forall_mem_of_tendsto_prod_nhds hO (fun x _ ↦ hVu x) hKO,
      hV.mono fun τ hτ ↦ ⟨(V τ).contMDiff, hτ.1⟩⟩
  have hc := (continuousAt_extChartAt (I := I') (u y)).tendsto
  -- The chart at `u y` is injective, so the curve with chart value `q` at `y` passes through `q`.
  have hq : ∀ᶠ q in 𝓝 (u y), V (extChartAt I' (u y) q) y = q := by
    have hs := extChartAt_source_mem_nhds (I := I') (u y)
    filter_upwards [hc.eventually hV, hs,
      ((hVu y).comp (hc.prodMk tendsto_const_nhds)).eventually hs] with q hq hqs hqs'
    exact (extChartAt I' (u y)).injOn hqs' hqs hq.2
  refine le_trans (le_of_eq ?_) (map_mono (hlim.comp hc))
  rw [map_map]
  exact map_id.symm.trans (map_congr (hq.mono fun q h ↦ h.symm))

end TauCeti
