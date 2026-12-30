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
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SemiFredholm
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothCokernel
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.MapChart.Convergence
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.Convergence
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.LocalModuli
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.ParameterDependence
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

The curves near `u` are `exp_u (φ k)` for `k` in a neighbourhood of `0` in `ker D_u`, for a map `φ`
to `W^{1,p}(u^* TN)`, `p > 2`, with `φ 0 = 0` and `dφ_0 k = k`
(`TauCeti.SobolevSection.exists_parametrization_expChart_isPseudoholomorphic`). So
`k ↦ h (exp_{u y} (φ k y))` has the derivative `k ↦ dh (k y)` at `0`, which is onto, and has a local
right inverse (`HasStrictFDerivAt.exists_tendsto_eventually_apply_eq`). Convergence in `W^{1,p}` of
pseudoholomorphic curves is convergence in `C¹`
(`TauCeti.SobolevSection.tendsto_fderiv_expChart_of_isPseudoholomorphic`). The complex structure and
the marked point of the domain are fixed.

If `h` is smooth, then the curves `v` can be chosen to be a smooth family: `v = V τ` with
`V (h (u y)) = u` and `(τ, x) ↦ V τ x` smooth at `(h (u y), x)` for every `x ∈ S`
(`TauCeti.exists_contMDiffAt_isPseudoholomorphic_apply_eq`). For this the local right inverse is
chosen smooth (`ContDiffAt.exists_contDiffAt_eventually_apply_eq`), and families of
pseudoholomorphic curves which are smooth as maps to `W^{1,p}(u^* TN)` are smooth in the parameter
and the point together (`TauCeti.SobolevSection.contMDiffAt_expChart_of_isPseudoholomorphic`).

In particular, if the solutions `ξ` take every value in `T_{u y} N` at `y`, then `h` can be the
chart of `N` at `u y`. So the points of `N` near `u y` are the values at `y` of the smooth
`J`-holomorphic maps `v : S → N` near `u` in the topology of uniform convergence. More precisely,
the evaluation `v ↦ v y` on these maps sends the neighbourhoods of `u` onto the neighbourhoods of
`u y` (`TauCeti.map_apply_nhdsWithin_setOf_isPseudoholomorphic_eq`).

## Main results

* `TauCeti.exists_tendsto_isPseudoholomorphic_apply_eq`: near a regular curve there are curves with
  prescribed values of a function at a point, converging to it in `C¹`.
* `TauCeti.exists_contMDiffAt_isPseudoholomorphic_apply_eq`: these curves can be chosen to form a
  smooth family.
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

omit [FiniteDimensional ℝ P] in
/-- In the exponential chart at a regular curve `u`, the pseudoholomorphic curves near `u` are
parametrized by a finite-dimensional space `K`, through a map `φ` smooth at `0`. If the values
`dh (ξ y₀)` of the solutions of the linearized equation fill `P`, then the derivative of
`k ↦ h (exp_u (φ k) (y₀))` at `0` is onto. -/
private theorem exists_parametrization_hasStrictFDerivAt
    (hr : ∀ q ∈ U, Manifold.IsNormalDomain I' N q (Metric.ball 0 r)) (hp_top : p ≠ ⊤)
    (huU : ∀ x, u x ∈ U)
    (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J u)
    (hsurj : Surjective (linearizedCauchyRiemannSmoothL G hJ)) {y₀ : S} {h : N → P}
    (hh : ContMDiffAt I' 𝓘(ℝ, P) 1 h (u y₀))
    (hev : ∀ c : P, ∃ ξ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL G hJ),
      mvfderiv I' h (u y₀) ((J.pullbackComplexStructure u).fiberEquiv y₀ (ξ y₀)) = c) :
    letI e := expChart (A := A) (p := p) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
      (.of_finrank_lt hp) hU hr
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : NormedSpace ℝ K) (_ : FiniteDimensional ℝ K)
      (φ : K → SobolevSection A volume p 1) (T : K →L[ℝ] P), φ 0 = 0 ∧ ContDiffAt ℝ ∞ φ 0 ∧
      (∀ᶠ k in 𝓝 0, ContMDiff 𝓘(ℝ, ℂ) I' ∞ (e (φ k)) ∧ IsPseudoholomorphic
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J (e (φ k))) ∧
      HasStrictFDerivAt (fun k ↦ h (e (φ k) y₀)) T 0 ∧ Surjective T := by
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
  have hTs : Surjective (T'.comp (fderiv ℝ φ 0)) := fun c ↦ by
    obtain ⟨ξ, hξ, hξc⟩ := hev c
    obtain ⟨k, hk⟩ := exists_ker_toSection_pullbackFiberEquivL_symm_eq A B (p := p) hJ hξ (y := y₀)
    exact ⟨k, (congrArg T' (hφ' k)).trans <|
      (hT'ev _).trans <| (congrArg (mvfderiv I' h (u y₀)) hk).trans hξc⟩
  have hfin := IsRealCauchyRiemannOperator.finiteDimensional_ker_sobolevL B
    (isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G hJ)
    (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J G hJ)
    (lt_of_lt_of_le (by simp [Complex.finrank_real_complex]) hp.le) hp_top
  have hT := hT'.comp 0 (hφ.hasStrictFDerivAt_fderiv (by simp))
  -- The norm of the kernel is found by unification with `hφ`.
  refine ⟨_, _, _, ?_, φ, ?_, ?_, hφ, ?_, ?_, ?_⟩
  exacts [hfin, T'.comp (fderiv ℝ φ 0), hφ0, hev'.mono fun k hk ↦ hk.2.2, hT, hTs]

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
  obtain ⟨K, _, _, _, φ, T, hφ0, hφ, hev', hT, hTs⟩ :=
    exists_parametrization_hasStrictFDerivAt hp hU hr hp_top huU hJ hsurj hh hev
  -- The composite of the parametrization with `h ∘ ev_{y₀}` has a surjective derivative onto the
  -- finite-dimensional space `P`, so it has a local right inverse `g` tending to `0`.
  obtain ⟨g, hg, hg'⟩ := hT.exists_tendsto_eventually_apply_eq
    (.of_surjective_of_finiteDimensional hTs)
  simp only [hφ0, expChart_zero, ContinuousMap.coe_mk] at hg hg'
  refine ⟨φ ∘ g, tendsto_nhdsWithin_iff.2 ⟨?_, hg.eventually hev'⟩, hg'⟩
  simpa only [hφ0] using hφ.continuousAt.tendsto.comp hg

/-- In the situation of `exists_tendsto_expChart_apply_eq`, if `h` is smooth, then the curves with
prescribed values can be chosen to depend smoothly on the value. -/
private theorem exists_contDiffAt_expChart_apply_eq
    (hr : ∀ q ∈ U, Manifold.IsNormalDomain I' N q (Metric.ball 0 r)) (hp_top : p ≠ ⊤)
    (huU : ∀ x, u x ∈ U)
    (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J u)
    (hsurj : Surjective (linearizedCauchyRiemannSmoothL G hJ)) {y₀ : S} {h : N → P}
    (hh : ContMDiffAt I' 𝓘(ℝ, P) ∞ h (u y₀))
    (hev : ∀ c : P, ∃ ξ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL G hJ),
      mvfderiv I' h (u y₀) ((J.pullbackComplexStructure u).fiberEquiv y₀ (ξ y₀)) = c) :
    letI e := expChart (A := A) (p := p) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
      (.of_finrank_lt hp) hU hr
    ∃ g : P → SobolevSection A volume p 1, g (h (u y₀)) = 0 ∧ ContDiffAt ℝ ∞ g (h (u y₀)) ∧
      (∀ᶠ τ in 𝓝 (h (u y₀)), ContMDiff 𝓘(ℝ, ℂ) I' ∞ (e (g τ)) ∧ IsPseudoholomorphic
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J (e (g τ))) ∧
      ∀ᶠ τ in 𝓝 (h (u y₀)), h (e (g τ) y₀) = τ := by
  obtain ⟨K, _, _, _, φ, T, hφ0, hφ, hev', hT, hTs⟩ := exists_parametrization_hasStrictFDerivAt
    hp hU hr hp_top huU hJ hsurj (hh.of_le (by simp)) hev
  let e := expChart (A := A) (p := p) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
    (.of_finrank_lt hp) hU hr
  have he0 : e (φ 0) = u := by simp [e, hφ0]
  have hsm : ContDiffAt ℝ ∞ (fun k ↦ h (e (φ k) y₀)) 0 := by
    have h₁ : ContMDiffAt 𝓘(ℝ, K) I' ∞ (fun k ↦ e (φ k) y₀) 0 :=
      (contMDiffAt_expChart_of_isPseudoholomorphic (u := ⟨u, u.contMDiff.continuous⟩)
        u.contMDiff hU hr hp hp_top J (n := ⊤) hφ (by
          rw [hφ0]
          exact zero_mem_expChart_source (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff _ hU hr
            huU) (hev'.mono fun k hk ↦ hk.2) y₀).comp (0 : K)
              (contMDiffAt_id.prodMk contMDiffAt_const)
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp_of_eq hh h₁ (congrFun he0 y₀))
  obtain ⟨g, hg0, hg, hg'⟩ := hsm.exists_contDiffAt_eventually_apply_eq (by simp) (by
    rw [hT.hasFDerivAt.fderiv]
    exact .of_surjective_of_finiteDimensional hTs)
  simp only [he0] at hg0 hg hg'
  refine ⟨φ ∘ g, by simp [hg0, hφ0], ContDiffAt.comp _ (by rwa [hg0]) hg, ?_, hg'⟩
  have hgt := hg.continuousAt.tendsto
  rw [hg0] at hgt
  exact hgt.eventually hev'

end PrescribedValue

variable [CompactSpace S] [SigmaCompactSpace N]

omit [IsManifold 𝓘(ℂ) ∞ S] in
variable (u) in
/-- The auxiliary data of an exponential chart at `u`: a Riemannian metric on `N`, a bundle atlas of
`u^* TN`, and a radius such that the tangent balls of that radius are normal domains near
`u(S)`. -/
private theorem exists_normalDomains_riemannianMetric :
    ∃ (_ : RiemannianBundle (fun y : N ↦ TangentSpace I' y))
      (_ : IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y))
      (_ : FiniteBundleAtlas ℂ S E' ((ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ
        (TangentSpace I' : N → Type _))) (U : Set N) (r : ℝ), IsOpen U ∧ (∀ x, u x ∈ U) ∧
      ∀ q ∈ U, Manifold.IsNormalDomain I' N q (Metric.ball 0 r) := by
  classical
  obtain ⟨m⟩ := nonempty_contMDiffRiemannianMetric (IB := I') (n := ⊤) (F := E')
    (E := fun y : N ↦ TangentSpace I' y)
  have : ContMDiffVectorBundle ∞ E' ((ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ
    (TangentSpace I' : N → Type _)) 𝓘(ℝ, ℂ) := Bundle.Pullback.contMDiffVectorBundle u.contMDiff
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := S) (F := E')
    (V := (ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ (TangentSpace I' : N → Type _))
  refine ⟨⟨m.toRiemannianMetric⟩, Bundle.instIsContMDiffRiemannianBundle m, A, ?_⟩
  let : RiemannianBundle (fun y : N ↦ TangentSpace I' y) := ⟨m.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y) :=
    Bundle.instIsContMDiffRiemannianBundle m
  obtain ⟨r, -, U, hU, hKU, hr⟩ := (isCompact_range
    u.contMDiff.continuous).exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball (I := I')
  exact ⟨U, r, hU, fun x ↦ hKU (mem_range_self x), hr⟩

omit [IsManifold 𝓘(ℂ) ∞ S] [T2Space S] [FiniteDimensional ℝ E'] [I'.Boundaryless]
  [IsManifold I' ∞ N] [T2Space N] [CompactSpace S] [SigmaCompactSpace N] in
/-- A family of maps, bundled as smooth maps where its members are smooth. -/
private theorem exists_contMDiffMap_coe_eq (u : C^∞⟮𝓘(ℝ, ℂ), S; I', N⟯) {P : Type*}
    (f : P → S → N) :
    ∃ V : P → C^∞⟮𝓘(ℝ, ℂ), S; I', N⟯, ∀ τ, ContMDiff 𝓘(ℝ, ℂ) I' ∞ (f τ) → ⇑(V τ) = f τ := by
  classical
  exact ⟨fun τ ↦ if hτ : ContMDiff 𝓘(ℝ, ℂ) I' ∞ (f τ) then ⟨f τ, hτ⟩ else u, fun τ hτ ↦
    congrArg DFunLike.coe (dite_eq_left hτ)⟩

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
  -- The exponential chart at `u` is taken for an auxiliary metric on `N`, and for `p = 3`.
  obtain ⟨_, _, A, U, r, hU, huU, hr⟩ := exists_normalDomains_riemannianMetric u
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (finrank ℝ ℂ : ℝ≥0∞) < 3 := by rw [Complex.finrank_real_complex]; norm_num
  obtain ⟨g, hg, hgT⟩ := exists_tendsto_expChart_apply_eq (A := A) hp hU hr (by norm_num) huU hJ
    hsurj hh hev
  let e := expChart (A := A) (p := 3) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
    (.of_finrank_lt hp) hU hr
  obtain ⟨V, hV'⟩ := exists_contMDiffMap_coe_eq u fun τ ↦ e (g τ)
  have hV : ∀ᶠ τ in 𝓝 (h (u y₀)), ⇑(V τ) = e (g τ) :=
    (hg.eventually self_mem_nhdsWithin).mono fun τ hτ ↦ hV' τ hτ.1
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

variable (G) in
/-- **Smooth families of curves with prescribed values.** Let `u` be a pseudoholomorphic curve from
a closed Riemann surface, with linearized operator `D_u` onto. Let `h` be a smooth map from a
neighbourhood of `u y₀` to a finite-dimensional vector space `P` such that the vectors `dh (ξ y₀)`,
for `ξ` in the kernel of `D_u`, fill `P`. Then there are pseudoholomorphic curves `V τ`, for `τ` in
`P` near `h (u y₀)`, with `h (V τ y₀) = τ` and `V (h (u y₀)) = u`, such that `(τ, x) ↦ V τ x` is
smooth at `(h (u y₀), x)` for every `x`. -/
theorem exists_contMDiffAt_isPseudoholomorphic_apply_eq
    (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J u)
    (hsurj : Surjective (linearizedCauchyRiemannSmoothL G hJ)) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {y₀ : S} {h : N → P}
    (hh : ContMDiffAt I' 𝓘(ℝ, P) ∞ h (u y₀))
    (hev : ∀ c : P, ∃ ξ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL G hJ),
      mvfderiv I' h (u y₀) ((J.pullbackComplexStructure u).fiberEquiv y₀ (ξ y₀)) = c) :
    ∃ V : P → C^∞⟮𝓘(ℝ, ℂ), S; I', N⟯, V (h (u y₀)) = u ∧
      (∀ᶠ τ in 𝓝 (h (u y₀)),
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J (V τ) ∧
          h (V τ y₀) = τ) ∧
      ∀ x, ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, ℂ)) I' ∞ (fun q : P × S ↦ V q.1 q.2)
        (h (u y₀), x) := by
  -- The exponential chart at `u` is taken for an auxiliary metric on `N`, and for `p = 3`.
  obtain ⟨_, _, A, U, r, hU, huU, hr⟩ := exists_normalDomains_riemannianMetric u
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (finrank ℝ ℂ : ℝ≥0∞) < 3 := by rw [Complex.finrank_real_complex]; norm_num
  obtain ⟨g, hg0, hg, hgJ, hgT⟩ := exists_contDiffAt_expChart_apply_eq (A := A) hp hU hr
    (by norm_num) huU hJ hsurj hh hev
  let e := expChart (A := A) (p := 3) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
    (.of_finrank_lt hp) hU hr
  obtain ⟨V, hV'⟩ := exists_contMDiffMap_coe_eq u fun τ ↦ e (g τ)
  have hV : ∀ᶠ τ in 𝓝 (h (u y₀)), ⇑(V τ) = e (g τ) := hgJ.mono fun τ hτ ↦ hV' τ hτ.1
  refine ⟨V, DFunLike.coe_injective (by simp [hV.self_of_nhds, hg0, e]), ?_, fun x ↦ ?_⟩
  · filter_upwards [hV, hgJ, hgT] with τ hτ hτ' hτT
    rw [hτ]
    exact ⟨hτ'.2, hτT⟩
  · refine (contMDiffAt_expChart_of_isPseudoholomorphic (u := ⟨u, u.contMDiff.continuous⟩)
      u.contMDiff hU hr hp (by norm_num) J (n := ⊤) hg (by
        rw [hg0]
        exact zero_mem_expChart_source (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff _ hU hr huU)
      (hgJ.mono fun τ hτ ↦ hτ.2) x).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually hV] with q hq
    exact congrFun hq q.2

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
