/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Basic
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothCokernel
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.Convergence
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.LocalModuli

/-!
# Pseudoholomorphic curves near a regular curve with prescribed values

Let `u` be a pseudoholomorphic curve from a closed Riemann surface `S` to an almost complex manifold
`(N, J)`, and suppose that `u` is regular: the linearized Cauchy–Riemann operator `D_u` is onto. The
curves near `u` then form a manifold with tangent space `ker D_u` at `u`. This file determines the
curves near `u` by their values at one point `y₀` of `S`. If `h` is a function near `u y₀` with
values in a finite-dimensional vector space `P`, and the vectors `dh (ξ y₀)` for `ξ` in `ker D_u`
fill `P`, then every `τ` near `h (u y₀)` is the value `h (v y₀)` of a pseudoholomorphic curve `v`
near `u`, and `v` converges to `u` in `C¹` as `τ` tends to `h (u y₀)`
(`TauCeti.exists_tendsto_isPseudoholomorphic_apply_eq`).

For the proof, the curves near `u` are written `exp_u ξ` for small sections `ξ` of `u^* TN` of class
`W^{1,p}`. By the implicit function theorem the solutions are parametrized by `ker D_u`. The
composite of this parametrization with `ξ ↦ h (exp_{u y₀} (ξ y₀))` has derivative `ξ ↦ dh (ξ y₀)`,
which is onto by hypothesis, so it has a local right inverse. Convergence in `W^{1,p}` of
pseudoholomorphic curves is convergence in `C¹`
(`TauCeti.SobolevSection.tendsto_fderiv_expChart`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52 (2012), Theorem 3.1.6 (the manifold of regular curves) and
  Section 3.4 (evaluation maps).
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology TauCeti.ComplexManifold

namespace TauCeti

/-- If the composite of the strict derivatives of `φ` at `a` and of `F` at `φ a` is onto, then
`F ∘ φ` has a right inverse near `F (φ a)` which tends to `a`. -/
private theorem exists_tendsto_eventually_apply_eq {K X P : Type*} [NormedAddCommGroup K]
    [NormedSpace ℝ K] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {φ : K → X} {φ' : K →L[ℝ] X} {F : X → P}
    {F' : X →L[ℝ] P} {a : K} (hF : HasStrictFDerivAt F F' (φ a)) (hφ : HasStrictFDerivAt φ φ' a)
    (hs : ∀ c, ∃ k, F' (φ' k) = c) :
    ∃ g : P → K, Tendsto g (𝓝 (F (φ a))) (𝓝 a) ∧ ∀ᶠ τ in 𝓝 (F (φ a)), F (φ (g τ)) = τ := by
  set T := F ∘ φ
  set T' := F'.comp φ'
  have hT : HasStrictFDerivAt T T' a := hF.comp a hφ
  obtain ⟨R, hR⟩ := T'.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
  let R' : P →L[ℝ] K := LinearMap.toContinuousLinearMap R
  have hT0 : HasStrictFDerivAt T T' (a + R' 0) := by simpa using hT
  have hc : HasStrictFDerivAt (fun τ : P ↦ T (a + R' τ))
      ((ContinuousLinearEquiv.refl ℝ P : P ≃L[ℝ] P) : P →L[ℝ] P) 0 := by
    convert hT0.comp (0 : P) (R'.hasStrictFDerivAt.const_add a) using 1
    ext v
    exact (LinearMap.congr_fun hR v).symm
  have h1 := hc.localInverse_tendsto
  have h2 := hc.eventually_right_inverse
  simp only [map_zero, add_zero] at h1 h2
  refine ⟨fun τ ↦ a + R' (hc.localInverse _ _ _ τ), ?_, h2⟩
  have h3 := ((R'.continuous.tendsto 0).comp h1).const_add a
  rwa [map_zero, add_zero] at h3

namespace SobolevSection

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [T2Space S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E' = 2 * finrank ℂ G)]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {u : C^∞⟮𝓘(ℝ, ℂ), S; I', N⟯} {J : SmoothAlmostComplexStructure I' N}

/-- `u^*(TN, J)` as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealMapChartEvaluation :
    VectorBundle ℝ G (J.pullbackComplexStructure u).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G (J.pullbackComplexStructure u).Fiber

section Chart

variable
  {A : FiniteBundleAtlas ℂ S E' ((ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ
    (TangentSpace I' : N → Type _))}
  {B : FiniteBundleAtlas ℂ S G (J.pullbackComplexStructure u).Fiber}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [I'.Boundaryless] [T2Space N] in
/-- The continuous representative of the element of `W^{1,p}(u^* TN)` given by a smooth section `ξ`
of `u^*(TN, J)` is `ξ`, read in the fibres of `u^* TN`. -/
private theorem toSection_pullbackFiberEquivL_symm_ofContMDiffSection
    (ξ : Cₛ^∞⟮𝓘(ℝ, ℂ); G, (J.pullbackComplexStructure u).Fiber⟯) (x : S) :
    toSection ((pullbackFiberEquivL u J A B p).symm
      (ofContMDiffSection B volume p 1 ⟨ξ, ξ.contMDiff.of_le (by simp)⟩)) x =
        (J.pullbackComplexStructure u).fiberEquiv x (ξ x) := by
  have h := Represents.pullbackFiberEquivL_symm u J (A := A)
    (chartValueL_ofContMDiffSection_ae B volume p 1 ⟨ξ, ξ.contMDiff.of_le (by simp)⟩)
  refine (congrFun (eq_toSection ?_ h) x).symm
  exact ((J.pullbackComplexStructure u).contMDiff_section_fiberEquiv G
    (fun x ↦ J.contMDiffAt_pullbackComplexStructure (u.contMDiff x)) ξ.contMDiff).continuous

variable [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y)]
  (hp : (finrank ℝ ℂ : ℝ≥0∞) < p) {U : Set N} {r : ℝ} (hU : IsOpen U)

omit [T2Space S] [FiniteDimensional ℝ P] in
/-- The value of a function `h` on `N` at `exp_u ξ (y₀)` has a strict derivative at `ξ = 0`, which
is `ξ ↦ dh (ξ y₀)`. -/
private theorem hasStrictFDerivAt_comp_expChart_apply
    (hr : ∀ q ∈ U, Manifold.IsNormalDomain I' N q (Metric.ball 0 r)) {y₀ : S} {h : N → P}
    (hh : ContMDiffAt I' 𝓘(ℝ, P) 1 h (u y₀)) :
    ∃ T' : SobolevSection A volume p 1 →L[ℝ] P,
      HasStrictFDerivAt (fun ξ : SobolevSection A volume p 1 ↦ h (expChart (A := A) (p := p)
        (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff (.of_finrank_lt hp) hU hr ξ y₀)) T' 0 ∧
      ∀ ξ, T' ξ = mvfderiv I' h (u y₀) (toSection ξ y₀) := by
  have hc := HasContinuousRepresentatives.of_finrank_lt (A := A) (μ := volume) hp
  let F : TangentSpace I' (u y₀) → P := h ∘ Manifold.riemannianExp I' N (u y₀)
  have hF : ContDiffAt ℝ 1 F 0 := by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := I') (0 : TangentSpace I' (u y₀))
      ?_ ((Manifold.contMDiffAt_riemannianExp (Manifold.zero_mem_expDomain _)).of_le (by simp)))
    rwa [Manifold.riemannianExp_zero]
  let L : TangentSpace I' (u y₀) →L[ℝ] P := mvfderiv I' h (u y₀)
  have hF' : HasStrictFDerivAt F L 0 :=
    hF.hasStrictFDerivAt (Manifold.hasFDerivAt_comp_riemannianExp_zero
      (hh.mdifferentiableAt one_ne_zero)) one_ne_zero
  have h0 : evalL (A := A) hc y₀ (0 : SobolevSection A volume p 1) = 0 := map_zero _
  have h1 := HasStrictFDerivAt.comp (f := evalL (A := A) hc y₀) (g := F)
    (0 : SobolevSection A volume p 1) (by rw [h0]; exact hF') (evalL hc y₀).hasStrictFDerivAt
  have hfun : (fun ξ : SobolevSection A volume p 1 ↦ h (expChart (A := A) (p := p)
      (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff hc hU hr ξ y₀)) =
        fun ξ ↦ F (evalL hc y₀ ξ) := funext fun ξ ↦
    congrArg h ((expChart_apply (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff hc hU hr ξ y₀).trans
      (congrArg (Manifold.riemannianExp I' N (u y₀)) (evalL_apply hc y₀ ξ).symm))
  exact ⟨L.comp (evalL hc y₀), by rw [hfun]; exact h1,
    fun ξ ↦ congrArg L (evalL_apply hc y₀ ξ)⟩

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
  have hp1 : 1 < p := lt_of_lt_of_le (by simp [Complex.finrank_real_complex]) hp.le
  obtain ⟨φ, _, W, -, -, hφ0, hφ, hφ', -, -, hev'⟩ :=
    exists_parametrization_expChart_isPseudoholomorphic A B hp hU hr hp_top huU hJ hsurj
  obtain ⟨T', hT', hT'ev⟩ := hasStrictFDerivAt_comp_expChart_apply (A := A) hp hU hr hh
  have hφs := hφ.hasStrictFDerivAt_fderiv (by simp)
  rw [← hφ0] at hT'
  obtain ⟨g, hg, hg'⟩ := exists_tendsto_eventually_apply_eq hT' hφs fun c ↦ by
    obtain ⟨ξ, hξ, hξc⟩ := hev c
    rw [linearizedCauchyRiemannSmoothL_def] at hξ
    have h1 := (hT'ev _).trans <| (congrArg (mvfderiv I' h (u y₀))
      (toSection_pullbackFiberEquivL_symm_ofContMDiffSection (A := A) (B := B) (p := p) ξ y₀)).trans
        hξc
    exact ⟨IsRealCauchyRiemannOperator.kerSmoothLEquivSobolevL B _ _ hp1 ⟨ξ, hξ⟩,
      (congrArg T' ((hφ' _).trans (congrArg (pullbackFiberEquivL u J A B p).symm
        (IsRealCauchyRiemannOperator.coe_kerSmoothLEquivSobolevL B _ _ hp1 ⟨ξ, hξ⟩)))).trans h1⟩
  simp only [hφ0, expChart_zero, ContinuousMap.coe_mk] at hg hg'
  refine ⟨φ ∘ g, tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩, hg'⟩
  · simpa only [hφ0] using hφ.continuousAt.tendsto.comp hg
  · exact (hg.eventually hev').mono fun τ hτ ↦ hτ.2.2

end Chart

end SobolevSection

open SobolevSection

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [T2Space S]
  [CompactSpace S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  [SigmaCompactSpace N]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E' = 2 * finrank ℂ G)]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {u : C^∞⟮𝓘(ℝ, ℂ), S; I', N⟯} {J : SmoothAlmostComplexStructure I' N}

local instance instVectorBundleRealEvaluation :
    VectorBundle ℝ G (J.pullbackComplexStructure u).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G (J.pullbackComplexStructure u).Fiber

/-- **Curves near a regular curve with prescribed values.** Let `u` be a pseudoholomorphic curve
from a closed Riemann surface, with linearized operator `D_u` onto. Let `h` be a `C¹` map from a
neighbourhood of `u y₀` to a finite-dimensional vector space `P` such that the vectors `dh (ξ y₀)`,
for `ξ` in the kernel of `D_u`, fill `P`. Then there are pseudoholomorphic curves `V τ`, for `τ` in
`P` near `h (u y₀)`, with `h (V τ y₀) = τ`, which converge to `u` in `C¹` as `τ → h (u y₀)`: the
values converge locally uniformly, and around every point `x`, in a chart of `S` at some point `c`
and the chart of `N` at `u x`, so do the derivatives. -/
theorem exists_tendsto_isPseudoholomorphic_apply_eq
    (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J u)
    (hsurj : Surjective (linearizedCauchyRiemannSmoothL G hJ)) {y₀ : S} {h : N → P}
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
    refine ((tendsto_fderiv_expChart (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff hU hr hp
      (by norm_num) huU J hi).comp (hg.prodMap tendsto_id)).congr' ?_
    filter_upwards [tendsto_fst.eventually hV] with q hq
    simp only [comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
    rw [hq]
    rfl

end TauCeti
