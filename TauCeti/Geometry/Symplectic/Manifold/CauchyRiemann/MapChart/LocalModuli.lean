/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.SobolevFiber
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.MapChart.Exponential
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import TauCeti.Analysis.Fredholm.LevelSet.Parametrization
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothCokernel
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.Zeros

/-!
# The space of pseudoholomorphic curves near a regular curve

Let `u : S → N` be a smooth pseudoholomorphic curve from a closed Riemann surface to a manifold with
an almost complex structure `J`, and suppose that `u` is regular: its linearized operator `D_u` is
onto. This file proves that the pseudoholomorphic curves near `u`, for the fixed complex structure
on `S`, are parametrized by a neighbourhood of `0` in the finite-dimensional space `ker D_u`.

In the exponential chart `ξ ↦ exp_u ξ` at `u`, for a Riemannian metric on `N` and `2 < p < ∞`, the
curves `W^{1,p}`-close to `u` are the maps `exp_u ξ` for small `ξ` in `W^{1,p}(u^* TN)`
(`TauCeti.SobolevSection.expChart`). There is a map `φ` from `ker D_u` to `W^{1,p}(u^* TN)`, smooth
at `0`, with `φ 0 = 0` and `dφ_0 k = k`, such that for `k` near `0` the map `exp_u (φ k)` is a
smooth pseudoholomorphic curve, and every pseudoholomorphic curve near `u` is of this form, for a
`k` which depends continuously on the curve
(`TauCeti.SobolevSection.exists_parametrization_expChart_isPseudoholomorphic`). No compatibility of
`J` with the metric is needed. The dimension of `ker D_u` is given by the index formula
(`TauCeti.finrank_ker_sobolevL_linearizedCauchyRiemannOperator_of_surjective`).

The proof applies the implicit function theorem to the `(0,1)`-part of the Cauchy–Riemann section
(`TauCeti.SobolevSection.zeroOneCauchyRiemannExpChart`), whose derivative at `0` is `D_u` and whose
zeros near `0` are the pseudoholomorphic curves near `u`, by elliptic regularity.

## Main results

* `TauCeti.SobolevSection.exists_parametrization_expChart_isPseudoholomorphic`: the
  pseudoholomorphic curves near a regular curve are parametrized by the kernel of its linearized
  operator.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Theorem 3.1.6 (i), whose proof in Section 3.2 is by the implicit function theorem, and Appendix
  A.3.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology TauCeti.ComplexManifold

namespace TauCeti

/-- The zero set of a smooth map `g` near a zero `0`, when `dg_0 = D ∘ P` for a surjective operator
`D` with finite-dimensional kernel and an isomorphism `P`: it is parametrized by `ker D`, with
derivative `P⁻¹` at `0`, and the pieces can be taken inside a given neighbourhood `s` of `0`. -/
private theorem exists_parametrization_zeros {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] {g : X → Z} {D : Y →L[ℝ] Z}
    (P : X ≃L[ℝ] Y) (hg : ContDiffAt ℝ ∞ g 0) (hg0 : g 0 = 0)
    (hD : fderiv ℝ g 0 = D.comp (P : X →L[ℝ] Y)) (hsurj : Function.Surjective D)
    [FiniteDimensional ℝ D.ker] {s : Set X} (hs : s ∈ 𝓝 0) :
    ∃ (φ : D.ker → X) (ψ : X → D.ker) (W : Set X), IsOpen W ∧ W ⊆ s ∧ φ 0 = 0 ∧
      ContDiffAt ℝ ∞ φ 0 ∧ (∀ k, fderiv ℝ φ 0 k = P.symm k) ∧ ContinuousOn ψ W ∧
      (∀ ξ ∈ W, g ξ = 0 → φ (ψ ξ) = ξ) ∧
      ∀ᶠ k in 𝓝 0, φ k ∈ W ∧ ψ (φ k) = k ∧ g (φ k) = 0 := by
  have hker : D.ker.map (P.symm : Y →ₗ[ℝ] X) = (fderiv ℝ g 0).ker := by
    ext x
    rw [hD]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨P x, by simpa using hx, P.symm_apply_apply x⟩
  let ι : D.ker ≃L[ℝ] (fderiv ℝ g 0).ker :=
    (P.symm.submoduleMap D.ker).trans (ContinuousLinearEquiv.ofEq _ _ hker)
  have : FiniteDimensional ℝ (fderiv ℝ g 0).ker := Module.Finite.equiv ι.toLinearEquiv
  obtain ⟨φ, ψ, V, hV, hφ0, hφ, hφ', hψ, hφψ, hev⟩ := exists_parametrization_levelSet (by simp) hg
    hg0 (by rw [hD]; exact LinearMap.range_eq_top.2 (hsurj.comp P.surjective))
    (.of_finiteDimensional _) ι
  refine ⟨φ, ψ, V ∩ interior s, hV.inter isOpen_interior, inter_subset_right.trans interior_subset,
    hφ0, hφ, fun k ↦ by rw [hφ']; rfl, hψ.mono inter_subset_left, fun ξ hξ ↦ hφψ ξ hξ.1, ?_⟩
  have hφt : Tendsto φ (𝓝 0) (𝓝 0) := by simpa [hφ0] using hφ.continuousAt.tendsto
  filter_upwards [hev, hφt.eventually (interior_mem_nhds.2 hs)] with k hk hks
  exact ⟨⟨hk.1, hks⟩, hk.2.2.1, hk.2.1⟩

namespace SobolevSection

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [T2Space S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E' = 2 * finrank ℂ G)]
  {u : C^∞⟮𝓘(ℝ, ℂ), S; I', N⟯} {J : SmoothAlmostComplexStructure I' N}

/-- `u^*(TN, J)` as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealMapChartLocalModuli :
    VectorBundle ℝ G (J.pullbackComplexStructure u).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G (J.pullbackComplexStructure u).Fiber

variable
  (A : FiniteBundleAtlas ℂ S E' ((ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ
    (TangentSpace I' : N → Type _)))
  (B : FiniteBundleAtlas ℂ S G (J.pullbackComplexStructure u).Fiber)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y)]
  (hp : (finrank ℝ ℂ : ℝ≥0∞) < p) {U : Set N} {r : ℝ} (hU : IsOpen U)
  (hr : ∀ q ∈ U, Manifold.IsNormalDomain I' N q (Metric.ball 0 r))

/-- **The pseudoholomorphic curves near a regular curve.** Let `u` be a smooth pseudoholomorphic
curve from a closed Riemann surface whose linearized operator `D_u` is onto on smooth sections, and
let `2 < p < ∞`. Let `U` be an open set containing `u(S)` such that the tangent balls of radius `r`
at the points of `U` are normal domains; `exp_u ξ` is the map `x ↦ exp_{u x} (ξ x)`.

There are a map `φ` from the kernel of the realization `W^{1,p} → L^p` of `D_u` to
`W^{1,p}(u^* TN)`, smooth at `0`, with `φ 0 = 0` and `dφ_0 k = k` as sections, an open set `W` in
the source of the exponential chart, and a continuous map `ψ` from `W` to the kernel, such that

* every `ξ ∈ W` for which `exp_u ξ` is a smooth pseudoholomorphic curve is `φ (ψ ξ)`;
* for `k` near `0`, the element `φ k` lies in `W`, the map `exp_u (φ k)` is a smooth
  pseudoholomorphic curve, and `ψ (φ k) = k`. -/
theorem exists_parametrization_expChart_isPseudoholomorphic (hp_top : p ≠ ⊤) (huU : ∀ x, u x ∈ U)
    (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J u)
    (hsurj : Function.Surjective (linearizedCauchyRiemannSmoothL G hJ)) :
    letI e := expChart (A := A) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff (.of_finrank_lt hp)
      hU hr
    letI D := (isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G hJ).sobolevL B
      (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J G hJ) volume p
    ∃ (φ : D.ker → SobolevSection A volume p 1) (ψ : SobolevSection A volume p 1 → D.ker)
      (W : Set (SobolevSection A volume p 1)), IsOpen W ∧ W ⊆ e.source ∧ φ 0 = 0 ∧
      ContDiffAt ℝ ∞ φ 0 ∧
      (∀ k, fderiv ℝ φ 0 k = (pullbackFiberEquivL u J A B p).symm k) ∧ ContinuousOn ψ W ∧
      (∀ ξ ∈ W, ContMDiff 𝓘(ℝ, ℂ) I' ∞ (e ξ) →
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J (e ξ) →
          φ (ψ ξ) = ξ) ∧
      ∀ᶠ k in 𝓝 0, φ k ∈ W ∧ ψ (φ k) = k ∧ ContMDiff 𝓘(ℝ, ℂ) I' ∞ (e (φ k)) ∧
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J (e (φ k)) := by
  have : ContMDiffVectorBundle ∞ E' ((ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ
    (TangentSpace I' : N → Type _)) 𝓘(ℝ, ℂ) := Bundle.Pullback.contMDiffVectorBundle u.contMDiff
  have hp1 : 1 < p := lt_of_lt_of_le (by simp [Complex.finrank_real_complex]) hp.le
  have := A.compactSpace
  -- The section is defined with an auxiliary smooth covariant derivative on `u^* TN`.
  obtain ⟨cov, hcov⟩ := CovariantDerivative.exists_contMDiffCovariantDerivative (I := 𝓘(ℝ, ℂ))
    (F := E') (V := (ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ
      (TangentSpace I' : N → Type _)) (n := ⊤) (k := ∞) (by simp)
  have hsrc := (isOpen_expChart_source (A := A) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
    (.of_finrank_lt hp) hU hr).mem_nhds (zero_mem_expChart_source
      (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff (.of_finrank_lt hp) hU hr huU)
  have hz := eventually_zeroOneCauchyRiemannExpChart_eq_zero_iff (A := A) (B := B) u J cov hp hU hr
    huU
  have := IsRealCauchyRiemannOperator.finiteDimensional_ker_sobolevL B
    (isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G hJ)
    (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J G hJ) hp1 hp_top
  have h0 : zeroOneCauchyRiemannExpChart u J A B cov hp hU hr 0 = 0 :=
    hz.self_of_nhds.2 ((cauchyRiemannExpChart_zero_eq_zero_iff_isPseudoholomorphic
      (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff _ J cov hp hU hr huU).2 hJ)
  have hg := (contDiffOn_zeroOneCauchyRiemannExpChart (A := A) (B := B) u J cov hp hU
    hr).contDiffAt hsrc
  have hd := fderiv_zeroOneCauchyRiemannExpChart_zero (A := A) (B := B) cov hp hU hr hJ huU hp_top
  have hs := (IsRealCauchyRiemannOperator.smoothL_surjective_iff_sobolevL_surjective B _ _ hp1
    hp_top).1 (by rwa [linearizedCauchyRiemannSmoothL_def] at hsurj)
  obtain ⟨φ, ψ, W, hW, hWs, hφ0, hφ, hφ', hψ, hφψ, hev⟩ := exists_parametrization_zeros
    (Z := zeroOneSobolevSections B volume p 0) (pullbackFiberEquivL u J A B p) hg h0 hd hs
      (inter_mem hsrc hz)
  have hiff {ξ : SobolevSection A volume p 1} (hξ : ξ ∈ W) :=
    (hWs hξ).2.trans (cauchyRiemannExpChart_eq_zero_iff_contMDiff_and_isPseudoholomorphic
      (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff J cov hp hU hr (hWs hξ).1)
  exact ⟨φ, ψ, W, hW, fun ξ hξ ↦ (hWs hξ).1, hφ0, hφ, hφ', hψ,
    fun ξ hξ hs hJξ ↦ hφψ ξ hξ ((hiff hξ).2 ⟨hs, hJξ⟩),
    hev.mono fun k hk ↦ ⟨hk.1, hk.2.1, (hiff hk.1).1 hk.2.2⟩⟩

end SobolevSection

end TauCeti
