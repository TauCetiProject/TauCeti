/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.MapChart.Exponential
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.Fredholm
import TauCeti.Analysis.Fredholm.Regularity.ZeroSet
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Existence
import TauCeti.Geometry.Symplectic.Finrank
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.Zeros

/-!
# Pseudoholomorphic curves near a curve do not depend on the Sobolev exponent

Let `u : S → N` be a smooth pseudoholomorphic curve from a closed Riemann surface to a Riemannian
manifold with an almost complex structure `J`. In the exponential chart `ξ ↦ exp_u ξ` at `u`
(`TauCeti.SobolevSection.expChart`), the pseudoholomorphic curves near `u` are the solutions of a
nonlinear equation in the Banach space `W^{1,p}(u^* TN)`, for a choice of `2 < p < ∞`. This file
proves that the solutions near `u`, with their topology and their smooth families, are the same for
all choices of `p`.

Let `2 < p ≤ q < ∞`. By elliptic regularity every solution in `W^{1,p}(u^* TN)` is smooth, so it is
the image of a solution in `W^{1,q}(u^* TN)`. The main result says that near `u` this inverse of
the inclusion `W^{1,q} → W^{1,p}` on solutions extends to a map from `W^{1,p}` to `W^{1,q}` which is
smooth at `0`. So a sequence of pseudoholomorphic curves converging to `u` in `W^{1,p}` converges to
`u` in `W^{1,q}`, and a family of pseudoholomorphic curves through `u` which is smooth as a map to
`W^{1,p}` is smooth as a map to `W^{1,q}`. This applies to a smooth parametrization of the curves
near a regular curve, but the results do not assume that `u` is regular.

The proof applies `ContinuousLinearMap.IsFredholm.exists_contDiffAt_zeroSet_of_regularity` to the
`(0,1)`-part of the Cauchy–Riemann section, whose derivative at `0` is the linearized operator
`D_u`. This operator is Fredholm at every exponent, and a section `ξ` in `W^{1,p}` with `D_u ξ` in
`L^q` is in `W^{1,q}`.

## Main results

* `TauCeti.SobolevSection.exists_contDiffAt_ofExponentLEL_eq_of_isPseudoholomorphic`: near a
  pseudoholomorphic curve, the inclusion `W^{1,q} → W^{1,p}` has an inverse on the pseudoholomorphic
  curves that is the restriction of a smooth map.
* `TauCeti.SobolevSection.tendsto_ofExponentLEL_nhds_zero_iff_of_isPseudoholomorphic`:
  pseudoholomorphic curves converge to `u` in `W^{1,p}` exactly when they do in `W^{1,q}`.
* `TauCeti.SobolevSection.contDiffAt_ofExponentLEL_comp_iff_of_isPseudoholomorphic`: a family of
  pseudoholomorphic curves through `u` is `C^n` in `W^{1,p}` exactly when it is `C^n` in `W^{1,q}`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 and Theorem C.1.10.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology TauCeti.ComplexManifold

namespace TauCeti

namespace SobolevSection

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [T2Space S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  {u : C^∞⟮𝓘(ℝ, ℂ), S; I', N⟯} {J : SmoothAlmostComplexStructure I' N}
  {A : FiniteBundleAtlas ℂ S E' ((ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ
    (TangentSpace I' : N → Type _))}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y)]

section Auxiliary

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E' = 2 * finrank ℂ G)]

/-- `u^*(TN, J)` as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealMapChartExponent :
    VectorBundle ℝ G (J.pullbackComplexStructure u).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G (J.pullbackComplexStructure u).Fiber

variable
  (B : FiniteBundleAtlas ℂ S G (J.pullbackComplexStructure u).Fiber)
  (cov : CovariantDerivative 𝓘(ℝ, ℂ) E' ((ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ
    (TangentSpace I' : N → Type _)))
  [cov.ContMDiffCovariantDerivative ∞]
  (hp : (finrank ℝ ℂ : ℝ≥0∞) < p) {U : Set N} {r : ℝ} (hU : IsOpen U)
  (hr : ∀ q ∈ U, Manifold.IsNormalDomain I' N q (Metric.ball 0 r))

/-- The comparison of the solutions at two exponents, for the zeros of the `(0,1)`-part of the
Cauchy–Riemann section. -/
private theorem exists_contDiffAt_zeroOneCauchyRiemannExpChart (huU : ∀ x, u x ∈ U)
    (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J u)
    (hpq : p ≤ q) (hq_top : q ≠ ⊤) :
    letI ι := A.sectionChartData.ofExponentLEL volume 1 hpq
    ∃ σ : SobolevSection A volume p 1 → SobolevSection A volume q 1,
      ContDiffAt ℝ ∞ σ 0 ∧ σ 0 = 0 ∧
      (∀ᶠ ξ in 𝓝 0, zeroOneCauchyRiemannExpChart u J A B cov hp hU hr ξ = 0 → ι (σ ξ) = ξ) ∧
      ∀ᶠ ξ in 𝓝 0, zeroOneCauchyRiemannExpChart u J A B cov (hp.trans_le hpq) hU hr ξ = 0 →
        σ (ι ξ) = ξ := by
  have hs {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (finrank ℝ ℂ : ℝ≥0∞) < p) :=
    (isOpen_expChart_source (A := A) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
      (.of_finrank_lt hp) hU hr).mem_nhds (zero_mem_expChart_source
        (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff (.of_finrank_lt hp) hU hr huU)
  have hq := hp.trans_le hpq
  have hg := (contDiffOn_zeroOneCauchyRiemannExpChart (A := A) (B := B) u J cov hp hU
    hr).contDiffAt (hs hp)
  have hg' := (contDiffOn_zeroOneCauchyRiemannExpChart (A := A) (B := B) u J cov hq hU
    hr).contDiffAt (hs hq)
  have h0 := (zeroOneCauchyRiemannExpChart_zero_eq_zero_iff_isPseudoholomorphic (A := A) (B := B)
    u J cov hq hU hr huU).2 hJ
  have hcomm : ∀ᶠ ξ in 𝓝 (0 : SobolevSection A volume q 1),
      zeroOneCauchyRiemannExpChart u J A B cov hp hU hr
          (A.sectionChartData.ofExponentLEL volume 1 hpq ξ) =
        zeroOneOfExponentLEL B volume 0 hpq
          (zeroOneCauchyRiemannExpChart u J A B cov hq hU hr ξ) := by
    filter_upwards [hs hq] with ξ hξ
    exact zeroOneCauchyRiemannExpChart_ofExponentLEL u J cov hp hU hr hpq hξ
  have hd := (hg.differentiableAt (by simp)).hasFDerivAt
  rw [← map_zero (A.sectionChartData.ofExponentLEL volume 1 hpq)] at hg hd
  -- The spaces are named: without them, elaboration times out on the instances of the targets.
  have h := ContinuousLinearMap.IsFredholm.exists_contDiffAt_zeroSet_of_regularity (𝕜 := ℝ)
    (E := SobolevSection A volume p 1) (E' := SobolevSection A volume q 1)
    (F := zeroOneSobolevSections B volume p 0) (F' := zeroOneSobolevSections B volume q 0)
    (n := ∞) (by simp) hg hd hg' h0 hcomm (SectionChartData.ofExponentLEL_injective hpq)
    (zeroOneOfExponentLEL_injective hpq) (denseRange_zeroOneOfExponentLEL B volume 0 hpq)
    (by
      rw [map_zero]
      exact isFredholm_fderiv_zeroOneCauchyRiemannExpChart_zero cov hp hU hr hJ huU
        (ne_top_of_le_ne_top hq_top hpq))
    fun ξ y hξ ↦ exists_ofExponentLEL_eq_of_fderiv_zeroOneCauchyRiemannExpChart_zero_eq cov hp hU hr
      hJ huU hpq hq_top (by rwa [map_zero] at hξ)
  rw [map_zero] at h
  obtain ⟨σ, hσ, hσ0, h₁, h₂⟩ := h
  exact ⟨σ, hσ, hσ0, h₁.mono fun ξ hξ h ↦ (hξ h).1, h₂⟩

/-- Near `0`, the zeros of the `(0,1)`-part of the Cauchy–Riemann section are the smooth
pseudoholomorphic curves. -/
private theorem eventually_zeroOneCauchyRiemannExpChart_eq_zero_iff_isPseudoholomorphic
    (huU : ∀ x, u x ∈ U) :
    ∀ᶠ ξ in 𝓝 (0 : SobolevSection A volume p 1),
      zeroOneCauchyRiemannExpChart u J A B cov hp hU hr ξ = 0 ↔
        ContMDiff 𝓘(ℝ, ℂ) I' ∞ (expChart (A := A) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
          (.of_finrank_lt hp) hU hr ξ) ∧
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J
          (expChart (A := A) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
            (.of_finrank_lt hp) hU hr ξ) := by
  filter_upwards [(isOpen_expChart_source (A := A) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
      (.of_finrank_lt hp) hU hr).mem_nhds (zero_mem_expChart_source
        (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff (.of_finrank_lt hp) hU hr huU),
    eventually_zeroOneCauchyRiemannExpChart_eq_zero_iff (A := A) (B := B) u J cov hp hU hr huU]
    with ξ hξ h
  exact h.trans (cauchyRiemannExpChart_eq_zero_iff_contMDiff_and_isPseudoholomorphic
    (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff J cov hp hU hr hξ)

end Auxiliary

variable (hp : (finrank ℝ ℂ : ℝ≥0∞) < p) (hpq : p ≤ q) (hq_top : q ≠ ⊤) {U : Set N} {r : ℝ}
  (hU : IsOpen U) (hr : ∀ q ∈ U, Manifold.IsNormalDomain I' N q (Metric.ball 0 r))
  (huU : ∀ x, u x ∈ U)
  (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J u)

include hq_top huU hJ

/-- **The pseudoholomorphic curves near a curve do not depend on the Sobolev exponent.** Let `u` be
a smooth pseudoholomorphic curve from a closed Riemann surface, and let `2 < p ≤ q < ∞`. Let `U` be
an open set containing `u(S)` such that the tangent balls of radius `r` at the points of `U` are
normal domains; `exp_u ξ` is the map `x ↦ exp_{u x} (ξ x)`.

There is a map `σ` from `W^{1,p}(u^* TN)` to `W^{1,q}(u^* TN)`, smooth at `0` with `σ 0 = 0`, which
near `0` is inverse to the inclusion of `W^{1,q}(u^* TN)` in `W^{1,p}(u^* TN)` on the elements `ξ`
for which `exp_u ξ` is a smooth pseudoholomorphic curve. No regularity of `u` is assumed. -/
theorem exists_contDiffAt_ofExponentLEL_eq_of_isPseudoholomorphic :
    letI ι := A.sectionChartData.ofExponentLEL volume 1 hpq
    letI e := expChart (A := A) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff (.of_finrank_lt hp)
      hU hr
    letI e' := expChart (A := A) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
      (.of_finrank_lt (hp.trans_le hpq)) hU hr
    ∃ σ : SobolevSection A volume p 1 → SobolevSection A volume q 1,
      ContDiffAt ℝ ∞ σ 0 ∧ σ 0 = 0 ∧
      (∀ᶠ ξ in 𝓝 0, ContMDiff 𝓘(ℝ, ℂ) I' ∞ (e ξ) →
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J (e ξ) →
          ι (σ ξ) = ξ) ∧
      ∀ᶠ ξ in 𝓝 0, ContMDiff 𝓘(ℝ, ℂ) I' ∞ (e' ξ) →
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J (e' ξ) →
          σ (ι ξ) = ξ := by
  have : ContMDiffVectorBundle ∞ E' ((ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ
    (TangentSpace I' : N → Type _)) 𝓘(ℝ, ℂ) := Bundle.Pullback.contMDiffVectorBundle u.contMDiff
  have := A.compactSpace
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x⟩⟩
  · -- There is only one section over the empty surface.
    have hsub {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (finrank ℝ ℂ : ℝ≥0∞) < p) :
        Subsingleton (SobolevSection A volume p 1) :=
      ⟨fun _ _ ↦ toSection_injective (.of_finrank_lt hp) (funext fun x ↦ hS.elim x)⟩
    have := hsub hp
    have := hsub (hp.trans_le hpq)
    exact ⟨0, contDiffAt_const, rfl, .of_forall fun _ _ _ ↦ Subsingleton.elim _ _,
      .of_forall fun _ _ _ ↦ Subsingleton.elim _ _⟩
  -- Choose a model fibre of `u^*(TN, J)`, a bundle atlas and a smooth connection on `u^* TN`.
  have : Fact (finrank ℝ E' = 2 * finrank ℂ (Fin (finrank ℝ E' / 2) → ℂ)) :=
    ⟨(J.almostComplexStructureAt (u x)).finrank_eq_two_mul_finrank_fin_fun⟩
  obtain ⟨B⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (F := Fin (finrank ℝ E' / 2) → ℂ)
    (V := (J.pullbackComplexStructure u).Fiber)
  obtain ⟨cov, hcov⟩ := CovariantDerivative.exists_contMDiffCovariantDerivative (I := 𝓘(ℝ, ℂ))
    (F := E') (V := (ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ
      (TangentSpace I' : N → Type _)) (n := ⊤) (k := ∞) (by simp)
  obtain ⟨σ, hσ, hσ0, h₁, h₂⟩ := exists_contDiffAt_zeroOneCauchyRiemannExpChart (A := A) B cov hp
    hU hr huU hJ hpq hq_top
  refine ⟨σ, hσ, hσ0, ?_, ?_⟩
  · filter_upwards [h₁, eventually_zeroOneCauchyRiemannExpChart_eq_zero_iff_isPseudoholomorphic B
      cov hp hU hr huU] with ξ h hξ hs hJξ using h (hξ.2 ⟨hs, hJξ⟩)
  · filter_upwards [h₂, eventually_zeroOneCauchyRiemannExpChart_eq_zero_iff_isPseudoholomorphic B
      cov (hp.trans_le hpq) hU hr huU] with ξ h hξ hs hJξ using h (hξ.2 ⟨hs, hJξ⟩)

/-- If `ξ` takes values in the pseudoholomorphic curves and converges to `0` in `W^{1,p}`, then it
is eventually the composite with `σ` of its image in `W^{1,p}`. -/
private theorem exists_contDiffAt_eventually_comp_ofExponentLEL_eq {X : Type*} {l : Filter X} :
    ∃ σ : SobolevSection A volume p 1 → SobolevSection A volume q 1,
      ContDiffAt ℝ ∞ σ 0 ∧ σ 0 = 0 ∧ ∀ ξ : X → SobolevSection A volume q 1,
        Tendsto (fun x ↦ A.sectionChartData.ofExponentLEL volume 1 hpq (ξ x)) l (𝓝 0) →
        (∀ᶠ x in l, ContMDiff 𝓘(ℝ, ℂ) I' ∞ (expChart (A := A) (u := ⟨u, u.contMDiff.continuous⟩)
            u.contMDiff (.of_finrank_lt (hp.trans_le hpq)) hU hr (ξ x)) ∧
          IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J
            (expChart (A := A) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
              (.of_finrank_lt (hp.trans_le hpq)) hU hr (ξ x))) →
        ∀ᶠ x in l, σ (A.sectionChartData.ofExponentLEL volume 1 hpq (ξ x)) = ξ x := by
  obtain ⟨σ, hσ, hσ0, h, -⟩ := exists_contDiffAt_ofExponentLEL_eq_of_isPseudoholomorphic (A := A)
    hp hpq hq_top hU hr huU hJ
  refine ⟨σ, hσ, hσ0, fun ξ hξ hξJ ↦ ?_⟩
  filter_upwards [hξ.eventually h, hξJ] with x hx hxJ
  rw [expChart_ofExponentLEL (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff (.of_finrank_lt hp) hU
    hr hpq (.of_finrank_lt (hp.trans_le hpq))] at hx
  exact SectionChartData.ofExponentLEL_injective hpq (hx hxJ.1 hxJ.2)

/-- **Convergence of pseudoholomorphic curves does not depend on the Sobolev exponent.** Let `u` be
a smooth pseudoholomorphic curve from a closed Riemann surface, and let `2 < p ≤ q < ∞`. If the maps
`exp_u (ξ x)` are smooth pseudoholomorphic curves, then `ξ` converges to `0` in `W^{1,p}(u^* TN)`
exactly when it converges to `0` in `W^{1,q}(u^* TN)`. -/
theorem tendsto_ofExponentLEL_nhds_zero_iff_of_isPseudoholomorphic {X : Type*} {l : Filter X}
    {ξ : X → SobolevSection A volume q 1}
    (hξ :
      letI e := expChart (A := A) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
        (.of_finrank_lt (hp.trans_le hpq)) hU hr
      ∀ᶠ x in l, ContMDiff 𝓘(ℝ, ℂ) I' ∞ (e (ξ x)) ∧
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J (e (ξ x))) :
    Tendsto (fun x ↦ A.sectionChartData.ofExponentLEL volume 1 hpq (ξ x)) l (𝓝 0) ↔
      Tendsto ξ l (𝓝 0) := by
  obtain ⟨σ, hσ, hσ0, h⟩ := exists_contDiffAt_eventually_comp_ofExponentLEL_eq (A := A) (l := l)
    hp hpq hq_top hU hr huU hJ
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · have hσt := hσ.continuousAt.tendsto.comp ht
    rw [hσ0] at hσt
    exact hσt.congr' (h ξ ht hξ)
  · have h0 := (A.sectionChartData.ofExponentLEL volume 1 hpq).continuous.tendsto 0
    rw [map_zero] at h0
    exact h0.comp ht

/-- **Smooth families of pseudoholomorphic curves do not depend on the Sobolev exponent.** Let `u`
be a smooth pseudoholomorphic curve from a closed Riemann surface, and let `2 < p ≤ q < ∞`. Let `ξ`
be a family in `W^{1,q}(u^* TN)`, with `ξ x₀ = 0`, such that the maps `exp_u (ξ x)` are smooth
pseudoholomorphic curves for `x` near `x₀`. Then `ξ` is of class `C^n` at `x₀` as a map to
`W^{1,p}(u^* TN)` exactly when it is as a map to `W^{1,q}(u^* TN)`. -/
theorem contDiffAt_ofExponentLEL_comp_iff_of_isPseudoholomorphic {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {x₀ : X} {n : ℕ∞} {ξ : X → SobolevSection A volume q 1} (hξ0 : ξ x₀ = 0)
    (hξ :
      letI e := expChart (A := A) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
        (.of_finrank_lt (hp.trans_le hpq)) hU hr
      ∀ᶠ x in 𝓝 x₀, ContMDiff 𝓘(ℝ, ℂ) I' ∞ (e (ξ x)) ∧
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J (e (ξ x))) :
    ContDiffAt ℝ n (fun x ↦ A.sectionChartData.ofExponentLEL volume 1 hpq (ξ x)) x₀ ↔
      ContDiffAt ℝ n ξ x₀ := by
  obtain ⟨σ, hσ, -, h⟩ := exists_contDiffAt_eventually_comp_ofExponentLEL_eq (A := A) (l := 𝓝 x₀)
    hp hpq hq_top hU hr huU hJ
  have h0 : A.sectionChartData.ofExponentLEL volume 1 hpq (ξ x₀) = 0 := by rw [hξ0, map_zero]
  refine ⟨fun hd ↦ ?_, fun hd ↦ (ContinuousLinearMap.contDiff _).contDiffAt.comp x₀ hd⟩
  have hσ' := hσ.of_le (m := n) (by exact_mod_cast le_top)
  rw [← h0] at hσ'
  refine (hσ'.comp x₀ hd).congr_of_eventuallyEq ?_
  exact (h ξ (by simpa only [h0] using hd.continuousAt.tendsto) hξ).mono fun _ hx ↦ hx.symm

end SobolevSection

end TauCeti
