/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
public import TauCeti.Geometry.Manifold.Diffeomorph.Family
public import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Data.Set.InjOnUnion
import TauCeti.Topology.Compactness.Injectivity

/-!
# Diffeomorphisms form an open set of maps

Let `M` be a compact boundaryless manifold modelled on a finite-dimensional space over `ℝ` or `ℂ`,
let `N` be a Hausdorff manifold and let `1 ≤ n`. In the weak Whitney `C^n` topology on the maps
`C^n⟮I, M; J, N⟯`, every map close enough to a `C^n` diffeomorphism `f₀ : M → N` is itself a `C^n`
diffeomorphism (`Diffeomorph.eventually_exists_diffeomorph_coe_eq`). So the diffeomorphisms form
an open subset of the space of `C^n` maps
(`Diffeomorph.isOpen_range_toContMDiffMap`).

A typical use is a map built from a map `h` of `M` which depends continuously on `h` and is the
identity when `h` is, such as the projection to `M` of the image of the graph `{(x, h x)}` under a
fixed diffeomorphism of a neighbourhood of the diagonal of `M × M`: for `h` close to the identity
such a map is close to the identity, hence a diffeomorphism.

The same holds over a noncompact `M` for perturbations with compact support: every map close
enough to `f₀` which agrees with `f₀` off a fixed compact set `S` is a diffeomorphism
(`Diffeomorph.eventually_exists_diffeomorph_coe_eq_of_isCompact`). This is the form needed for maps
of a noncompact manifold equal to the identity outside a common compact set, such as compactly
supported symplectomorphisms read through a chart of the diagonal.

**Local picture.** Fix `x ∈ M`, the extended charts `φ` at `x` and `ψ` at `f₀ x`, and the
coordinate representative `u₀ = ψ ∘ f₀ ∘ φ⁻¹` near `c = φ x`. Its derivative `A` at `c` is
invertible, and on `closedBall c r` the derivative of `u₀` stays within `K / 2` of `A`, where `K`
is small against `‖A⁻¹‖⁻¹`. The coordinate derivatives of maps near `f₀` converge uniformly on
`closedBall c r` (`ContMDiffMap.tendstoUniformlyOn_iteratedFDerivWithin_extChartAt`), so for every
`g` near `f₀` the representative `u = ψ ∘ g ∘ φ⁻¹` has derivative within `K` of `A` on the ball.
By the mean value inequality `u` then approximates the linear map `A` on the ball in the
sense of `ApproximatesLinearOn`, which makes it injective there (`ApproximatesLinearOn.injOn`) and
onto a ball of fixed radius around `u c`
(`ApproximatesLinearOn.surjOn_closedBall_of_nonlinearRightInverse`), and `u c` is close to
`u₀ c`. Its derivative is invertible, being close to `A`. Hence, uniformly
for `g` near `f₀`: `g` is injective on a fixed neighbourhood of `x`, has invertible differential
there, and its image contains a fixed neighbourhood of `f₀ x`.

**Global picture.** Compactness makes these local statements uniform on a compact neighbourhood
`L` of `S` and on `f₀ '' S`: injectivity on a neighbourhood of every point and of the diagonal
persists on `L` (`TauCeti.eventually_injOn_of_injOn_fst_prodMk`, applied to the evaluation map,
which is continuous), the maps near `f₀` send `S` into `f₀ '' L`, have invertible differentials
on `S`, and their images contain `f₀ '' S`. Off `S` a map agreeing with `f₀` is injective with
invertible differentials, and it reaches every point off `f₀ '' S`. Two points with the same image
therefore both lie in `L` unless both lie off `S`. A bijective local diffeomorphism is a
diffeomorphism (`IsLocalDiffeomorph.diffeomorphOfBijective`). For compact `M` take `S = M`.

## Main results

* `Diffeomorph.eventually_exists_diffeomorph_coe_eq_of_isCompact`: maps near a diffeomorphism in
  the weak Whitney topology which agree with it off a fixed compact set are diffeomorphisms.
* `Diffeomorph.eventually_mem_range_toContMDiffMap_of_tendsto`: for compact `K` and `1 ≤ n`, a
  family of `C^n` self-maps converging to the identity which eventually fixes `Kᶜ` pointwise is
  eventually a family of diffeomorphisms.
* `Diffeomorph.eventually_exists_diffeomorph_coe_eq`: for compact `M`, maps near a diffeomorphism
  in the weak Whitney topology are diffeomorphisms.
* `Diffeomorph.isOpen_range_toContMDiffMap`: the diffeomorphisms form an open subset of the
  `C^n` maps.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 2, §1 (the diffeomorphisms form an open set of maps).
-/

public section

open Set Filter Topology Function
open scoped Manifold ContDiff NNReal TauCeti.ManifoldWeakWhitney

namespace Diffeomorph

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]

omit [FiniteDimensional 𝕜 E] in
/-- Let `A` be the derivative at `c = φ x` of the coordinate representative `ψ ∘ f₀ ∘ φ⁻¹` of `f₀`
in the charts `φ` at `x` and `ψ` at `f₀ x`, and let `K > 0`. For some `r > 0`, `closedBall c r`
lies in the chart target, its preimage is mapped by `f₀` into the source of `ψ`, and the derivative
of `ψ ∘ f₀ ∘ φ⁻¹` stays within `K / 2` of `A` on it. -/
private theorem exists_pos_forall_mem_closedBall (f₀ : M ≃ₘ^n⟮I, J⟯ N) (hn : 1 ≤ n) (x : M)
    {A : E →L[𝕜] F}
    (hA : A = fderiv 𝕜 (extChartAt J (f₀ x) ∘ f₀ ∘ (extChartAt I x).symm) (extChartAt I x x))
    {K : ℝ≥0} (hK : 0 < K) :
    ∃ r > 0, ∀ z ∈ Metric.closedBall (extChartAt I x x) r, z ∈ (extChartAt I x).target ∧
      f₀ ((extChartAt I x).symm z) ∈ (extChartAt J (f₀ x)).source ∧
      dist (fderiv 𝕜 (extChartAt J (f₀ x) ∘ f₀ ∘ (extChartAt I x).symm) z) A < K / 2 := by
  set φ := extChartAt I x
  set ψ := extChartAt J (f₀ x)
  have hT : IsOpen φ.target := isOpen_extChartAt_target x
  -- The points of the chart target which `f₀` maps into the target chart form an open set `D`.
  set D := φ.target ∩ φ.symm ⁻¹' (f₀ ⁻¹' ψ.source)
  have hD : IsOpen D := (continuousOn_extChartAt_symm x).isOpen_inter_preimage hT
    (f₀.continuous.isOpen_preimage _ (isOpen_extChartAt_source _))
  have hcD : φ x ∈ D := ⟨mem_extChartAt_target x, by
    simp only [mem_preimage, φ, extChartAt_to_inv]; exact mem_extChartAt_source (f₀ x)⟩
  -- The derivative of the coordinate representative of `f₀` is continuous at `φ x`.
  have hcont : ContinuousAt (fderiv 𝕜 (ψ ∘ f₀ ∘ φ.symm)) (φ x) :=
    (((f₀.toContMDiffMap.contDiffWithinAt_extChartAt hcD.1 hcD.2).contDiffAt
      (hT.mem_nhds hcD.1)).fderiv_right (m := 0) (by simpa using hn)).continuousAt
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 hcont (K / 2) (half_pos hK)
  obtain ⟨ρ, hρ, hρD⟩ := Metric.isOpen_iff.1 hD (φ x) hcD
  refine ⟨min δ ρ / 2, half_pos (lt_min hδ hρ), fun z hz ↦ ?_⟩
  have hz' : dist z (φ x) < min δ ρ :=
    (Metric.mem_closedBall.1 hz).trans_lt (half_lt_self (lt_min hδ hρ))
  obtain ⟨hzT, hzs⟩ := hρD (Metric.mem_ball.2 (hz'.trans_le (min_le_right δ ρ)))
  exact ⟨hzT, hzs, hA ▸ hδc (hz'.trans_le (min_le_left δ ρ))⟩

/-- On `closedBall c r` as in `exists_pos_forall_mem_closedBall`, every map `g` near `f₀` still
carries the preimage of the ball into the target chart, and the derivative of its coordinate
representative `ψ ∘ g ∘ φ⁻¹` stays within `K / 2` of that of `f₀`. -/
private theorem eventually_forall_mem_closedBall (f₀ : M ≃ₘ^n⟮I, J⟯ N) (hn : 1 ≤ n) (x : M)
    {r : ℝ} (hr : ∀ z ∈ Metric.closedBall (extChartAt I x x) r, z ∈ (extChartAt I x).target ∧
      f₀ ((extChartAt I x).symm z) ∈ (extChartAt J (f₀ x)).source) {K : ℝ≥0} (hK : 0 < K) :
    ∀ᶠ g : C^n⟮I, M; J, N⟯ in 𝓝 f₀.toContMDiffMap,
      ∀ z ∈ Metric.closedBall (extChartAt I x x) r,
        g ((extChartAt I x).symm z) ∈ (extChartAt J (f₀ x)).source ∧
        dist (fderiv 𝕜 (extChartAt J (f₀ x) ∘ f₀ ∘ (extChartAt I x).symm) z)
          (fderiv 𝕜 (extChartAt J (f₀ x) ∘ g ∘ (extChartAt I x).symm) z) < K / 2 := by
  have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  set φ := extChartAt I x
  set ψ := extChartAt J (f₀ x)
  set C := Metric.closedBall (φ x) r
  have hT : IsOpen φ.target := isOpen_extChartAt_target x
  have hCT : C ⊆ φ.target := fun z hz ↦ (hr z hz).1
  -- The chart test with `m = 0` keeps the images in the target chart.
  have hKc : IsCompact (Subtype.val ⁻¹' C : Set φ.target) := by
    refine Topology.IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hCT]
    exact isCompact_closedBall _ r
  have hsrc := (ContMDiffMap.isOpen_chartJetSet x (f₀ x) 0 (by simp) hKc isOpen_univ).mem_nhds
    ((ContMDiffMap.mem_chartJetSet (f := f₀.toContMDiffMap)).2 fun z hz ↦
      ⟨(hr z hz).2, mem_univ _⟩)
  -- The first coordinate derivatives converge uniformly on the compact ball.
  have hunif := Metric.tendstoUniformlyOn_iff.1
    (ContMDiffMap.tendstoUniformlyOn_iteratedFDerivWithin_extChartAt
      (f₀ := f₀.toContMDiffMap) (isCompact_closedBall _ r) hCT (fun z hz ↦ (hr z hz).2) (m := 1)
      (by exact_mod_cast hn)) (K / 2) (half_pos hK)
  filter_upwards [hsrc, hunif] with g hgs hgu z hz
  have h := hgu z hz
  rw [dist_iteratedFDerivWithin_one _ _ (hT.uniqueDiffWithinAt (hCT hz))
    (hT.uniqueDiffWithinAt (hCT hz)), fderivWithin_of_isOpen hT (hCT hz),
    fderivWithin_of_isOpen hT (hCT hz)] at h
  exact ⟨(ContMDiffMap.mem_chartJetSet.1 hgs ⟨z, hCT hz⟩ hz).1, h⟩

/-- **Uniform chart estimate.** Let `A` be the derivative at `c = φ x` of the coordinate
representative `ψ ∘ f₀ ∘ φ⁻¹` of `f₀` in the charts `φ` at `x` and `ψ` at `f₀ x`, and let `K > 0`.
Then for some `r > 0` and every map `g` near `f₀`, `closedBall c r` lies in the chart target and
`g` maps its preimage into the source of `ψ`, the derivative of `ψ ∘ g ∘ φ⁻¹` stays within `K` of
`A` on `ball c r`, and `ψ ∘ g ∘ φ⁻¹` approximates `A` there with constant `K`. -/
private theorem exists_pos_eventually_approximatesLinearOn (f₀ : M ≃ₘ^n⟮I, J⟯ N) (hn : 1 ≤ n)
    (x : M) {A : E →L[𝕜] F}
    (hA : A = fderiv 𝕜 (extChartAt J (f₀ x) ∘ f₀ ∘ (extChartAt I x).symm) (extChartAt I x x))
    {K : ℝ≥0} (hK : 0 < K) :
    ∃ r > 0, ∀ᶠ g : C^n⟮I, M; J, N⟯ in 𝓝 f₀.toContMDiffMap,
      (∀ z ∈ Metric.closedBall (extChartAt I x x) r, z ∈ (extChartAt I x).target ∧
        g ((extChartAt I x).symm z) ∈ (extChartAt J (f₀ x)).source) ∧
      (∀ z ∈ Metric.ball (extChartAt I x x) r,
        ‖fderiv 𝕜 (extChartAt J (f₀ x) ∘ g ∘ (extChartAt I x).symm) z - A‖ < K) ∧
      ApproximatesLinearOn (extChartAt J (f₀ x) ∘ g ∘ (extChartAt I x).symm) A
        (Metric.ball (extChartAt I x x) r) K := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  set φ := extChartAt I x
  set ψ := extChartAt J (f₀ x)
  obtain ⟨r, hr, hf₀r⟩ := exists_pos_forall_mem_closedBall f₀ hn x hA hK
  refine ⟨r, hr, ?_⟩
  filter_upwards [eventually_forall_mem_closedBall f₀ hn x
    (fun z hz ↦ ⟨(hf₀r z hz).1, (hf₀r z hz).2.1⟩) hK] with g hg
  have hT : IsOpen φ.target := isOpen_extChartAt_target x
  -- On the open ball, the derivative of `ψ ∘ g ∘ φ⁻¹` exists and is within `K` of `A`.
  have hdiff (z : E) (hz : z ∈ Metric.ball (φ x) r) : DifferentiableAt 𝕜 (ψ ∘ g ∘ φ.symm) z :=
    ((g.contDiffWithinAt_extChartAt (hf₀r z (Metric.ball_subset_closedBall hz)).1
      (hg z (Metric.ball_subset_closedBall hz)).1).contDiffAt
      (hT.mem_nhds (hf₀r z (Metric.ball_subset_closedBall hz)).1)).differentiableAt hn0
  have hbound (z : E) (hz : z ∈ Metric.ball (φ x) r) : ‖fderiv 𝕜 (ψ ∘ g ∘ φ.symm) z - A‖ < K := by
    have hz' := Metric.ball_subset_closedBall hz
    calc ‖fderiv 𝕜 (ψ ∘ g ∘ φ.symm) z - A‖
        ≤ dist (fderiv 𝕜 (ψ ∘ g ∘ φ.symm) z) (fderiv 𝕜 (ψ ∘ f₀ ∘ φ.symm) z) +
          dist (fderiv 𝕜 (ψ ∘ f₀ ∘ φ.symm) z) A := by
          rw [← dist_eq_norm]; exact dist_triangle _ _ _
      _ < K / 2 + K / 2 := add_lt_add (by rw [dist_comm]; exact (hg z hz').2) (hf₀r z hz').2.2
      _ = K := add_halves _
  refine ⟨fun z hz ↦ ⟨(hf₀r z hz).1, (hg z hz).1⟩, hbound, ?_⟩
  -- The mean value inequality needs a real structure on `E` for convexity.
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  exact (convex_ball (φ x) r).approximatesLinearOn_of_nnnorm_fderiv_sub_le hdiff
    fun z hz ↦ (hbound z hz).le

omit [I.Boundaryless] in
/-- A map `g` whose coordinate representative `ψ ∘ g ∘ φ⁻¹` approximates an invertible linear map
`A` closely enough on `ball c r`, with derivative there in a set of invertible maps, is
injective with invertible differential on the preimage `φ⁻¹(ball c r)` of the ball in the chart
domain. -/
private theorem injOn_and_isInvertible_mfderiv (hn : 1 ≤ n) {x : M} {y : N}
    {g : C^n⟮I, M; J, N⟯} {A : E ≃L[𝕜] F} {K : ℝ≥0} {r : ℝ}
    (hKN : Subsingleton E ∨ K < ‖(A.symm : F →L[𝕜] E)‖₊⁻¹)
    (hsrc : ∀ z ∈ Metric.ball (extChartAt I x x) r,
      g ((extChartAt I x).symm z) ∈ (extChartAt J y).source)
    (hinv : ∀ z ∈ Metric.ball (extChartAt I x x) r,
      (fderiv 𝕜 (extChartAt J y ∘ g ∘ (extChartAt I x).symm) z).IsInvertible)
    (happrox : ApproximatesLinearOn (extChartAt J y ∘ g ∘ (extChartAt I x).symm) (A : E →L[𝕜] F)
      (Metric.ball (extChartAt I x x) r) K) :
    InjOn g ((extChartAt I x).source ∩ extChartAt I x ⁻¹' Metric.ball (extChartAt I x x) r) ∧
      ∀ p ∈ (extChartAt I x).source ∩ extChartAt I x ⁻¹' Metric.ball (extChartAt I x x) r,
        (mfderiv I J g p).IsInvertible := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  have : IsManifold I 1 M := IsManifold.of_le hn
  have : IsManifold J 1 N := IsManifold.of_le hn
  have : FiniteDimensional 𝕜 F := A.toLinearEquiv.finiteDimensional
  set φ := extChartAt I x
  set ψ := extChartAt J y
  have hO : IsOpen (φ.source ∩ φ ⁻¹' Metric.ball (φ x) r) :=
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      Metric.isOpen_ball
  -- On the preimage of the ball, `g` is read in the charts as `ψ ∘ g ∘ φ⁻¹`.
  have hgψ {p : M} (hp : p ∈ φ.source) : g (φ.symm (φ p)) = g p := by rw [φ.left_inv hp]
  refine ⟨fun p hp q hq hpq ↦ φ.injOn hp.1 hq.1 ((happrox.injOn hKN) hp.2 hq.2 ?_), ?_⟩
  · simp only [Function.comp_apply, hgψ hp.1, hgψ hq.1, hpq]
  intro p hp
  have hev : (ψ ∘ g) =ᶠ[𝓝 p] (ψ ∘ g ∘ φ.symm) ∘ φ := by
    filter_upwards [hO.mem_nhds hp] with q hq
    simp only [Function.comp_apply, hgψ hq.1]
  have hcomp : (mfderiv I 𝓘(𝕜, F) (ψ ∘ g) p).IsInvertible := by
    rw [hev.mfderiv_eq]
    refine TauCeti.isInvertible_mfderiv_comp (f := φ) ?_ (isInvertible_mfderiv_extChartAt hp.1)
    rw [mfderiv_eq_fderiv]
    exact hinv _ hp.2
  have hgp : g p ∈ (chartAt G y).source := by
    rw [← extChartAt_source (I := J)]
    exact hgψ hp.1 ▸ hsrc _ hp.2
  have hψd : MDifferentiableAt J 𝓘(𝕜, F) ψ (g p) := mdifferentiableAt_extChartAt hgp
  have hgd : MDifferentiableAt I J g p := g.contMDiff.mdifferentiableAt hn0
  exact (TauCeti.isInvertible_mfderiv_of_isInvertible_mfderiv_comp rfl hψd hgd hcomp).1

omit [FiniteDimensional 𝕜 E] in
/-- For an invertible linear map `A` and `ε > 0` there is `K > 0` below `ε` and, unless `E` is
trivial, below `‖A⁻¹‖⁻¹`. -/
private theorem exists_pos_lt_and_lt_inv (A : E ≃L[𝕜] F) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ≥0, 0 < K ∧ (K : ℝ) < ε ∧ (Subsingleton E ∨ K < ‖(A.symm : F →L[𝕜] E)‖₊⁻¹) := by
  set ε₂ : ℝ≥0 := ⟨ε / 2, (half_pos hε).le⟩
  have hε₂ : (ε₂ : ℝ) < ε := half_lt_self hε
  rcases A.subsingleton_or_nnNorm_symm_pos with hE | hN
  · exact ⟨ε₂, NNReal.coe_pos.1 (half_pos hε), hε₂, Or.inl hE⟩
  · exact ⟨min ε₂ (‖(A.symm : F →L[𝕜] E)‖₊⁻¹ / 2), lt_min (NNReal.coe_pos.1 (half_pos hε))
      (half_pos (inv_pos.2 hN)), (NNReal.coe_le_coe.2 (min_le_left _ _)).trans_lt hε₂,
      Or.inr ((min_le_right _ _).trans_lt (NNReal.half_lt_self (inv_pos.2 hN).ne'))⟩

omit [I.Boundaryless] [IsManifold I n M] [IsManifold J n N] in
/-- If the coordinate representative `ψ ∘ g ∘ φ⁻¹` of `g`, in the charts `φ` at `x` and `ψ` at `y`,
approximates an invertible linear map `A` with constant `K` on `ball (φ x) r`, then the image
of `g` contains the points `w` of the chart domain of `ψ` with `ψ w` within `ρ / 2` of `ψ y`, for
`ρ = (‖A⁻¹‖⁻¹ - K) r / 2`, as soon as `ψ (g x)` is within `ρ / 2` of `ψ y`. -/
private theorem inter_preimage_ball_subset_range {x : M} {y : N} {g : C^n⟮I, M; J, N⟯}
    {A : E ≃L[𝕜] F} {K : ℝ≥0} {r : ℝ} (hr : 0 < r)
    (hsrc : ∀ z ∈ Metric.closedBall (extChartAt I x x) r,
      g ((extChartAt I x).symm z) ∈ (extChartAt J y).source)
    (happrox : ApproximatesLinearOn (extChartAt J y ∘ g ∘ (extChartAt I x).symm)
      (A : E →L[𝕜] F) (Metric.ball (extChartAt I x x) r) K)
    (hgx : dist (extChartAt J y (g x)) (extChartAt J y y) <
      ((A.toNonlinearRightInverse.nnNorm : ℝ)⁻¹ - K) * (r / 2) / 2) :
    (extChartAt J y).source ∩ extChartAt J y ⁻¹' Metric.ball (extChartAt J y y)
      (((A.toNonlinearRightInverse.nnNorm : ℝ)⁻¹ - K) * (r / 2) / 2) ⊆ range g := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  set φ := extChartAt I x
  set ψ := extChartAt J y
  intro w hw
  have hsub : Metric.closedBall (φ x) (r / 2) ⊆ Metric.ball (φ x) r :=
    Metric.closedBall_subset_ball (half_lt_self hr)
  -- The point `ψ w` lies in the closed ball about `ψ (g x)` which `ψ ∘ g ∘ φ⁻¹` covers.
  have hwρ : ψ w ∈ Metric.closedBall ((ψ ∘ g ∘ φ.symm) (φ x))
      (((A.toNonlinearRightInverse.nnNorm : ℝ)⁻¹ - K) * (r / 2)) := by
    rw [Metric.mem_closedBall, Function.comp_apply, Function.comp_apply, extChartAt_to_inv x]
    linarith [dist_triangle (ψ w) (ψ y) (ψ (g x)), Metric.mem_ball.1 hw.2,
      dist_comm (ψ y) (ψ (g x))]
  obtain ⟨z, hz, hzw⟩ := happrox.surjOn_closedBall_of_nonlinearRightInverse
    A.toNonlinearRightInverse (half_pos hr).le hsub hwρ
  exact ⟨φ.symm z, ψ.injOn (hsrc z (Metric.ball_subset_closedBall (hsub hz))) hw.1 hzw⟩

/-- **Local stability of diffeomorphisms.** For every point `x`, uniformly for maps `g` near a
diffeomorphism `f₀`, `g` is injective with invertible differential on a fixed neighbourhood of
`x`, and its image contains a fixed neighbourhood of `f₀ x`. -/
private theorem exists_nhds_eventually_injOn (f₀ : M ≃ₘ^n⟮I, J⟯ N) (hn : 1 ≤ n) (x : M) :
    ∃ O ∈ 𝓝 x, ∃ Y ∈ 𝓝 (f₀ x), ∀ᶠ g : C^n⟮I, M; J, N⟯ in 𝓝 f₀.toContMDiffMap,
      InjOn g O ∧ (∀ p ∈ O, (mfderiv I J g p).IsInvertible) ∧ Y ⊆ range g := by
  have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  set φ := extChartAt I x
  set ψ := extChartAt J (f₀ x)
  obtain ⟨A, hA⟩ := (f₀.isLocalDiffeomorph x).isInvertible_fderiv_writtenInExtChartAt hn0
  -- Linear maps within `ε₁` of `A` are invertible; choose `K` accordingly.
  obtain ⟨ε₁, hε₁, hε₁A⟩ := Metric.isOpen_iff.1 ContinuousLinearEquiv.isOpen _ (mem_range_self A)
  obtain ⟨K, hK0, hKε, hKN⟩ := exists_pos_lt_and_lt_inv A hε₁
  obtain ⟨r, hr, hev⟩ := exists_pos_eventually_approximatesLinearOn f₀ hn x hA hK0
  set O := φ.source ∩ φ ⁻¹' Metric.ball (φ x) r
  have hO : O ∈ 𝓝 x := ((continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) Metric.isOpen_ball).mem_nhds
    ⟨mem_extChartAt_source x, Metric.mem_ball_self hr⟩
  have hloc {g : C^n⟮I, M; J, N⟯} (hg : (∀ z ∈ Metric.closedBall (φ x) r, z ∈ φ.target ∧
        g (φ.symm z) ∈ ψ.source) ∧
      (∀ z ∈ Metric.ball (φ x) r, ‖fderiv 𝕜 (ψ ∘ g ∘ φ.symm) z - (A : E →L[𝕜] F)‖ < K) ∧
      ApproximatesLinearOn (ψ ∘ g ∘ φ.symm) (A : E →L[𝕜] F) (Metric.ball (φ x) r) K) :
      InjOn g O ∧ ∀ p ∈ O, (mfderiv I J g p).IsInvertible :=
    injOn_and_isInvertible_mfderiv hn hKN
      (fun z hz ↦ (hg.1 z (Metric.ball_subset_closedBall hz)).2)
      (fun z hz ↦ hε₁A (by rw [Metric.mem_ball, dist_eq_norm]; exact (hg.2.1 z hz).trans hKε))
      hg.2.2
  rcases subsingleton_or_nontrivial F with hF | hF
  · -- If `F` is trivial, the image of `g` contains the whole chart domain around `f₀ x`.
    refine ⟨O, hO, ψ.source, extChartAt_source_mem_nhds (f₀ x), ?_⟩
    filter_upwards [hev] with g hg
    have hgx : g x ∈ ψ.source := by
      have h := (hg.1 (φ x) (Metric.mem_closedBall_self hr.le)).2
      rwa [extChartAt_to_inv x] at h
    exact ⟨(hloc hg).1, (hloc hg).2, fun w hw ↦ ⟨x, ψ.injOn hgx hw (Subsingleton.elim _ _)⟩⟩
  -- Otherwise `E` is nontrivial, `K < ‖A⁻¹‖⁻¹`, and maps `g` near `f₀` have `ψ (g x)` near
  -- `ψ (f₀ x)`.
  have hKN' : K < ‖(A.symm : F →L[𝕜] E)‖₊⁻¹ :=
    hKN.resolve_left fun hE ↦ not_subsingleton F ((Equiv.subsingleton_congr A.toEquiv).1 hE)
  have hρ : 0 < ((A.toNonlinearRightInverse.nnNorm : ℝ)⁻¹ - K) * (r / 2) / 2 :=
    half_pos (mul_pos (sub_pos.2 (by exact_mod_cast hKN')) (half_pos hr))
  have hval : ∀ᶠ g : C^n⟮I, M; J, N⟯ in 𝓝 f₀.toContMDiffMap, dist (ψ (g x)) (ψ (f₀ x)) <
      ((A.toNonlinearRightInverse.nnNorm : ℝ)⁻¹ - K) * (r / 2) / 2 :=
    Metric.tendsto_nhds.1 ((continuousAt_extChartAt (f₀ x)).tendsto.comp
      ((ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp
        (continuous_id.prodMk continuous_const)).tendsto f₀.toContMDiffMap)) _ hρ
  refine ⟨O, hO, ψ.source ∩ ψ ⁻¹' Metric.ball (ψ (f₀ x))
    (((A.toNonlinearRightInverse.nnNorm : ℝ)⁻¹ - K) * (r / 2) / 2),
    inter_mem (extChartAt_source_mem_nhds (f₀ x))
    ((continuousAt_extChartAt (f₀ x)).preimage_mem_nhds (Metric.ball_mem_nhds _ hρ)), ?_⟩
  filter_upwards [hev, hval] with g hg hgv
  exact ⟨(hloc hg).1, (hloc hg).2,
    inter_preimage_ball_subset_range hr (fun z hz ↦ (hg.1 z hz).2) hg.2.2 hgv⟩

variable [T2Space N]

/-- **Diffeomorphisms are stable under small compactly supported perturbations.** Let `M` be a
boundaryless manifold modelled on a finite-dimensional space over `ℝ` or `ℂ`, let `N` be
Hausdorff, `1 ≤ n`, and let `S ⊆ M` be compact. Every `C^n` map `M → N` close enough to a `C^n`
diffeomorphism `f₀` in the weak Whitney topology which agrees with `f₀` off `S` is a `C^n`
diffeomorphism. The manifold `M` need not be compact. -/
theorem eventually_exists_diffeomorph_coe_eq_of_isCompact (f₀ : M ≃ₘ^n⟮I, J⟯ N) (hn : 1 ≤ n)
    {S : Set M} (hS : IsCompact S) :
    ∀ᶠ g : C^n⟮I, M; J, N⟯ in 𝓝 f₀.toContMDiffMap,
      (∀ x ∉ S, g x = f₀ x) → ∃ f : M ≃ₘ^n⟮I, J⟯ N, ⇑f = ⇑g := by
  have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : T2Space M := f₀.toHomeomorph.isEmbedding.t2Space
  have hSc : IsClosed S := hS.isClosed
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  choose O hO Y hY hev using exists_nhds_eventually_injOn f₀ hn
  have hcont : ∀ x, ContinuousAt (fun q : C^n⟮I, M; J, N⟯ × M ↦ q.1 q.2)
      (f₀.toContMDiffMap, x) := fun _ ↦
    ContMDiffMap.continuous_eval_manifoldWeakWhitney.continuousAt
  -- A compact set `L` with `S` in its interior; near `f₀` the maps are injective on `L` and map
  -- `S` into the image under `f₀` of the interior of `L`.
  obtain ⟨L, hL, hSL⟩ := exists_compact_superset hS
  have hinjL : ∀ᶠ g : C^n⟮I, M; J, N⟯ in 𝓝 f₀.toContMDiffMap, InjOn g L :=
    TauCeti.eventually_injOn_of_injOn_fst_prodMk (φ := fun q : C^n⟮I, M; J, N⟯ × M ↦ q.1 q.2)
      hL (fun x _ ↦ hcont x)
      (fun x _ ↦ ⟨_, prod_mem_nhds (hev x) (hO x), fun ⟨g, a⟩ hq ⟨g', b⟩ hq' h ↦ by
        obtain ⟨rfl, hab⟩ := Prod.mk.inj h
        exact Prod.ext rfl (hq.1.1 hq.2 hq'.2 hab)⟩)
      f₀.injective.injOn
  have hmaps : ∀ᶠ g : C^n⟮I, M; J, N⟯ in 𝓝 f₀.toContMDiffMap, ∀ x ∈ S, g x ∈ f₀ '' L :=
    hS.eventually_forall_of_forall_eventually fun x hx ↦
      (hcont x).preimage_mem_nhds (mem_of_superset
        ((f₀.toHomeomorph.isOpenMap _ isOpen_interior).mem_nhds (mem_image_of_mem f₀ (hSL hx)))
        (image_mono interior_subset))
  -- Invertible differentials on `S`, and images containing `f₀ '' S`, by compactness.
  have hinv : ∀ᶠ g : C^n⟮I, M; J, N⟯ in 𝓝 f₀.toContMDiffMap,
      ∀ p ∈ S, (mfderiv I J g p).IsInvertible :=
    hS.eventually_forall_of_forall_eventually fun x _ ↦
      ((hev x).prod_nhds (hO x)).mono fun q hq ↦ hq.1.2.1 q.2 hq.2
  have hsurj : ∀ᶠ g : C^n⟮I, M; J, N⟯ in 𝓝 f₀.toContMDiffMap, ∀ w ∈ f₀ '' S, w ∈ range g :=
    (hS.image f₀.continuous).eventually_forall_of_forall_eventually fun w _ ↦ by
      have h := (hev (f₀.symm w)).prod_nhds (hY (f₀.symm w))
      rw [f₀.apply_symm_apply] at h
      exact h.mono fun q hq ↦ hq.1.2.2 hq.2
  filter_upwards [hinjL, hmaps, hinv, hsurj] with g hgL hgm hgv hgs hgS
  -- Off `S` the map `g` agrees with `f₀` near every point, so its differential is invertible.
  have hloc : IsLocalDiffeomorph I J n g := fun p ↦ by
    refine (TauCeti.isLocalDiffeomorphAt_iff_exists_mfderiv_eq g.contMDiff.contMDiffOn isOpen_univ
      (mem_univ p) BoundarylessManifold.isInteriorPoint hn).2 ?_
    by_cases hp : p ∈ S
    · exact hgv p hp
    · have heq : (g : M → N) =ᶠ[𝓝 p] f₀ := eventually_of_mem (hSc.isOpen_compl.mem_nhds hp) hgS
      rw [heq.mfderiv_eq]
      exact ⟨(f₀.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv hn0, rfl⟩
  -- Two points with the same image both lie in `L`, unless both lie off `S`.
  have hbij : Bijective g :=
    f₀.bijective.bijective_of_eqOn_compl (fun x hx ↦ hgS x hx) (hSL.trans interior_subset) hgL
      hgm hgs
  exact ⟨hloc.diffeomorphOfBijective hbij, hloc.coe_diffeomorphOfBijective _⟩

section

variable [T2Space M]

/-- **Fixed-support perturbations converge to diffeomorphisms.** Let `K ⊆ M` be compact and
`1 ≤ n`. A family of `C^n` self-maps converging to the identity which eventually fixes `Kᶜ`
pointwise is eventually a family of diffeomorphisms. -/
theorem eventually_mem_range_toContMDiffMap_of_tendsto {α : Type*} {l : Filter α}
    {F : α → C^n⟮I, M; I, M⟯}
    (hF : Tendsto F l (𝓝 (Diffeomorph.refl I M n).toContMDiffMap))
    {K : Set M} (hK : IsCompact K) (hn : 1 ≤ n)
    (hFK : ∀ᶠ a in l, ∀ x ∉ K, F a x = x) :
    ∀ᶠ a in l, F a ∈ range (toContMDiffMap : (M ≃ₘ^n⟮I, I⟯ M) → C^n⟮I, M; I, M⟯) := by
  have h := hF.eventually (eventually_exists_diffeomorph_coe_eq_of_isCompact
    (Diffeomorph.refl I M n) hn hK)
  filter_upwards [h, hFK] with a ha hfix
  obtain ⟨f, hf⟩ := ha hfix
  exact ⟨f, ContMDiffMap.ext fun x ↦ by simpa using congrFun hf x⟩

end

variable [CompactSpace M]

/-- **Diffeomorphisms are stable under small perturbations in the weak Whitney topology.** Let `M`
be a compact boundaryless manifold modelled on a finite-dimensional space over `ℝ` or `ℂ`, let `N`
be Hausdorff and `1 ≤ n`. Every `C^n` map `M → N` close enough to a `C^n` diffeomorphism `f₀` in
the weak Whitney topology is a `C^n` diffeomorphism. -/
theorem eventually_exists_diffeomorph_coe_eq (f₀ : M ≃ₘ^n⟮I, J⟯ N) (hn : 1 ≤ n) :
    ∀ᶠ g : C^n⟮I, M; J, N⟯ in 𝓝 f₀.toContMDiffMap, ∃ f : M ≃ₘ^n⟮I, J⟯ N, ⇑f = ⇑g := by
  filter_upwards [eventually_exists_diffeomorph_coe_eq_of_isCompact f₀ hn isCompact_univ]
    with g hg
  exact hg fun x hx ↦ absurd (mem_univ x) hx

/-- **The diffeomorphisms form an open set of maps.** For a compact boundaryless manifold `M`
modelled on a finite-dimensional space over `ℝ` or `ℂ`, a Hausdorff manifold `N` and `1 ≤ n`, the
`C^n` diffeomorphisms `M → N` form an open subset of the `C^n` maps in the weak Whitney
topology. -/
theorem isOpen_range_toContMDiffMap (hn : 1 ≤ n) :
    IsOpen (range (toContMDiffMap : (M ≃ₘ^n⟮I, J⟯ N) → C^n⟮I, M; J, N⟯)) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨f₀, rfl⟩
  filter_upwards [eventually_exists_diffeomorph_coe_eq f₀ hn] with g ⟨f, hf⟩
  exact ⟨f, ContMDiffMap.ext fun x ↦ by simp [hf]⟩

end Diffeomorph
