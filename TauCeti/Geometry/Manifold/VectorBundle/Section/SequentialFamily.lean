/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.CompletelyMetrizable
public import TauCeti.Geometry.Manifold.VectorBundle.Section.FrameCover
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Calculus.SmoothSeries
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Differential
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Convergent sequences of sections lie on `C¹` one-parameter families

Let `V` be a smooth vector bundle with Banach (complete) model fibre `F` over a σ-compact
boundaryless manifold `M` modelled on a finite-dimensional real space, and give its `C^k`
sections, `k ≥ 1`, the compact derivative topology `ContMDiffSection.frameTopology` of a covering
frame system. This topology is not normable when `M` is not compact, so results proved for
families of sections indexed by a Banach manifold, such as those obtained from the implicit
function theorem, do not directly say anything about it. This file supplies the comparison.

If `Yₙ → X₀` in this topology, then a subsequence `Y_{φ j}` lies on a single family
`s ↦ v s` of sections indexed by the real line, jointly `C¹` on `ℝ × M` as a map into the total
space, with `v 0 = X₀` and `v (cⱼ) = Y_{φ j}` for parameters `cⱼ → 0`
(`ContMDiffSection.exists_contMDiff_family_of_tendsto_frameTopology`). The family is

`v s = X₀ + ∑ⱼ ψⱼ(s) • (Y_{φ j} - X₀)`,

for bump functions `ψⱼ` of the parameter with disjoint supports, `ψⱼ(cⱼ) = 1` and `ψⱼ(0) = 0`.
This is the construction of the special curve lemma of Kriegl and Michor, which places a fast
converging sequence on a single smooth curve through its limit.
Read in a chart and a frame, its terms are `C¹` with derivatives bounded by the `C¹` norms of the
coefficients of `Y_{φ j} - X₀` on a compact coordinate set, weighted by the size of `ψⱼ'`. Choosing
the subsequence so that these weighted norms are summable on countably many coordinate sets
covering `M`, the series is `C¹` (`TauCeti.contDiffOn_one_tsum_of_isPreconnected`).

Consequently a condition on sections that is open in every jointly `C¹` one-parameter family is
open in the compact derivative topology
(`ContMDiffSection.isOpen_frameTopology_of_forall_isOpen`): the topology is metrizable, so it is
enough to test convergent sequences, as in Kriegl and Michor's comparison of the topology of a
metrizable space with the final topology for smooth curves.

## Main results

* `ContMDiffSection.exists_contMDiff_family_of_tendsto_frameTopology`: a subsequence of a
  convergent sequence of sections lies on a jointly `C¹` one-parameter family through the limit.
* `ContMDiffSection.isOpen_frameTopology_of_forall_isOpen`: a condition that is open along every
  jointly `C¹` one-parameter family of sections is open in the compact derivative topology.

## References

* M. Hirsch, *Differential Topology*, GTM 33, Chapter 2, §1 (the compact-open `C^k` topology).
* A. Kriegl, P. W. Michor, *The Convenient Setting of Global Analysis*, Mathematical Surveys and
  Monographs 53, AMS, 1997, §2 (the special curve lemma 2.8) and §4 (the `c^∞`-topology, which
  for metrizable spaces is the given topology).
-/

public section

noncomputable section

open Bundle Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ContMDiffSection

/-! ### Bump functions of the parameter -/

/-- The `j`-th bump function of the parameter, centred at `4⁻ʲ`, supported in
`(4⁻ʲ / 2, 3 • 4⁻ʲ / 2)` and equal to `1` near its centre. -/
private def paramBump (j : ℕ) : ContDiffBump ((4 : ℝ)⁻¹ ^ j) :=
  ⟨4⁻¹ ^ j / 4, 4⁻¹ ^ j / 2, by positivity, by
    have : (0 : ℝ) < 4⁻¹ ^ j := by positivity
    linarith⟩

private theorem paramBump_rOut (j : ℕ) : (paramBump j).rOut = 4⁻¹ ^ j / 2 := rfl

private theorem paramBump_self (j : ℕ) : paramBump j ((4 : ℝ)⁻¹ ^ j) = 1 :=
  (paramBump j).one_of_mem_closedBall (Metric.mem_closedBall_self (paramBump j).rIn_pos.le)

/-- The `j`-th bump function is nonzero exactly on `(4⁻ʲ / 2, 3 • 4⁻ʲ / 2)`. -/
private theorem paramBump_ne_zero_iff {j : ℕ} {s : ℝ} :
    paramBump j s ≠ 0 ↔ (4 : ℝ)⁻¹ ^ j / 2 < s ∧ s < 3 * 4⁻¹ ^ j / 2 := by
  rw [← mem_support, (paramBump j).support_eq, Metric.mem_ball, Real.dist_eq, abs_lt,
    paramBump_rOut]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private theorem paramBump_zero (j : ℕ) : paramBump j 0 = 0 := by
  by_contra h
  linarith [(paramBump_ne_zero_iff.1 h).1, show (0 : ℝ) < 4⁻¹ ^ j by positivity]

/-- The supports of the bump functions are pairwise disjoint. -/
private theorem eq_of_paramBump_ne_zero {i j : ℕ} {s : ℝ} (hi : paramBump i s ≠ 0)
    (hj : paramBump j s ≠ 0) : i = j := by
  -- A later centre is at most a quarter of an earlier one.
  have hle : ∀ {a b : ℕ}, a < b → (4 : ℝ)⁻¹ ^ b ≤ 4⁻¹ ^ a / 4 := fun {a b} hab ↦ by
    calc (4 : ℝ)⁻¹ ^ b ≤ 4⁻¹ ^ (a + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
      _ = 4⁻¹ ^ a / 4 := by rw [pow_succ, div_eq_mul_inv]
  rcases lt_trichotomy i j with h | h | h
  · linarith [hle h, (paramBump_ne_zero_iff.1 hi).1, (paramBump_ne_zero_iff.1 hj).2,
      show (0 : ℝ) < 4⁻¹ ^ i by positivity]
  · exact h
  · linarith [hle h, (paramBump_ne_zero_iff.1 hj).1, (paramBump_ne_zero_iff.1 hi).2,
      show (0 : ℝ) < 4⁻¹ ^ j by positivity]

/-- At every parameter at most one bump function is nonzero. -/
private theorem exists_forall_ne_paramBump_eq_zero (s : ℝ) :
    ∃ j₀, ∀ j ≠ j₀, paramBump j s = 0 := by
  by_cases h : ∃ j₀, paramBump j₀ s ≠ 0
  · obtain ⟨j₀, hj₀⟩ := h
    exact ⟨j₀, fun j hj ↦ by_contra fun hs ↦ hj (eq_of_paramBump_ne_zero hs hj₀)⟩
  · push Not at h
    exact ⟨0, fun j _ ↦ h j⟩

private theorem paramBump_apply_center {i j : ℕ} (hij : i ≠ j) :
    paramBump i ((4 : ℝ)⁻¹ ^ j) = 0 :=
  by_contra fun h ↦ hij (eq_of_paramBump_ne_zero h (by rw [paramBump_self]; exact one_ne_zero))

/-- A bound for the derivative of the `j`-th bump function. -/
private theorem exists_norm_fderiv_paramBump_le (j : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ s, ‖fderiv ℝ (paramBump j) s‖ ≤ C := by
  obtain ⟨C, hC⟩ := HasCompactSupport.exists_bound_of_continuous
    ((paramBump j).hasCompactSupport.fderiv (𝕜 := ℝ))
    (((paramBump j).contDiff (n := 1)).continuous_fderiv one_ne_zero)
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- The derivative bound of the `j`-th bump function. -/
private def paramBumpBound (j : ℕ) : ℝ := (exists_norm_fderiv_paramBump_le j).choose

private theorem paramBumpBound_nonneg (j : ℕ) : 0 ≤ paramBumpBound j :=
  (exists_norm_fderiv_paramBump_le j).choose_spec.1

private theorem norm_fderiv_paramBump_le (j : ℕ) (s : ℝ) :
    ‖fderiv ℝ (paramBump j) s‖ ≤ paramBumpBound j :=
  (exists_norm_fderiv_paramBump_le j).choose_spec.2 s

/-! ### The series in a chart -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of `(s, y) ↦ ψⱼ(s) • h(y)` at `(s, y)` is bounded by `Cⱼ ‖h y‖ + ‖h' y‖`,
where `Cⱼ` bounds the derivative of `ψⱼ` and `ψⱼ` takes values in `[0, 1]`. -/
private theorem norm_paramBump_smul_fderiv_le (j : ℕ) {h : E → F} {y : E} {a b : ℝ}
    (ha : ‖h y‖ ≤ a) (hb : ‖fderiv ℝ h y‖ ≤ b) (s : ℝ) :
    ‖paramBump j s • (fderiv ℝ h y).comp (ContinuousLinearMap.snd ℝ ℝ E) +
      ((fderiv ℝ (paramBump j) s).comp (ContinuousLinearMap.fst ℝ ℝ E)).smulRight (h y)‖ ≤
      paramBumpBound j * a + b := by
  have h₁ : ‖paramBump j s • (fderiv ℝ h y).comp (ContinuousLinearMap.snd ℝ ℝ E)‖ ≤ b := by
    rw [norm_smul, Real.norm_of_nonneg (paramBump j).nonneg]
    calc paramBump j s * ‖(fderiv ℝ h y).comp (ContinuousLinearMap.snd ℝ ℝ E)‖
        ≤ 1 * (‖fderiv ℝ h y‖ * 1) :=
          mul_le_mul (paramBump j).le_one ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ℝ ℝ E)
              (norm_nonneg _))) (norm_nonneg _) zero_le_one
      _ ≤ b := by simpa using hb
  have h₂ : ‖((fderiv ℝ (paramBump j) s).comp (ContinuousLinearMap.fst ℝ ℝ E)).smulRight
      (h y)‖ ≤ paramBumpBound j * a := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    refine mul_le_mul ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) ha (norm_nonneg _)
      (paramBumpBound_nonneg j)
    simpa using mul_le_mul (norm_fderiv_paramBump_le j s)
      (ContinuousLinearMap.norm_fst_le ℝ ℝ E) (norm_nonneg _) (paramBumpBound_nonneg j)
  linarith [norm_add_le (paramBump j s • (fderiv ℝ h y).comp (ContinuousLinearMap.snd ℝ ℝ E))
    (((fderiv ℝ (paramBump j) s).comp (ContinuousLinearMap.fst ℝ ℝ E)).smulRight (h y))]

/-- In a chart, the series `∑ⱼ ψⱼ(s) • hⱼ(y)` of a sequence of `C¹` coefficients `hⱼ` is `C¹` on
`ℝ × B` for an open convex set `B`, as soon as the bounds on `B` of `hⱼ` and of its derivative,
weighted by the derivative bound of `ψⱼ`, are summable. -/
private theorem contDiffOn_tsum_paramBump_smul [CompleteSpace F] {B : Set E} (hB : IsOpen B)
    (hBc : Convex ℝ B) (hBne : B.Nonempty) {h : ℕ → E → F} (hh : ∀ j, ContDiffOn ℝ 1 (h j) B)
    {a b : ℕ → ℝ}
    (ha : ∀ j, ∀ y ∈ B, ‖h j y‖ ≤ a j) (hb : ∀ j, ∀ y ∈ B, ‖fderiv ℝ (h j) y‖ ≤ b j)
    (hsum : Summable fun j ↦ paramBumpBound j * a j + b j) :
    ContDiffOn ℝ 1 (fun p : ℝ × E ↦ ∑' j, paramBump j p.1 • h j p.2) (univ ×ˢ B) := by
  have hdiff : ∀ j, ∀ y ∈ B, HasFDerivAt (h j) (fderiv ℝ (h j) y) y := fun j y hy ↦
    ((hh j).differentiableOn one_ne_zero y hy).differentiableAt (hB.mem_nhds hy) |>.hasFDerivAt
  obtain ⟨y₀, hy₀⟩ := hBne
  refine TauCeti.contDiffOn_one_tsum_of_isPreconnected
    (f' := fun j p ↦ paramBump j p.1 • (fderiv ℝ (h j) p.2).comp (ContinuousLinearMap.snd ℝ ℝ E) +
      ((fderiv ℝ (paramBump j) p.1).comp (ContinuousLinearMap.fst ℝ ℝ E)).smulRight (h j p.2))
    hsum (isOpen_univ.prod hB) (isPreconnected_univ.prod hBc.isPreconnected)
    (fun j p hp ↦ ?_) (fun j ↦ ?_) (fun j p hp ↦ ?_) (x₀ := (0, y₀)) ⟨mem_univ _, hy₀⟩
    (by simp [paramBump_zero])
  · -- The derivative of a term, by the product rule.
    have hψ : HasFDerivAt (fun p : ℝ × E ↦ paramBump j p.1)
        ((fderiv ℝ (paramBump j) p.1).comp (ContinuousLinearMap.fst ℝ ℝ E)) p :=
      (((paramBump j).contDiff (n := 1)).differentiable one_ne_zero p.1).hasFDerivAt.comp p
        hasFDerivAt_fst
    exact hψ.smul ((hdiff j p.2 hp.2).comp p hasFDerivAt_snd)
  · -- The derivative of a term is continuous.
    have hfd : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (h j) p.2) (univ ×ˢ B) :=
      ((hh j).continuousOn_fderiv_of_isOpen hB le_rfl).comp continuousOn_snd fun p hp ↦ hp.2
    have hψ' : Continuous fun p : ℝ × E ↦ fderiv ℝ (paramBump j) p.1 :=
      (((paramBump j).contDiff (n := 1)).continuous_fderiv one_ne_zero).comp continuous_fst
    have hhc : ContinuousOn (fun p : ℝ × E ↦ h j p.2) (univ ×ˢ B) :=
      (hh j).continuousOn.comp continuousOn_snd fun p hp ↦ hp.2
    refine ((((paramBump j).continuous.comp continuous_fst).continuousOn).smul
      (hfd.clm_comp continuousOn_const)).add ?_
    exact ((StrongDual.smulRightL ℝ (ℝ × E) F).continuous₂.comp_continuousOn
      ((hψ'.continuousOn.clm_comp continuousOn_const).prodMk hhc)).congr fun _ _ ↦ rfl
  · -- The derivative of a term is bounded by the weighted coefficient bounds.
    exact norm_paramBump_smul_fderiv_le j (ha j p.2 hp.2) (hb j p.2 hp.2) p.1

end Chart

section Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F]
  {V : M → Type*} [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V]

variable (F V) in
/-- The base set of the trivialization of the atlas at `x`, as an open set. -/
private def atlasDomain (x : M) : Opens M :=
  ⟨(trivializationAt F V x).baseSet, (trivializationAt F V x).open_baseSet⟩

variable (F V) in
/-- The point `x` of the base set of the trivialization at `x`. -/
private def atlasPoint (x : M) : atlasDomain F V x :=
  ⟨x, mem_baseSet_trivializationAt F V x⟩

private theorem extChartAt_atlasPoint_apply (x : M) (y : atlasDomain F V x) :
    extChartAt I (atlasPoint F V x) y = extChartAt I x y :=
  Opens.extChartAt_apply _ _ _

variable [I.Boundaryless]

variable (I F V) in
/-- A closed coordinate ball around `x` inside the chart target of the atlas domain at `x`. -/
private theorem exists_closedBall_subset_target (x : M) : ∃ r > 0,
    Metric.closedBall (extChartAt I x x) r ⊆ (extChartAt I (atlasPoint F V x)).target := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (isOpen_extChartAt_target (I := I) (atlasPoint F V x)) _
    (mem_extChartAt_target (I := I) (atlasPoint F V x))
  refine ⟨ε / 2, half_pos hε, (Metric.closedBall_subset_ball (half_lt_self hε)).trans ?_⟩
  rwa [extChartAt_atlasPoint_apply] at hball

variable (I F V) in
/-- The radius of the coordinate ball at `x`. -/
private def pieceRadius (x : M) : ℝ := (exists_closedBall_subset_target I F V x).choose

private theorem pieceRadius_pos (x : M) : 0 < pieceRadius I F V x :=
  (exists_closedBall_subset_target I F V x).choose_spec.1

private theorem closedBall_pieceRadius_subset (x : M) :
    Metric.closedBall (extChartAt I x x) (pieceRadius I F V x) ⊆
      (extChartAt I (atlasPoint F V x)).target :=
  (exists_closedBall_subset_target I F V x).choose_spec.2

variable (I F V) in
/-- The points of `M` whose coordinates in the chart at `x` lie in the open coordinate ball. -/
private def chartNbhd (x : M) : Set M :=
  (extChartAt I x).source ∩ extChartAt I x ⁻¹' Metric.ball (extChartAt I x x) (pieceRadius I F V x)

private theorem chartNbhd_mem_nhds (x : M) : chartNbhd I F V x ∈ 𝓝 x :=
  inter_mem (extChartAt_source_mem_nhds x) ((continuousAt_extChartAt x).preimage_mem_nhds
    (Metric.ball_mem_nhds _ (pieceRadius_pos x)))

private theorem mem_baseSet_of_mem_chartNbhd {x z : M} (hz : z ∈ chartNbhd I F V x) :
    z ∈ (trivializationAt F V x).baseSet := by
  have hT := closedBall_pieceRadius_subset x (Metric.ball_subset_closedBall hz.2)
  rw [Opens.extChartAt_target_eq] at hT
  have h : (extChartAt I x).symm (extChartAt I x z) ∈ (atlasDomain F V x : Set M) := hT.2
  rwa [(extChartAt I x).left_inv hz.1] at h

variable [FiniteDimensional ℝ E]

variable (I F V) in
/-- The coordinate ball at `x`, as a compact subset of the chart target of the atlas domain. -/
private def chartPiece (x : M) : Compacts (extChartAt I (atlasPoint F V x)).target :=
  ⟨Subtype.val ⁻¹' Metric.closedBall (extChartAt I x x) (pieceRadius I F V x), by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 (closedBall_pieceRadius_subset x)]
    exact isCompact_closedBall _ _⟩

variable [NormedSpace ℝ F] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  {k : ℕ} [ContMDiffVectorBundle k F V I] [IsManifold I k M]

variable (I) in
/-- The `C^m` seminorm of a section on the coordinate ball at `x`, in the trivialization at `x`. -/
private def pieceSeminorm (x : M) (m : ℕ) (hm : (m : ℕ∞ω) ≤ k) : Seminorm ℝ Cₛ^k⟮I; F, V⟯ :=
  (trivializationAt F V x).chartDerivativeSeminorm (U := atlasDomain F V x) subset_rfl
    (atlasPoint F V x) (chartPiece I F V x) m hm

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
/-- The coefficients of a section in the trivialization at `x`, read in the chart at `x`. -/
private abbrev chartCoeff (x : M) (W : Cₛ^k⟮I; F, V⟯) : E → F :=
  writtenInExtChartAt I 𝓘(ℝ, F) (atlasPoint F V x)
    ((trivializationAt F V x).frameCoordinates (U := atlasDomain F V x) subset_rfl W)

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
private theorem contDiffOn_chartCoeff (x : M) (W : Cₛ^k⟮I; F, V⟯) :
    ContDiffOn ℝ k (chartCoeff x W) (extChartAt I (atlasPoint F V x)).target :=
  ((((trivializationAt F V x).frameCoordinates (U := atlasDomain F V x) subset_rfl W).contMDiff
    ).comp_contMDiffOn (contMDiffOn_extChartAt_symm _)).contDiffOn

/-- On the coordinate ball, the values and the derivative of the chart coefficients are bounded by
the `C⁰` and `C¹` seminorms of the section. -/
private theorem norm_chartCoeff_le (x : M) (W : Cₛ^k⟮I; F, V⟯) (h0 : ((0 : ℕ) : ℕ∞ω) ≤ k)
    (h1 : ((1 : ℕ) : ℕ∞ω) ≤ k) {y : E}
    (hy : y ∈ Metric.closedBall (extChartAt I x x) (pieceRadius I F V x)) :
    ‖chartCoeff x W y‖ ≤ pieceSeminorm I x 0 h0 W ∧
      ‖fderiv ℝ (chartCoeff x W) y‖ ≤ pieceSeminorm I x 1 h1 W := by
  have hyT := closedBall_pieceRadius_subset x hy
  set g := (trivializationAt F V x).frameCoordinates (U := atlasDomain F V x) subset_rfl W
  have hg : chartCoeff x W = g ∘ (extChartAt I (atlasPoint F V x)).symm := by
    simp only [chartCoeff, writtenInExtChartAt, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, Function.id_comp, g]
  constructor
  · have h := ((trivializationAt F V x).chartDerivativeSeminorm_le_iff (U := atlasDomain F V x)
      subset_rfl (atlasPoint F V x) (chartPiece I F V x) 0 h0 W (apply_nonneg _ _)).1 le_rfl
      ⟨y, hyT⟩ hy
    rwa [ContMDiffMap.norm_chartIteratedFDeriv_zero, ← Function.comp_apply (f := g), ← hg] at h
  · have h := ContMDiffMap.norm_fderivWithin_sub_le_chartDerivativeSeminorm (chartPiece I F V x)
      h1 0 g (z := ⟨y, hyT⟩) hy
    rw [ContMDiffMap.coe_zero, Pi.zero_comp, fderivWithin_zero, Pi.zero_apply, sub_zero,
      sub_zero, ← hg, fderivWithin_of_isOpen (isOpen_extChartAt_target (atlasPoint F V x)) hyT,
      ContMDiffMap.chartDerivativeSeminorm_apply] at h
    exact h.trans_eq (Bundle.Trivialization.chartDerivativeSeminorm_apply _ _ _ _ _ _ W).symm

omit [FiniteDimensional ℝ E] [IsManifold I k M] in
/-- In the chart at `x`, the coefficients of a section at a point `z` of the coordinate
neighbourhood are those of the section at `z` in the trivialization at `x`. -/
private theorem chartCoeff_extChartAt (x : M) (W : Cₛ^k⟮I; F, V⟯) {z : M}
    (hz : z ∈ chartNbhd I F V x) :
    chartCoeff x W (extChartAt I x z) = (trivializationAt F V x ⟨z, W z⟩).2 := by
  have hT := closedBall_pieceRadius_subset x (Metric.ball_subset_closedBall hz.2)
  have hcoe : ((extChartAt I (atlasPoint F V x)).symm (extChartAt I x z) : M) = z := by
    rw [Opens.coe_extChartAt_symm_apply _ _ hT]
    exact (extChartAt I x).left_inv hz.1
  simp only [chartCoeff, writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.comp_apply, id_eq]
  exact (Bundle.Trivialization.frameCoordinates_apply _ _ W _).trans
    (congrArg (fun b ↦ (trivializationAt F V x ⟨b, W b⟩).2) hcoe)

omit [FiniteDimensional ℝ E] [IsManifold I k M] [ContMDiffVectorBundle k F V I]
  [VectorBundle ℝ F V] in
/-- The coordinates of `w₀ + ∑ⱼ ψⱼ(s) • wⱼ` in a linear trivialization are
`e w₀ + ∑ⱼ ψⱼ(s) • e wⱼ`: at most one term of the series is nonzero. -/
private theorem trivialization_add_tsum_paramBump_smul (e : Trivialization F (π F V))
    [e.IsLinear ℝ] {b : M} (hb : b ∈ e.baseSet) (w₀ : V b) (w : ℕ → V b) (s : ℝ) :
    (e ⟨b, w₀ + ∑' j, paramBump j s • w j⟩).2 =
      (e ⟨b, w₀⟩).2 + ∑' j, paramBump j s • (e ⟨b, w j⟩).2 := by
  obtain ⟨j₀, hj₀⟩ := exists_forall_ne_paramBump_eq_zero s
  rw [tsum_eq_single j₀ fun j hj ↦ by rw [hj₀ j hj, zero_smul],
    tsum_eq_single j₀ fun j hj ↦ by rw [hj₀ j hj, zero_smul]]
  simp only [← e.continuousLinearMapAt_apply_of_mem ℝ hb, map_add, map_smul]

/-- **The family is `C¹` over a coordinate neighbourhood.** If the `C⁰` and `C¹` seminorms of the
sections `Zⱼ` on the coordinate ball at `x` are eventually at most `2⁻ʲ / (Cⱼ + 1)`, where `Cⱼ`
bounds the derivative of `ψⱼ`, then `(s, z) ↦ X₀ z + ∑ⱼ ψⱼ(s) • Zⱼ z` is `C¹` at every point of
`ℝ` times the coordinate neighbourhood of `x`. -/
private theorem contMDiffAt_add_tsum_paramBump_smul [CompleteSpace F] (h0 : ((0 : ℕ) : ℕ∞ω) ≤ k)
    (h1 : ((1 : ℕ) : ℕ∞ω) ≤ k) (X₀ : Cₛ^k⟮I; F, V⟯) (Z : ℕ → Cₛ^k⟮I; F, V⟯) (x : M) (l : ℕ)
    (hZ : ∀ j ≥ l, pieceSeminorm I x 0 h0 (Z j) ≤ 2⁻¹ ^ j / (paramBumpBound j + 1) ∧
      pieceSeminorm I x 1 h1 (Z j) ≤ 2⁻¹ ^ j / (paramBumpBound j + 1))
    (s₀ : ℝ) {x₀ : M} (hx₀ : x₀ ∈ chartNbhd I F V x) :
    ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, F)) 1
      (fun z : ℝ × M ↦ TotalSpace.mk' F z.2 (X₀ z.2 + ∑' j, paramBump j z.1 • Z j z.2))
      (s₀, x₀) := by
  have h1' : (1 : ℕ∞ω) ≤ k := by simpa using h1
  have : ContMDiffVectorBundle 1 F V I := .of_le h1'
  have : IsManifold I 1 M := .of_le h1'
  set B := Metric.ball (extChartAt I x x) (pieceRadius I F V x)
  have hBT : B ⊆ (extChartAt I (atlasPoint F V x)).target :=
    Metric.ball_subset_closedBall.trans (closedBall_pieceRadius_subset x)
  have hsmooth (W : Cₛ^k⟮I; F, V⟯) : ContDiffOn ℝ 1 (chartCoeff x W) B :=
    ((contDiffOn_chartCoeff x W).of_le h1').mono hBT
  -- The weighted bounds of the coefficients are summable.
  have hsum : Summable fun j ↦
      paramBumpBound j * pieceSeminorm I x 0 h0 (Z j) + pieceSeminorm I x 1 h1 (Z j) := by
    refine Summable.of_norm_bounded_eventually_nat
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)) ?_
    filter_upwards [eventually_ge_atTop l] with j hj
    obtain ⟨ha, hb⟩ := hZ j hj
    have hC := paramBumpBound_nonneg j
    rw [Real.norm_of_nonneg (add_nonneg (mul_nonneg hC (apply_nonneg _ _)) (apply_nonneg _ _))]
    calc _ ≤ paramBumpBound j * (2⁻¹ ^ j / (paramBumpBound j + 1)) +
          2⁻¹ ^ j / (paramBumpBound j + 1) := by gcongr
      _ = 2⁻¹ ^ j := by field_simp
  -- So the series of chart coefficients is `C¹` on `ℝ × B`.
  have hG : ContDiffAt ℝ 1 (fun q : ℝ × E ↦
      chartCoeff x X₀ q.2 + ∑' j, paramBump j q.1 • chartCoeff x (Z j) q.2)
      (s₀, extChartAt I x x₀) :=
    (((hsmooth X₀).comp contDiff_snd.contDiffOn fun q (hq : q ∈ univ ×ˢ B) ↦ hq.2).add
      (contDiffOn_tsum_paramBump_smul Metric.isOpen_ball (convex_ball _ _)
        ⟨_, Metric.mem_ball_self (pieceRadius_pos x)⟩ (fun j ↦ hsmooth (Z j))
        (fun j _ hy ↦ (norm_chartCoeff_le x (Z j) h0 h1 (Metric.ball_subset_closedBall hy)).1)
        (fun j _ hy ↦ (norm_chartCoeff_le x (Z j) h0 h1 (Metric.ball_subset_closedBall hy)).2)
        hsum)).contDiffAt ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨mem_univ _, hx₀.2⟩)
  -- Read the family in the trivialization at `x` and the chart at `x`.
  refine ((trivializationAt F V x).contMDiffAt_iff
    ((trivializationAt F V x).mem_source.2 (mem_baseSet_of_mem_chartNbhd hx₀))).2
    ⟨contMDiffAt_snd, ?_⟩
  have hsrc : x₀ ∈ (chartAt H x).source := by rw [← extChartAt_source (I := I)]; exact hx₀.1
  refine (hG.contMDiffAt.comp (s₀, x₀) (contMDiffAt_fst.prodMk_space
    ((contMDiffAt_extChartAt' hsrc).comp (s₀, x₀) contMDiffAt_snd))).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds
    ((isOpen_extChartAt_preimage' x Metric.isOpen_ball).mem_nhds hx₀)] with q hq
  simp only [Function.comp_apply]
  rw [trivialization_add_tsum_paramBump_smul _ (mem_baseSet_of_mem_chartNbhd hq),
    chartCoeff_extChartAt x X₀ hq]
  exact congrArg _ (tsum_congr fun j ↦ by rw [chartCoeff_extChartAt x (Z j) hq])

/-! ### Sequences and families -/

/-- **A convergent sequence of sections has a subsequence on a `C¹` one-parameter family.** Let
`V` be a smooth vector bundle with Banach (complete) model fibre `F` over a σ-compact boundaryless
manifold `M` modelled on a finite-dimensional real space, and give the `C^k` sections of `V`,
`k ≥ 1`, the compact derivative topology of a covering frame system. If `Yₙ → X₀`, then there
are a subsequence `Y_{φ j}`, parameters `cⱼ → 0` and a family `v` of sections indexed by `ℝ`,
jointly `C¹` on `ℝ × M` as a map into the total space of `V`, with `v 0 = X₀` and
`v cⱼ = Y_{φ j}`.

The family is built as in the special curve lemma of Kriegl and Michor (*The Convenient Setting of
Global Analysis*, 2.8). -/
theorem exists_contMDiff_family_of_tendsto_frameTopology [CompleteSpace F] [SigmaCompactSpace M]
    (hk : 1 ≤ k)
    {ι : Type*} (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
    (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet) (hcover : ∀ x, ∃ i, x ∈ U i)
    {X₀ : Cₛ^k⟮I; F, V⟯} {Y : ℕ → Cₛ^k⟮I; F, V⟯}
    (hY : letI := frameTopology (I := I) (n := k) e U hU; Tendsto Y atTop (𝓝 X₀)) :
    ∃ (φ : ℕ → ℕ) (c : ℕ → ℝ) (v : ℝ → (x : M) → V x), StrictMono φ ∧
      Tendsto c atTop (𝓝 0) ∧ (∀ x, v 0 x = X₀ x) ∧ (∀ j x, v (c j) x = Y (φ j) x) ∧
      ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, F)) 1
        (fun z : ℝ × M ↦ TotalSpace.mk' F z.2 (v z.1 z.2)) := by
  have h0 : ((0 : ℕ) : ℕ∞ω) ≤ k := by simp
  have h1 : ((1 : ℕ) : ℕ∞ω) ≤ k := by exact_mod_cast hk
  have hc : Tendsto (fun j : ℕ ↦ (4 : ℝ)⁻¹ ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  -- Pass to the frame system of the trivialization atlas, whose seminorms on the coordinate
  -- pieces tend to zero along the sequence.
  rw [frameTopology_eq_of_covers e U hU hcover (fun x ↦ trivializationAt F V x) (atlasDomain F V)
    (fun _ ↦ subset_rfl) fun x ↦ ⟨x, (atlasPoint F V x).property⟩] at hY
  have hconv (x : M) (m : ℕ) (hm : (m : ℕ∞ω) ≤ k) :
      Tendsto (fun n ↦ pieceSeminorm I x m hm (Y n - X₀)) atTop (𝓝 0) :=
    (tendsto_frameTopology_iff _ _ _).1 hY x (atlasPoint F V x) (chartPiece I F V x) m hm
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨id, _, fun _ x ↦ X₀ x, strictMono_id, hc, fun _ ↦ rfl, fun _ x ↦ hM.elim x,
      fun z ↦ hM.elim z.2⟩
  -- Countably many coordinate neighbourhoods cover `M`.
  obtain ⟨S, hSc, hSU⟩ :=
    countable_cover_nhds_of_sigmaCompact (chartNbhd_mem_nhds (I := I) (F := F) (V := V))
  obtain ⟨p, rfl⟩ := hSc.exists_eq_range <| by
    obtain ⟨x⟩ := hM
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (hSU ▸ mem_univ x : x ∈ ⋃ y ∈ S, chartNbhd I F V y)
    exact ⟨y, hy⟩
  -- Extract a subsequence whose seminorms on the first `j` pieces are at most `δ j`.
  set δ : ℕ → ℝ := fun j ↦ 2⁻¹ ^ j / (paramBumpBound j + 1)
  have hδ (j : ℕ) : 0 < δ j := div_pos (by positivity) (by linarith [paramBumpBound_nonneg j])
  obtain ⟨φ, hφ, hφδ⟩ := extraction_forall_of_eventually (P := fun j n ↦ ∀ l ∈ Iic j,
      pieceSeminorm I (p l) 0 h0 (Y n - X₀) ≤ δ j ∧ pieceSeminorm I (p l) 1 h1 (Y n - X₀) ≤ δ j)
    fun j ↦ (eventually_all_finite (finite_Iic j)).2 fun l _ ↦
      ((hconv (p l) 0 h0).eventually (ge_mem_nhds (hδ j))).and
        ((hconv (p l) 1 h1).eventually (ge_mem_nhds (hδ j)))
  refine ⟨φ, _, fun s x ↦ X₀ x + ∑' j, paramBump j s • (Y (φ j) - X₀) x, hφ, hc,
    fun x ↦ by simp [paramBump_zero], fun j x ↦ ?_, ?_⟩
  · dsimp only
    rw [tsum_eq_single j fun i hi ↦ by rw [paramBump_apply_center hi, zero_smul], paramBump_self,
      one_smul, coe_sub, Pi.sub_apply, add_sub_cancel]
  · rintro ⟨s₀, x₀⟩
    obtain ⟨_, ⟨l, rfl⟩, hl⟩ :=
      mem_iUnion₂.1 (hSU ▸ mem_univ x₀ : x₀ ∈ ⋃ y ∈ range p, chartNbhd I F V y)
    exact contMDiffAt_add_tsum_paramBump_smul h0 h1 X₀ (fun j ↦ Y (φ j) - X₀) (p l) l
      (fun j hj ↦ hφδ j l hj) s₀ hl

/-- **Conditions open along `C¹` families are open.** Let `V` be a smooth vector bundle with
Banach (complete) model fibre `F` over a σ-compact boundaryless manifold `M` modelled on a
finite-dimensional real space, and give the `C^k` sections of `V`, `k ≥ 1`, the compact
derivative topology of a covering frame system. Let `P` be a condition on sections such that,
for every family `v` of sections indexed by `ℝ` that is jointly `C¹` on `ℝ × M` as a map into
the total space, the parameters `s` with `P (v s)` form an open set. Then the sections satisfying
`P` form an open set.

As in Kriegl and Michor (*The Convenient Setting of Global Analysis*, §4), metrizability reduces
openness to convergent sequences, which lie on such families by the special curve lemma. -/
theorem isOpen_frameTopology_of_forall_isOpen [CompleteSpace F] [SigmaCompactSpace M] (hk : 1 ≤ k)
    {ι : Type*} (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
    (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet) (hcover : ∀ x, ∃ i, x ∈ U i)
    {P : ((x : M) → V x) → Prop}
    (hP : ∀ v : ℝ → (x : M) → V x, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, F)) 1
      (fun z : ℝ × M ↦ TotalSpace.mk' F z.2 (v z.1 z.2)) → IsOpen {s | P (v s)}) :
    letI := frameTopology (I := I) (n := k) e U hU
    IsOpen {X : Cₛ^k⟮I; F, V⟯ | P X} := by
  let := frameTopology (I := I) (n := k) e U hU
  have := metrizableSpace_frameTopology (I := I) (n := k) e U hU hcover
  -- The topology is metrizable, so it is enough to test convergent sequences.
  rw [← isClosed_compl_iff]
  refine IsSeqClosed.isClosed fun {Y X₀} hY hYX hX₀ ↦ ?_
  obtain ⟨φ, c, v, -, hc, hv0, hvc, hv⟩ :=
    exists_contMDiff_family_of_tendsto_frameTopology hk e U hU hcover hYX
  have h0 : P (v 0) := by
    rw [funext hv0]
    exact hX₀
  obtain ⟨j, hj⟩ := (hc.eventually ((hP v hv).mem_nhds h0)).exists
  rw [funext (hvc j)] at hj
  exact hY (φ j) hj

end Atlas

end ContMDiffSection
