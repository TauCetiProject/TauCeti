/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.Probability.StochasticOrder.Convex
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Order.Lattice
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Distance
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Continuous
import TauCeti.MeasureTheory.MeasurableSpace.Disjointed
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separation

/-!
# Strassen's dilation theorem

Let `σ` and `τ` be Borel probability measures on a finite-dimensional real normed space `E`, with
`τ` carried by a compact set `K`. They are ordered in the convex order,
`∫ ψ dσ ≤ ∫ ψ dτ` for every continuous convex `ψ : E → ℝ`, if and only if there is a dilation from
`σ` to `τ`: a Markov kernel `D : Kernel E E` with `τ = D ∘ₘ σ` whose fibres have barycenter at
their base point, `∫ x, x ∂D s = s` for `σ`-almost every `s`
(`TauCeti.exists_dilation_of_convexOrder`, `TauCeti.forall_integral_le_iff_exists_dilation`).

The reverse implication is Jensen's inequality on the compact convex hull of `K`. For the forward
implication, testing the convex order against the distance to `convexHull ℝ K` shows that `σ` is
carried by `convexHull ℝ K` as well, reducing to the case of a compact convex set `K`. On `K × K`,
the martingale couplings with first marginal `σ` form a compact convex set of probability measures,
and its second-marginal projection `ℰ` is compact and convex in `ProbabilityMeasure K`. For any
continuous `g : C(K, ℝ)` and a finite Borel partition of `K` into small pieces, replacing `σ` by
the discrete law on the piece barycenters and lifting each barycenter to a probability measure on
`K` attaining the concave envelope of `g` produces martingale couplings `π_n` whose first marginals
converge weakly to `σ` and whose second marginals integrate `g` to at least `∫ g dτ` (verified by
separating the compact convex hull of the graph of `g` with finitely many affine majorants and
applying Jensen's inequality to their minimum). A weak cluster point of `(π_n)` lies in `ℰ` and
witnesses that `g` does not separate `τ` from `ℰ`. By `TauCeti.mem_of_forall_exists_integral_le`,
`τ ∈ ℰ`, and disintegrating the resulting martingale coupling yields `D`.

## Main results

* `TauCeti.exists_dilation_of_convexOrder`: **Strassen's dilation theorem** for compactly supported
  probability measures on a finite-dimensional real normed space.
* `TauCeti.integral_le_of_dilation`: Jensen's inequality for dilations of compactly supported
  probability measures.
* `TauCeti.forall_integral_le_iff_exists_dilation`: equivalence of the convex order (tested against
  continuous convex functions on `E`) and the existence of a dilation.
* `TauCeti.forall_integral_le_of_convexOn_iff_exists_dilation`: equivalence with convex order
  tested against continuous convex functions on a compact convex carrier `K`.
* `TauCeti.ConvexOrderLE.exists_dilation` and `TauCeti.convexOrderLE_iff_exists_dilation`: the
  one-dimensional form in terms of `TauCeti.ConvexOrderLE`.

## References

* V. Strassen, *The existence of probability measures with given marginals*, Ann. Math. Statist.
  36 (1965), 423–439, Theorem 2.
* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Theorem 7.A.1, p. 324.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti

section FiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Support reduction -/

omit [BorelSpace E] in
/-- If `τ` is carried by a compact set `K` and `σ` lies below `τ` in the convex order, then `σ`
is carried by `convexHull ℝ K`. -/
private lemma measure_convexHull_compl_eq_zero_of_convexOrder {K : Set E} (hK : IsCompact K)
    {σ τ : Measure E} [IsProbabilityMeasure σ] [IsProbabilityMeasure τ] (hτ : τ Kᶜ = 0)
    (horder : ∀ ψ : E → ℝ, ConvexOn ℝ univ ψ → Continuous ψ →
      ∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂τ) :
    σ (convexHull ℝ K)ᶜ = 0 := by
  have hKne : K.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h, compl_empty, measure_univ] at hτ
    exact one_ne_zero hτ
  set C := convexHull ℝ K
  have hCcomp : IsCompact C := hK.convexHull
  have hCconv : Convex ℝ C := convex_convexHull ℝ K
  have hCne : C.Nonempty := hKne.mono (subset_convexHull ℝ K)
  let ψ : E → ℝ := fun x ↦ Metric.infDist x C - 1
  have hψconv : ConvexOn ℝ univ ψ :=
    hCconv.convexOn_infDist.sub (concaveOn_const (1 : ℝ) convex_univ)
  have hψcont : Continuous ψ := (Metric.continuous_infDist_pt C).sub continuous_const
  have hτC : ∀ᵐ x ∂τ, x ∈ C := (ae_iff.2 hτ).mono fun x hx ↦ subset_convexHull ℝ K hx
  have hτint : ∫ x, ψ x ∂τ = -1 := by
    have hcongr : ψ =ᵐ[τ] fun _ ↦ (-1 : ℝ) := hτC.mono fun x hx ↦ by
      simp [ψ, Metric.infDist_zero_of_mem hx]
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
  have hσle : ∫ x, ψ x ∂σ ≤ -1 := hτint ▸ horder ψ hψconv hψcont
  have hψint : Integrable ψ σ := by
    by_contra hni
    rw [integral_undef hni] at hσle
    linarith
  have hdint : Integrable (fun x ↦ Metric.infDist x C) σ :=
    (hψint.add (integrable_const (1 : ℝ))).congr (ae_of_all _ fun x ↦ by simp [ψ])
  have hdle : ∫ x, Metric.infDist x C ∂σ ≤ 0 := by
    have h1 : ∫ x, Metric.infDist x C ∂σ = ∫ x, (ψ x + 1) ∂σ := by simp [ψ]
    rw [h1, integral_add hψint (integrable_const (1 : ℝ)), integral_const, probReal_univ, one_smul]
    linarith
  have hd0 : ∀ᵐ x ∂σ, Metric.infDist x C = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ Metric.infDist_nonneg) hdint).1
      (le_antisymm hdle (integral_nonneg fun _ ↦ Metric.infDist_nonneg))
  exact ae_iff.1 (hd0.mono fun x hx ↦ (hCcomp.isClosed.mem_iff_infDist_zero hCne).2 hx)

/-! ### Concave envelope via Carathéodory and Hahn–Banach -/

/-- A point `(x, M)` in the compact convex hull of the graph of `g : C(K, ℝ)` is realized by a
finitely supported probability measure on `K` with barycenter `x` and `g`-integral `M`. -/
private lemma exists_prob_barycenter_and_integral_eq {K : Set E} {g : C(K, ℝ)} {x : K} {M : ℝ}
    (hM : (x.val, M) ∈ convexHull ℝ ((fun y : K ↦ (y.val, g y)) '' univ)) :
    ∃ μ : ProbabilityMeasure K,
      ∫ y : K, y.val ∂(μ : Measure K) = x.val ∧
      ∫ y : K, g y ∂(μ : Measure K) = M := by
  classical
  obtain ⟨ι, _, z, w, hzs, -, hw₀, hw₁, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hM
  have hy_ex : ∀ i : ι, ∃ y : K, (y.val, g y) = z i := fun i ↦ by
    obtain ⟨y, -, hy⟩ := hzs (mem_range_self i)
    exact ⟨y, hy⟩
  choose y hy using hy_ex
  let μm : Measure K := ∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (y i)
  have hμprob : IsProbabilityMeasure μm := by
    refine ⟨?_⟩
    simp only [μm, _root_.sum_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hw₀ i).le, hw₁, ENNReal.ofReal_one]
  refine ⟨⟨μm, hμprob⟩, ?_, ?_⟩
  · have h1 := congrArg Prod.fst hsum
    simp only [Prod.fst_sum, Prod.smul_fst, ← hy] at h1
    rw [ProbabilityMeasure.coe_mk, integral_finsetSum_measure (fun i _ ↦
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h1
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw₀ i).le]
  · have h2 := congrArg Prod.snd hsum
    simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, ← hy] at h2
    rw [ProbabilityMeasure.coe_mk, integral_finsetSum_measure (fun i _ ↦
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h2
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw₀ i).le, smul_eq_mul]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Separating `(x, M + δ)` from the compact convex hull of the graph of `g` produces a continuous
affine majorant of `g` on `K` whose value at `x` is strictly below `M + δ`. -/
private lemma exists_affine_majorant_lt {K : Set E} {g : C(K, ℝ)} {x : K} {M δ : ℝ}
    (hK : IsCompact K) (hδ : 0 < δ)
    (hmem : (x.val, M) ∈ convexHull ℝ ((fun y : K ↦ (y.val, g y)) '' univ))
    (hnot : (x.val, M + δ) ∉ convexHull ℝ ((fun y : K ↦ (y.val, g y)) '' univ)) :
    ∃ (ℓ : StrongDual ℝ E) (c : ℝ),
      (∀ y : K, g y ≤ ℓ y.val + c) ∧ ℓ x.val + c < M + δ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  set G : Set (E × ℝ) := (fun y : K ↦ (y.val, g y)) '' univ
  set C : Set (E × ℝ) := convexHull ℝ G
  have hCcomp : IsCompact C :=
    (isCompact_univ.image (continuous_subtypeVal.prodMk g.continuous)).convexHull
  obtain ⟨L, u, hLC, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ G)
    hCcomp.isClosed hnot
  let ℓ₀ : StrongDual ℝ E := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
  set α : ℝ := L (0, 1)
  have hLsplit (z : E) (t : ℝ) : L (z, t) = ℓ₀ z + α * t := by
    have hpair : (z, t) = ContinuousLinearMap.inl ℝ E ℝ z + t • ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    rw [hpair, map_add, map_smul, smul_eq_mul, mul_comm]
    rfl
  have hαpos : 0 < α := by
    have h1 := (hLC (x.val, M) hmem).trans hu
    rw [hLsplit, hLsplit] at h1
    nlinarith
  refine ⟨-(α⁻¹ • ℓ₀), α⁻¹ * u, fun y ↦ ?_, ?_⟩
  · have hy := hLC (y.val, g y) (subset_convexHull ℝ G (mem_image_of_mem _ (mem_univ y)))
    rw [hLsplit] at hy
    simp only [neg_apply, smul_apply, smul_eq_mul]
    have hdiv : g y ≤ (u - ℓ₀ y.val) / α := (le_div_iff₀ hαpos).2 (by linarith)
    have hring : (u - ℓ₀ y.val) / α = -(α⁻¹ * ℓ₀ y.val) + α⁻¹ * u := by ring
    linarith
  · rw [hLsplit] at hu
    simp only [neg_apply, smul_apply, smul_eq_mul]
    have hdiv : (u - ℓ₀ x.val) / α < M + δ := (div_lt_iff₀ hαpos).2 (by linarith)
    have hring : (u - ℓ₀ x.val) / α = -(α⁻¹ * ℓ₀ x.val) + α⁻¹ * u := by ring
    linarith

/-- For a continuous function `g` on a compact set `K` and a point `x ∈ K`, there exists a
probability measure `μ` on `K` with barycenter `x` such that `g` admits continuous affine majorants
on `K` whose values at `x` approach `∫ g dμ` arbitrarily closely from above. -/
private lemma exists_prob_barycenter_and_affine_approx {K : Set E} (hK : IsCompact K)
    (g : C(K, ℝ)) (x : K) :
    ∃ μ : ProbabilityMeasure K,
      ∫ y : K, y.val ∂(μ : Measure K) = x.val ∧
      ∀ δ > 0, ∃ (ℓ : StrongDual ℝ E) (c : ℝ),
        (∀ y : K, g y ≤ ℓ y.val + c) ∧ ℓ x.val + c < ∫ y : K, g y ∂(μ : Measure K) + δ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  set G : Set (E × ℝ) := (fun y : K ↦ (y.val, g y)) '' univ
  set C : Set (E × ℝ) := convexHull ℝ G
  have hCcomp : IsCompact C :=
    (isCompact_univ.image (continuous_subtypeVal.prodMk g.continuous)).convexHull
  set S : Set ℝ := {t : ℝ | (x.val, t) ∈ C}
  have hSne : S.Nonempty := ⟨g x, subset_convexHull ℝ G (mem_image_of_mem _ (mem_univ x))⟩
  have hScomp : IsCompact S := by
    have hclosed : IsClosed S := hCcomp.isClosed.preimage (continuous_const.prodMk continuous_id)
    have hsub : S ⊆ Prod.snd '' C := fun t ht ↦ ⟨(x.val, t), ht, rfl⟩
    exact (hCcomp.image continuous_snd).of_isClosed_subset hclosed hsub
  obtain ⟨M, hMS, hMmax⟩ := hScomp.exists_isMaxOn hSne continuousOn_id
  obtain ⟨μ, hbar, hint⟩ := exists_prob_barycenter_and_integral_eq hMS
  refine ⟨μ, hbar, fun δ hδ ↦ ?_⟩
  rw [hint]
  exact exists_affine_majorant_lt hK hδ hMS fun hmem ↦ by
    have hle : M + δ ≤ M := hMmax hmem
    linarith

/-! ### Finite-partition discretization and martingale couplings -/

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A compact set `K` can be covered by finitely many pairwise disjoint measurable sets, each of
diameter at most `2 * r`. -/
private lemma exists_disjoint_measurable_cover {K : Set E} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ (m : ℕ) (B : Fin m → Set K),
      (∀ j, MeasurableSet (B j)) ∧
      Pairwise (Function.onFun Disjoint B) ∧
      (⋃ j, B j) = univ ∧
      ∀ j, ∀ x ∈ B j, ∀ y ∈ B j, dist x y ≤ 2 * r := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun c : K ↦ Metric.ball c r) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ mem_iUnion.2 ⟨x, Metric.mem_ball_self hr⟩)
  let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let U : Fin t.card → Set K := fun j ↦ Metric.ball (e j).val r
  obtain ⟨B, hBsub, hBm, hBdisj, hBuniv, -⟩ :=
    (Set.to_countable (univ : Set (Fin t.card))).exists_measurableSet_pairwiseDisjoint_biUnion_eq
      (S := U) fun _ _ ↦ Metric.isOpen_ball.measurableSet
  refine ⟨t.card, B, hBm, fun i j hij ↦ hBdisj (mem_univ i) (mem_univ j) hij, ?_,
    fun j x hx y hy ↦ ?_⟩
  · simp only [mem_univ, iUnion_true] at hBuniv
    rw [hBuniv]
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    exact mem_iUnion.2 ⟨e.symm ⟨c, hc⟩, by simpa [U] using hxc⟩
  · have hx' : dist x (e j).val < r := Metric.mem_ball.1 (hBsub j hx)
    have hy' : dist y (e j).val < r := Metric.mem_ball.1 (hBsub j hy)
    linarith [dist_triangle_right x y (e j).val]

/-- The conditional mean of `Subtype.val` on a positive-measure piece `B ⊆ K` lies in `K` (for
compact convex `K`) and stays within `2 * r` of every point of `B` if `B` has diameter at most
`2 * r`. -/
private lemma piece_barycenter_mem_and_dist_le {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    {σK : ProbabilityMeasure K} {B : Set K} (hBm : MeasurableSet B)
    (hBpos : 0 < (σK : Measure K).real B) {r : ℝ}
    (hdiam : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ 2 * r) :
    let w := (σK : Measure K).real B
    let b : E := w⁻¹ • ∫ y in B, y.val ∂(σK : Measure K)
    b ∈ K ∧ ∀ x ∈ B, ‖b - x.val‖ ≤ 2 * r := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  intro w b
  have hBne0 : (σK : Measure K) B ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hBpos
  let ν : Measure K := ((σK : Measure K) B)⁻¹ • (σK : Measure K).restrict B
  have hνprob : IsProbabilityMeasure ν :=
    ⟨by simp [ν, ENNReal.inv_mul_cancel hBne0 (measure_ne_top _ _)]⟩
  have hνint : Integrable (fun y : K ↦ y.val) ν :=
    continuous_subtypeVal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb_eq : b = ∫ y : K, y.val ∂ν := by
    simp only [b, ν, w, Measure.real, integral_smul_measure, ENNReal.toReal_inv]
  refine ⟨hb_eq ▸ hKc.integral_mem hK.isClosed (ae_of_all _ fun y ↦ y.property) hνint,
    fun x hx ↦ ?_⟩
  have hsub : b - x.val = ∫ y : K, (y.val - x.val) ∂ν := by
    rw [hb_eq, integral_sub hνint (integrable_const x.val), integral_const, probReal_univ, one_smul]
  rw [hsub]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hae : ∀ᵐ y ∂ν, y ∈ B := by
    rw [ae_iff]
    simp only [ν, smul_apply, smul_eq_mul, mul_eq_zero]
    right
    rw [← Set.compl_def, Measure.restrict_apply hBm.compl, compl_inter_self, measure_empty]
  have hle : ∀ᵐ y ∂ν, ‖y.val - x.val‖ ≤ 2 * r := hae.mono fun y hy ↦ by
    rw [← dist_eq_norm]
    exact hdiam y hy x hx
  exact (integral_mono_ae (hνint.sub (integrable_const _)).norm (integrable_const _) hle).trans_eq
    (by simp)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A finite minimum of continuous affine functions `z ↦ ℓ j z + c j` is continuous, and its
negation is convex on `univ`. -/
private lemma continuous_and_convexOn_neg_inf' {ι : Type*} {S : Finset ι} (hSne : S.Nonempty)
    (ℓ : ι → StrongDual ℝ E) (c : ι → ℝ) :
    Continuous (fun z : E ↦ S.inf' hSne fun j ↦ ℓ j z + c j) ∧
      ConvexOn ℝ univ (fun z : E ↦ -(S.inf' hSne fun j ↦ ℓ j z + c j)) := by
  have hneg : (fun z : E ↦ -(S.inf' hSne fun j ↦ ℓ j z + c j)) =
      fun z : E ↦ S.sup' hSne fun j ↦ -(ℓ j z + c j) := by
    ext z
    induction hSne using Finset.Nonempty.cons_induction with
    | singleton j => simp
    | cons j s hjs hs ih => rw [Finset.inf'_cons hs, Finset.sup'_cons hs, neg_inf, ih]
  have hcont_neg : Continuous (fun z : E ↦ -(S.inf' hSne fun j ↦ ℓ j z + c j)) := by
    rw [hneg]
    exact Continuous.finset_sup'_apply hSne fun j _ ↦ by fun_prop
  refine ⟨by simpa only [Function.comp_def, neg_neg] using continuous_neg.comp hcont_neg, ?_⟩
  have hconc : ConcaveOn ℝ univ (fun z : E ↦ S.inf' hSne fun j ↦ ℓ j z + c j) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ Finset.le_inf' hSne _ fun j hj ↦ ?_⟩
    have hlin : ℓ j (a • x + b • y) + c j = a * (ℓ j x + c j) + b * (ℓ j y + c j) := by
      simp only [map_add, map_smul, smul_eq_mul]
      linear_combination -c j * hab
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left (Finset.inf'_le _ hj) ha)
      (mul_le_mul_of_nonneg_left (Finset.inf'_le _ hj) hb)
  exact hconc.neg

/-- Jensen's inequality on each positive-measure piece `B j` of a partition gives
`∫ φ dσK ≤ ∑ j ∈ S, σK.real (B j) * φ (b j)` for any continuous concave `φ : E → ℝ`. -/
private lemma integral_le_sum_piece_barycenters {K : Set E} (hK : IsCompact K)
    {σK : ProbabilityMeasure K} {m : ℕ} {B : Fin m → Set K}
    (hBm : ∀ j, MeasurableSet (B j)) (hBdisj : Pairwise (Function.onFun Disjoint B))
    (hBuniv : (⋃ j, B j) = univ) {b : Fin m → K}
    (hb : ∀ j, 0 < (σK : Measure K).real (B j) →
      (b j).val = ((σK : Measure K).real (B j))⁻¹ • ∫ y in B j, y.val ∂(σK : Measure K))
    {φ : E → ℝ} (hφcont : Continuous φ) (hnegφconv : ConvexOn ℝ univ (fun z ↦ -φ z)) :
    let S := Finset.univ.filter fun j : Fin m ↦ 0 < (σK : Measure K).real (B j)
    ∫ x : K, φ x.val ∂(σK : Measure K) ≤ ∑ j ∈ S, (σK : Measure K).real (B j) * φ (b j).val := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  intro S
  have hφKint : Integrable (fun x : K ↦ φ x.val) (σK : Measure K) :=
    (hφcont.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpart : ∫ x : K, φ x.val ∂(σK : Measure K) =
      ∑ j ∈ S, ∫ x in B j, φ x.val ∂(σK : Measure K) := by
    nth_rw 1 [← Measure.restrict_univ (μ := (σK : Measure K)), ← hBuniv]
    rw [integral_iUnion_fintype hBm hBdisj (fun _ ↦ hφKint.integrableOn),
      ← Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        have hB0 : (σK : Measure K) (B j) = 0 := by
          have := le_antisymm hj measureReal_nonneg
          simpa [Measure.real, ENNReal.toReal_eq_zero_iff, measure_ne_top] using this
        rw [Measure.restrict_eq_zero.2 hB0, integral_zero_measure]]
  rw [hpart]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj' : 0 < (σK : Measure K).real (B j) := (Finset.mem_filter.1 hj).2
  have hBne0 : (σK : Measure K) (B j) ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hj'
  let ν : Measure K := ((σK : Measure K) (B j))⁻¹ • (σK : Measure K).restrict (B j)
  have hνprob : IsProbabilityMeasure ν :=
    ⟨by simp [ν, ENNReal.inv_mul_cancel hBne0 (measure_ne_top _ _)]⟩
  have hbj : (b j).val = ∫ x : K, x.val ∂ν := by
    rw [hb j hj']
    simp [ν, Measure.real, integral_smul_measure, ENNReal.toReal_inv]
  have hjensen := hnegφconv.map_integral_le hφcont.neg.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ mem_univ _)
    (continuous_subtypeVal.integrable_of_hasCompactSupport (μ := ν)
      (HasCompactSupport.of_compactSpace (fun x : K ↦ x.val)))
    ((hφcont.neg.comp continuous_subtypeVal).integrable_of_hasCompactSupport (μ := ν)
      (HasCompactSupport.of_compactSpace (fun x : K ↦ -φ x.val)))
  rw [← hbj, integral_neg, neg_le_neg_iff] at hjensen
  simp only [ν, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def,
    smul_eq_mul] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hj'.le
  rwa [← mul_assoc, mul_inv_cancel₀ hj'.ne', one_mul] at hmul

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- First-marginal transport bound for a finite piece-barycenter discretization of `σK`. -/
private lemma abs_sum_piece_sub_integral_le {K : Set E} (hK : IsCompact K)
    {σK : ProbabilityMeasure K} {m : ℕ} {B : Fin m → Set K}
    (hBm : ∀ j, MeasurableSet (B j)) (hBdisj : Pairwise (Function.onFun Disjoint B))
    (hBuniv : (⋃ j, B j) = univ) {b : Fin m → K} {r : ℝ}
    (hb_dist : ∀ j, 0 < (σK : Measure K).real (B j) → ∀ x ∈ B j, dist (b j) x ≤ 2 * r)
    (f : C(K, ℝ)) {ε : ℝ} (hf : ∀ x y : K, dist x y ≤ 2 * r → |f x - f y| ≤ ε) :
    let S := Finset.univ.filter fun j : Fin m ↦ 0 < (σK : Measure K).real (B j)
    |∑ j ∈ S, (σK : Measure K).real (B j) * f (b j) - ∫ x : K, f x ∂(σK : Measure K)| ≤ ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  intro S
  have hSsum : ∑ j ∈ S, (σK : Measure K).real (B j) = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      exact le_antisymm hj measureReal_nonneg,
      ← measureReal_iUnion_fintype hBdisj hBm, hBuniv, probReal_univ]
  have hfint : Integrable f (σK : Measure K) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpart : ∫ x : K, f x ∂(σK : Measure K) =
      ∑ j ∈ S, ∫ x in B j, f x ∂(σK : Measure K) := by
    nth_rw 1 [← Measure.restrict_univ (μ := (σK : Measure K)), ← hBuniv]
    rw [integral_iUnion_fintype hBm hBdisj (fun _ ↦ hfint.integrableOn),
      ← Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        have hB0 : (σK : Measure K) (B j) = 0 := by
          have := le_antisymm hj measureReal_nonneg
          simpa [Measure.real, ENNReal.toReal_eq_zero_iff, measure_ne_top] using this
        rw [Measure.restrict_eq_zero.2 hB0, integral_zero_measure]]
  rw [hpart, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hbound : ∑ j ∈ S, |(σK : Measure K).real (B j) * f (b j) -
      ∫ x in B j, f x ∂(σK : Measure K)| ≤ ∑ j ∈ S, (σK : Measure K).real (B j) * ε := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hconst : (σK : Measure K).real (B j) * f (b j) =
        ∫ _ in B j, f (b j) ∂(σK : Measure K) := by simp [integral_const, smul_eq_mul]
    rw [hconst, ← integral_sub (integrable_const _) hfint.integrableOn,
      ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : ∀ᵐ x ∂(σK : Measure K).restrict (B j), ‖f (b j) - f x‖ ≤ ε :=
      (ae_restrict_mem (hBm j)).mono fun x hx ↦ by
        rw [Real.norm_eq_abs]
        exact hf (b j) x (hb_dist j (Finset.mem_filter.1 hj).2 x hx)
    exact (integral_mono_ae ((integrable_const _).sub hfint.integrableOn).norm
      (integrable_const _) hle).trans_eq (by simp [smul_eq_mul])
  exact hbound.trans_eq (by rw [← Finset.sum_mul, hSsum, one_mul])

/-- Integral formula for a finite weighted sum of product measures `(dirac (b j)).prod (μ j)`. -/
private lemma integral_finsetSum_dirac_prod {K : Set E} (hK : IsCompact K) {ι F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {S : Finset ι} {w : ι → ℝ}
    (hw : ∀ j ∈ S, 0 ≤ w j) (b : ι → K) (μ : ι → ProbabilityMeasure K) {φ : K × K → F}
    (hφ : Continuous φ) :
    ∫ p : K × K, φ p ∂(∑ j ∈ S, ENNReal.ofReal (w j) •
        ((Measure.dirac (b j)).prod (μ j : Measure K))) =
      ∑ j ∈ S, w j • ∫ y : K, φ (b j, y) ∂(μ j : Measure K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hcomp (j : ι) : Integrable φ ((Measure.dirac (b j)).prod (μ j : Measure K)) :=
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum_measure fun j _ ↦ (hcomp j).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw j hj),
    MeasureTheory.integral_prod φ (hcomp j), integral_dirac]

/-- Using convex order and affine majorants at the piece barycenters `b j`, the weighted average
of `∫ g d(μ j)` dominates `∫ g dτK`. -/
private lemma integral_le_sum_barycenter_measures {K : Set E} (hK : IsCompact K)
    {σK τK : ProbabilityMeasure K}
    (horder : ∀ ψ : E → ℝ, ConvexOn ℝ univ ψ → Continuous ψ →
      ∫ x : K, ψ x.val ∂(σK : Measure K) ≤ ∫ x : K, ψ x.val ∂(τK : Measure K))
    {m : ℕ} {B : Fin m → Set K} (hBm : ∀ j, MeasurableSet (B j))
    (hBdisj : Pairwise (Function.onFun Disjoint B)) (hBuniv : (⋃ j, B j) = univ)
    {b : Fin m → K}
    (hb : ∀ j, 0 < (σK : Measure K).real (B j) →
      (b j).val = ((σK : Measure K).real (B j))⁻¹ • ∫ y in B j, y.val ∂(σK : Measure K))
    (g : C(K, ℝ)) {μ : Fin m → ProbabilityMeasure K}
    (hμapprox : ∀ j, ∀ δ > 0, ∃ (ℓ : StrongDual ℝ E) (c : ℝ),
      (∀ y : K, g y ≤ ℓ y.val + c) ∧ ℓ (b j).val + c < ∫ y : K, g y ∂(μ j : Measure K) + δ) :
    let S := Finset.univ.filter fun j : Fin m ↦ 0 < (σK : Measure K).real (B j)
    ∫ y : K, g y ∂(τK : Measure K) ≤
      ∑ j ∈ S, (σK : Measure K).real (B j) * ∫ y : K, g y ∂(μ j : Measure K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  intro S
  have hSsum : ∑ j ∈ S, (σK : Measure K).real (B j) = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      exact le_antisymm hj measureReal_nonneg,
      ← measureReal_iUnion_fintype hBdisj hBm, hBuniv, probReal_univ]
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at hSsum
    exact zero_ne_one hSsum
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  choose ℓ c hℓge hℓlt using fun j ↦ hμapprox j δ hδ
  let φ : E → ℝ := fun z ↦ S.inf' hSne fun j ↦ ℓ j z + c j
  obtain ⟨hφcont, hnegφconv⟩ := continuous_and_convexOn_neg_inf' hSne ℓ c
  have h1 : ∫ y : K, g y ∂(τK : Measure K) ≤ ∫ y : K, φ y.val ∂(τK : Measure K) :=
    integral_mono
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hφcont.comp continuous_subtypeVal).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun y ↦ Finset.le_inf' hSne _ fun j _ ↦ hℓge j y
  have h2 : ∫ y : K, φ y.val ∂(τK : Measure K) ≤ ∫ x : K, φ x.val ∂(σK : Measure K) := by
    have hord := horder (fun z ↦ -φ z) hnegφconv hφcont.neg
    simp only [integral_neg] at hord
    linarith
  have h3 : ∫ x : K, φ x.val ∂(σK : Measure K) ≤
      ∑ j ∈ S, (σK : Measure K).real (B j) * φ (b j).val :=
    integral_le_sum_piece_barycenters hK hBm hBdisj hBuniv hb hφcont hnegφconv
  have h4 : ∑ j ∈ S, (σK : Measure K).real (B j) * φ (b j).val ≤
      (∑ j ∈ S, (σK : Measure K).real (B j) * ∫ y : K, g y ∂(μ j : Measure K)) + δ := by
    refine (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
      ((Finset.inf'_le (f := fun k ↦ ℓ k (b j).val + c k) hj).trans (hℓlt j).le)
      measureReal_nonneg).trans_eq ?_
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hSsum, one_mul]
  linarith

/-- Given a tolerance `r > 0`, there is a martingale coupling `π` on `K × K` whose first marginal
is within `2 * r` of `σK` in the transport sense and whose second marginal integrates `g` to at
least `∫ g dτK`. -/
private lemma exists_approx_martingale_coupling {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    {σK τK : ProbabilityMeasure K}
    (horder : ∀ ψ : E → ℝ, ConvexOn ℝ univ ψ → Continuous ψ →
      ∫ x : K, ψ x.val ∂(σK : Measure K) ≤ ∫ x : K, ψ x.val ∂(τK : Measure K))
    (g : C(K, ℝ)) {r : ℝ} (hr : 0 < r) :
    ∃ π : ProbabilityMeasure (K × K),
      (∀ f : C(K, ℝ), ∫ p : K × K, f p.1 • (p.2.val - p.1.val) ∂(π : Measure (K × K)) = 0) ∧
      ∫ y : K, g y ∂(τK : Measure K) ≤ ∫ p : K × K, g p.2 ∂(π : Measure (K × K)) ∧
      ∀ f : C(K, ℝ), ∀ ε : ℝ,
        (∀ x y : K, dist x y ≤ 2 * r → |f x - f y| ≤ ε) →
        |∫ p : K × K, f p.1 ∂(π : Measure (K × K)) - ∫ x : K, f x ∂(σK : Measure K)| ≤ ε := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : Nonempty K := nonempty_of_isProbabilityMeasure (σK : Measure K)
  obtain ⟨x₀⟩ := ‹Nonempty K›
  obtain ⟨m, B, hBm, hBdisj, hBuniv, hBdiam⟩ := exists_disjoint_measurable_cover hK hr
  let S : Finset (Fin m) := Finset.univ.filter fun j ↦ 0 < (σK : Measure K).real (B j)
  have hSsum : ∑ j ∈ S, (σK : Measure K).real (B j) = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      exact le_antisymm hj measureReal_nonneg,
      ← measureReal_iUnion_fintype hBdisj hBm, hBuniv, probReal_univ]
  let b : Fin m → K := fun j ↦
    if hj : 0 < (σK : Measure K).real (B j) then
      ⟨((σK : Measure K).real (B j))⁻¹ • ∫ y in B j, y.val ∂(σK : Measure K),
        (piece_barycenter_mem_and_dist_le hK hKc (hBm j) hj (hBdiam j)).1⟩
    else x₀
  choose μ hμbar hμapprox using fun j ↦ exists_prob_barycenter_and_affine_approx hK g (b j)
  let πm : Measure (K × K) :=
    ∑ j ∈ S, ENNReal.ofReal ((σK : Measure K).real (B j)) •
      ((Measure.dirac (b j)).prod (μ j : Measure K))
  have hπprob : IsProbabilityMeasure πm := ⟨by
    simp only [πm, _root_.sum_apply, smul_apply, ← Set.univ_prod_univ, Measure.prod_prod,
      measure_univ, mul_one, smul_eq_mul]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ measureReal_nonneg), hSsum, ENNReal.ofReal_one]⟩
  refine ⟨⟨πm, hπprob⟩, fun f ↦ ?_, ?_, fun f ε hf ↦ ?_⟩
  · rw [ProbabilityMeasure.coe_mk, integral_finsetSum_dirac_prod hK (fun _ _ ↦ measureReal_nonneg)
      b μ (by fun_prop)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hint_y : Integrable (fun y : K ↦ y.val) (μ j : Measure K) :=
      continuous_subtypeVal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    dsimp only
    rw [integral_smul, integral_sub hint_y (integrable_const _), integral_const, probReal_univ,
      one_smul, hμbar j, sub_self, smul_zero, smul_zero]
  · rw [ProbabilityMeasure.coe_mk, integral_finsetSum_dirac_prod hK (fun _ _ ↦ measureReal_nonneg)
      b μ (by fun_prop : Continuous fun p : K × K ↦ g p.2)]
    simp only [smul_eq_mul]
    exact integral_le_sum_barycenter_measures hK horder hBm hBdisj hBuniv
      (fun j hj ↦ by dsimp only [b]; rw [dite_eq_left hj]) g hμapprox
  · rw [ProbabilityMeasure.coe_mk, integral_finsetSum_dirac_prod hK (fun _ _ ↦ measureReal_nonneg)
      b μ (by fun_prop : Continuous fun p : K × K ↦ f p.1)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact abs_sum_piece_sub_integral_le hK hBm hBdisj hBuniv
      (fun j hj x hx ↦ by
        have hbj : b j = ⟨((σK : Measure K).real (B j))⁻¹ • ∫ y in B j, y.val ∂(σK : Measure K),
            (piece_barycenter_mem_and_dist_le hK hKc (hBm j) hj (hBdiam j)).1⟩ := dite_eq_left hj
        rw [hbj, Subtype.dist_eq, dist_eq_norm]
        exact (piece_barycenter_mem_and_dist_le hK hKc (hBm j) hj (hBdiam j)).2 x hx) f hf

/-- The set of martingale couplings on `K × K` with first marginal `σK` is compact and convex. -/
private lemma isCompact_and_convex_martingaleCouplings {K : Set E} (hK : IsCompact K)
    (σK : ProbabilityMeasure K) :
    let M : Set (ProbabilityMeasure (K × K)) :=
      {π | π.map Prod.fst = σK ∧
        ∀ f : C(K, ℝ), ∫ p : K × K, f p.1 • (p.2.val - p.1.val) ∂(π : Measure (K × K)) = 0}
    IsCompact M ∧ Convex ℝ≥0∞ (((↑) : ProbabilityMeasure (K × K) → Measure (K × K)) '' M) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  intro M
  refine ⟨?_, ?_⟩
  · have hMclosed : IsClosed M := by
      have hMeq : M = {π : ProbabilityMeasure (K × K) | π.map Prod.fst = σK} ∩
          {π | ∀ f : C(K, ℝ),
            ∫ p : K × K, f p.1 • (p.2.val - p.1.val) ∂(π : Measure (K × K)) = 0} := ofPred_and
      rw [hMeq]
      refine (isClosed_eq (ProbabilityMeasure.continuous_map
        (continuous_fst : Continuous (Prod.fst : K × K → K))) continuous_const).inter ?_
      simp only [ofPred_forall]
      exact isClosed_iInter fun f ↦ isClosed_eq
        (ProbabilityMeasure.continuous_integral_of_continuous_of_compactSpace
          (f := fun p : K × K ↦ f p.1 • (p.2.val - p.1.val)) (by fun_prop))
        continuous_const
    exact hMclosed.isCompact
  · rintro _ ⟨π₁, h₁, rfl⟩ _ ⟨π₂, h₂, rfl⟩ a b _ _ hab
    have ha : a ≠ ∞ := (ENNReal.add_ne_top.1 (hab ▸ ENNReal.one_ne_top)).1
    have hb : b ≠ ∞ := (ENNReal.add_ne_top.1 (hab ▸ ENNReal.one_ne_top)).2
    refine ⟨ProbabilityMeasure.convexComb hab π₁ π₂, ⟨?_, fun f ↦ ?_⟩,
      ProbabilityMeasure.toMeasure_convexComb hab π₁ π₂⟩
    · rw [ProbabilityMeasure.map_convexComb continuous_fst.measurable, h₁.1, h₂.1,
        ProbabilityMeasure.convexComb_self]
    · have hcont : Continuous fun p : K × K ↦ f p.1 • (p.2.val - p.1.val) := by fun_prop
      have hint (π : ProbabilityMeasure (K × K)) :
          Integrable (fun p : K × K ↦ f p.1 • (p.2.val - p.1.val)) (π : Measure (K × K)) :=
        hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [ProbabilityMeasure.toMeasure_convexComb,
        integral_add_measure ((hint π₁).smul_measure ha) ((hint π₂).smul_measure hb),
        integral_smul_measure, integral_smul_measure, h₁.2 f, h₂.2 f, smul_zero, smul_zero,
        add_zero]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A sequence of couplings on `K × K` whose first-marginal integrals of any `f : C(K, ℝ)` are
bounded by the modulus of continuity of `f` at scale `2 / (n + 1)` has first-marginal integrals
converging to those of `σK`. -/
private lemma tendsto_integral_fst_of_modulus {K : Set E} (hK : IsCompact K)
    {σK : ProbabilityMeasure K} {πs : ℕ → ProbabilityMeasure (K × K)}
    (hclose : ∀ n : ℕ, ∀ f : C(K, ℝ), ∀ ε : ℝ,
      (∀ x y : K, dist x y ≤ 2 * (1 / (n + 1 : ℝ)) → |f x - f y| ≤ ε) →
      |∫ p : K × K, f p.1 ∂(πs n : Measure (K × K)) - ∫ x : K, f x ∂(σK : Measure K)| ≤ ε)
    (f : K →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ p : K × K, f p.1 ∂(πs n : Measure (K × K)))
      atTop (𝓝 (∫ x : K, f x ∂(σK : Measure K))) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.dist_eq]
  refine (hclose n f.toContinuousMap (ε / 2) fun x y hxy ↦ ?_).trans_lt (half_lt_self hε)
  have hlt : dist x y < δ := hxy.trans_lt (by
    have hpos : (0 : ℝ) < n + 1 := by positivity
    have h1 : (2 / δ : ℝ) < n + 1 := hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n))
    rw [div_lt_iff₀ hδ] at h1
    rw [mul_one_div, div_lt_iff₀ hpos]
    linarith)
  exact (huc hlt).le

/-- On a compact convex set `K`, for any continuous `g : C(K, ℝ)` there is a martingale coupling
with first marginal `σK` whose second marginal integrates `g` to at least `∫ g dτK`. -/
private lemma exists_martingale_coupling_integral_ge {K : Set E} (hK : IsCompact K)
    (hKc : Convex ℝ K) {σK τK : ProbabilityMeasure K}
    (horder : ∀ ψ : E → ℝ, ConvexOn ℝ univ ψ → Continuous ψ →
      ∫ x : K, ψ x.val ∂(σK : Measure K) ≤ ∫ x : K, ψ x.val ∂(τK : Measure K))
    (g : C(K, ℝ)) :
    ∃ π : ProbabilityMeasure (K × K),
      π.map Prod.fst = σK ∧
      (∀ f : C(K, ℝ), ∫ p : K × K, f p.1 • (p.2.val - p.1.val) ∂(π : Measure (K × K)) = 0) ∧
      ∫ y : K, g y ∂(τK : Measure K) ≤
        ∫ y : K, g y ∂((π.map Prod.snd : ProbabilityMeasure K) : Measure K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  choose πs hmart hge hclose using fun n : ℕ ↦
    exists_approx_martingale_coupling hK hKc horder g (r := 1 / (n + 1 : ℝ)) (by positivity)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨π, -, hlim⟩ := (isCompact_univ (X := ProbabilityMeasure (K × K))).ultrafilter_le_nhds'
    (U.map πs) Filter.univ_mem
  have hlim : Tendsto πs (U : Filter ℕ) (𝓝 π) := by
    rw [Ultrafilter.coe_map] at hlim
    exact hlim
  have hπfst : π.map Prod.fst = σK := by
    refine ProbabilityMeasure.toMeasure_injective <|
      ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    have h1 : Tendsto (fun n ↦ ∫ p : K × K, f p.1 ∂(πs n : Measure (K × K)))
        (U : Filter ℕ) (𝓝 (∫ p : K × K, f p.1 ∂(π : Measure (K × K)))) :=
      (ProbabilityMeasure.continuous_integral_of_compactSpace
        (f.toContinuousMap.comp ContinuousMap.fst)).continuousAt.tendsto.comp hlim
    have h2 := (tendsto_integral_fst_of_modulus hK hclose f).mono_left (Ultrafilter.of_le atTop)
    rw [ProbabilityMeasure.toMeasure_map, integral_map continuous_fst.aemeasurable
      f.continuous.aestronglyMeasurable]
    exact tendsto_nhds_unique h1 h2
  have hπmart (f : C(K, ℝ)) :
      ∫ p : K × K, f p.1 • (p.2.val - p.1.val) ∂(π : Measure (K × K)) = 0 := by
    have hlim' := (ProbabilityMeasure.continuous_integral_of_continuous_of_compactSpace
      (f := fun p : K × K ↦ f p.1 • (p.2.val - p.1.val)) (by fun_prop)).continuousAt.tendsto.comp
        hlim
    simp only [Function.comp_def, hmart] at hlim'
    exact tendsto_nhds_unique hlim' tendsto_const_nhds
  refine ⟨π, hπfst, hπmart, ?_⟩
  have hlim_g : Tendsto (fun n ↦ ∫ p : K × K, g p.2 ∂(πs n : Measure (K × K)))
      (U : Filter ℕ) (𝓝 (∫ p : K × K, g p.2 ∂(π : Measure (K × K)))) :=
    (ProbabilityMeasure.continuous_integral_of_compactSpace
      (g.comp ContinuousMap.snd)).continuousAt.tendsto.comp hlim
  rw [ProbabilityMeasure.toMeasure_map, integral_map continuous_snd.aemeasurable
    g.continuous.aestronglyMeasurable]
  exact ge_of_tendsto hlim_g (.of_forall hge)

/-- On a compact convex set `K`, probability measures `σK` and `τK` ordered in the convex order
admit a martingale coupling on `K × K`. -/
private lemma exists_martingale_coupling_on_compact {K : Set E} (hK : IsCompact K)
    (hKc : Convex ℝ K) {σK τK : ProbabilityMeasure K}
    (horder : ∀ ψ : E → ℝ, ConvexOn ℝ univ ψ → Continuous ψ →
      ∫ x : K, ψ x.val ∂(σK : Measure K) ≤ ∫ x : K, ψ x.val ∂(τK : Measure K)) :
    ∃ π : ProbabilityMeasure (K × K),
      π.map Prod.fst = σK ∧
      π.map Prod.snd = τK ∧
      ∀ f : C(K, ℝ), ∫ p : K × K, f p.1 • (p.2.val - p.1.val) ∂(π : Measure (K × K)) = 0 := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  set M : Set (ProbabilityMeasure (K × K)) :=
    {π | π.map Prod.fst = σK ∧
      ∀ f : C(K, ℝ), ∫ p : K × K, f p.1 • (p.2.val - p.1.val) ∂(π : Measure (K × K)) = 0}
  obtain ⟨hMcomp, hMconv⟩ := isCompact_and_convex_martingaleCouplings hK σK
  set ℰ : Set (ProbabilityMeasure K) :=
    (fun π : ProbabilityMeasure (K × K) ↦ π.map Prod.snd) '' M
  have hℰcomp : IsCompact ℰ := hMcomp.image (ProbabilityMeasure.continuous_map continuous_snd)
  have hℰconv : Convex ℝ≥0∞ (((↑) : ProbabilityMeasure K → Measure K) '' ℰ) := by
    rintro _ ⟨_, ⟨π₁, h₁, rfl⟩, rfl⟩ _ ⟨_, ⟨π₂, h₂, rfl⟩, rfl⟩ a b ha hb hab
    obtain ⟨π, hπM, hπeq⟩ := hMconv (mem_image_of_mem _ h₁) (mem_image_of_mem _ h₂) ha hb hab
    refine ⟨π.map Prod.snd, mem_image_of_mem _ hπM, ?_⟩
    simp only [ProbabilityMeasure.toMeasure_map, hπeq,
      Measure.map_add _ _ continuous_snd.measurable,
      Measure.map_smul _ continuous_snd.measurable.aemeasurable]
  suffices hmem : τK ∈ ℰ by
    obtain ⟨π, ⟨hfst, hmart⟩, hsnd⟩ := hmem
    exact ⟨π, hfst, hsnd, hmart⟩
  refine TauCeti.mem_of_forall_exists_integral_le hℰcomp hℰconv fun g ↦ ?_
  obtain ⟨π, hfst, hmart, hge⟩ := exists_martingale_coupling_integral_ge hK hKc horder g
  exact ⟨π.map Prod.snd, ⟨π, ⟨hfst, hmart⟩, rfl⟩, hge⟩

/-! ### Disintegration into a dilation kernel -/

/-- Almost every fibre of the conditional kernel of a martingale coupling on `K × K` has barycenter
at its base point. -/
private lemma ae_barycenter_condKernel_of_martingale {K : Set E} (hK : IsCompact K)
    [Nonempty K] [StandardBorelSpace K]
    {σK : ProbabilityMeasure K} {π : ProbabilityMeasure (K × K)}
    (hfst : π.map Prod.fst = σK)
    (hmart : ∀ f : C(K, ℝ),
      ∫ p : K × K, f p.1 • (p.2.val - p.1.val) ∂(π : Measure (K × K)) = 0) :
    ∀ᵐ x ∂(σK : Measure K), ∫ y : K, y.val ∂(π : Measure (K × K)).condKernel x = x.val := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hπfst : (π : Measure (K × K)).fst = σK := by
    simpa [Measure.fst, ProbabilityMeasure.toMeasure_map] using congrArg Subtype.val hfst
  set κ : Kernel K K := (π : Measure (K × K)).condKernel
  have hdis : (σK : Measure K) ⊗ₘ κ = (π : Measure (K × K)) := by
    rw [← hπfst, Measure.disintegrate]
  let h : K → E := fun x ↦ (∫ y : K, y.val ∂κ x) - x.val
  have hint_p : Integrable (fun p : K × K ↦ p.2.val - p.1.val) ((σK : Measure K) ⊗ₘ κ) :=
    (by fun_prop : Continuous fun p : K × K ↦ p.2.val - p.1.val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hh_int : Integrable h (σK : Measure K) := by
    have h1 : Integrable (fun x : K ↦ ∫ y : K, (y.val - x.val) ∂κ x) (σK : Measure K) := by
      have hcomp := hint_p.integral_compProd (κ := Kernel.const Unit (σK : Measure K))
        (η := Kernel.prodMkLeft Unit κ)
      simpa [Measure.compProd] using hcomp
    refine h1.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [h]
    rw [integral_sub (continuous_subtypeVal.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _), integral_const,
      probReal_univ, one_smul]
  have hzero : h =ᵐ[(σK : Measure K)] 0 := by
    refine hh_int.ae_eq_zero_of_forall_integral_smul_eq_zero fun φ ↦ ?_
    have hcont_f : Continuous fun p : K × K ↦ φ p.1 • (p.2.val - p.1.val) := by fun_prop
    have hint_f : Integrable (fun p : K × K ↦ φ p.1 • (p.2.val - p.1.val))
        ((σK : Measure K) ⊗ₘ κ) :=
      hcont_f.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have heq : ∫ p : K × K, φ p.1 • (p.2.val - p.1.val) ∂((σK : Measure K) ⊗ₘ κ) = 0 := by
      simpa only [hdis, BoundedContinuousFunction.coe_toContinuousMap] using hmart φ.toContinuousMap
    rw [Measure.integral_compProd hint_f] at heq
    rw [← heq]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [h]
    rw [integral_smul, integral_sub (continuous_subtypeVal.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _), integral_const,
      probReal_univ, one_smul]
  exact hzero.mono fun x hx ↦ sub_eq_zero.1 hx

/-- Disintegrating a martingale coupling on `K × K` yields a Markov kernel `D : Kernel E E` with
`τ = D ∘ₘ σ` and `∫ x, x ∂D s = s` for `σ`-almost every `s`. -/
private lemma exists_dilation_of_martingale_coupling {K : Set E} (hK : IsCompact K)
    {σ τ : Measure E} (hσ : σ Kᶜ = 0)
    {σK τK : ProbabilityMeasure K}
    (hσK : (σK : Measure K).map Subtype.val = σ) (hτK : (τK : Measure K).map Subtype.val = τ)
    {π : ProbabilityMeasure (K × K)}
    (hfst : π.map Prod.fst = σK) (hsnd : π.map Prod.snd = τK)
    (hmart : ∀ f : C(K, ℝ),
      ∫ p : K × K, f p.1 • (p.2.val - p.1.val) ∂(π : Measure (K × K)) = 0) :
    ∃ D : Kernel E E, IsMarkovKernel D ∧ τ = D ∘ₘ σ ∧ ∀ᵐ s ∂σ, ∫ x, x ∂D s = s := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : Nonempty K := nonempty_of_isProbabilityMeasure (σK : Measure K)
  have : PolishSpace K := hK.isClosed.polishSpace
  obtain ⟨x₀⟩ := ‹Nonempty K›
  have hπfst : (π : Measure (K × K)).fst = σK := by
    simpa [Measure.fst, ProbabilityMeasure.toMeasure_map] using congrArg Subtype.val hfst
  have hπsnd : (π : Measure (K × K)).snd = τK := by
    simpa [Measure.snd, ProbabilityMeasure.toMeasure_map] using congrArg Subtype.val hsnd
  set κ : Kernel K K := (π : Measure (K × K)).condKernel
  have hdis : (σK : Measure K) ⊗ₘ κ = (π : Measure (K × K)) := by
    rw [← hπfst, Measure.disintegrate]
  have hbar_K : ∀ᵐ x ∂(σK : Measure K), ∫ y : K, y.val ∂κ x = x.val :=
    ae_barycenter_condKernel_of_martingale hK hfst hmart
  let r : E → K := fun s ↦
    ⟨if s ∈ K then s else x₀.val, by split_ifs with hs; exacts [hs, x₀.property]⟩
  have hr : Measurable r :=
    (measurable_id.ite hK.isClosed.measurableSet measurable_const).subtype_mk
  let D : Kernel E E := (κ.map Subtype.val).comap r hr
  have hDmarkov : IsMarkovKernel D := ⟨fun s ↦ ⟨by
    simp only [D, Kernel.comap_apply, Kernel.map_apply _ continuous_subtypeVal.measurable]
    rw [Measure.map_apply continuous_subtypeVal.measurable MeasurableSet.univ, preimage_univ,
      measure_univ]⟩⟩
  have hr_map : σ.map r = σK := by
    rw [← hσK, Measure.map_map hr continuous_subtypeVal.measurable]
    exact (Measure.map_congr (ae_of_all _ fun x : K ↦ Subtype.ext (by simp [r, x.property]))).trans
      Measure.map_id
  refine ⟨D, hDmarkov, ?_, ?_⟩
  · have hDcomp : D ∘ₘ σ = ((κ ∘ₘ (σK : Measure K)).map Subtype.val) := by
      dsimp only [D]
      rw [← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
        Measure.deterministic_comp_eq_map hr, hr_map,
        Measure.map_comp (σK : Measure K) κ continuous_subtypeVal.measurable]
    rw [hDcomp, ← Measure.snd_compProd, hdis, hπsnd, hτK]
  · have hbar_E : ∀ᵐ s ∂σ, s ∈ K ∧ ∫ y : K, y.val ∂κ (r s) = (r s).val :=
      (ae_iff.2 hσ).and (ae_of_ae_map hr.aemeasurable (hr_map.symm ▸ hbar_K))
    refine hbar_E.mono fun s ⟨hsK, hbars⟩ ↦ ?_
    simp only [D, Kernel.comap_apply, Kernel.map_apply _ continuous_subtypeVal.measurable]
    rw [integral_map (f := fun x : E ↦ x) continuous_subtypeVal.aemeasurable
      aestronglyMeasurable_id, hbars]
    simp [r, hsK]

/-! ### Strassen's dilation theorem -/

/-- **Strassen's dilation theorem.** Let `σ` and `τ` be Borel probability measures on a
finite-dimensional real normed space `E`, with `τ` carried by a compact set `K`. If
`∫ ψ dσ ≤ ∫ ψ dτ` for every continuous convex `ψ : E → ℝ`, then there exists a Markov kernel
`D : Kernel E E` with `τ = D ∘ₘ σ` whose fibres have barycenter at their base point,
`∫ x, x ∂D s = s` for `σ`-almost every `s`. -/
theorem exists_dilation_of_convexOrder {K : Set E} (hK : IsCompact K) {σ τ : Measure E}
    [IsProbabilityMeasure σ] [IsProbabilityMeasure τ] (hτ : τ Kᶜ = 0)
    (horder : ∀ ψ : E → ℝ, ConvexOn ℝ univ ψ → Continuous ψ →
      ∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂τ) :
    ∃ D : Kernel E E, IsMarkovKernel D ∧ τ = D ∘ₘ σ ∧ ∀ᵐ s ∂σ, ∫ x, x ∂D s = s := by
  set C : Set E := convexHull ℝ K
  have hCcomp : IsCompact C := hK.convexHull
  have hCconv : Convex ℝ C := convex_convexHull ℝ K
  have hτC : τ Cᶜ = 0 := measure_mono_null (compl_subset_compl.2 (subset_convexHull ℝ K)) hτ
  have hσC : σ Cᶜ = 0 := measure_convexHull_compl_eq_zero_of_convexOrder hK hτ horder
  have hCmeas : MeasurableSet C := hCcomp.isClosed.measurableSet
  let σC : Measure C := σ.comap Subtype.val
  let τC : Measure C := τ.comap Subtype.val
  have hσC_map : σC.map Subtype.val = σ := by
    rw [map_comap_subtypeVal hCmeas, Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hσC)]
  have hτC_map : τC.map Subtype.val = τ := by
    rw [map_comap_subtypeVal hCmeas, Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hτC)]
  have hσCprob : IsProbabilityMeasure σC :=
    ⟨by rw [← preimage_univ (f := Subtype.val),
      ← Measure.map_apply continuous_subtypeVal.measurable MeasurableSet.univ, hσC_map,
      measure_univ]⟩
  have hτCprob : IsProbabilityMeasure τC :=
    ⟨by rw [← preimage_univ (f := Subtype.val),
      ← Measure.map_apply continuous_subtypeVal.measurable MeasurableSet.univ, hτC_map,
      measure_univ]⟩
  have horderC : ∀ ψ : E → ℝ, ConvexOn ℝ univ ψ → Continuous ψ →
      ∫ x : C, ψ x.val ∂σC ≤ ∫ x : C, ψ x.val ∂τC := fun ψ hψ hψc ↦ by
    rw [← integral_map continuous_subtypeVal.aemeasurable hψc.aestronglyMeasurable,
      ← integral_map continuous_subtypeVal.aemeasurable hψc.aestronglyMeasurable,
      hσC_map, hτC_map]
    exact horder ψ hψ hψc
  obtain ⟨π, hfst, hsnd, hmart⟩ :=
    exists_martingale_coupling_on_compact hCcomp hCconv (σK := ⟨σC, hσCprob⟩) (τK := ⟨τC, hτCprob⟩)
      horderC
  exact exists_dilation_of_martingale_coupling hCcomp hσC
    (σK := ⟨σC, hσCprob⟩) (τK := ⟨τC, hτCprob⟩) hσC_map hτC_map hfst hsnd hmart

/-- **Jensen's inequality for dilations.** Let `D : Kernel E E` be a Markov kernel with
`τ = D ∘ₘ σ` and `∫ x, x ∂D s = s` for `σ`-almost every `s`. If `τ` is carried by a compact convex
set `K`, then `∫ ψ dσ ≤ ∫ ψ dτ` for every function `ψ : E → ℝ` that is convex and continuous on
`K`. -/
theorem integral_le_of_dilation {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    {σ τ : Measure E} [IsProbabilityMeasure σ] (hτ : τ Kᶜ = 0)
    {D : Kernel E E} [IsMarkovKernel D] (hcomp : τ = D ∘ₘ σ)
    (hbar : ∀ᵐ s ∂σ, ∫ x, x ∂D s = s) {ψ : E → ℝ} (hψ : ConvexOn ℝ K ψ)
    (hψc : ContinuousOn ψ K) :
    ∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂τ := by
  have : IsProbabilityMeasure τ := hcomp ▸ inferInstance
  have hDK : ∀ᵐ s ∂σ, ∀ᵐ x ∂D s, x ∈ K :=
    Measure.ae_ae_of_ae_comp (hcomp ▸ ae_iff.2 hτ)
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn hψc.norm).isBounded.subset_closedBall 0
  have hψτ : Integrable ψ τ := by
    have haesm : AEStronglyMeasurable ψ τ := by
      rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hτ)]
      exact hψc.aestronglyMeasurable hKmeas
    exact Integrable.of_bound haesm C
      ((ae_iff.2 hτ).mono fun x hx ↦ by simpa using hC (mem_image_of_mem _ hx))
  have hψD : ∀ᵐ s ∂σ, Integrable ψ (D s) :=
    Measure.ae_integrable_of_integrable_comp (hcomp ▸ hψτ)
  have hidD : ∀ᵐ s ∂σ, Integrable id (D s) := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    exact hDK.mono fun s hs ↦ Integrable.of_bound aestronglyMeasurable_id R
      (hs.mono fun x hx ↦ by simpa using hR hx)
  have hσK : ∀ᵐ s ∂σ, s ∈ K :=
    (hDK.and (hidD.and hbar)).mono fun s ⟨hsK, hsid, hsbar⟩ ↦
      hsbar ▸ hKc.integral_mem hK.isClosed hsK hsid
  have hψσ : Integrable ψ σ := by
    have haesm : AEStronglyMeasurable ψ σ := by
      rw [← Measure.restrict_eq_self_of_ae_mem hσK]
      exact hψc.aestronglyMeasurable hKmeas
    exact Integrable.of_bound haesm C
      (hσK.mono fun s hs ↦ by simpa using hC (mem_image_of_mem _ hs))
  have hψcomp : Integrable ψ ((D ∘ₖ Kernel.const Unit σ) ()) := by
    have h1 : Integrable ψ (D ∘ₘ σ) := hcomp ▸ hψτ
    rwa [Measure.comp_eq_comp_const_apply] at h1
  have hcomp_int : ∫ x, ψ x ∂τ = ∫ s, ∫ x, ψ x ∂D s ∂σ := by
    rw [hcomp, Measure.comp_eq_comp_const_apply, Kernel.integral_comp hψcomp, Kernel.const_apply]
  rw [hcomp_int]
  refine integral_mono_ae hψσ (by simpa only [Kernel.const_apply] using hψcomp.integral_comp) ?_
  filter_upwards [hDK, hidD, hψD, hbar] with s hsK hsid hsψ hsbar
  calc
    ψ s = ψ (∫ x, x ∂D s) := congrArg ψ hsbar.symm
    _ ≤ ∫ x, ψ x ∂D s := hψ.map_integral_le hψc hK.isClosed hsK hsid hsψ

/-- **Strassen's theorem, characterization by global convex functions.** For probability measures
`σ` and `τ` on a finite-dimensional real normed space `E` with `τ` carried by a compact set `K`,
`σ` lies below `τ` in the convex order if and only if `τ = D ∘ₘ σ` for a Markov kernel `D` whose
fibres have barycenter at their base point. -/
theorem forall_integral_le_iff_exists_dilation {K : Set E} (hK : IsCompact K) {σ τ : Measure E}
    [IsProbabilityMeasure σ] [IsProbabilityMeasure τ] (hτ : τ Kᶜ = 0) :
    (∀ ψ : E → ℝ, ConvexOn ℝ univ ψ → Continuous ψ → ∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂τ) ↔
      ∃ D : Kernel E E, IsMarkovKernel D ∧ τ = D ∘ₘ σ ∧ ∀ᵐ s ∂σ, ∫ x, x ∂D s = s := by
  refine ⟨exists_dilation_of_convexOrder hK hτ, ?_⟩
  rintro ⟨D, hD, hcomp, hbar⟩ ψ hψ hψc
  exact integral_le_of_dilation hK.convexHull (convex_convexHull ℝ K)
    (measure_mono_null (compl_subset_compl.2 (subset_convexHull ℝ K)) hτ) hcomp hbar
    (hψ.subset (subset_univ _) (convex_convexHull ℝ K)) hψc.continuousOn

/-- **Strassen's theorem, characterization on a compact convex carrier.** For probability measures
`σ` and `τ` on a finite-dimensional real normed space `E` with `τ` carried by a compact convex set
`K`, `∫ ψ dσ ≤ ∫ ψ dτ` for every convex function continuous on `K` if and only if `τ = D ∘ₘ σ` for
a Markov kernel `D` whose fibres have barycenter at their base point. -/
theorem forall_integral_le_of_convexOn_iff_exists_dilation {K : Set E} (hK : IsCompact K)
    (hKc : Convex ℝ K) {σ τ : Measure E} [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
    (hτ : τ Kᶜ = 0) :
    (∀ ψ : E → ℝ, ConvexOn ℝ K ψ → ContinuousOn ψ K → ∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂τ) ↔
      ∃ D : Kernel E E, IsMarkovKernel D ∧ τ = D ∘ₘ σ ∧ ∀ᵐ s ∂σ, ∫ x, x ∂D s = s := by
  refine ⟨fun h ↦ exists_dilation_of_convexOrder hK hτ fun ψ hψ hψc ↦
    h ψ (hψ.subset (subset_univ K) hKc) hψc.continuousOn, ?_⟩
  rintro ⟨D, hD, hcomp, hbar⟩ ψ hψ hψc
  exact integral_le_of_dilation hK hKc hτ hcomp hbar hψ hψc

end FiniteDim

section Real

/-- **Strassen's dilation theorem on `ℝ`.** Two compactly supported probability measures on `ℝ` in
the convex order `TauCeti.ConvexOrderLE` are linked by a Markov kernel whose fibres have
barycenter at their base point. -/
theorem ConvexOrderLE.exists_dilation {K : Set ℝ} (hK : IsCompact K) {σ τ : Measure ℝ}
    [IsProbabilityMeasure σ] [IsProbabilityMeasure τ] (hτ : τ Kᶜ = 0) (h : ConvexOrderLE σ τ) :
    ∃ D : Kernel ℝ ℝ, IsMarkovKernel D ∧ τ = D ∘ₘ σ ∧ ∀ᵐ s ∂σ, ∫ x, x ∂D s = s := by
  refine exists_dilation_of_convexOrder hK hτ fun ψ hψ hψc ↦ ?_
  have hψτ : Integrable ψ τ := by
    obtain ⟨C, hC⟩ := (hK.image hψc.norm).isBounded.subset_closedBall 0
    exact Integrable.of_bound hψc.aestronglyMeasurable C
      ((ae_iff.2 hτ).mono fun x hx ↦ by simpa using hC (mem_image_of_mem _ hx))
  exact (h.integrable_and_integral_le hψ hψτ).2

/-- **Characterization of the convex order on `ℝ` by dilations.** For probability measures `σ` and
`τ` on `ℝ` with `τ` carried by a compact set `K`, `σ ≤cx τ` if and only if `τ = D ∘ₘ σ` for a
Markov kernel `D` whose fibres have barycenter at their base point. -/
theorem convexOrderLE_iff_exists_dilation {K : Set ℝ} (hK : IsCompact K) {σ τ : Measure ℝ}
    [IsProbabilityMeasure σ] [IsProbabilityMeasure τ] (hτ : τ Kᶜ = 0) :
    ConvexOrderLE σ τ ↔
      ∃ D : Kernel ℝ ℝ, IsMarkovKernel D ∧ τ = D ∘ₘ σ ∧ ∀ᵐ s ∂σ, ∫ x, x ∂D s = s := by
  refine ⟨fun h ↦ h.exists_dilation hK hτ, ?_⟩
  rintro ⟨D, hD, hcomp, hbar⟩
  have hCcomp : IsCompact (convexHull ℝ K) := hK.convexHull
  have hτC : τ (convexHull ℝ K)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (subset_convexHull ℝ K)) hτ
  have hord := (forall_integral_le_iff_exists_dilation hK hτ).2 ⟨D, hD, hcomp, hbar⟩
  have hσC : σ (convexHull ℝ K)ᶜ = 0 :=
    measure_convexHull_compl_eq_zero_of_convexOrder hK hτ hord
  obtain ⟨R, hR⟩ := hCcomp.isBounded.subset_closedBall 0
  have hidσ : Integrable id σ := Integrable.of_bound aestronglyMeasurable_id R
    ((ae_iff.2 hσC).mono fun x hx ↦ by simpa using hR hx)
  have hidτ : Integrable id τ := Integrable.of_bound aestronglyMeasurable_id R
    ((ae_iff.2 hτC).mono fun x hx ↦ by simpa using hR hx)
  exact convexOrderLE_def.2 ⟨hidσ, hidτ, fun ψ hψ _ _ ↦
    hord ψ hψ (continuousOn_univ.1 (hψ.continuousOn isOpen_univ))⟩

end Real

end TauCeti
