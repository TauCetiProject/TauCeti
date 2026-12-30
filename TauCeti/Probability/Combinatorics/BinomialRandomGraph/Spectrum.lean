/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.Maps
public import TauCeti.Probability.Distributions.Semicircle.LocationScale
import Mathlib.MeasureTheory.Integral.Indicator
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.SpectralMeasure.ExtremeEigenvalues
import TauCeti.Analysis.Matrix.SpectralMeasure.Scaling
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.ConstantShift
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import TauCeti.Probability.RandomMatrix.Wigner.Centering.SpectralMeasure
import TauCeti.Probability.RandomMatrix.Wigner.Edge.Limit
import TauCeti.Probability.RandomMatrix.Wigner.SemicircleLaw

/-!
# The adjacency spectrum of the binomial random graph

Fix an edge probability `p` and let `A` be the adjacency matrix of the binomial random graph
`G(n, p)`. Its largest eigenvalue is `p * n` to first order, all other eigenvalues have absolute
value at most about `2 * √(p * (1 - p) * n)`, and the empirical distribution of the eigenvalues
of `A / √n` approaches the semicircle law of variance `p * (1 - p)`.

The graphs `G(n, p)` are realized together as the initial windows `G.restrictFin n` of the
binomial random graph `G` on `ℕ`, whose edge indicators form one infinite array of independent
Bernoulli variables. The adjacency matrices of the windows, divided by `√n`, are the Wigner
matrices of this array with zero diagonal. The edge limits and the semicircle law for Wigner
matrices, applied to the centred indicators, give almost sure limits along the windows. The mean
`p` of the indicators contributes a matrix that is constant off the diagonal: it creates the one
eigenvalue near `p * n` and does not affect the other limits. Statements in probability for
`G(n, p)` follow, since the window on `n` labels has the law `G(n, p)`.

## Main results

* `SimpleGraph.ae_tendsto_largestEigenvalue_restrictFin_div`: almost surely the largest adjacency
  eigenvalue of the window on `n` labels, divided by `n`, tends to `p`.
* `SimpleGraph.ae_tendsto_nontrivialSpectralRadius_restrictFin_div_sqrt`: almost surely the
  nontrivial spectral radius of the window, divided by `√n`, tends to `2 * √(p * (1 - p))`.
* `SimpleGraph.ae_tendsto_spectralMeasure_adjMatrix_restrictFin`: almost surely the empirical
  spectral measures of the adjacency matrices of the windows, divided by `√n`, converge weakly to
  the semicircle law of variance `p * (1 - p)`.
* `SimpleGraph.binomialRandom_spectrum`: the resulting limits in probability for `G(n, p)` with
  `0 < p < 1`.

## References

* P. Van Mieghem, *Graph Spectra for Complex Networks*, 2nd ed., Cambridge University Press, 2023,
  Theorem 50, p. 261, Theorem 52, p. 263, and art. 190, p. 264.
* Z. Füredi, J. Komlós, *The eigenvalues of random symmetric matrices*, Combinatorica 1 (1981),
  233-241.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Topology unitInterval
open scoped BoundedContinuousFunction ENNReal Matrix.Norms.L2Operator NNReal

namespace SimpleGraph

/-! ### The array of centred edge indicators -/

open scoped Classical in
/-- The edge indicators of a graph on `ℕ`, shifted by `-c`, as an array above the diagonal. -/
private noncomputable def edgeArray (c : ℝ) (ij : StrictUpper) (G : SimpleGraph ℕ) : ℂ :=
  (if s(ij.val.1, ij.val.2) ∈ G.edgeSet then 1 else 0) - c

open scoped Classical in
/-- The Wigner matrix of the shifted edge indicators is the shifted adjacency matrix of a window,
divided by `√n`. -/
private theorem wignerMatrix_edgeArray (c : ℝ) (n : ℕ) (G : SimpleGraph ℕ) :
    wignerMatrix (edgeArray c) (fun _ _ ↦ 0) n G =
      ((Real.sqrt n)⁻¹ • ((G.restrictFin n).adjMatrix ℝ - (of fun _ _ ↦ c) + c • 1)).map
        ((↑) : ℝ → ℂ) := by
  ext i j
  rcases lt_trichotomy i.val j.val with h | h | h
  · simp [wignerMatrix_apply_of_lt _ _ _ h, edgeArray, one_apply_ne (Fin.ne_of_val_ne h.ne),
      apply_ite ((↑) : ℝ → ℂ)]
  · obtain rfl := Fin.ext h
    simp
  · simp [wignerMatrix_apply_of_gt _ _ _ h, edgeArray, one_apply_ne (Fin.ne_of_val_ne h.ne'),
      apply_ite ((↑) : ℝ → ℂ), G.adj_comm j.val]

variable (p : I)

open scoped Classical in
/-- Each shifted edge indicator of `G(ℕ, p)` is a shifted Bernoulli variable. -/
private theorem identDistrib_edgeArray (c : ℝ) (ij : StrictUpper) :
    IdentDistrib (edgeArray c ij) (fun b : Prop ↦ (if b then 1 else 0 : ℂ) - c)
      G(ℕ, p) Ber(True, False, p) := by
  have hdiag : ¬ s(ij.val.1, ij.val.2).IsDiag := by simpa using ij.property.ne
  have hlaw : IdentDistrib (fun G : SimpleGraph ℕ ↦ s(ij.val.1, ij.val.2) ∈ G.edgeSet) id
      G(ℕ, p) Ber(True, False, p) := by
    refine ⟨(measurable_mem_edgeSet_apply _).aemeasurable, aemeasurable_id, ?_⟩
    have h := congrArg (Measure.map fun ω : Sym2 ℕ → Prop ↦ ω s(ij.val.1, ij.val.2))
      (binomialRandom_map_mem_edgeSet (V := ℕ) p)
    rw [Measure.map_map (measurable_pi_apply _) measurable_mem_edgeSet,
      Measure.infinitePi_map_eval] at h
    simpa [Function.comp_def, hdiag] using h
  exact hlaw.comp (u := fun b : Prop ↦ (if b then 1 else 0 : ℂ) - c) .of_discrete

/-- The shifted edge indicators of `G(ℕ, p)` are independent. -/
private theorem iIndepFun_edgeArray (c : ℝ) : iIndepFun (edgeArray c) G(ℕ, p) := by
  classical
  have hinj : Function.Injective fun ij : StrictUpper ↦ s(ij.val.1, ij.val.2) := by
    rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨a', b'⟩, hab'⟩ h
    simp only [Sym2.eq_iff] at h
    simp only [Subtype.mk.injEq, Prod.mk.injEq]
    dsimp only at hab hab'
    lia
  exact ((iIndepFun_mem_edgeSet_binomialRandom (V := ℕ) p).precomp hinj).comp
    (fun _ b ↦ (if b then 1 else 0 : ℂ) - c) fun _ ↦ .of_discrete

open scoped Classical in
/-- A Bernoulli variable shifted by its mean has moments of all orders. -/
private theorem memLp_bernoulli (q : ℝ≥0∞) :
    MemLp (fun b : Prop ↦ (if b then 1 else 0 : ℂ) - (p : ℝ)) q Ber(True, False, p) :=
  .of_bound Measurable.of_discrete.aestronglyMeasurable (1 + ‖((p : ℝ) : ℂ)‖)
    (.of_forall fun b ↦ (norm_sub_le _ _).trans (by split_ifs <;> simp))

open scoped Classical in
/-- A Bernoulli variable shifted by its mean is centred. -/
private theorem integral_bernoulli :
    ∫ b, ((if b then 1 else 0 : ℂ) - (p : ℝ)) ∂Ber(True, False, p) = 0 := by
  rw [integral_bernoulliMeasure]
  simp
  ring

open scoped Classical in
/-- A Bernoulli variable of mean `p` has variance `p * (1 - p)`. -/
private theorem integral_norm_sq_bernoulli :
    ∫ b, ‖(if b then 1 else 0 : ℂ) - (p : ℝ)‖ ^ 2 ∂Ber(True, False, p) =
      (Real.toNNReal (p * (1 - p)) : ℝ) := by
  rw [integral_bernoulliMeasure, Real.coe_toNNReal _ (mul_nonneg (nonneg p) (one_sub_nonneg p))]
  have h : ‖(1 : ℂ) - (p : ℝ)‖ = 1 - p := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (one_sub_nonneg p)]
  simp [h, abs_of_nonneg (nonneg p)]
  ring

/-! ### Almost sure limits along the windows -/

/-- The normalizing factors `1 / √(n + 1)` tend to `0`. -/
private theorem tendsto_inv_sqrt_add_one :
    Tendsto (fun n : ℕ ↦ (Real.sqrt (n + 1 : ℕ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))

open scoped Classical in
/-- Almost surely the centred adjacency matrices of the windows, divided by `√n`, have operator
norms tending to `2 * √(p * (1 - p))`. -/
private theorem ae_tendsto_l2_opNorm_centred :
    ∀ᵐ G ∂G(ℕ, p), Tendsto (fun n : ℕ ↦ (Real.sqrt (n + 1 : ℕ))⁻¹ *
      ‖(G.restrictFin (n + 1)).adjMatrix ℝ - (of fun _ _ ↦ (p : ℝ)) + (p : ℝ) • 1‖) atTop
      (𝓝 (2 * Real.sqrt (p * (1 - p)))) := by
  have hv : 0 ≤ (p : ℝ) * (1 - p) := mul_nonneg (nonneg p) (one_sub_nonneg p)
  have hlim := (iIndepFun_edgeArray p p).ae_tendsto_eigenvalues₀_zero_and_card_sub_one_wignerMatrix
    (η := fun _ _ ↦ 0) (identDistrib_edgeArray p p) (memLp_bernoulli p 4) (integral_bernoulli p)
    (integral_norm_sq_bernoulli p) (fun _ ↦ .refl aemeasurable_const) (memLp_const 0)
  filter_upwards [hlim] with G ⟨hmax, hmin⟩
  have h := hmax.abs.max hmin.abs
  simp only [← IsHermitian.l2_opNorm_eq_max_abs_eigenvalues₀, wignerMatrix_edgeArray,
    l2_opNorm_map_ofReal, norm_smul, abs_neg, max_self, Real.coe_toNNReal _ hv, norm_inv,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  rwa [abs_of_nonneg (by positivity)] at h

open scoped Classical in
/-- Almost surely the matrices with entries `A i j - p`, for `A` the adjacency matrices of the
windows, divided by `√n`, have operator norms eventually below every bound larger than
`2 * √(p * (1 - p))`. -/
private theorem ae_eventually_l2_opNorm_sub_const_lt :
    ∀ᵐ G ∂G(ℕ, p), ∀ r > 2 * Real.sqrt (p * (1 - p)), ∀ᶠ n : ℕ in atTop,
      (Real.sqrt (n + 1 : ℕ))⁻¹ *
        ‖(G.restrictFin (n + 1)).adjMatrix ℝ - of fun _ _ ↦ (p : ℝ)‖ < r := by
  filter_upwards [ae_tendsto_l2_opNorm_centred p] with G hG r hr
  have h := hG.add (tendsto_inv_sqrt_add_one.mul_const ‖(p : ℝ)‖)
  rw [zero_mul, add_zero] at h
  filter_upwards [h.eventually_lt_const hr] with n hn
  refine lt_of_le_of_lt ?_ hn
  rw [← mul_add]
  gcongr
  calc ‖(G.restrictFin (n + 1)).adjMatrix ℝ - of fun _ _ ↦ (p : ℝ)‖
      = ‖((G.restrictFin (n + 1)).adjMatrix ℝ - (of fun _ _ ↦ (p : ℝ)) + (p : ℝ) • 1) -
          (p : ℝ) • 1‖ := by rw [add_sub_cancel_right]
    _ ≤ _ := (norm_sub_le _ _).trans (by simp [norm_smul])

open scoped Classical in
/-- **The largest eigenvalue of the random graph.** Almost surely the largest adjacency eigenvalue
of the window of `G(ℕ, p)` on `n + 1` labels, divided by `n + 1`, tends to `p`. -/
theorem ae_tendsto_largestEigenvalue_restrictFin_div :
    ∀ᵐ G ∂G(ℕ, p), Tendsto (fun n : ℕ ↦
      (G.restrictFin (n + 1)).largestEigenvalue / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (p : ℝ)) := by
  filter_upwards [ae_eventually_l2_opNorm_sub_const_lt p] with G hG
  have hzero := tendsto_inv_sqrt_add_one.mul_const (2 * Real.sqrt (p * (1 - p)) + 1)
  rw [zero_mul] at hzero
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun n ↦ norm_nonneg _)
    ?_ hzero)
  filter_upwards [hG _ (lt_add_one _)] with n hn
  have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have h := (G.restrictFin (n + 1)).abs_largestEigenvalue_sub_mul_card_le_l2_opNorm (nonneg p)
  rw [Fintype.card_fin] at h
  calc ‖(G.restrictFin (n + 1)).largestEigenvalue / ((n + 1 : ℕ) : ℝ) - p‖
      = ((n + 1 : ℕ) : ℝ)⁻¹ *
          |(G.restrictFin (n + 1)).largestEigenvalue - p * (n + 1 : ℕ)| := by
        rw [Real.norm_eq_abs, div_sub' hpos.ne', abs_div, abs_of_pos hpos, mul_comm (p : ℝ),
          div_eq_inv_mul]
    _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ‖(G.restrictFin (n + 1)).adjMatrix ℝ - of fun _ _ ↦ (p : ℝ)‖ := by
        gcongr
    _ = (Real.sqrt (n + 1 : ℕ))⁻¹ * ((Real.sqrt (n + 1 : ℕ))⁻¹ *
          ‖(G.restrictFin (n + 1)).adjMatrix ℝ - of fun _ _ ↦ (p : ℝ)‖) := by
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le]
    _ ≤ _ := by gcongr

open scoped Classical in
/-- **The semicircle law for the random graph.** Almost surely the empirical spectral measures of
the adjacency matrices of the windows of `G(ℕ, p)` on `n + 1` labels, divided by `√(n + 1)`,
converge weakly to the semicircle law of mean `0` and variance `p * (1 - p)`. -/
theorem ae_tendsto_spectralMeasure_adjMatrix_restrictFin :
    ∀ᵐ G ∂G(ℕ, p), Tendsto (fun n : ℕ ↦
      ((Real.sqrt (n + 1 : ℕ))⁻¹ • (G.restrictFin (n + 1)).adjMatrix ℝ).spectralMeasure
        (((G.restrictFin (n + 1)).isHermitian_adjMatrix ℝ).smul (IsSelfAdjoint.all _)) :
          ℕ → ProbabilityMeasure ℝ) atTop
      (𝓝 ⟨semicircleReal 0 (Real.toNNReal (p * (1 - p))), inferInstance⟩) := by
  have hid := identDistrib_edgeArray p p
  let e₀ : StrictUpper := ⟨(0, 1), Nat.zero_lt_one⟩
  have hcentred := ae_tendsto_spectralMeasure_wignerMatrix_zero_of_memLp (iIndepFun_edgeArray p p)
    (fun ij ↦ (hid ij).trans (hid e₀).symm) ((hid e₀).symm.memLp_snd (memLp_bernoulli p 2))
    ((hid e₀).integral_eq.trans (integral_bernoulli p)) _
    (((hid e₀).comp (measurable_norm.pow_const 2)).integral_eq.trans
      (integral_norm_sq_bernoulli p))
  have hshift : (fun ij G ↦ edgeArray 0 ij G - (p : ℝ)) = edgeArray p := by
    ext ij G
    simp [edgeArray]
  filter_upwards [(ae_tendsto_spectralMeasure_wignerMatrix_center_iff G(ℕ, p) (edgeArray 0)
    (fun _ _ ↦ 0) (p : ℝ) _).2 (by simpa only [hshift] using hcentred)] with G hG
  refine hG.congr fun n ↦ ?_
  have h := wignerMatrix_edgeArray 0 (n + 1) G
  have h0 : (of fun _ _ ↦ 0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 0 := by
    ext
    simp
  rw [h0, sub_zero, zero_smul, add_zero] at h
  simp only [h, spectralMeasure_map_ofReal]

open scoped Classical in
/-- **The nontrivial spectral radius of the random graph.** Almost surely the largest absolute value
of an adjacency eigenvalue other than the first one of the window of `G(ℕ, p)` on `n + 1` labels,
divided by `√(n + 1)`, tends to `2 * √(p * (1 - p))`. -/
theorem ae_tendsto_nontrivialSpectralRadius_restrictFin_div_sqrt :
    ∀ᵐ G ∂G(ℕ, p), Tendsto (fun n : ℕ ↦
      (G.restrictFin (n + 1)).nontrivialSpectralRadius / Real.sqrt (n + 1 : ℕ)) atTop
      (𝓝 (2 * Real.sqrt (p * (1 - p)))) := by
  have hv : 0 ≤ (p : ℝ) * (1 - p) := mul_nonneg (nonneg p) (one_sub_nonneg p)
  filter_upwards [ae_eventually_l2_opNorm_sub_const_lt p,
    ae_tendsto_spectralMeasure_adjMatrix_restrictFin p] with G hnorm hweak
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun r hr ↦ ?_⟩
  · rcases lt_or_ge a 0 with ha0 | ha0
    · exact .of_forall fun n ↦ ha0.trans_le
        (div_nonneg (nontrivialSpectralRadius_nonneg _) (Real.sqrt_nonneg _))
    -- The semicircle law forces an eigenvalue below `-a * √(n + 1)`, and it is not the first one.
    have hmem : -(2 * Real.sqrt (p * (1 - p))) ∈
        ((⟨semicircleReal 0 (Real.toNNReal (p * (1 - p))), inferInstance⟩ :
          ProbabilityMeasure ℝ) : Measure ℝ).support := by
      simp [support_semicircleReal, Real.coe_toNNReal _ hv]
    filter_upwards [ProbabilityMeasure.eventually_measure_pos_of_tendsto_of_mem_support hweak hmem
      (Iio_mem_nhds (neg_lt_neg ha))] with n hn
    rw [← map_spectralMeasure_mul _ ((G.restrictFin (n + 1)).isHermitian_adjMatrix ℝ),
      ProbabilityMeasure.toMeasure_map, Measure.map_apply (by fun_prop) measurableSet_Iio,
      IsHermitian.spectralMeasure_pos_iff] at hn
    obtain ⟨k, hk⟩ := hn
    rw [← adjEigenvalues_def, Set.mem_preimage, Set.mem_Iio] at hk
    have hpos : 0 < Real.sqrt (n + 1 : ℕ) := Real.sqrt_pos.2 (by positivity)
    rw [inv_mul_lt_iff₀ hpos] at hk
    have hk0 : (k : ℕ) ≠ 0 := fun h ↦ by
      have hle := (G.restrictFin (n + 1)).largestEigenvalue_nonneg
      rw [largestEigenvalue_def, ← show k = ⟨0, Fintype.card_pos⟩ from Fin.ext h] at hle
      nlinarith
    rw [lt_div_iff₀ hpos]
    linarith [neg_le_abs ((G.restrictFin (n + 1)).adjEigenvalues k),
      (G.restrictFin (n + 1)).abs_adjEigenvalues_le_nontrivialSpectralRadius hk0]
  · filter_upwards [hnorm r hr] with n hn
    rw [div_eq_inv_mul]
    refine lt_of_le_of_lt ?_ hn
    gcongr
    exact nontrivialSpectralRadius_le_l2_opNorm_sub_const _ _

/-! ### Limits in probability -/

open scoped Classical in
/-- **The spectrum of `G(n, p)`.** Let `0 < p < 1`. In probability as `n` tends to infinity, the
largest adjacency eigenvalue divided by `p * n` tends to `1`; for every `ε > 0`, all other
eigenvalues have absolute value at most `(2 + ε) * √(p * (1 - p) * n)`; and for every bounded
continuous `f`, the average of `f` over the eigenvalues divided by `√n` tends to the integral of
`f` against the semicircle law of mean `0` and variance `p * (1 - p)`. -/
theorem binomialRandom_spectrum {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ binomialRandom (Fin n) p
      {G | ε < |(⨆ i, adjEigenvalues G i) / (p * n) - 1|}) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ binomialRandom (Fin n) p
      {G | (2 + ε) * Real.sqrt (p * (1 - p) * n) < nontrivialSpectralRadius G}) atTop (𝓝 0)) ∧
    ∀ (f : ℝ →ᵇ ℝ) (ε : ℝ), 0 < ε → Tendsto (fun n : ℕ ↦ binomialRandom (Fin n) p
      {G | ε < |(n : ℝ)⁻¹ * ∑ i, f (adjEigenvalues G i / Real.sqrt n) -
        ∫ x, f x ∂(semicircleReal 0 (Real.toNNReal (p * (1 - p))))|}) atTop (𝓝 0) := by
  have hv : 0 < (p : ℝ) * (1 - p) := mul_pos hp0 (sub_pos.2 hp1)
  -- Events that almost surely fail eventually along the windows have probability tending to `0`.
  have key (S : (n : ℕ) → Set (SimpleGraph (Fin n)))
      (hS : ∀ᵐ G ∂G(ℕ, p), ∀ᶠ n : ℕ in atTop, G.restrictFin (n + 1) ∉ S (n + 1)) :
      Tendsto (fun n ↦ G(Fin n, p) (S n)) atTop (𝓝 0) := by
    have hmeas (n : ℕ) : MeasurableSet (S n) := (Set.toFinite _).measurableSet
    rw [← tendsto_add_atTop_iff_nat 1]
    simp_rw [← binomialRandom_map_restrictFin p,
      Measure.map_apply (measurable_restrictFin _) (hmeas _)]
    simpa using tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      MeasurableSet.empty (fun n ↦ measurable_restrictFin (n + 1) (hmeas (n + 1)))
      (hS.mono fun G hG ↦ hG.mono fun n hn ↦ iff_of_false hn (Set.notMem_empty G))
  refine ⟨fun ε hε ↦ key (fun n ↦ {G | ε < |(⨆ i, G.adjEigenvalues i) / (p * n) - 1|}) ?_,
    fun ε hε ↦ key
      (fun n ↦ {G | (2 + ε) * Real.sqrt (p * (1 - p) * n) < G.nontrivialSpectralRadius}) ?_,
    fun f ε hε ↦ key (fun n ↦ {G | ε < |(n : ℝ)⁻¹ * ∑ i, f (G.adjEigenvalues i / Real.sqrt n) -
      ∫ x, f x ∂(semicircleReal 0 (Real.toNNReal (p * (1 - p))))|}) ?_⟩
  · filter_upwards [ae_tendsto_largestEigenvalue_restrictFin_div p] with G hG
    have h := ((hG.div_const (p : ℝ)).sub_const 1).abs
    rw [div_self hp0.ne', sub_self, abs_zero] at h
    filter_upwards [h.eventually_lt_const hε] with n hn
    have : Nonempty (Fin (Fintype.card (Fin (n + 1)))) := ⟨⟨0, Fintype.card_pos⟩⟩
    have hsup : ⨆ i, (G.restrictFin (n + 1)).adjEigenvalues i =
        (G.restrictFin (n + 1)).largestEigenvalue :=
      le_antisymm (ciSup_le fun i ↦ (G.restrictFin (n + 1)).adjEigenvalues_le_largestEigenvalue i)
        ((G.restrictFin (n + 1)).largestEigenvalue_def.trans_le
          (le_ciSup (Set.finite_range _).bddAbove _))
    refine not_lt.2 ?_
    rw [hsup, mul_comm (p : ℝ), ← div_div]
    exact hn.le
  · filter_upwards [ae_tendsto_nontrivialSpectralRadius_restrictFin_div_sqrt p] with G hG
    have hlt : 2 * Real.sqrt (p * (1 - p)) < (2 + ε) * Real.sqrt (p * (1 - p)) := by
      gcongr
      linarith
    filter_upwards [hG.eventually_lt_const hlt] with n hn
    refine not_lt.2 ?_
    rw [Real.sqrt_mul hv.le, ← mul_assoc]
    exact ((div_lt_iff₀ (Real.sqrt_pos.2 (by positivity))).1 hn).le
  · filter_upwards [ae_tendsto_spectralMeasure_adjMatrix_restrictFin p] with G hG
    have h := ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hG f).sub_const
      (∫ x, f x ∂(semicircleReal 0 (Real.toNNReal (p * (1 - p)))))).abs
    simp only [ProbabilityMeasure.coe_mk, sub_self, abs_zero] at h
    filter_upwards [h.eventually_lt_const hε] with n hn
    refine not_lt.2 ?_
    rw [← map_spectralMeasure_mul _ ((G.restrictFin (n + 1)).isHermitian_adjMatrix ℝ),
      ProbabilityMeasure.toMeasure_map, integral_map (by fun_prop)
        f.continuous.aestronglyMeasurable, integral_spectralMeasure_eq_sum_eigenvalues₀,
      ← adjEigenvalues_def] at hn
    simpa only [Fintype.card_fin, smul_eq_mul, div_eq_inv_mul] using hn.le

end SimpleGraph
