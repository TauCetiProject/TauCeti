/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.Duality
public import TauCeti.Probability.RandomSums.FirstChaos.Truncation
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Probability.Process.JohnNirenberg.UnitSum
import TauCeti.Probability.RandomSums.Norm.Orthogonal
import TauCeti.Probability.RandomSums.Realization
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Bounded truncations and copies of `c₀`

Let `ξ i`, `i ∈ ι`, be independent random scalars with a common unit law
(`MeasureTheory.Measure.IsUnitLaw`): random signs over `ℝ`, uniform phases over `ℂ`. For a finite
set `t` of indices let `P_t f = ∑ i ∈ t, ξ i ⊗ ∫ conj (ξ i) f` be the truncation
`TauCeti.BiorthogonalAt.truncation` of `Lᵖ(μ; Y)`. If `ι` is infinite and the operators `P_t` are
uniformly bounded, then `Y` contains no copy of `c₀`
(`MeasureTheory.Measure.IsUnitLaw.forall_not_antilipschitzWith_of_norm_truncation_le`), for every
exponent `1 ≤ p ≤ ∞`.

Bounds for truncations pass from `Y` to spaces that embed isomorphically into `Y`, so it suffices
that `P_t` has norm at least `√n / (8e) - 1` on `Lᵖ(μ; c₀)` for a set `t` of `n` indices
(`MeasureTheory.Measure.IsUnitLaw.sqrt_card_le_mul_one_add_norm_truncation`). For this, choose
finitely many tuples `y k` of `n` scalars of norm one such that every such tuple is within
`1 / (n + 1)` of one of them in every coordinate, and put `uₖ = ∑ i ∈ t, ξ i conj (y k i)`. The
function `f = ∑ k, eₖ ⊗ uₖ / |uₖ|` with values in `c₀` is bounded by one. The coefficients
`m k i = ∫ conj (ξ i) uₖ / |uₖ|` have modulus at most one, and `∑ i ∈ t, y k i * m k i = ∫ |uₖ|`
is at least `√n / (8e)` by Khintchine's inequality. At almost every point `ω` some `y k` is close to
`(ξ i ω)_i`, and then the coordinate `k` of `P_t f ω`, which is `∑ i ∈ t, ξ i ω * m k i`, has
modulus at least `√n / (8e) - 1`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.4, pp. 108–121.
-/

public section

open MeasureTheory ContinuousLinearMap ProbabilityTheory ZeroAtInftyContinuousMap
open scoped ENNReal NNReal ComplexConjugate ZeroAtInfty

namespace TauCeti

variable {Ω ι 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  {μ : Measure Ω} {ν : Measure 𝕜} [IsProbabilityMeasure ν] {ξ : ι → Ω → 𝕜}

/-- **Khintchine's inequality for scalar sums with coefficients of norm one**, from the second to
the first moment. -/
private theorem sqrt_card_le_mul_integral_norm_sum (hν : ν.IsUnitLaw) (hi : iIndepFun ξ μ)
    (hξ : ∀ i, HasLaw (ξ i) ν μ) (t : Finset ι) {x : ι → 𝕜} (hx : ∀ i, ‖x i‖ = 1) :
    √t.card ≤ 8 * Real.exp 1 * ∫ ω, ‖∑ i ∈ t, ξ i ω * x i‖ ∂μ := by
  have := hi.isProbabilityMeasure
  have hint : Integrable (fun ω ↦ ∑ i ∈ t, ξ i ω * x i) μ :=
    integrable_finsetSum _ fun i _ ↦
      (memLp_one_iff_integrable.1 ((hξ i).memLp (hν.memLp_id 1))).mul_const _
  have hb := hi.eLpNorm_finsetSum_smul_le_of_momentBound hξ
    (hν.momentBound_mul_div (E := 𝕜) (p := 2) (q := 1) le_rfl one_le_two) x t
  rw [ENNReal.ofReal_ofNat, ENNReal.ofReal_one,
    hi.eLpNorm_finsetSum_smul_eq_lawNorm hξ 2 x t,
    Measure.lawNorm_two_eq_ofReal_sqrt hν.integral_id hν.integral_norm_sq] at hb
  simp only [smul_eq_mul, hx] at hb
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity),
    Real.coe_toNNReal _ (by positivity)] at hb
  convert hb using 2
  · simp
  · ring

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- Finitely many tuples of scalars of norm one approximate all such tuples on the coordinates in
`t`. -/
private theorem exists_finset_net (t : Finset ι) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : Finset ℕ) (y : ℕ → ι → 𝕜), (∀ k i, ‖y k i‖ = 1) ∧
      ∀ z : ι → 𝕜, (∀ i ∈ t, ‖z i‖ = 1) → ∃ k ∈ s, ∀ i ∈ t, ‖z i - y k i‖ ≤ δ := by
  classical
  have : Nonempty (Metric.sphere (0 : 𝕜) 1) := ⟨⟨1, by simp⟩⟩
  let w : ℕ → t → Metric.sphere (0 : 𝕜) 1 := TopologicalSpace.denseSeq _
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun k ↦ Metric.ball (w k) δ)
    (fun _ ↦ Metric.isOpen_ball) fun z _ ↦ by
      obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq
        (t → Metric.sphere (0 : 𝕜) 1)).exists_dist_lt z hδ
      exact Set.mem_iUnion.2 ⟨k, hk⟩
  refine ⟨s, fun k i ↦ if hi : i ∈ t then w k ⟨i, hi⟩ else 1, fun k i ↦ ?_, fun z hz ↦ ?_⟩
  · dsimp only
    split_ifs with hi
    · exact mem_sphere_zero_iff_norm.1 (w k ⟨i, hi⟩).property
    · simp
  · obtain ⟨k, hks, hk⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ fun i : t ↦
      (⟨z i, mem_sphere_zero_iff_norm.2 (hz i i.property)⟩ : Metric.sphere (0 : 𝕜) 1)))
    refine ⟨k, hks, fun i hi ↦ ?_⟩
    dsimp only
    rw [dite_eq_left hi, ← dist_eq_norm]
    exact ((dist_pi_lt_iff hδ).1 hk ⟨i, hi⟩).le

/-- The phase of a random scalar sum is measurable. -/
private theorem aestronglyMeasurable_normalize_sum (hξ : ∀ i, AEStronglyMeasurable (ξ i) μ)
    (t : Finset ι) (x : ι → 𝕜) :
    AEStronglyMeasurable (fun ω ↦ NormedSpace.normalize (∑ i ∈ t, ξ i ω * x i)) μ := by
  have hn : Measurable (NormedSpace.normalize : 𝕜 → 𝕜) :=
    (by fun_prop : Measurable fun z : 𝕜 ↦ ‖z‖⁻¹ • z)
  exact (hn.comp_aemeasurable (Finset.aemeasurable_fun_sum t fun i _ ↦
    (hξ i).aemeasurable.mul_const _)).aestronglyMeasurable

/-- The coefficients of the phase of the random sum `∑ i ∈ t, ξ i * conj (y i)` against the
coordinates `ξ i`, paired with `y`, give the first absolute moment of the sum. -/
private theorem sum_mul_integral_conj_mul_normalize (hξ : ∀ i, MemLp (ξ i) 1 μ)
    (t : Finset ι) (y : ι → 𝕜) :
    ∑ i ∈ t, y i * ∫ ω, conj (ξ i ω) *
        NormedSpace.normalize (∑ j ∈ t, ξ j ω * conj (y j)) ∂μ =
      ((∫ ω, ‖∑ i ∈ t, ξ i ω * conj (y i)‖ ∂μ : ℝ) : 𝕜) := by
  have hint (i : ι) : Integrable (fun ω ↦ conj (ξ i ω) *
      NormedSpace.normalize (∑ j ∈ t, ξ j ω * conj (y j))) μ :=
    (memLp_one_iff_integrable.1 (hξ i).star).mul_bdd
      (aestronglyMeasurable_normalize_sum (fun i ↦ (hξ i).aestronglyMeasurable) t _)
      (ae_of_all _ fun ω ↦ NormedSpace.norm_normalize_le_one _)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ ↦ (hint i).const_mul _, ← integral_ofReal]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  have hconj : ∑ i ∈ t, y i * conj (ξ i ω) = conj (∑ i ∈ t, ξ i ω * conj (y i)) := by
    simp [mul_comm]
  dsimp only
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, hconj]
  generalize ∑ i ∈ t, ξ i ω * conj (y i) = z
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [NormedSpace.normalize, mul_smul_comm, RCLike.conj_mul, RCLike.real_smul_eq_coe_mul]
    have : (‖z‖ : 𝕜) ≠ 0 := by simpa using hz
    push_cast
    field_simp

/-- On a probability space the `Lᵖ` norm is at least every almost sure lower bound of the norm. -/
private theorem le_norm_of_ae_le_norm {E : Type*} [NormedAddCommGroup E] [IsProbabilityMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : Lp E p μ} {c : ℝ} (hc : ∀ᵐ ω ∂μ, c ≤ ‖f ω‖) : c ≤ ‖f‖ := by
  have hp : p ≠ 0 := (one_pos.trans_le Fact.out).ne'
  have hle := mul_rpow_le_eLpNorm_of_ae_le (μ := μ) hp .univ (by simp)
    (hc.mono fun ω hω _ ↦ (ENNReal.ofReal_le_ofReal hω).trans_eq (ofReal_norm (f ω)))
  rw [measure_univ, ENNReal.one_rpow, mul_one, ← Lp.eNorm_def, ← ofReal_norm] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg f)).1 hle

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The test function `∑ k ∈ s, eₖ ⊗ uₖ / |uₖ|` with values in `c₀`, where `eₖ` are the coordinate
vectors and `uₖ = ∑ j ∈ t, ξ j * conj (y k j)`. It is bounded by one, and the coordinate `k ∈ s` of
its coefficient at `i` is the coefficient of the phase `uₖ / |uₖ|`. -/
private theorem exists_norm_le_one_forall_integral_eq [IsProbabilityMeasure μ]
    (h : BiorthogonalAt ξ ξ p μ) (t : Finset ι) (s : Finset ℕ) (y : ℕ → ι → 𝕜) :
    ∃ f : Lp C₀(ℕ, 𝕜) p μ, ‖f‖ ≤ 1 ∧ ∀ k ∈ s, ∀ i, (∫ ω, conj (ξ i ω) • f ω ∂μ) k =
      ∫ ω, conj (ξ i ω) * NormedSpace.normalize (∑ j ∈ t, ξ j ω * conj (y k j)) ∂μ := by
  let g (ω : Ω) : C₀(ℕ, 𝕜) :=
    ∑ k ∈ s, single k (NormedSpace.normalize (∑ j ∈ t, ξ j ω * conj (y k j)))
  have hg : AEStronglyMeasurable g μ :=
    Finset.aestronglyMeasurable_fun_sum s fun k _ ↦ by
      simpa only [singleCLM_apply] using
        (singleCLM 𝕜 k : 𝕜 →L[𝕜] C₀(ℕ, 𝕜)).continuous.comp_aestronglyMeasurable
          (aestronglyMeasurable_normalize_sum (fun i ↦ (h.memLp_left i).aestronglyMeasurable) t
            fun j ↦ conj (y k j))
  have hg1 (ω : Ω) : ‖g ω‖ ≤ 1 := by
    rw [← coe_nnNorm, nnnorm_sum_single, NNReal.coe_le_one]
    exact Finset.sup_le fun k _ ↦ NormedSpace.norm_normalize_le_one _
  let f : Lp C₀(ℕ, 𝕜) p μ := (MemLp.of_bound hg 1 (ae_of_all _ hg1)).toLp g
  have hf : f =ᵐ[μ] g := MemLp.coeFn_toLp _
  refine ⟨f, ?_, fun k hk i ↦ ?_⟩
  · simpa [measureUnivNNReal] using
      Lp.norm_le_of_ae_bound zero_le_one (hf.mono fun ω hω ↦ hω ▸ hg1 ω)
  · rw [← evalCLM_apply (𝕜 := 𝕜) k,
      ← (evalCLM 𝕜 k).integral_comp_comm (h.integrable_conj_smul i (Lp.memLp f))]
    exact integral_congr_ae (hf.mono fun ω hω ↦ by simp [hω, g, hk])

/-- **Truncations on `Lᵖ(μ; c₀)` are unbounded.** For independent coordinates `ξ i` with a common
unit law, such as real signs or uniform complex phases, the truncation of `Lᵖ(μ; c₀)` to `n`
coordinates has norm at least `√n / (8e) - 1`, at every exponent `1 ≤ p ≤ ∞`. -/
theorem _root_.MeasureTheory.Measure.IsUnitLaw.sqrt_card_le_mul_one_add_norm_truncation
    (hν : ν.IsUnitLaw) (hi : iIndepFun ξ μ) (hξ : ∀ i, HasLaw (ξ i) ν μ) (t : Finset ι) :
    √t.card ≤ 8 * Real.exp 1 * (1 +
      ‖(hν.biorthogonalAt_self (fun _ _ hij ↦ hi.indepFun hij) hξ p).truncation C₀(ℕ, 𝕜) t‖) := by
  have := hi.isProbabilityMeasure
  have h : BiorthogonalAt ξ ξ p μ := hν.biorthogonalAt_self (fun _ _ hij ↦ hi.indepFun hij) hξ p
  obtain ⟨s, y, hy, hnet⟩ := exists_finset_net (𝕜 := 𝕜) t (δ := (t.card + 1 : ℝ)⁻¹)
    (by positivity)
  obtain ⟨f, hf, hfk⟩ := exists_norm_le_one_forall_integral_eq h t s y
  have hnorm (i : ι) : ∀ᵐ ω ∂μ, ‖ξ i ω‖ = 1 :=
    (hξ i).ae_iff (p := fun z ↦ ‖z‖ = 1) (by fun_prop) |>.2 hν.ae_norm_eq_one
  have hcoef {k : ℕ} (hk : k ∈ s) (i : ι) : ‖(∫ ω, conj (ξ i ω) • f ω ∂μ) k‖ ≤ 1 := by
    rw [hfk k hk]
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (C := 1) ((hnorm i).mono fun ω hω ↦ by
      rw [norm_mul, RCLike.norm_conj, hω, one_mul]
      exact NormedSpace.norm_normalize_le_one _)
  have hlow : ∀ᵐ ω ∂μ, √t.card / (8 * Real.exp 1) - 1 ≤
      ‖(h.truncation C₀(ℕ, 𝕜) t f : Lp C₀(ℕ, 𝕜) p μ) ω‖ := by
    rw [h.truncation_apply, Submodule.coe_sum]
    simp only [coe_chaosTerm]
    filter_upwards [Lp.coeFn_sum_toSpanSingleton_compLp t h.coord
      (fun i ↦ ∫ ω, conj (ξ i ω) • f ω ∂μ), t.eventually_all.2 fun i _ ↦ h.coeFn_coord i,
      t.eventually_all.2 fun i _ ↦ hnorm i] with ω hω hc hn
    obtain ⟨k, hk, hkt⟩ := hnet (fun i ↦ ξ i ω) hn
    let m (i : ι) : 𝕜 := (∫ ω, conj (ξ i ω) • f ω ∂μ) k
    have hsum : √t.card / (8 * Real.exp 1) ≤ ‖∑ i ∈ t, y k i * m i‖ := by
      simp only [m, hfk k hk]
      rw [sum_mul_integral_conj_mul_normalize (fun i ↦ (h.memLp_left i).mono_exponent Fact.out),
        RCLike.norm_ofReal, abs_of_nonneg (by positivity), div_le_iff₀' (by positivity)]
      exact sqrt_card_le_mul_integral_norm_sum hν hi hξ t fun i ↦ by simp [hy]
    have hdiff : ‖∑ i ∈ t, y k i * m i - ∑ i ∈ t, ξ i ω * m i‖ ≤ 1 := by
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ i ∈ t, (y k i * m i - ξ i ω * m i)‖ ≤ ∑ i ∈ t, (t.card + 1 : ℝ)⁻¹ := by
            refine norm_sum_le_of_le t fun i hi ↦ ?_
            rw [← sub_mul, norm_mul, norm_sub_rev]
            exact mul_le_of_le_one_right (by positivity) (hcoef hk i) |>.trans (hkt i hi)
        _ ≤ 1 := by
            rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one (by positivity)]
            linarith
    have heval : ∑ i ∈ t, ξ i ω * m i = (∑ i ∈ t, h.coord i ω • ∫ ω, conj (ξ i ω) • f ω ∂μ) k := by
      rw [← evalCLM_apply (𝕜 := 𝕜) k, map_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [m, hc i hi]
    rw [hω]
    refine le_trans ?_ (norm_coe_le_norm _ k)
    rw [← heval]
    linarith [norm_sub_norm_le (∑ i ∈ t, y k i * m i) (∑ i ∈ t, ξ i ω * m i)]
  have hle : √t.card / (8 * Real.exp 1) - 1 ≤ ‖h.truncation C₀(ℕ, 𝕜) t‖ := by
    simpa using (le_norm_of_ae_le_norm hlow).trans
      ((Submodule.norm_coe _).trans_le (le_opNorm_of_le (h.truncation C₀(ℕ, 𝕜) t) hf))
  rwa [sub_le_iff_le_add', div_le_iff₀' (by positivity)] at hle

/-- **Bounded truncations exclude `c₀`.** Let `ξ i`, `i ∈ ι`, be infinitely many independent
coordinates with a common unit law, and let `1 ≤ p ≤ ∞`. If the truncations of `Lᵖ(μ; Y)` to finite
sets of coordinates are uniformly bounded, then the Banach space `Y` contains no copy of `c₀`: no
bounded operator from `c₀` to `Y` is bounded below. -/
theorem _root_.MeasureTheory.Measure.IsUnitLaw.forall_not_antilipschitzWith_of_norm_truncation_le
    [Infinite ι] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace 𝕜 Y]
    [CompleteSpace Y] (hν : ν.IsUnitLaw) (hi : iIndepFun ξ μ) (hξ : ∀ i, HasLaw (ξ i) ν μ)
    {K : ℝ}
    (hK : ∀ t, ‖(hν.biorthogonalAt_self (fun _ _ hij ↦ hi.indepFun hij) hξ p).truncation Y t‖ ≤ K)
    (T : C₀(ℕ, 𝕜) →L[𝕜] Y) (B : ℝ≥0) : ¬AntilipschitzWith B T := by
  intro hT
  obtain ⟨n, hn⟩ := exists_nat_gt ((8 * Real.exp 1 * (1 + B * K * ‖T‖)) ^ 2)
  obtain ⟨t, rfl⟩ := Infinite.exists_subset_card_eq ι n
  refine (Real.lt_sqrt_of_sq_lt hn).not_ge ((hν.sqrt_card_le_mul_one_add_norm_truncation (p := p)
    hi hξ t).trans ?_)
  gcongr
  exact (BiorthogonalAt.norm_truncation_le_of_antilipschitzWith _ t hT).trans
    (by gcongr; exact hK t)

end TauCeti
