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
import TauCeti.Analysis.Normed.Module.Normalize.Measurable
import TauCeti.MeasureTheory.Function.Lp.LowerBound
import TauCeti.MeasureTheory.Integral.Normalize
import TauCeti.Probability.RandomSums.MomentBound.InnerProduct
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
import TauCeti.Topology.MetricSpace.Pseudo.Pi

/-!
# Bounded truncations and copies of `c₀`

Let `ξ i`, `i ∈ ι`, be independent random scalars with a common unit law
(`MeasureTheory.Measure.IsUnitLaw`): random signs over `ℝ`, uniform phases over `ℂ`. For a finite
set `t` of indices let `P_t f = ∑ i ∈ t, ξ i ⊗ ∫ conj (ξ i) f` be the truncation
`TauCeti.BiorthogonalAt.truncation` of `Lᵖ(μ; Y)`. If `ι` is infinite and the operators `P_t` are
uniformly bounded on a cofinal family of finite sets, then `Y` contains no copy of `c₀`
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

open MeasureTheory ContinuousLinearMap ProbabilityTheory ZeroAtInftyContinuousMap Filter
open scoped ENNReal NNReal ComplexConjugate ZeroAtInfty

namespace TauCeti

variable {Ω ι 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  {μ : Measure Ω} {ν : Measure 𝕜} [IsProbabilityMeasure ν] {ξ : ι → Ω → 𝕜}

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- The test function `∑ k < N, eₖ ⊗ uₖ / |uₖ|` with values in `c₀`, where `eₖ` are the coordinate
vectors and `uₖ = ∑ j ∈ t, ξ j * conj (y k j)`. It is bounded by one, and the coordinate `k < N` of
its coefficient at `i` is the coefficient of the phase `uₖ / |uₖ|`. -/
private theorem exists_norm_le_one_forall_integral_eq [IsProbabilityMeasure μ]
    (h : BiorthogonalAt ξ ξ p μ) (t : Finset ι) (N : ℕ) (y : ℕ → ι → 𝕜) :
    ∃ f : Lp C₀(ℕ, 𝕜) p μ, ‖f‖ ≤ 1 ∧ ∀ k < N, ∀ i, (∫ ω, conj (ξ i ω) • f ω ∂μ) k =
      ∫ ω, conj (ξ i ω) * NormedSpace.normalize (∑ j ∈ t, ξ j ω * conj (y k j)) ∂μ := by
  let g (ω : Ω) : C₀(ℕ, 𝕜) :=
    ∑ k ∈ Finset.range N, single k (NormedSpace.normalize (∑ j ∈ t, ξ j ω * conj (y k j)))
  have hg : AEStronglyMeasurable g μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ by
      simpa only [singleCLM_apply] using
        (singleCLM 𝕜 k : 𝕜 →L[𝕜] C₀(ℕ, 𝕜)).continuous.comp_aestronglyMeasurable
          (Finset.aestronglyMeasurable_fun_sum t fun j _ ↦
            (h.memLp_left j).aestronglyMeasurable.mul_const (conj (y k j))).normalize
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

/-- **Lower bound for truncations on `Lᵖ(μ; c₀)`.** For independent coordinates `ξ i` with a common
unit law, such as real signs or uniform complex phases, the truncation of `Lᵖ(μ; c₀)` to `n`
coordinates has norm at least `√n / (8e) - 1`, at every exponent `1 ≤ p ≤ ∞`. Hence the truncations
are not uniformly bounded if there are infinitely many coordinates. -/
theorem _root_.MeasureTheory.Measure.IsUnitLaw.sqrt_card_le_mul_one_add_norm_truncation
    (hν : ν.IsUnitLaw) (hi : iIndepFun ξ μ) (hξ : ∀ i, HasLaw (ξ i) ν μ) (t : Finset ι) :
    √t.card ≤ 8 * Real.exp 1 * (1 +
      ‖(hν.biorthogonalAt_self (fun _ _ hij ↦ hi.indepFun hij) hξ p).truncation C₀(ℕ, 𝕜) t‖) := by
  have := hi.isProbabilityMeasure
  have h : BiorthogonalAt ξ ξ p μ := hν.biorthogonalAt_self (fun _ _ hij ↦ hi.indepFun hij) hξ p
  obtain ⟨N, y, hy, hnet⟩ :=
    (isCompact_sphere (0 : 𝕜) 1).totallyBounded.exists_forall_exists_lt_forall_dist_lt
      ⟨1, by simp⟩ t (δ := (t.card + 1 : ℝ)⁻¹) (by positivity)
  obtain ⟨f, hf, hfk⟩ := exists_norm_le_one_forall_integral_eq h t N y
  have hnorm (i : ι) : ∀ᵐ ω ∂μ, ‖ξ i ω‖ = 1 :=
    (hξ i).ae_iff (p := fun z ↦ ‖z‖ = 1) (by fun_prop) |>.2 hν.ae_norm_eq_one
  have hcoef {k : ℕ} (hk : k < N) (i : ι) : ‖(∫ ω, conj (ξ i ω) • f ω ∂μ) k‖ ≤ 1 := by
    rw [hfk k hk]
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (C := 1) ((hnorm i).mono fun ω hω ↦ by
      rw [norm_mul, RCLike.norm_conj, hω, one_mul]
      exact NormedSpace.norm_normalize_le_one _)
  have hlow : ∀ᵐ ω ∂μ, √t.card / (8 * Real.exp 1) - 1 ≤
      ‖(h.truncation C₀(ℕ, 𝕜) t f : Lp C₀(ℕ, 𝕜) p μ) ω‖ := by
    rw [h.coe_truncation_apply]
    filter_upwards [Lp.coeFn_sum_toSpanSingleton_compLp t h.coord
      (fun i ↦ ∫ ω, conj (ξ i ω) • f ω ∂μ), t.eventually_all.2 fun i _ ↦ h.coeFn_coord i,
      t.eventually_all.2 fun i _ ↦ hnorm i] with ω hω hc hn
    obtain ⟨k, hk, hkt⟩ := hnet (fun i ↦ ξ i ω) fun i hi ↦ mem_sphere_zero_iff_norm.2 (hn i hi)
    let m (i : ι) : 𝕜 := (∫ ω, conj (ξ i ω) • f ω ∂μ) k
    have hsum : √t.card / (8 * Real.exp 1) ≤ ‖∑ i ∈ t, y k i * m i‖ := by
      simp only [m, hfk k hk]
      rw [sum_mul_integral_conj_mul_normalize fun i _ ↦ (h.memLp_left i).integrable Fact.out,
        RCLike.norm_ofReal, abs_of_nonneg (by positivity), div_le_iff₀' (by positivity)]
      simpa [fun i ↦ mem_sphere_zero_iff_norm.1 (hy k i)] using
        hν.sqrt_sum_norm_sq_le_mul_integral_norm_sum_smul hi hξ t fun i ↦ conj (y k i)
    have hdiff : ‖∑ i ∈ t, y k i * m i - ∑ i ∈ t, ξ i ω * m i‖ ≤ 1 := by
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ i ∈ t, (y k i * m i - ξ i ω * m i)‖ ≤ ∑ i ∈ t, (t.card + 1 : ℝ)⁻¹ := by
            refine norm_sum_le_of_le t fun i hi ↦ ?_
            rw [← sub_mul, norm_mul, norm_sub_rev, ← dist_eq_norm]
            exact mul_le_of_le_one_right (by positivity) (hcoef hk i) |>.trans (hkt i hi).le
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
    simpa [measureUnivNNReal] using
      (Lp.le_norm_of_ae_le_norm (one_pos.trans_le (Fact.out : 1 ≤ p)).ne' hlow).trans
        ((Submodule.norm_coe _).trans_le (le_opNorm_of_le (h.truncation C₀(ℕ, 𝕜) t) hf))
  rwa [sub_le_iff_le_add', div_le_iff₀' (by positivity)] at hle

/-- **Bounded truncations exclude `c₀`.** Let `ξ i`, `i ∈ ι`, be infinitely many independent
coordinates with a common unit law, and let `1 ≤ p ≤ ∞`. If the truncations of `Lᵖ(μ; Y)` are
uniformly bounded on a cofinal family of finite sets, then the Banach space `Y` contains no
copy of `c₀`. No bounded operator from `c₀` to `Y` is bounded below. -/
theorem _root_.MeasureTheory.Measure.IsUnitLaw.forall_not_antilipschitzWith_of_norm_truncation_le
    [Infinite ι] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace 𝕜 Y]
    [CompleteSpace Y] (hν : ν.IsUnitLaw) (hi : iIndepFun ξ μ) (hξ : ∀ i, HasLaw (ξ i) ν μ)
    {K : ℝ} (hK : ∃ᶠ t in atTop,
      ‖(hν.biorthogonalAt_self (fun _ _ hij ↦ hi.indepFun hij) hξ p).truncation Y t‖ ≤ K)
    (T : C₀(ℕ, 𝕜) →L[𝕜] Y) (B : ℝ≥0) : ¬AntilipschitzWith B T := by
  intro hT
  obtain ⟨n, hn⟩ := exists_nat_gt ((8 * Real.exp 1 * (1 + B * K * ‖T‖)) ^ 2)
  obtain ⟨s, rfl⟩ := Infinite.exists_subset_card_eq ι n
  obtain ⟨t, ht, hst⟩ := (hK.and_eventually (eventually_ge_atTop s)).exists
  have hn' := hn.trans_le (Nat.cast_le.mpr (Finset.card_le_card hst))
  refine (Real.lt_sqrt_of_sq_lt hn').not_ge ((hν.sqrt_card_le_mul_one_add_norm_truncation (p := p)
    hi hξ t).trans ?_)
  gcongr
  exact (BiorthogonalAt.norm_truncation_le_of_antilipschitzWith _ t hT).trans
    (by gcongr)

end TauCeti
