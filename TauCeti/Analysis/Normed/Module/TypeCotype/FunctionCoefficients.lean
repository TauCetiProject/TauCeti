/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.Symmetry
public import TauCeti.MeasureTheory.Function.Lorentz.Embedding
import TauCeti.Analysis.Normed.Lp.Weak.Basic
import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.PisierDomination
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Function.Lorentz.Distribution
import TauCeti.MeasureTheory.Function.Lorentz.MixedDomination
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.FiniteSum
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Basic
import TauCeti.Probability.RandomSums.Norm.Contraction

/-!
# Random sums with function coefficients under finite cotype

Let `ν` be a coefficient law on `𝕜 = ℝ` or `ℂ` that is invariant under all scalars of modulus
one and takes values in the closed unit ball, such as real signs or complex Haar phases. Write
`H_q(x) = lawNorm ν q x` for the `L^q` norm of a random sum `∑ ξᵢ xᵢ` with independent
coefficients of law `ν`, and suppose that `E` has cotype `q` with optimal constant
`cot E ν q q ≤ C`, where `1 ≤ q < ∞`.

For a finite tuple `x`, the map `a ↦ H_q((aᵢ xᵢ)ᵢ)` on scalar tuples is the norm of an operator
on `C(ι, 𝕜)` that is `(q, 1)`-summing with constant `C H_q(x)`, by the cotype of the Bochner
space `L^q(E)`. Pisier's domination theorem on the finite set `ι` then yields a probability
`μ` on the index set with
`H_q((aᵢ xᵢ)ᵢ) ≤ q ^ (1 / q) C H_q(x) ∫₀^∞ μ {i | |aᵢ| > t} ^ (1 / q) dt`
(`TauCeti.TypeCotype.exists_isProbabilityMeasure_lawNorm_smul_le`). Since `μ` does not depend on
`a`, substituting values `aᵢ = fᵢ(w)` of scalar functions on an arbitrary measure space bounds the
moment of the random sum with function coefficients:

* `TauCeti.TypeCotype.eLpNorm_lawNorm_smul_le_mul_setLIntegral_iSup`: the `L^q` norm of
  `w ↦ H_q((fᵢ(w) xᵢ)ᵢ)` is at most `q ^ (1 / q) C H_q(x) ∫₀^∞ maxᵢ μ {|fᵢ| > t} ^ (1 / q) dt`;
* `TauCeti.TypeCotype.eLpNorm_lawNorm_smul_le_mul_iSup_eLpNorm`: for `q < r < ∞`, its `L^r` norm
  is at most `q ^ (1 / q) L(q, r) C H_q(x) maxᵢ ‖fᵢ‖_r`, where `L(q, r)` is the sharp constant
  `TauCeti.lorentzEmbeddingConstant q r` of the embedding of `L^r` into `L^{q, 1}`.

The first bound uses Minkowski's inequality in the level variable, and the second the sharp
Lorentz embedding under the probability `μ` on the index set. No integrability of the `fᵢ` is
assumed, no σ-finiteness of the measure, and no completeness of `E`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.2.6 and Corollary 7.2.7, pp. 79–81.
* G. Pisier, *Factorization of operators through `L_{p∞}` or `L_{p1}` and non-commutative
  generalizations*, Math. Ann. 276 (1986), 105–136.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {s : ℝ≥0∞} {q : ℝ} {C : ℝ≥0}

/-- The synthesis operator `g ↦ (z ↦ ∑ i, g i • z i • x i)` from `C(ι, 𝕜)` to the Bochner space
of the product law has norm `‖T g‖ = H_s((g i • x i)ᵢ)` at each `g`. -/
private theorem exists_synthesis [TopologicalSpace ι] [Fact (1 ≤ s)] (hν : MemLp id s ν)
    (x : ι → E) : ∃ T : C(ι, 𝕜) →L[𝕜] Lp E s (Measure.pi fun _ : ι ↦ ν),
      ∀ g : C(ι, 𝕜), ‖T g‖ₑ = lawNorm ν s (fun i ↦ g i • x i) := by
  have hmem (i : ι) : MemLp (fun z : ι → 𝕜 ↦ z i • x i) s (Measure.pi fun _ : ι ↦ ν) :=
    (hν.comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ ν) i)).smul
      (memLp_top_const (x i))
  refine ⟨∑ i, (ContinuousMap.evalCLM 𝕜 i).smulRight ((hmem i).toLp _), fun g ↦ ?_⟩
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousMap.evalCLM_apply]
  rw [Lp.eNorm_sum_smul_eq_eLpNorm, lawNorm_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Filter.eventually_all.2 fun i ↦ (hmem i).coeFn_toLp] with z hz
  simp only [hz, smul_comm (g _) (z _)]

/-- By the contraction principle, an operator on `C(ι, 𝕜)` whose norm at each `g` is the random
norm of `(g i • x i)ᵢ` has norm at most `H_s(x)`. -/
private theorem norm_le_toReal_lawNorm [TopologicalSpace ι] [CompactSpace ι]
    (hsymm : SymmetricLaw 𝕜 id ν) (hs : 1 ≤ s) (x : ι → E) (hx : lawNorm ν s x ≠ ∞)
    {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (T : C(ι, 𝕜) →L[𝕜] F)
    (hT : ∀ g, ‖T g‖ₑ = lawNorm ν s (fun i ↦ g i • x i)) :
    ‖T‖ ≤ (lawNorm ν s x).toReal := by
  refine T.opNorm_le_bound ENNReal.toReal_nonneg fun g ↦ ?_
  have h := lawNorm_smul_le_of_norm_le hsymm hs (M := ‖g‖₊) (fun i ↦ g.norm_coe_le_norm i) x
  rw [← hT, ← ofReal_norm, ← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity)] at h
  rw [mul_comm]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- An operator from `C(ι, 𝕜)` to the Bochner space of the product law whose norm at each `g` is
the random norm of `(g i • x i)ᵢ` is `(s, 1)`-summing with constant `C H_s(x)` when `E` has
cotype `s` with constant `C`: the Bochner space inherits the cotype, and every randomized sum of
the inputs has supremum norm at most their weak `ℓ¹` norm. -/
private theorem norm_toLp_le_of_cot_le [TopologicalSpace ι] [CompactSpace ι]
    (hsymm : SymmetricLaw 𝕜 id ν) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) [Fact (1 ≤ s)] (hs : s ≠ ∞)
    (hC : cot E ν s s ≤ C) (x : ι → E)
    (T : C(ι, 𝕜) →L[𝕜] Lp E s (Measure.pi fun _ : ι ↦ ν))
    (hT : ∀ g, ‖T g‖ₑ = lawNorm ν s (fun i ↦ g i • x i)) {m : ℕ} (f : Fin m → C(ι, 𝕜)) :
    ‖WithLp.toLp s (fun j ↦ T (f j))‖ ≤
      C * (lawNorm ν s x).toReal * weakLpNorm (𝕜 := 𝕜) 1 f := by
  have hmem : MemLp id s ν := MemLp.of_bound aestronglyMeasurable_id 1 (by simpa using hν)
  -- The finite cotype test of `E`, in the form used by the Bochner transfer.
  have hcot (y : Fin m → E) : eLpNorm y s Measure.count ≤
      C * eLpNorm (fun z : Fin m → 𝕜 ↦ ∑ j, z j • y j) s (Measure.pi fun _ ↦ ν) := by
    have h := (hmem.ofReal_norm_toLp_le_cot_mul (ne_top_of_le_ne_top ENNReal.coe_ne_top hC)
      y).trans (mul_le_mul_of_nonneg_right hC (zero_le))
    rwa [lawNorm_def, ofReal_norm, ← eLpNorm_count_eq_enorm_toLp] at h
  have hB := eLpNorm_lp_le_of_cotype_bound (ξ := fun j (z : Fin m → 𝕜) ↦ z j)
    (fun j ↦ (measurable_pi_apply j).aestronglyMeasurable) hcot (fun j ↦ T (f j)) hs le_rfl
  rw [max_self, eLpNorm_count_eq_enorm_toLp] at hB
  -- Every randomized sum of the images is bounded by `‖T‖` times the weak `ℓ¹` norm.
  have hunit : ∀ᵐ z ∂Measure.pi (fun _ : Fin m ↦ ν), ∀ j, ‖z j‖ ≤ 1 :=
    ae_all_iff.2 fun j ↦
      (measurePreserving_eval (fun _ : Fin m ↦ ν) j).quasiMeasurePreserving.ae hν
  have hR : eLpNorm (fun z : Fin m → 𝕜 ↦ ∑ j, z j • T (f j)) s (Measure.pi fun _ ↦ ν) ≤
      ENNReal.ofReal (‖T‖ * weakLpNorm (𝕜 := 𝕜) 1 f) := by
    refine (eLpNorm_le_of_ae_bound (C := ‖T‖ * weakLpNorm (𝕜 := 𝕜) 1 f)
      (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
        (measurable_pi_apply j).aestronglyMeasurable.smul_const _)
      (hunit.mono fun z hz ↦ ?_)).trans (by simp)
    simp_rw [← map_smul, ← _root_.map_sum]
    exact (T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_sum_smul_le_weakLpNorm_one f hz) (norm_nonneg T))
  have hTn := norm_le_toReal_lawNorm hsymm Fact.out x (hmem.lawNorm_ne_top x) T hT
  have h := hB.trans (mul_le_mul' le_rfl hR)
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)] at h
  refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h).trans ?_
  rw [mul_assoc]
  gcongr

/-- **Pisier's domination for random sums.** Let the coefficient law `ν` be invariant under all
scalars of modulus one and supported in the closed unit ball, and let `E` have cotype `q` with
constant `C` for `ν`, where `1 ≤ q < ∞`. Then for every finite tuple `x` some probability measure
`μ` on the index set dominates all coefficient changes:
`H_q((aᵢ xᵢ)ᵢ) ≤ q ^ (1 / q) C H_q(x) ∫₀^∞ μ {i | |aᵢ| > t} ^ (1 / q) dt` for every `a`. -/
theorem exists_isProbabilityMeasure_lawNorm_smul_le [Nonempty ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hsymm : SymmetricLaw 𝕜 id ν) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1)
    (hq : 1 ≤ q) (hC : cot E ν (.ofReal q) (.ofReal q) ≤ C) (x : ι → E) :
    ∃ μ : Measure ι, IsProbabilityMeasure μ ∧ ∀ a : ι → 𝕜,
      lawNorm ν (.ofReal q) (fun i ↦ a i • x i) ≤
        ENNReal.ofReal (q ^ (1 / q)) * C * lawNorm ν (.ofReal q) x *
          ∫⁻ t in Ioi (0 : ℝ), μ {i | ENNReal.ofReal t < ‖a i‖ₑ} ^ (1 / q) := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq⟩
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hmem : MemLp id (.ofReal q) ν := MemLp.of_bound aestronglyMeasurable_id 1 (by simpa using hν)
  have hx := hmem.lawNorm_ne_top x
  obtain ⟨T, hT⟩ := exists_synthesis hmem x
  obtain ⟨μ, hμ, -, hmix⟩ := T.exists_isProbabilityMeasure_mixed_bound_of_summing
    ENNReal.ofReal_ne_top fun _ ↦ norm_toLp_le_of_cot_le hsymm hν ENNReal.ofReal_ne_top hC x T hT
  rw [ENNReal.toReal_ofReal hq0.le] at hmix
  refine ⟨μ, hμ, fun a ↦ ?_⟩
  -- Pass from Pisier's mixed domination to domination by the tail integral.
  have hLor := T.eNorm_apply_le_mul_setLIntegral_of_forall_le μ hq
    (C := ENNReal.ofReal (q ^ (1 / q)) * C * lawNorm ν (.ofReal q) x) (fun g ↦ ?_)
    ⟨a, continuous_of_discreteTopology⟩
  · simpa [hT] using hLor
  have hexp : 0 ≤ 1 - 1 / q := sub_nonneg.2 (div_le_one_of_le₀ hq hq0.le)
  have h₁ : ENNReal.ofReal ((∫ t, ‖g t‖ ∂μ) ^ (1 / q)) = (∫⁻ t, ‖g t‖ₑ ∂μ) ^ (1 / q) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ofReal_integral_norm_eq_lintegral_eNorm .of_finite]
  have h₂ : ENNReal.ofReal (‖g‖ ^ (1 - 1 / q)) = ‖g‖ₑ ^ (1 - 1 / q) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hexp, ofReal_norm]
  have h₃ : ENNReal.ofReal (C * (lawNorm ν (.ofReal q) x).toReal) =
      C * lawNorm ν (.ofReal q) x := by
    rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hx]
  calc ‖T g‖ₑ = ENNReal.ofReal ‖T g‖ := (ofReal_norm _).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hmix g)
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), h₁, h₂, h₃, ← mul_assoc]

section FunctionCoefficients

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [Fintype ι] in
/-- The distribution function `(t, w) ↦ ρ {i | |gᵢ(w)| > t}` of finitely many measurable functions
under a measure on the index set is jointly measurable. -/
private theorem measurable_measure_setOf_lt [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (ρ : Measure ι) {g : ι → Ω → 𝕜} (hg : ∀ i, Measurable (g i)) :
    Measurable fun p : ℝ × Ω ↦ ρ {i | ENNReal.ofReal p.1 < ‖g i p.2‖ₑ} := by
  let := Fintype.ofFinite ι
  classical
  simp only [measure_setOf_eq_sum_ite]
  exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite
    (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst)
      ((hg i).eNorm.comp measurable_snd)) measurable_const measurable_const

omit [Fintype ι] in
/-- **Minkowski's inequality in the level variable**, for an s-finite measure. For a probability
`ρ` on the index set and measurable coefficient functions `gᵢ`, the `L^q` norm of
`w ↦ ∫₀^∞ ρ {i | |gᵢ(w)| > t} ^ (1 / q) dt` is at most `∫₀^∞ maxᵢ μ {|gᵢ| > t} ^ (1 / q) dt`. -/
private theorem eLpNorm_setLIntegral_measure_le_of_sFinite [Finite ι] [SFinite μ]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (ρ : Measure ι) [IsProbabilityMeasure ρ]
    (hq : 1 ≤ q) {g : ι → Ω → 𝕜} (hg : ∀ i, Measurable (g i)) :
    eLpNorm (fun w ↦ ∫⁻ t in Ioi (0 : ℝ), ρ {i | ENNReal.ofReal t < ‖g i w‖ₑ} ^ (1 / q))
        (.ofReal q) μ ≤
      ∫⁻ t in Ioi (0 : ℝ), (⨆ i, μ {w | ENNReal.ofReal t < ‖g i w‖ₑ}) ^ (1 / q) := by
  let := Fintype.ofFinite ι
  classical
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let F : ℝ × Ω → ℝ≥0∞ := fun p ↦ ρ {i | ENNReal.ofReal p.1 < ‖g i p.2‖ₑ} ^ (1 / q)
  have hF : Measurable F := (measurable_measure_setOf_lt ρ hg).pow_const _
  have hFw (t : ℝ) : Measurable fun w ↦ F (t, w) := hF.comp measurable_prodMk_left
  have hFt (w : Ω) : Measurable fun t ↦ F (t, w) := hF.comp measurable_prodMk_right
  -- The `L^q` norm in `w` at each level `t`.
  have hlev (t : ℝ) : eLpNorm (fun w ↦ F (t, w)) (.ofReal q) μ =
      (∫⁻ w, ρ {i | ENNReal.ofReal t < ‖g i w‖ₑ} ∂μ) ^ (1 / q) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top
      (hFw t).aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
    simp only [F, eNorm_eq_self, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  have hlevm : Measurable fun t ↦ eLpNorm (fun w ↦ F (t, w)) (.ofReal q) μ := by
    simp only [hlev]
    exact (measurable_measure_setOf_lt ρ hg).lintegral_prod_right'.pow_const _
  have hswap := eLpNorm_eLpNorm_swap_le (μ := volume.restrict (Ioi (0 : ℝ))) (ν := μ) (p := 1)
    (q := .ofReal q) hF.aestronglyMeasurable (by simpa using ENNReal.ofReal_le_ofReal hq)
  rw [eLpNorm_one_eq_lintegral_eNorm hlevm.aestronglyMeasurable] at hswap
  refine (le_of_eq ?_).trans (hswap.trans (lintegral_mono fun t ↦ ?_))
  · congr 1
    funext w
    rw [eLpNorm_one_eq_lintegral_eNorm (hFt w).aestronglyMeasurable]
    simp [F]
  -- At each level, `ρ` averages the distribution functions of the `gᵢ`.
  rw [eNorm_eq_self, hlev]
  gcongr
  simp only [measure_setOf_eq_sum_ite]
  rw [lintegral_finsetSum _ fun i _ ↦
    Measurable.ite (measurableSet_lt measurable_const (hg i).eNorm) measurable_const
      measurable_const]
  calc ∑ i, ∫⁻ w, (if ENNReal.ofReal t < ‖g i w‖ₑ then ρ {i} else 0) ∂μ
      = ∑ i, ρ {i} * μ {w | ENNReal.ofReal t < ‖g i w‖ₑ} := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← lintegral_indicator_const (measurableSet_lt measurable_const (hg i).eNorm)]
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    _ ≤ ∑ i, ρ {i} * ⨆ j, μ {w | ENNReal.ofReal t < ‖g j w‖ₑ} :=
        Finset.sum_le_sum fun i _ ↦ by
          gcongr
          exact le_iSup (fun j ↦ μ {w | ENNReal.ofReal t < ‖g j w‖ₑ}) i
    _ = _ := by rw [← Finset.sum_mul, Measure.sum_singleton_eq_one, one_mul]

omit [Fintype ι] in
/-- **Minkowski's inequality in the level variable**, for an arbitrary measure: the bound of
`eLpNorm_setLIntegral_measure_le_of_sFinite` holds whenever its right side is finite, since the
coefficient functions are then carried by a σ-finite part of `μ`. -/
private theorem eLpNorm_setLIntegral_measure_le [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (ρ : Measure ι) [IsProbabilityMeasure ρ] (hq : 1 ≤ q)
    {g : ι → Ω → 𝕜} (hg : ∀ i, Measurable (g i))
    (hJ : ∫⁻ t in Ioi (0 : ℝ), (⨆ i, μ {w | ENNReal.ofReal t < ‖g i w‖ₑ}) ^ (1 / q) ≠ ∞) :
    eLpNorm (fun w ↦ ∫⁻ t in Ioi (0 : ℝ), ρ {i | ENNReal.ofReal t < ‖g i w‖ₑ} ^ (1 / q))
        (.ofReal q) μ ≤
      ∫⁻ t in Ioi (0 : ℝ), (⨆ i, μ {w | ENNReal.ofReal t < ‖g i w‖ₑ}) ^ (1 / q) := by
  let := Fintype.ofFinite ι
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let u : Ω → ℝ≥0∞ := fun w ↦ ⨆ i, ‖g i w‖ₑ
  -- Every superlevel set of positive height has finite measure, since `t ↦ maxᵢ μ {|gᵢ| > t}`
  -- decreases and its power has finite integral.
  have hfin (t : ℝ) (ht : 0 < t) : (⨆ i, μ {w | ENNReal.ofReal t < ‖g i w‖ₑ}) ≠ ∞ := by
    intro htop
    refine hJ (eq_top_iff.2 ((le_of_eq ?_).trans
      (lintegral_mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) t ⊆ Ioi 0))))
    rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ ∞) fun s hs ↦ ?_, setLIntegral_const]
    · simp [ht]
    have : (⨆ i, μ {w | ENNReal.ofReal s < ‖g i w‖ₑ}) = ∞ := eq_top_iff.2 (htop ▸ iSup_mono
      fun i ↦ measure_mono fun w hw ↦ (ENNReal.ofReal_le_ofReal hs.2).trans_lt hw)
    simp [this, hq0]
  have : SigmaFinite (μ.restrict {w | 0 < u w}) := by
    refine sigmaFinite_restrict_pos_of_measure_lt_ne_top
      (Measurable.iSup fun i ↦ (hg i).eNorm).aemeasurable fun n ↦ ?_
    have hc : ((n : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal ((n : ℝ) + 1)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity)]
      norm_cast
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card ι))
      (hfin ((n : ℝ) + 1)⁻¹ (by positivity))) ?_
    calc μ {w | ((n : ℝ≥0∞) + 1)⁻¹ < u w}
        = μ (⋃ i, {w | ENNReal.ofReal ((n : ℝ) + 1)⁻¹ < ‖g i w‖ₑ}) := by
          simp only [hc, u, lt_iSup_iff, ofPred_exists]
      _ ≤ ∑ i, μ {w | ENNReal.ofReal ((n : ℝ) + 1)⁻¹ < ‖g i w‖ₑ} :=
          measure_iUnion_fintype_le μ _
      _ ≤ ∑ _i : ι, ⨆ j, μ {w | ENNReal.ofReal ((n : ℝ) + 1)⁻¹ < ‖g j w‖ₑ} :=
          Finset.sum_le_sum fun i _ ↦
            le_iSup (fun j ↦ μ {w | ENNReal.ofReal ((n : ℝ) + 1)⁻¹ < ‖g j w‖ₑ}) i
      _ = _ := by simp
  -- Off `{u > 0}` every coefficient vanishes, so the integrand does too.
  have hsupp : Function.support (fun w ↦ ∫⁻ t in Ioi (0 : ℝ),
      ρ {i | ENNReal.ofReal t < ‖g i w‖ₑ} ^ (1 / q)) ⊆ {w | 0 < u w} := by
    intro w hw
    by_contra h0
    have hzero (i : ι) : ‖g i w‖ₑ = 0 :=
      le_antisymm ((le_iSup (fun j ↦ ‖g j w‖ₑ) i).trans (not_lt.1 h0)) zero_le
    simp [hzero, hq0] at hw
  rw [← eLpNorm_restrict_eq_of_support_subset
    ((measurable_measure_setOf_lt ρ hg).pow_const _).lintegral_prod_left'.aestronglyMeasurable
    hsupp]
  refine (eLpNorm_setLIntegral_measure_le_of_sFinite ρ hq hg).trans (lintegral_mono fun t ↦ ?_)
  gcongr with i
  exact Measure.restrict_le_self

/-- **Random sums with function coefficients, tail form.** Let the coefficient law `ν` be
invariant under all scalars of modulus one and supported in the closed unit ball, and let `E` have
cotype `q` with constant `C` for `ν`, where `1 ≤ q < ∞`. For finitely many a.e. strongly measurable
scalar functions `fᵢ` on an arbitrary measure space,
`‖w ↦ H_q((fᵢ(w) xᵢ)ᵢ)‖_q ≤ q ^ (1 / q) C H_q(x) ∫₀^∞ maxᵢ μ {|fᵢ| > t} ^ (1 / q) dt`. -/
theorem eLpNorm_lawNorm_smul_le_mul_setLIntegral_iSup (hsymm : SymmetricLaw 𝕜 id ν)
    (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (hq : 1 ≤ q) (hC : cot E ν (.ofReal q) (.ofReal q) ≤ C)
    {f : ι → Ω → 𝕜} (hf : ∀ i, AEStronglyMeasurable (f i) μ) (x : ι → E) :
    eLpNorm (fun w ↦ lawNorm ν (.ofReal q) (fun i ↦ f i w • x i)) (.ofReal q) μ ≤
      ENNReal.ofReal (q ^ (1 / q)) * C * lawNorm ν (.ofReal q) x *
        ∫⁻ t in Ioi (0 : ℝ), (⨆ i, μ {w | ENNReal.ofReal t < ‖f i w‖ₑ}) ^ (1 / q) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  let : MeasurableSpace ι := ⊤
  obtain ⟨ρ, hρ, hdom⟩ := exists_isProbabilityMeasure_lawNorm_smul_le hsymm hν hq hC x
  -- Replace the coefficients by measurable representatives.
  let g : ι → Ω → 𝕜 := fun i ↦ (hf i).mk (f i)
  have hg (i : ι) : Measurable (g i) := (hf i).stronglyMeasurable_mk.measurable
  have hfg : ∀ᵐ w ∂μ, ∀ i, f i w = g i w := ae_all_iff.2 fun i ↦ (hf i).ae_eq_mk
  have htail (t : ℝ) (i : ι) :
      μ {w | ENNReal.ofReal t < ‖f i w‖ₑ} = μ {w | ENNReal.ofReal t < ‖g i w‖ₑ} :=
    measure_congr (hfg.mono fun w hw ↦ (congrArg (fun a ↦ ENNReal.ofReal t < ‖a‖ₑ) (hw i)).to_iff)
  have hM : eLpNorm (fun w ↦ lawNorm ν (.ofReal q) (fun i ↦ f i w • x i)) (.ofReal q) μ =
      eLpNorm (fun w ↦ lawNorm ν (.ofReal q) (fun i ↦ g i w • x i)) (.ofReal q) μ :=
    eLpNorm_congr_ae (hfg.mono fun w hw ↦ by simp only [hw])
  simp only [hM, htail]
  set K := ENNReal.ofReal (q ^ (1 / q)) * C * lawNorm ν (.ofReal q) x
  -- The domination by `ρ` holds at every point, with a constant independent of the point.
  have hle : eLpNorm (fun w ↦ lawNorm ν (.ofReal q) (fun i ↦ g i w • x i)) (.ofReal q) μ ≤
      K * eLpNorm (fun w ↦ ∫⁻ t in Ioi (0 : ℝ), ρ {i | ENNReal.ofReal t < ‖g i w‖ₑ} ^ (1 / q))
        (.ofReal q) μ := by
    rw [← eLpNorm_const_mul_ennreal_of_pos (by simpa using zero_lt_one.trans_le hq)]
    exact eLpNorm_mono_eNorm ((measurable_lawNorm_smul ENNReal.ofReal_ne_top x).comp
      (Measurable.of_eval hg)).aestronglyMeasurable fun w ↦ by
        simpa only [eNorm_eq_self] using hdom fun i ↦ g i w
  rcases eq_or_ne K 0 with hK | hK
  · exact hle.trans (by simp [hK])
  rcases eq_or_ne (∫⁻ t in Ioi (0 : ℝ), (⨆ i, μ {w | ENNReal.ofReal t < ‖g i w‖ₑ}) ^ (1 / q)) ∞
    with hJ | hJ
  · rw [hJ, ENNReal.mul_top hK]
    exact le_top
  exact hle.trans (mul_le_mul' le_rfl (eLpNorm_setLIntegral_measure_le ρ hq hg hJ))

omit [Fintype ι] in
/-- On a probability space with finitely many atoms, the `L^r` norm in `w` of the `ℓ^r(ρ)` norms of
`(fᵢ(w))ᵢ` is at most the largest `L^r` norm of the `fᵢ`. -/
private theorem eLpNorm_eLpNorm_le_iSup [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ρ : Measure ι) [IsProbabilityMeasure ρ] {r : ℝ} (hr : 0 < r) {f : ι → Ω → 𝕜}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    eLpNorm (fun w ↦ eLpNorm (fun i ↦ f i w) (.ofReal r) ρ) (.ofReal r) μ ≤
      ⨆ i, eLpNorm (f i) (.ofReal r) μ := by
  let := Fintype.ofFinite ι
  have hr0 : ENNReal.ofReal r ≠ 0 := by simpa using hr
  have hN (w : Ω) : eLpNorm (fun i ↦ f i w) (.ofReal r) ρ =
      (∑ i, ‖f i w‖ₑ ^ r * ρ {i}) ^ (1 / r) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 ENNReal.ofReal_ne_top
      (.of_discrete), lintegral_fintype, ENNReal.toReal_ofReal hr.le]
  have hm (i : ι) : AEMeasurable (fun w ↦ ‖f i w‖ₑ ^ r * ρ {i}) μ :=
    ((hf i).aemeasurable.eNorm.pow_const r).mul_const _
  simp only [hN]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 ENNReal.ofReal_ne_top
    ((Finset.aemeasurable_fun_sum _ fun i _ ↦ hm i).pow_const _).aestronglyMeasurable,
    ENNReal.toReal_ofReal hr.le, one_div, ENNReal.rpow_inv_le_iff hr]
  simp only [eNorm_eq_self, ← ENNReal.rpow_mul, inv_mul_cancel₀ hr.ne', ENNReal.rpow_one]
  rw [lintegral_finsetSum' _ fun i _ ↦ hm i]
  calc ∑ i, ∫⁻ w, ‖f i w‖ₑ ^ r * ρ {i} ∂μ
      = ∑ i, (∫⁻ w, ‖f i w‖ₑ ^ r ∂μ) * ρ {i} :=
        Finset.sum_congr rfl fun i _ ↦
          lintegral_mul_const'' _ ((hf i).aemeasurable.eNorm.pow_const r)
    _ ≤ ∑ i, (⨆ j, eLpNorm (f j) (.ofReal r) μ) ^ r * ρ {i} := by
        gcongr with i
        rw [← ENNReal.rpow_inv_le_iff hr, ← one_div, ← ENNReal.toReal_ofReal hr.le,
          ← eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 ENNReal.ofReal_ne_top (hf i),
          ENNReal.toReal_ofReal hr.le]
        exact le_iSup (fun j ↦ eLpNorm (f j) (.ofReal r) μ) i
    _ = _ := by rw [← Finset.mul_sum, Measure.sum_singleton_eq_one, mul_one]

/-- **Random sums with function coefficients, `L^r` form.** Let the coefficient law `ν` be
invariant under all scalars of modulus one and supported in the closed unit ball, and let `E` have
cotype `q` with constant `C` for `ν`, where `1 ≤ q < r < ∞`. For finitely many a.e. strongly
measurable scalar functions `fᵢ` on an arbitrary measure space,
`‖w ↦ H_q((fᵢ(w) xᵢ)ᵢ)‖_r ≤ q ^ (1 / q) L(q, r) C H_q(x) maxᵢ ‖fᵢ‖_r`, where
`L(q, r) = TauCeti.lorentzEmbeddingConstant q r`. -/
theorem eLpNorm_lawNorm_smul_le_mul_iSup_eLpNorm (hsymm : SymmetricLaw 𝕜 id ν)
    (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (hq : 1 ≤ q) {r : ℝ} (hqr : q < r)
    (hC : cot E ν (.ofReal q) (.ofReal q) ≤ C) {f : ι → Ω → 𝕜}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (x : ι → E) :
    eLpNorm (fun w ↦ lawNorm ν (.ofReal q) (fun i ↦ f i w • x i)) (.ofReal r) μ ≤
      ENNReal.ofReal (q ^ (1 / q) * lorentzEmbeddingConstant q r) * C *
        lawNorm ν (.ofReal q) x * ⨆ i, eLpNorm (f i) (.ofReal r) μ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  let : MeasurableSpace ι := ⊤
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hr : 0 < r := hq0.trans hqr
  obtain ⟨ρ, hρ, hdom⟩ := exists_isProbabilityMeasure_lawNorm_smul_le hsymm hν hq hC x
  set A := ENNReal.ofReal (q ^ (1 / q)) * C * lawNorm ν (.ofReal q) x
  set K := A * ENNReal.ofReal (lorentzEmbeddingConstant q r)
  -- The tail integral under `ρ` is the normalized Lorentz gauge, bounded by the `ℓ^r(ρ)` norm.
  have hpt (w : Ω) : lawNorm ν (.ofReal q) (fun i ↦ f i w • x i) ≤
      K * eLpNorm (fun i ↦ f i w) (.ofReal r) ρ := by
    refine (hdom _).trans ?_
    rw [mul_assoc A]
    have he := eLorentzNorm_div_le_lorentzEmbeddingConstant_mul_eLpNorm
      (f := fun i ↦ f i w) (μ := ρ) hq0 hqr (hq.trans_lt hqr)
    have hΦ := (ENNReal.eq_div_iff (by simpa using hq0) ENNReal.ofReal_ne_top).2
      (eLorentzNorm_one_eq_lintegral_distribution (f := fun i ↦ f i w) (μ := ρ) .of_discrete
        hq0).symm
    rw [← hΦ] at he
    exact mul_le_mul' le_rfl he
  calc eLpNorm (fun w ↦ lawNorm ν (.ofReal q) (fun i ↦ f i w • x i)) (.ofReal r) μ
      ≤ eLpNorm (fun w ↦ K * eLpNorm (fun i ↦ f i w) (.ofReal r) ρ) (.ofReal r) μ :=
        eLpNorm_mono_eNorm ((measurable_lawNorm_smul ENNReal.ofReal_ne_top x).comp_aemeasurable
          (AEMeasurable.of_eval fun i ↦ (hf i).aemeasurable)).aestronglyMeasurable
          fun w ↦ by simpa only [eNorm_eq_self] using hpt w
    _ = K * eLpNorm (fun w ↦ eLpNorm (fun i ↦ f i w) (.ofReal r) ρ) (.ofReal r) μ :=
        eLpNorm_const_mul_ennreal_of_pos (by simpa using hr)
    _ ≤ K * ⨆ i, eLpNorm (f i) (.ofReal r) μ := mul_le_mul' le_rfl (eLpNorm_eLpNorm_le_iSup ρ hr hf)
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity)]
        ring

end FunctionCoefficients

end TauCeti.TypeCotype
