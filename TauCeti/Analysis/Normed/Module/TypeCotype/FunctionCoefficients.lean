/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.Symmetry
public import TauCeti.MeasureTheory.Function.Lorentz.Embedding
import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.PisierDomination
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lorentz.Distribution
import TauCeti.MeasureTheory.Function.Lorentz.MixedDomination
import TauCeti.MeasureTheory.Function.Lorentz.JointTail
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.FiniteSum
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.Independence.PhaseContraction
import TauCeti.Probability.RandomSums.UnitRandomization

/-!
# Random sums with function coefficients under finite cotype

Let `ν` be a coefficient law on `𝕜 = ℝ` or `ℂ` that is invariant under all scalars of modulus
one and takes values in the closed unit ball, such as real signs or complex Haar phases. Write
`H_q(x) = lawNorm ν q x` for the `L^q` norm of a random sum `∑ ξᵢ xᵢ` with independent
coefficients of law `ν`, and suppose that `E` has cotype `q` with optimal constant
`cot E ν q q ≤ C`, where `1 ≤ q < ∞`.

For a tuple `x` indexed by a nonempty finite set `ι`, the map `a ↦ H_q((aᵢ xᵢ)ᵢ)` on scalar
tuples is the norm of an operator on `C(ι, 𝕜)` that is `(q, 1)`-summing with constant `C H_q(x)`,
by the cotype of the Bochner space `L^q(E)`. Pisier's domination theorem on `ι` then yields a
probability
`ρ` on the index set with
`H_q((aᵢ xᵢ)ᵢ) ≤ q ^ (1 / q) C H_q(x) ∫₀^∞ ρ {i | |aᵢ| > t} ^ (1 / q) dt`
(`TauCeti.TypeCotype.exists_isProbabilityMeasure_lawNorm_smul_le`). Since `ρ` does not depend on
`a`, substituting values `aᵢ = fᵢ(w)` of a.e. strongly measurable scalar functions on an
arbitrary measure space `(Ω, μ)` bounds the moment of the random sum with function coefficients:

* `TauCeti.TypeCotype.eLpNorm_lawNorm_smul_le_mul_setLIntegral_iSup`: the `L^q` norm of
  `w ↦ H_q((fᵢ(w) xᵢ)ᵢ)` is at most `q ^ (1 / q) C H_q(x) ∫₀^∞ maxᵢ μ {|fᵢ| > t} ^ (1 / q) dt`;
* `TauCeti.TypeCotype.eLpNorm_lawNorm_smul_le_mul_iSup_eLpNorm`: for `q < r < ∞`, its `L^r` norm
  is at most `q ^ (1 / q) L(q, r) C H_q(x) maxᵢ ‖fᵢ‖_r`, where `L(q, r)` is the sharp constant
  `TauCeti.lorentzEmbeddingConstant q r` of the embedding of `L^r` into the normalized Lorentz
  gauge `‖·‖_{q,1} / q`.

The first bound uses Minkowski's inequality in the level variable, and the second the sharp
Lorentz embedding under the probability `ρ` on the index set. No integrability of the `fᵢ` is
assumed, no σ-finiteness of the measure, and no completeness of `E`.

Conversely, the tail bound characterizes the cotype constant
(`TauCeti.TypeCotype.cot_le_of_forall_eLpNorm_lawNorm_smul_le`): if `ν` has `q`-th moment one
and the tail bound holds with a multiplier `A` in place of `q ^ (1 / q) C` for all coefficients
in the Lorentz class `L^{q,1}(μ)`, on a measure space carrying arbitrarily long families of
disjoint sets of a common positive finite measure, then `cot E ν q q ≤ A`. Testing indicators of
`n` such sets, normalized to have tail integral one, recovers the cotype inequality at length `n`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.2.6 and Corollary 7.2.7, pp. 79–81.
* G. Pisier, *Factorization of operators through `L_{p∞}` or `L_{p1}` and non-commutative
  generalizations*, Math. Ann. 276 (1986), 105–136.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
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
private theorem norm_le_toReal_lawNorm [TopologicalSpace ι]
    (hsymm : SymmetricLaw 𝕜 id ν) (hs : 1 ≤ s) (x : ι → E) (hx : lawNorm ν s x ≠ ∞)
    {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (T : C(ι, 𝕜) →L[𝕜] F)
    (hT : ∀ g, ‖T g‖ₑ = lawNorm ν s (fun i ↦ g i • x i)) :
    ‖T‖ ≤ (lawNorm ν s x).toReal := by
  borelize E
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
  · simp [Subsingleton.elim T 0]
  -- The summands `zᵢ • xᵢ` are independent and invariant under unit scalars under the product
  -- law, so the contraction principle applies to the coefficients `g i`.
  have hind : iIndepFun (fun i (z : ι → 𝕜) ↦ z i • x i) (Measure.pi fun _ : ι ↦ ν) :=
    (iIndepFun_pi (X := fun _ (z : 𝕜) ↦ z) fun _ ↦ aemeasurable_id).comp
      (fun i (c : 𝕜) ↦ c • x i) fun _ ↦ by fun_prop
  have hsym (i : ι) (c : 𝕜) (hc : ‖c‖ = 1) : IdentDistrib (fun z : ι → 𝕜 ↦ c • z i • x i)
      (fun z ↦ z i • x i) (Measure.pi fun _ : ι ↦ ν) (Measure.pi fun _ : ι ↦ ν) := by
    have hcoord : IdentDistrib (fun z : ι → 𝕜 ↦ z i) id (Measure.pi fun _ : ι ↦ ν) ν :=
      (measurePreserving_eval _ i).hasLaw.identDistrib (MeasurePreserving.id ν).hasLaw
    have h := symmetricLaw_iff.1 (SymmetricLaw.of_identDistrib hcoord hsymm) c hc
    simpa only [Function.comp_def, smul_assoc] using h.comp (measurable_smul_const (x i))
  have h : ‖T‖ₑ ≤ lawNorm ν s x := T.opENorm_le_bound fun g ↦ by
    rw [hT, mul_comm, lawNorm_def, lawNorm_def]
    simp_rw [smul_comm _ (g _)]
    exact hind.eLpNorm_sum_smul_le_of_phase_invariant_except_one
      (fun i ↦ (by fun_prop : Continuous fun z : ι → 𝕜 ↦ z i • x i).aestronglyMeasurable) j
      (fun i _ ↦ hsym i) (M := ‖g‖₊) (fun i ↦ g.norm_coe_le_norm i) hs
  simpa only [toReal_eNorm] using ENNReal.toReal_mono hx h

/-- An operator from `C(ι, 𝕜)` to the Bochner space of the product law whose norm at each `g` is
the random norm of `(g i • x i)ᵢ` is `(s, 1)`-summing with constant `C H_s(x)` when `E` has
cotype `s` with constant `C`: the Bochner space inherits the cotype, and every randomized sum of
the inputs has supremum norm at most their weak `ℓ¹` norm. -/
private theorem norm_toLp_le_of_cot_le [TopologicalSpace ι]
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
    have h := (hmem.cot_le_iff ENNReal.coe_ne_top).mp hC m y
    rwa [lawNorm_def, ofReal_norm, ← eLpNorm_count_eq_enorm_toLp] at h
  have hB := eLpNorm_lp_le_of_cotype_bound (ξ := fun j (z : Fin m → 𝕜) ↦ z j)
    (fun j ↦ (measurable_pi_apply j).aestronglyMeasurable) hcot (fun j ↦ T (f j)) hs le_rfl
  rw [max_self, eLpNorm_count_eq_enorm_toLp] at hB
  -- Every randomized sum of the images is bounded by `‖T‖` times the weak `ℓ¹` norm.
  have hunit : ∀ᵐ z ∂Measure.pi (fun _ : Fin m ↦ ν), ∀ j, ‖z j‖ ≤ 1 :=
    Measure.ae_pi_of_ae fun _ ↦ hν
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
constant `C` for `ν`, where `1 ≤ q < ∞`. Then for every tuple `x` on a nonempty finite index set,
some probability measure `ρ` on that index set dominates all coefficient changes:
`H_q((aᵢ xᵢ)ᵢ) ≤ q ^ (1 / q) C H_q(x) ∫₀^∞ ρ {i | |aᵢ| > t} ^ (1 / q) dt` for every `a`. -/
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
  have hbound (g : C(ι, 𝕜)) : ‖T g‖ₑ ≤
      (ENNReal.ofReal (q ^ (1 / q)) * C * lawNorm ν (.ofReal q) x) *
        (∫⁻ i, ‖g i‖ₑ ∂μ) ^ (1 / q) * ‖g‖ₑ ^ (1 - 1 / q) := by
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
  have hLor := T.eNorm_apply_le_mul_setLIntegral_of_forall_le μ hq hbound
    ⟨a, continuous_of_discreteTopology⟩
  simpa only [hT, ContinuousMap.coe_mk] using hLor

section FunctionCoefficients

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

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
  have hle : eLpNorm (fun w ↦ lawNorm ν (.ofReal q) (fun i ↦ f i w • x i)) (.ofReal q) μ ≤
      ENNReal.ofReal (q ^ (1 / q)) * C * lawNorm ν (.ofReal q) x *
        eLpNorm (fun w ↦ ∫⁻ t in Ioi (0 : ℝ), ρ {i | ENNReal.ofReal t < ‖f i w‖ₑ} ^ (1 / q))
          (.ofReal q) μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (.ofReal q)
      ((measurable_lawNorm_smul x).comp_aemeasurable
        (AEMeasurable.of_eval fun i ↦ (hf i).aemeasurable)).aestronglyMeasurable
      (.of_forall fun w ↦ by simpa only [eNorm_eq_self] using hdom fun i ↦ f i w)
  exact hle.trans (mul_le_mul' le_rfl (eLpNorm_setLIntegral_measure_le ρ hq (fun i ↦ (hf i).eNorm)))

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
      ≤ K * eLpNorm (fun w ↦ eLpNorm (fun i ↦ f i w) (.ofReal r) ρ) (.ofReal r) μ :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (.ofReal r)
          ((measurable_lawNorm_smul x).comp_aemeasurable
            (AEMeasurable.of_eval fun i ↦ (hf i).aemeasurable)).aestronglyMeasurable
          (.of_forall fun w ↦ by simpa only [eNorm_eq_self] using hpt w)
    _ ≤ K * ⨆ i, eLpNorm (f i) (.ofReal r) μ :=
      mul_le_mul' le_rfl (eLpNorm_eLpNorm_le_iSup ρ ENNReal.ofReal_ne_top hf)
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity)]
        ring

end FunctionCoefficients

section DisjointTests

open Function

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Indicators of sets of measure `b` with a common value `a` have joint tail integral at most
`‖a‖ₑ * b ^ (1 / q)`. -/
private theorem setLIntegral_iSup_measure_indicator_le {n : ℕ} (hq : 0 < q) {b : ℝ≥0∞}
    {s : Fin n → Set Ω} (hs : ∀ i, μ (s i) = b) (a : 𝕜) :
    ∫⁻ t in Ioi (0 : ℝ), (⨆ i, μ {w | ENNReal.ofReal t < ‖(s i).indicator (fun _ ↦ a) w‖ₑ}) ^
      (1 / q) ≤ ‖a‖ₑ * b ^ (1 / q) := by
  have hpt (t : ℝ) (ht : 0 < t) :
      (⨆ i, μ {w | ENNReal.ofReal t < ‖(s i).indicator (fun _ ↦ a) w‖ₑ}) ^ (1 / q) ≤
        (Iio ‖a‖).indicator (fun _ ↦ b ^ (1 / q)) t := by
    by_cases hta : t < ‖a‖
    · rw [indicator_of_mem hta]
      refine ENNReal.rpow_le_rpow (iSup_le fun i ↦ (measure_mono fun w hw ↦ ?_).trans (hs i).le)
        (by positivity)
      by_contra hwi
      simp [indicator_of_notMem hwi] at hw
    · rw [indicator_of_notMem hta]
      have hzero (i : Fin n) : μ {w | ENNReal.ofReal t < ‖(s i).indicator (fun _ ↦ a) w‖ₑ} = 0 := by
        refine measure_mono_null (fun w hw ↦ hta ?_) measure_empty
        by_cases hwi : w ∈ s i
        · rw [mem_ofPred_eq, indicator_of_mem hwi, ← ofReal_norm] at hw
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).1 hw
        · simp [indicator_of_notMem hwi] at hw
      simp [hzero, hq]
  calc ∫⁻ t in Ioi (0 : ℝ), (⨆ i, μ {w | ENNReal.ofReal t <
        ‖(s i).indicator (fun _ ↦ a) w‖ₑ}) ^ (1 / q)
      ≤ ∫⁻ t in Ioi (0 : ℝ), (Iio ‖a‖).indicator (fun _ ↦ b ^ (1 / q)) t :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ = ‖a‖ₑ * b ^ (1 / q) := by
        rw [lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
          Iio_inter_Ioi, Real.volume_Ioo, sub_zero, ofReal_norm, mul_comm]

/-- On disjoint sets of measure `b`, a coefficient `a` with `‖a‖ₑ ^ q * b = 1` on the `i`-th set
turns the random norm of a tuple into a function whose `L^q` norm is the `ℓ^q` norm of the tuple,
for a law with `q`-th moment one. -/
private theorem eLpNorm_lawNorm_indicator_smul (hν : eLpNorm id (.ofReal q) ν = 1) (hq : 1 ≤ q)
    {n : ℕ} {s : Fin n → Set Ω} {b : ℝ≥0∞} (hsm : ∀ i, MeasurableSet (s i))
    (hsd : Pairwise (Disjoint on s)) (hs : ∀ i, μ (s i) = b) {a : 𝕜} (ha : ‖a‖ₑ ^ q * b = 1)
    (x : Fin n → E) :
    eLpNorm (fun w ↦ lawNorm ν (.ofReal q) (fun i ↦ (s i).indicator (fun _ ↦ a) w • x i))
      (.ofReal q) μ = ENNReal.ofReal ‖WithLp.toLp (.ofReal q) x‖ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq⟩
  have hp0 : ENNReal.ofReal q ≠ 0 := by positivity
  set g : Ω → ℝ≥0∞ := fun w ↦ lawNorm ν (.ofReal q) (fun i ↦ (s i).indicator (fun _ ↦ a) w • x i)
  -- At each point at most one coefficient is nonzero.
  have hg (w : Ω) : g w ^ q = ∑ i, (s i).indicator (fun _ ↦ (‖a‖ₑ * ‖x i‖ₑ) ^ q) w := by
    by_cases h : ∃ i, w ∈ s i
    · obtain ⟨i, hi⟩ := h
      have hj (j : Fin n) (hji : j ≠ i) : w ∉ s j := fun hj ↦ disjoint_left.1 (hsd hji) hj hi
      have htuple : (fun j ↦ (s j).indicator (fun _ ↦ a) w • x j) = Pi.single i (a • x i) := by
        funext j
        by_cases hji : j = i
        · subst hji
          simp [indicator_of_mem hi]
        · simp [indicator_of_notMem (hj j hji), hji]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ indicator_of_notMem (hj j hji) _) (by simp),
        indicator_of_mem hi]
      simp only [g, htuple, lawNorm_single, hν, one_mul, eNorm_smul]
    · push Not at h
      simp only [g, indicator_of_notMem (h _), zero_smul]
      rw [show (fun _ : Fin n ↦ (0 : E)) = 0 from rfl, lawNorm_zero, Finset.sum_const_zero,
        ENNReal.zero_rpow_of_pos hq0]
  have hgm : AEStronglyMeasurable g μ :=
    ((measurable_lawNorm_smul x).comp
      (measurable_pi_iff.2 fun i ↦ measurable_const.indicator (hsm i))).aestronglyMeasurable
  have hL : eLpNorm g (.ofReal q) μ ^ q = ∑ i, ‖x i‖ₑ ^ q := by
    have h := lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 ENNReal.ofReal_ne_top hgm
    rw [ENNReal.toReal_ofReal hq0.le] at h
    simp only [← h, eNorm_eq_self, hg]
    rw [lintegral_finsetSum _ fun i _ ↦ measurable_const.indicator (hsm i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lintegral_indicator_const (hsm i), hs i, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      mul_right_comm, ha, one_mul]
  have hR : eLpNorm x (.ofReal q) Measure.count ^ q = ∑ i, ‖x i‖ₑ ^ q := by
    have h := lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 ENNReal.ofReal_ne_top
      (.of_discrete (f := x) (μ := Measure.count))
    rw [ENNReal.toReal_ofReal hq0.le] at h
    rw [← h, lintegral_fintype]
    simp
  rw [ofReal_norm, ← eLpNorm_count_eq_enorm_toLp]
  exact ENNReal.rpow_left_injective hq0.ne' (hL.trans hR.symm)

/-- **Cotype from disjoint tests.** Let `ν` have `q`-th moment one, and let the measure space carry,
for every `n`, `n` pairwise disjoint measurable sets of a common positive finite measure. If the
tail estimate for random sums with function coefficients holds with multiplier `A` for all
coefficients in the Lorentz class `L^{q,1}(μ)`, then `E` has cotype `q` for `ν` with constant
`A`. -/
theorem cot_le_of_forall_eLpNorm_lawNorm_smul_le (hν : eLpNorm id (.ofReal q) ν = 1)
    (hq : 1 ≤ q)
    (hμ : ∀ n : ℕ, ∃ (s : Fin n → Set Ω) (b : ℝ≥0∞), b ≠ 0 ∧ b ≠ ∞ ∧
      (∀ i, MeasurableSet (s i)) ∧ Pairwise (Disjoint on s) ∧ ∀ i, μ (s i) = b)
    {A : ℝ≥0∞} (hA : ∀ (n : ℕ) (f : Fin n → Ω → 𝕜), (∀ i, MemLorentz (f i) (.ofReal q) 1 μ) →
      ∀ x : Fin n → E,
        eLpNorm (fun w ↦ lawNorm ν (.ofReal q) (fun i ↦ f i w • x i)) (.ofReal q) μ ≤
          A * lawNorm ν (.ofReal q) x *
            ∫⁻ t in Ioi (0 : ℝ), (⨆ i, μ {w | ENNReal.ofReal t < ‖f i w‖ₑ}) ^ (1 / q)) :
    cot E ν (.ofReal q) (.ofReal q) ≤ A := by
  rcases eq_or_ne A ∞ with rfl | hAtop
  · exact le_top
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hmem : MemLp id (.ofReal q) ν :=
    (memLp_iff_eLpNorm_of_ne_zero (by positivity)).2 (by simp [hν])
  refine (hmem.cot_le_iff hAtop).2 fun n x ↦ ?_
  obtain ⟨s, b, hb0, hb, hsm, hsd, hs⟩ := hμ n
  have hb0' : b ^ (1 / q) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hb0) hb).ne'
  have hb' : b ^ (1 / q) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hb
  -- Test with the common coefficient `a = b ^ (-1 / q)` on each set.
  set a : 𝕜 := (((b ^ (1 / q))⁻¹).toReal : 𝕜)
  have ha : ‖a‖ₑ = (b ^ (1 / q))⁻¹ := by
    rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hb0')]
  have haq : ‖a‖ₑ ^ q * b = 1 := by
    rw [ha, ENNReal.inv_rpow, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
      ENNReal.inv_mul_cancel hb0 hb]
  have hf (i : Fin n) : MemLorentz ((s i).indicator fun _ ↦ a) (.ofReal q) 1 μ :=
    memLorentz_indicator_const (hsm i).nullMeasurableSet a (.inl ENNReal.ofReal_ne_top)
      eNorm_ne_top (by rw [hs i]; exact hb)
  have hJ := setLIntegral_iSup_measure_indicator_le (μ := μ) hq0 hs a
  rw [ha, ENNReal.inv_mul_cancel hb0' hb'] at hJ
  calc ENNReal.ofReal ‖WithLp.toLp (.ofReal q) x‖
      = _ := (eLpNorm_lawNorm_indicator_smul hν hq hsm hsd hs haq x).symm
    _ ≤ _ := hA n _ hf x
    _ ≤ A * lawNorm ν (.ofReal q) x * 1 := by gcongr
    _ = _ := mul_one _

end DisjointTests

end TauCeti.TypeCotype
