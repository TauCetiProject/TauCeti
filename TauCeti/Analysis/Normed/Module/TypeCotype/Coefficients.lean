/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.Symmetry
public import TauCeti.MeasureTheory.Function.Lorentz.Embedding
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator
import TauCeti.Analysis.Normed.Module.TypeCotype.Bochner
import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.PisierDomination
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lorentz.Distribution
import TauCeti.MeasureTheory.Function.Lorentz.MixedDomination
import TauCeti.MeasureTheory.Function.Lorentz.JointTail
import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Function.LpSeminorm.DisjointSum
import TauCeti.Probability.RandomSums.FiniteSpace
import TauCeti.Probability.RandomSums.Norm.Synthesis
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
* `TauCeti.TypeCotype.eLpNorm_lawNorm_smul_le`: for `q < r < ∞`, its `L^r` norm
  is at most `q ^ (1 / q) L(q, r) C H_q(x) maxᵢ ‖fᵢ‖_r`, where `L(q, r)` is the sharp constant
  `TauCeti.lorentzEmbeddingConstant q r` of the embedding of `L^r` into the normalized Lorentz
  gauge `‖·‖_{q,1} / q`.

The inner moment need not equal the cotype exponent. If `ν` is any field-symmetric law with finite
`s`-moment, `1 ≤ s ≤ ∞`, and the Bochner space `L^s(E)` over the product law of `ν` has unit cotype
`q` with constant `C`, then `TauCeti.TypeCotype.eLpNorm_lawNorm_smul_le_of_cot_Lp` gives the second
bound for `H_s` in place of `H_q`, with the multiplier unchanged.

The first bound uses Minkowski's inequality in the level variable, and the second the sharp
Lorentz embedding under the probability `ρ` on the index set. No integrability of the `fᵢ` is
assumed, no σ-finiteness of the measure, and no completeness of `E`; the second bound needs no
measurability either.

Conversely, the tail bound gives an upper bound on the cotype constant
(`TauCeti.TypeCotype.cot_le_of_forall_eLpNorm_lawNorm_smul_le`): if `ν` has `q`-th moment one
and the tail bound holds with a multiplier `A` in place of `q ^ (1 / q) C` for all coefficients
in the Lorentz class `L^{q,1}(μ)`, on a measure space carrying arbitrarily long families of
disjoint sets of a common positive finite measure, then `cot E ν q q ≤ A`; this direction holds
over any normed scalar field. Testing unit
indicators of `n` such sets of measure `b`, both sides carry the factor `b ^ (1 / q)`, and
cancelling it recovers the cotype inequality at length `n`.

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

section Domination

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {s : ℝ≥0∞} {q : ℝ} {C : ℝ≥0}

/-- The synthesis operator `g ↦ (z ↦ ∑ i, z i • g i • x i)` from `C(ι, 𝕜)` to the Bochner space
of the product law has norm `‖T g‖ = H_s((g i • x i)ᵢ)` at each `g`. -/
private theorem exists_synthesis [TopologicalSpace ι] [Fact (1 ≤ s)] (hν : MemLp id s ν)
    (x : ι → E) : ∃ T : C(ι, 𝕜) →L[𝕜] Lp E s (Measure.pi fun _ : ι ↦ ν),
      ∀ g : C(ι, 𝕜), ‖T g‖ₑ = lawNorm ν s (fun i ↦ g i • x i) := by
  have ha (i : ι) : MemLp (fun z : ι → 𝕜 ↦ z i) s (Measure.pi fun _ : ι ↦ ν) :=
    hν.comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ ν) i)
  refine ⟨(⟨synthesisLp ha, continuous_synthesisLp ha⟩ : (ι → E) →L[𝕜] _).comp
    (ContinuousLinearMap.pi fun i ↦ (ContinuousMap.evalCLM 𝕜 i).smulRight (x i)), fun g ↦ ?_⟩
  simpa using eNorm_synthesisLp_coordinates hν fun i ↦ g i • x i

/-- By the contraction principle, an operator on `C(ι, 𝕜)` whose norm at each `g` is the random
norm of `(g i • x i)ᵢ` has norm at most `H_s(x)`. -/
private theorem norm_le_toReal_lawNorm [TopologicalSpace ι]
    (hsymm : SymmetricLaw 𝕜 id ν) (hs : 1 ≤ s) (x : ι → E) (hx : lawNorm ν s x ≠ ∞)
    {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (T : C(ι, 𝕜) →L[𝕜] F)
    (hT : ∀ g, ‖T g‖ₑ = lawNorm ν s (fun i ↦ g i • x i)) :
    ‖T‖ ≤ (lawNorm ν s x).toReal := by
  have h : ‖T‖ₑ ≤ lawNorm ν s x := T.opENorm_le_bound fun g ↦ by
    rw [hT, mul_comm]
    exact lawNorm_smul_le_of_forall_norm_le hsymm hs (M := ‖g‖₊) (fun i ↦ g.norm_coe_le_norm i) x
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
  have hCLp := hmem.cot_Lp_le (E := E) (μ := Measure.pi fun _ : ι ↦ ν) (q := s) hs le_rfl
  rw [max_self] at hCLp
  have hB := (hmem.cot_le_iff ENNReal.coe_ne_top).mp (hCLp.trans hC) m (fun j ↦ T (f j))
  -- Every randomized sum of the images is bounded by `‖T‖` times the weak `ℓ¹` norm.
  have hunit : ∀ᵐ z ∂Measure.pi (fun _ : Fin m ↦ ν), ∀ j, ‖z j‖ ≤ 1 :=
    Measure.ae_pi_of_ae fun _ ↦ hν
  have hR : eLpNorm (fun z : Fin m → 𝕜 ↦ ∑ j, z j • T (f j)) s (Measure.pi fun _ ↦ ν) ≤
      ENNReal.ofReal (‖T‖ * weakLpNorm (𝕜 := 𝕜) 1 f) := by
    refine (eLpNorm_le_of_ae_bound (C := ‖T‖ * weakLpNorm (𝕜 := 𝕜) 1 f)
      (hmem.sum_smul_pi fun j ↦ T (f j)).aestronglyMeasurable
      (hunit.mono fun z hz ↦ ?_)).trans (by simp)
    simp_rw [← map_smul, ← _root_.map_sum]
    exact (T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_sum_smul_le_weakLpNorm_one f hz) (norm_nonneg T))
  have hTn := norm_le_toReal_lawNorm hsymm Fact.out x (hmem.lawNorm_ne_top x) T hT
  have h := hB.trans (mul_le_mul' le_rfl (by simpa only [lawNorm_def] using hR))
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)] at h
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
cotype `q` with constant `C` for `ν`, where `1 ≤ q < r < ∞`. For finitely many scalar functions
`fᵢ` on an arbitrary measure space,
`‖w ↦ H_q((fᵢ(w) xᵢ)ᵢ)‖_r ≤ q ^ (1 / q) L(q, r) C H_q(x) maxᵢ ‖fᵢ‖_r`, where
`L(q, r) = TauCeti.lorentzEmbeddingConstant q r`. No measurability is assumed: a coefficient that
is not a.e. strongly measurable has infinite `L^r` seminorm. -/
theorem eLpNorm_lawNorm_smul_le (hsymm : SymmetricLaw 𝕜 id ν)
    (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (hq : 1 ≤ q) {r : ℝ} (hqr : q < r)
    (hC : cot E ν (.ofReal q) (.ofReal q) ≤ C) (f : ι → Ω → 𝕜) (x : ι → E) :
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
  suffices h : eLpNorm (fun w ↦ lawNorm ν (.ofReal q) (fun i ↦ f i w • x i)) (.ofReal r) μ ≤
      K * ⨆ i, eLpNorm (f i) (.ofReal r) μ by
    refine h.trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    ring
  -- A zero multiplier makes the random norm vanish; otherwise only finite norms need work, and
  -- they force the coefficients to be a.e. strongly measurable.
  rcases eq_or_ne K 0 with hK | hK
  · have h0 (w : Ω) : lawNorm ν (.ofReal q) (fun i ↦ f i w • x i) = 0 :=
      nonpos_iff_eq_zero.1 ((hpt w).trans_eq (by rw [hK, zero_mul]))
    simp [h0]
  by_cases hsup : ⨆ i, eLpNorm (f i) (.ofReal r) μ = ∞
  · rw [hsup, ENNReal.mul_top hK]
    exact le_top
  have hf (i : ι) : AEStronglyMeasurable (f i) μ := aestronglyMeasurable_of_eLpNorm_ne_top
    (ne_top_of_le_ne_top hsup (le_iSup (fun j ↦ eLpNorm (f j) (.ofReal r) μ) i))
  calc eLpNorm (fun w ↦ lawNorm ν (.ofReal q) (fun i ↦ f i w • x i)) (.ofReal r) μ
      ≤ K * eLpNorm (fun w ↦ eLpNorm (fun i ↦ f i w) (.ofReal r) ρ) (.ofReal r) μ :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (.ofReal r)
          ((measurable_lawNorm_smul x).comp_aemeasurable
            (AEMeasurable.of_eval fun i ↦ (hf i).aemeasurable)).aestronglyMeasurable
          (.of_forall fun w ↦ by simpa only [eNorm_eq_self] using hpt w)
    _ ≤ K * ⨆ i, eLpNorm (f i) (.ofReal r) μ :=
      mul_le_mul' le_rfl (eLpNorm_eLpNorm_le_iSup ρ f)

/-- **Function coefficients with a separate inner moment.** Let `ν` be a field-symmetric law with
finite `s`-moment, where `1 ≤ s ≤ ∞`, let `u` be the unit law, and suppose that the Bochner space
`L^s(E)` over the product law of `ν` has `u`-cotype `q` with constant `C`, where `1 ≤ q < r < ∞`.
For finitely many scalar functions `fᵢ` on an arbitrary measure space,
`‖w ↦ H_s((fᵢ(w) xᵢ)ᵢ)‖_r ≤ q ^ (1 / q) L(q, r) C H_s(x) maxᵢ ‖fᵢ‖_r`, where `H_s = lawNorm ν s`
and `L(q, r) = TauCeti.lorentzEmbeddingConstant q r`. The moment `s` stays the same on both sides,
so passing to the larger cotype exponent `q` costs no change of moment. -/
theorem eLpNorm_lawNorm_smul_le_of_cot_Lp {u : Measure 𝕜} [IsProbabilityMeasure u]
    [Fact (1 ≤ s)] (hν : SymmetricLaw 𝕜 id ν) (hs : MemLp id s ν) (hu : IsUnitLaw u)
    (hq : 1 ≤ q) {r : ℝ} (hqr : q < r)
    (hC : cot (Lp E s (Measure.pi fun _ : ι ↦ ν)) u (.ofReal q) (.ofReal q) ≤ C)
    (f : ι → Ω → 𝕜) (x : ι → E) :
    eLpNorm (fun w ↦ lawNorm ν s (fun i ↦ f i w • x i)) (.ofReal r) μ ≤
      ENNReal.ofReal (q ^ (1 / q) * lorentzEmbeddingConstant q r) * C *
        lawNorm ν s x * ⨆ i, eLpNorm (f i) (.ofReal r) μ := by
  classical
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hq)).ne'
  -- Apply the estimate to the coordinate generators of the Bochner space.
  let y (i : ι) := synthesisLp (fun i ↦ hs.comp_measurePreserving
    (measurePreserving_eval (fun _ : ι ↦ ν) i)) (Pi.single i (x i))
  have hy (a : ι → 𝕜) : lawNorm u (.ofReal q) (fun i ↦ a i • y i) =
      lawNorm ν s (fun i ↦ a i • x i) := by
    simpa only [y, Pi.single_smul, map_smul] using
      lawNorm_synthesisLp_single hν hs hu.ae_norm_eq_one hq0 fun i ↦ a i • x i
  have hy1 : lawNorm u (.ofReal q) y = lawNorm ν s x :=
    lawNorm_synthesisLp_single hν hs hu.ae_norm_eq_one hq0 x
  simpa only [hy, hy1] using eLpNorm_lawNorm_smul_le (μ := μ) hu.symmetricLaw
    (hu.ae_norm_eq_one.mono fun _ h ↦ h.le) hq hqr hC f y

end FunctionCoefficients

end Domination

section DisjointTests

open Function

variable {𝕜 E Ω : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {ν : Measure 𝕜}
  [IsProbabilityMeasure ν] {q : ℝ} [MeasurableSpace Ω] {μ : Measure Ω}

/-- On disjoint measurable sets of measure `b`, unit coefficients on the `i`-th set turn the random
norm of a tuple into a function whose `L^q` norm is `b ^ (1 / q)` times the `ℓ^q` norm of the
tuple, for a law with `q`-th moment one. -/
private theorem eLpNorm_lawNorm_indicator_one_smul (hν : eLpNorm id (.ofReal q) ν = 1)
    (hq : 1 ≤ q) {n : ℕ} {s : Fin n → Set Ω} {b : ℝ≥0∞} (hsm : ∀ i, MeasurableSet (s i))
    (hsd : Pairwise (Disjoint on s)) (hs : ∀ i, μ (s i) = b) (x : Fin n → E) :
    eLpNorm (fun w ↦ lawNorm ν (.ofReal q) (fun i ↦ (s i).indicator (fun _ ↦ (1 : 𝕜)) w • x i))
      (.ofReal q) μ = b ^ (1 / q) * ENNReal.ofReal ‖WithLp.toLp (.ofReal q) x‖ := by
  classical
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq⟩
  have hp0 : ENNReal.ofReal q ≠ 0 := by positivity
  have hmeas : AEStronglyMeasurable id ν :=
    aestronglyMeasurable_of_eLpNorm_ne_top (by rw [hν]; exact ENNReal.one_ne_top)
  -- At each point at most one coefficient is nonzero, so the random norm is the disjoint
  -- indicator sum of the norms `‖x i‖ₑ`.
  have hg : (fun w ↦ lawNorm ν (.ofReal q) (fun i ↦ (s i).indicator (fun _ ↦ (1 : 𝕜)) w • x i)) =
      fun w ↦ ∑ i, (s i).indicator (fun _ ↦ ‖x i‖ₑ) w := by
    funext w
    have htuple : (fun j ↦ (s j).indicator (fun _ ↦ (1 : 𝕜)) w • x j) =
        ∑ i, (s i).indicator (fun _ ↦ Pi.single i (x i)) w := by
      refine (Finset.univ_sum_single _).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      by_cases hw : w ∈ s i <;> simp [hw]
    rw [htuple, Finset.comp_sum_indicator hsd (fun i ↦ Pi.single i (x i))
      (φ := lawNorm ν (.ofReal q)) lawNorm_zero w]
    simp only [hmeas.lawNorm_single, hν, one_mul]
  rw [hg, eLpNorm_sum_indicator_const hp0 ENNReal.ofReal_ne_top hsm hsd, ofReal_norm,
    ← eLpNorm_count_eq_enorm_toLp, eLpNorm_count_eq_tsum hp0 ENNReal.ofReal_ne_top, tsum_fintype]
  simp only [hs, ← Finset.mul_sum, ENNReal.toReal_ofReal (zero_le_one.trans hq), one_div]
  exact ENNReal.mul_rpow_of_nonneg _ _ (by positivity)

/-- **Cotype from disjoint tests.** Let `ν` have `q`-th moment one, and let the measure space carry,
for every `n`, `n` pairwise disjoint measurable sets of a common positive finite measure. If the
tail estimate for random sums with function coefficients holds with multiplier `A` for all
coefficients in the Lorentz class `L^{q,1}(μ)`, then `cot E ν q q ≤ A`; in particular, `E` has
cotype `q` for `ν` when `A < ∞`. -/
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
  -- Test with unit coefficients on the sets: both sides carry the factor `b ^ (1 / q)`.
  have hf (i : Fin n) : MemLorentz ((s i).indicator fun _ ↦ (1 : 𝕜)) (.ofReal q) 1 μ :=
    memLorentz_indicator_const (hsm i).nullMeasurableSet 1 (.inl ENNReal.ofReal_ne_top)
      eNorm_ne_top (by rw [hs i]; exact hb)
  have hJ := setLIntegral_iSup_measure_indicator_le (μ := μ) hq0 (fun i ↦ (hs i).le) (1 : 𝕜)
  rw [eNorm_one, one_mul] at hJ
  have h := (eLpNorm_lawNorm_indicator_one_smul hν hq hsm hsd hs x).symm.trans_le
    ((hA n _ hf x).trans (mul_le_mul' le_rfl hJ))
  rw [mul_comm (b ^ (1 / q))] at h
  exact (ENNReal.mul_le_mul_iff_left hb0' hb').1 h

end DisjointTests

end TauCeti.TypeCotype
