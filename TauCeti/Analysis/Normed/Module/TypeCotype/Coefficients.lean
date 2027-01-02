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
import TauCeti.Analysis.Normed.Module.TypeCotype.Bochner
import TauCeti.Analysis.Normed.Module.TypeCotype.ContinuousMap
import TauCeti.MeasureTheory.Function.Lorentz.JointTail
import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.Probability.RandomSums.FiniteSpace
import TauCeti.Probability.RandomSums.Norm.Disjoint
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

The inner moment need not equal the cotype exponent. If `1 ≤ s ≤ ∞` and `C` is instead a cotype
`q` constant for `ν` of the Bochner space `L^s(E)` over the product law of `ν`, the domination by a
probability on `ι` holds for `H_s` in place of `H_q`, with the tail integral unchanged
(`TauCeti.TypeCotype.exists_isProbabilityMeasure_lawNorm_smul_le_of_cot_Lp_le`). If `ν` is any
field-symmetric law with finite `s`-moment, `1 ≤ s ≤ ∞`, and the Bochner space `L^s(E)` over the
product law of `ν` has unit cotype `q` with constant `C`, then
`TauCeti.TypeCotype.eLpNorm_lawNorm_smul_le_of_cot_Lp` gives the second bound for `H_s` in place of
`H_q`, with the multiplier unchanged.

The first bound uses Minkowski's inequality in the level variable, and the second the sharp
Lorentz embedding under the probability `ρ` on the index set. No integrability of the `fᵢ` is
assumed, no σ-finiteness of the measure, and no completeness of `E`; the second bound needs no
measurability either.

Conversely, the tail bound gives an upper bound on the cotype constant
(`TauCeti.TypeCotype.cot_le_of_forall_eLpNorm_lawNorm_smul_le`): if `ν` has `q`-th moment one
and the tail bound holds with a multiplier `A` in place of `q ^ (1 / q) C` for all coefficients
in the Lorentz class `L^{q,1}(μ)`, on a measure space carrying arbitrarily long families of
disjoint sets of a common positive finite measure, then `cot E ν q q ≤ A`; this direction holds
over any normed scalar field. At a fixed length, the best multiplier on disjoint coefficients
is exactly the cotype constant at that length (`TauCeti.TypeCotype.cotypeAt_le_iff_disjoint_tests`).
It is already detected by the indicators of any one such family of sets.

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
private theorem eNorm_le_lawNorm [TopologicalSpace ι]
    (hsymm : SymmetricLaw 𝕜 id ν) (hs : 1 ≤ s) (x : ι → E)
    {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (T : C(ι, 𝕜) →L[𝕜] F)
    (hT : ∀ g, ‖T g‖ₑ = lawNorm ν s (fun i ↦ g i • x i)) :
    ‖T‖ₑ ≤ lawNorm ν s x := T.opENorm_le_bound fun g ↦ by
  rw [hT, mul_comm]
  exact lawNorm_smul_le_of_forall_norm_le hsymm hs (M := ‖g‖₊) (fun i ↦ g.norm_coe_le_norm i) x

/-- **Pisier domination with a separate random moment.** Let the coefficient law `ν` be invariant
under all scalars of modulus one and supported in the closed unit ball, let `1 ≤ s ≤ ∞` and
`1 ≤ q < ∞`, and let the Bochner space `L^s(E)` of the product law have cotype `q` with constant
`C` for `ν`. Then for every tuple `x` on a nonempty finite index set, some probability measure `ρ`
on that index set dominates all coefficient changes:
`H_s((aᵢ xᵢ)ᵢ) ≤ q ^ (1 / q) C H_s(x) ∫₀^∞ ρ {i | |aᵢ| > t} ^ (1 / q) dt` for every `a`.

Since `s` can differ from `q`, one can improve the cotype exponent used for domination without
changing the random norm being estimated. -/
theorem exists_isProbabilityMeasure_lawNorm_smul_le_of_cot_Lp_le [Nonempty ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fact (1 ≤ s)] (hsymm : SymmetricLaw 𝕜 id ν)
    (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (hq : 1 ≤ q)
    (hC : cot (Lp E s (Measure.pi fun _ : ι ↦ ν)) ν (.ofReal q) (.ofReal q) ≤ C)
    (x : ι → E) :
    ∃ μ : Measure ι, IsProbabilityMeasure μ ∧ ∀ a : ι → 𝕜,
      lawNorm ν s (fun i ↦ a i • x i) ≤ ENNReal.ofReal (q ^ (1 / q)) * C * lawNorm ν s x *
        ∫⁻ t in Ioi (0 : ℝ), μ {i | ENNReal.ofReal t < ‖a i‖ₑ} ^ (1 / q) := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hmem : MemLp id s ν := MemLp.of_bound aestronglyMeasurable_id 1 (by simpa using hν)
  obtain ⟨T, hT⟩ := exists_synthesis hmem x
  obtain ⟨μ, hμ, -, hdom⟩ :=
    T.exists_isProbabilityMeasure_setLIntegral_bound_of_cot_le hν hq hC
  refine ⟨μ, hμ, fun a ↦ ?_⟩
  have h := hdom ⟨a, continuous_of_discreteTopology⟩
  simp only [hT, ContinuousMap.coe_mk] at h
  exact h.trans (by gcongr; exact eNorm_le_lawNorm hsymm Fact.out x T hT)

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
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq⟩
  have hmem : MemLp id (.ofReal q) ν := MemLp.of_bound aestronglyMeasurable_id 1 (by simpa using hν)
  -- The Bochner space of the product law inherits the cotype of `E`.
  have hCLp := hmem.cot_Lp_le (E := E) (μ := Measure.pi fun _ : ι ↦ ν) (q := .ofReal q)
    ENNReal.ofReal_ne_top le_rfl
  rw [max_self] at hCLp
  exact exists_isProbabilityMeasure_lawNorm_smul_le_of_cot_Lp_le hsymm hν hq (hCLp.trans hC) x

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
  -- The tail integral under `ρ` is bounded by the `ℓ^r(ρ)` norm.
  have hpt (w : Ω) : lawNorm ν (.ofReal q) (fun i ↦ f i w • x i) ≤
      K * eLpNorm (fun i ↦ f i w) (.ofReal r) ρ := by
    refine (hdom _).trans ?_
    rw [mul_assoc A]
    exact mul_le_mul' le_rfl (setLIntegral_measure_rpow_le_lorentzEmbeddingConstant_mul_eLpNorm
      hq0 hqr (hq.trans_lt hqr))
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

variable {p : ℝ≥0∞} {A : ℝ≥0∞} {n : ℕ}

/-- **Disjoint coefficient estimate.** At length `n`, pairwise a.e. disjoint coefficients
cost only the cotype constant, times their largest spatial norm. The random moment `p`
can differ from the spatial exponent `r` as long as the law has unit `p`-moment. -/
theorem eLpNorm_lawNorm_smul_le_of_pairwise_aedisjoint {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hν : eLpNorm id p ν = 1) (hA : cotypeAt E ν r p n ≤ A) (hAtop : A ≠ ∞)
    {f : Fin n → Ω → 𝕜} (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hd : Pairwise fun i j ↦ AEDisjoint μ (support (f i)) (support (f j))) (x : Fin n → E) :
    eLpNorm (fun w ↦ lawNorm ν p (fun i ↦ f i w • x i)) r μ ≤
      A * lawNorm ν p x * ⨆ i, eLpNorm (f i) r μ := by
  have hm : MemLp id p ν := memLp_iff_eLpNorm_of_isFiniteMeasure.2 (by simp [hν])
  rw [eLpNorm_lawNorm_smul_of_pairwise_aedisjoint hm.aestronglyMeasurable hf hd,
    hν, one_mul, mul_comm (A * _)]
  refine le_trans ?_ (mul_le_mul_right ((hm.cotypeAt_le_iff hAtop).1 hA x) _)
  rw [ofReal_norm, ← eLpNorm_count_eq_enorm_toLp]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' r .of_discrete (.of_forall fun i ↦ ?_)
  rw [eNorm_eq_self]
  exact mul_le_mul_left (le_iSup (fun j ↦ eLpNorm (f j) r μ) i) _

/-- A single family of pairwise a.e. disjoint functions with the same positive finite
`Lʳ` norm detects the exact cotype constant at its length. In particular one may take
normalized indicators of sets of equal positive finite measure. -/
theorem cotypeAt_le_iff_of_pairwise_aedisjoint {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hν : eLpNorm id p ν = 1) {f : Fin n → Ω → 𝕜} (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hd : Pairwise fun i j ↦ AEDisjoint μ (support (f i)) (support (f j)))
    {B : ℝ≥0∞} (hB : ∀ i, eLpNorm (f i) r μ = B) (hB0 : B ≠ 0) (hBtop : B ≠ ∞)
    (hAtop : A ≠ ∞) :
    cotypeAt E ν r p n ≤ A ↔ ∀ x : Fin n → E,
      eLpNorm (fun w ↦ lawNorm ν p (fun i ↦ f i w • x i)) r μ ≤ A * lawNorm ν p x * B := by
  have hm : MemLp id p ν := memLp_iff_eLpNorm_of_isFiniteMeasure.2 (by simp [hν])
  rw [hm.cotypeAt_le_iff hAtop]
  refine forall_congr' fun x ↦ ?_
  rw [eLpNorm_lawNorm_smul_of_pairwise_aedisjoint hm.aestronglyMeasurable hf hd, hν, one_mul]
  simp_rw [hB]
  rw [eLpNorm_const_mul_ennreal .of_discrete, eLpNorm_eNorm _ .of_discrete,
    eLpNorm_count_eq_enorm_toLp, ofReal_norm, mul_comm B, ENNReal.mul_le_mul_iff_left hB0 hBtop]

/-- **Sharp cotype test at a fixed length.** Suppose the space carries `n` pairwise a.e.
disjoint null-measurable sets of equal positive finite mass. The joint tail inequality
for disjoint Lorentz coefficients then admits exactly the same finite multipliers as
the cotype inequality at length `n`. Only the reverse implication uses the sets. -/
theorem cotypeAt_le_iff_disjoint_tests
    (hν : eLpNorm id p ν = 1) (hq : 1 ≤ q) {s : Fin n → Set Ω} {b : ℝ≥0∞}
    (hsm : ∀ i, NullMeasurableSet (s i) μ) (hsd : Pairwise (AEDisjoint μ on s))
    (hs : ∀ i, μ (s i) = b) (hb0 : b ≠ 0) (hb : b ≠ ∞) (hAtop : A ≠ ∞) :
    cotypeAt E ν (.ofReal q) p n ≤ A ↔
      ∀ f : Fin n → Ω → 𝕜, (∀ i, MemLorentz (f i) (.ofReal q) 1 μ) →
        (Pairwise fun i j ↦ AEDisjoint μ (support (f i)) (support (f j))) →
        ∀ x : Fin n → E,
          eLpNorm (fun w ↦ lawNorm ν p (fun i ↦ f i w • x i)) (.ofReal q) μ ≤
            A * lawNorm ν p x *
              ∫⁻ t in Ioi (0 : ℝ), (⨆ i, μ {w | ENNReal.ofReal t < ‖f i w‖ₑ}) ^ (1 / q) := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  constructor
  · intro hA f hf hd x
    have hm := fun i ↦ (hf i).aestronglyMeasurable
    exact (eLpNorm_lawNorm_smul_le_of_pairwise_aedisjoint hν hA hAtop hm hd x).trans
      (mul_le_mul_right (iSup_eLpNorm_le_setLIntegral_iSup_measure hq hm) _)
  intro hA
  have hq0 := zero_lt_one.trans_le hq
  let f := fun i ↦ (s i).indicator fun _ ↦ (1 : 𝕜)
  have hf (i) : MemLorentz (f i) (.ofReal q) 1 μ :=
    memLorentz_indicator_const (hsm i) 1 (.inl ENNReal.ofReal_ne_top)
      eNorm_ne_top ((hs i).trans_ne hb)
  have hd : Pairwise fun i j ↦ AEDisjoint μ (support (f i)) (support (f j)) :=
    fun _ _ hij ↦ (hsd hij).mono support_indicator_subset support_indicator_subset
  have hJ := setLIntegral_iSup_measure_indicator_le (μ := μ) hq0 (fun i ↦ (hs i).le) (1 : 𝕜)
  rw [eNorm_one, one_mul] at hJ
  have hi (i) : eLpNorm (f i) (.ofReal q) μ = b ^ (1 / q) := by
    unfold f
    rw [eLpNorm_indicator_const (hsm i) (by positivity) ENNReal.ofReal_ne_top,
      hs, eNorm_one, one_mul, ENNReal.toReal_ofReal hq0.le]
  refine (cotypeAt_le_iff_of_pairwise_aedisjoint hν (fun i ↦ (hf i).aestronglyMeasurable)
    hd hi (ENNReal.rpow_pos (pos_iff_ne_zero.2 hb0) hb).ne'
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hb) hAtop).2 fun x ↦ ?_
  exact (hA f hf hd x).trans (mul_le_mul_right hJ _)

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
  rw [cot_def]
  refine iSup_le fun n ↦ ?_
  obtain ⟨s, b, hb0, hb, hsm, hsd, hs⟩ := hμ n
  exact (cotypeAt_le_iff_disjoint_tests hν hq (fun i ↦ (hsm i).nullMeasurableSet)
    hsd.aedisjoint hs hb0 hb hAtop).2
    fun f hf _ ↦ hA n f hf

end DisjointTests

end TauCeti.TypeCotype
