/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Realization
public import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.Analysis.Normed.Group.InfiniteSum
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Comparing randomized series in product spaces

A finite comparison of coefficient norms in Bochner spaces transfers unconditional
convergence in product `Lᵖ` from one randomization to another. The coefficient fields
and the spatial fibres may differ. In particular, this allows one to pass from complex
phases on a complexification to real signs on the original space.

We use `ProbabilityTheory.iIndepFun.eLpNorm_finsetSum_smul_eq_lawNorm` on each finite
selection and `Summable.of_norm_sum_le` for the passage to the limit.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {ι Ω α 𝕜 E : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {P : Measure Ω} {μ : Measure α} [SFinite μ] {ν : Measure 𝕜} {a : ι → Ω → 𝕜}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Realize a randomized family of Bochner functions by elements of product `Lᵖ`.
Each finite sum has the coefficient norm of the restricted tuple, and convergence
is exactly convergence of the pointwise sums in the product seminorm. -/
theorem exists_eNorm_sum_eq_lawNorm_and_hasSum_iff
    (hi : iIndepFun a P) (ha : ∀ i, HasLaw (a i) ν P) (hp : ∀ i, MemLp (a i) p P)
    (f : ι → Lp E p μ) :
    ∃ u : ι → Lp E p (P.prod μ),
      (∀ i, ⇑(u i) =ᵐ[P.prod μ] fun z ↦ a i z.1 • f i z.2) ∧
      (∀ s : Finset ι, ‖∑ i ∈ s, u i‖ₑ = ν.lawNorm p (fun i : s ↦ f i)) ∧
      ∀ F, HasSum u F ↔ Tendsto (fun s : Finset ι ↦ eLpNorm (fun z ↦
        (∑ i ∈ s, a i z.1 • f i z.2) - F z) p (P.prod μ)) atTop (𝓝 0) := by
  have hm (i : ι) : MemLp (fun z : Ω × α ↦ a i z.1 • f i z.2) p (P.prod μ) :=
    MemLp.op_fst_snd (op := (· • ·)) (continuous_fst.smul continuous_snd)
      ⟨1, fun c x ↦ by simp [norm_smul]⟩ (hp i) (Lp.memLp (f i))
  refine ⟨fun i ↦ (hm i).toLp _, fun i ↦ (hm i).coeFn_toLp, fun s ↦ ?_, fun F ↦ ?_⟩
  · rw [Lp.eNorm_def, eLpNorm_congr_ae (Lp.coeFn_finsetSum_toLp hm),
      ← hi.eLpNorm_finsetSum_smul_eq_lawNorm ha p f s]
    have hs := memLp_finsetSum s fun i _ ↦ hm i
    have ht : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s, a i ω • f i) P :=
      Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        (hp i).aestronglyMeasurable.smul_const _
    rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hs.aestronglyMeasurable,
      ← eLpNorm_eNorm _ ht]
    simp only [Lp.eNorm_sum_smul_eq_eLpNorm]
  · rw [HasSum, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    exact tendsto_congr fun s ↦ eLpNorm_congr_ae
      ((Lp.coeFn_finsetSum_toLp (s := s) hm).sub Filter.EventuallyEq.rfl)

/-- A two-sided comparison for all finite selections passes to the sums in product
`Lᵖ`. Only the target fibre needs to be complete. The two randomizations need not
be defined on a common probability space. -/
theorem exists_tendsto_eLpNorm_sum_smul_prod_of_lawNorm_le
    {Ω' α' 𝕜' E' : Type*} [MeasurableSpace Ω'] [MeasurableSpace α']
    [NormedField 𝕜'] [MeasurableSpace 𝕜'] [OpensMeasurableSpace 𝕜']
    [SecondCountableTopology 𝕜'] [NormedAddCommGroup E'] [NormedSpace 𝕜' E']
    [CompleteSpace E'] {Q : Measure Ω'} {μ' : Measure α'} [SFinite μ']
    {ρ : Measure 𝕜'} {b : ι → Ω' → 𝕜'} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hi : iIndepFun a P) (hj : iIndepFun b Q)
    (ha : ∀ i, HasLaw (a i) ν P) (hb : ∀ i, HasLaw (b i) ρ Q)
    (hp : ∀ i, MemLp (a i) p P) (hq : ∀ i, MemLp (b i) q Q)
    {f : ι → Lp E p μ} {g : ι → Lp E' q μ'} {A B : ℝ≥0}
    (hu : ∀ s : Finset ι, ρ.lawNorm q (fun i : s ↦ g i) ≤
      A * ν.lawNorm p (fun i : s ↦ f i))
    (hl : ∀ s : Finset ι, ν.lawNorm p (fun i : s ↦ f i) ≤
      B * ρ.lawNorm q (fun i : s ↦ g i))
    {F : Lp E p (P.prod μ)} (hF : Tendsto (fun s : Finset ι ↦ eLpNorm (fun z ↦
      (∑ i ∈ s, a i z.1 • f i z.2) - F z) p (P.prod μ)) atTop (𝓝 0)) :
    ∃ G : Lp E' q (Q.prod μ'), Tendsto (fun s : Finset ι ↦ eLpNorm (fun z ↦
      (∑ i ∈ s, b i z.1 • g i z.2) - G z) q (Q.prod μ')) atTop (𝓝 0) ∧
      ‖G‖ₑ ≤ A * ‖F‖ₑ ∧ ‖F‖ₑ ≤ B * ‖G‖ₑ := by
  obtain ⟨u, -, hnu, hsu⟩ := hi.exists_eNorm_sum_eq_lawNorm_and_hasSum_iff ha hp f
  obtain ⟨v, -, hnv, hsv⟩ := hj.exists_eNorm_sum_eq_lawNorm_and_hasSum_iff hb hq g
  have h := (hsu F).mpr hF
  simp_rw [← hnu, ← hnv] at hu hl
  have hv : Summable v := h.summable.of_norm_sum_le (C := A) fun s ↦ by
    simpa only [toReal_eNorm, ENNReal.toReal_mul, ENNReal.coe_toReal] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top) (hu s)
  refine ⟨_, (hsv _).mp hv.hasSum, ?_, ?_⟩
  · exact le_of_tendsto_of_tendsto' hv.hasSum.eNorm
      (ENNReal.Tendsto.const_mul h.eNorm (Or.inr ENNReal.coe_ne_top)) hu
  · exact le_of_tendsto_of_tendsto' h.eNorm
      (ENNReal.Tendsto.const_mul hv.hasSum.eNorm (Or.inr ENNReal.coe_ne_top)) hl

end ProbabilityTheory.iIndepFun
