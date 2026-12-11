/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import TauCeti.Analysis.Normed.Module.BoundedCoefficients
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Finite coefficient bounds for `Lᵖ` seminorms

`TauCeti.eLpNorm_sum_smul_le_of_forall_norm_eq_one` transfers a common bound for all
unimodular combinations of a finite family of functions to coefficients in the closed
scalar unit disk, when `1 ≤ p`. It applies on any measure space with a real or complex
seminormed fibre, without a separate integrability assumption. This supplies contraction
estimates for finite transforms in `Lᵖ`.
-/

public section

open scoped ENNReal

namespace TauCeti

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {s : Finset ι}

/-- On any measure space, a common `eLpNorm` bound for the unimodular combinations of a
finite family of functions also bounds its combinations with coefficients in the closed
unit disk, when `1 ≤ p`. The fibre may be seminormed. -/
theorem eLpNorm_sum_smul_le_of_forall_norm_eq_one {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ι → α → E}
    {S : ℝ≥0∞}
    (hS : ∀ c : ι → 𝕜, (∀ i, ‖c i‖ = 1) →
      MeasureTheory.eLpNorm (fun x ↦ ∑ i ∈ s, c i • f i x) p μ ≤ S)
    {a : ι → 𝕜} (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) :
    MeasureTheory.eLpNorm (fun x ↦ ∑ i ∈ s, a i • f i x) p μ ≤ S := by
  classical
  by_cases htop : S = ∞
  · simp [htop]
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hm (c : ι → 𝕜) (hc : ∀ i, ‖c i‖ = 1) :
      MeasureTheory.MemLp (fun x ↦ ∑ i ∈ s, c i • f i x) p μ :=
    (hS c hc).trans_lt (lt_top_iff_ne_top.mpr htop)
  have hf (i : s) : MeasureTheory.MemLp (f i) p μ := by
    -- Flipping just the selected sign isolates twice that term in the difference of phase sums.
    have h := ((hm (fun _ ↦ 1) (by simp)).add
      ((hm (fun j ↦ if j = i then -1 else 1)
        (by intro j; split_ifs <;> simp)).const_smul' (-1 : 𝕜))).const_smul'
        ((2 : 𝕜)⁻¹)
    convert h using 1
    funext x
    simp only [Pi.smul_apply, Pi.add_apply, Finset.smul_sum, smul_smul,
      ← Finset.sum_add_distrib, ← add_smul]
    norm_num [mul_ite, add_ite, ite_smul, i.property]
  let Q := SeparationQuotient.mkCLM 𝕜 E
  have hf' (i : s) : MeasureTheory.MemLp (Q ∘ f i) p μ :=
    (hf i).congr_eNorm (Q.continuous.comp_aestronglyMeasurable (hf i).aestronglyMeasurable)
      (.of_forall fun x ↦ by simp [← ofReal_norm, Q])
  let v (i : s) := (hf' i).toLp (Q ∘ f i)
  have hsum (b : s → 𝕜) : ‖∑ i, b i • v i‖ₑ =
      MeasureTheory.eLpNorm (fun x ↦ ∑ i : s, b i • f i x) p μ := by
    rw [MeasureTheory.Lp.eNorm_def,
      MeasureTheory.eLpNorm_congr_ae (MeasureTheory.Lp.coeFn_finsetSum_smul_toLp hf' b)]
    have hm : MeasureTheory.AEStronglyMeasurable (fun x ↦ ∑ i : s, b i • f i x) μ := by
      simpa only [Finset.sum_fn, Pi.smul_def] using
        Finset.aestronglyMeasurable_sum Finset.univ
          (fun i _ ↦ (hf i).aestronglyMeasurable.const_smul (b i))
    simp only [Function.comp_apply, ← map_smul, ← map_sum]
    apply MeasureTheory.eLpNorm_congr_eNorm_ae
      (Q.continuous.comp_aestronglyMeasurable hm) hm
    exact .of_forall fun x ↦ by
      simp only [← ofReal_norm, Q, SeparationQuotient.mkCLM_apply, SeparationQuotient.norm_mk]
  have key (b : s → 𝕜) :
      MeasureTheory.eLpNorm (fun x ↦ ∑ i : s, b i • f i x) p μ ≤ S ↔
        ‖∑ i, b i • v i‖ ≤ (S.toNNReal : ℝ) := by
    rw [← hsum, ← ENNReal.coe_toNNReal htop, eNorm_eq_nnNorm, ENNReal.coe_le_coe]
    exact NNReal.coe_le_coe.symm
  have hphase (b : s → 𝕜) (hb : ∀ i, ‖b i‖ = 1) :
      MeasureTheory.eLpNorm (fun x ↦ ∑ i : s, b i • f i x) p μ ≤ S := by
    let c (i : ι) : 𝕜 := if hi : i ∈ s then b ⟨i, hi⟩ else 1
    have hc : ∀ i, ‖c i‖ = 1 := by intro i; dsimp [c]; split_ifs <;> simp [hb]
    simpa only [← Finset.sum_coe_sort s, c, Finset.coe_mem, dite_true] using hS c hc
  simpa only [fun x : α ↦ Finset.sum_coe_sort s (fun i ↦ a i • f i x)] using
    (key (fun i ↦ a i)).mpr (by
      simpa using norm_sum_smul_le_of_forall_norm_eq_one (s := Finset.univ)
        (fun b hb ↦ (key b).mp (hphase b hb)) zero_le_one (fun i _ ↦ ha i i.property))

end TauCeti
