/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.SteinhausSum.Lp
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Steinhaus moments of Bochner functions

At matching moment and spatial exponents the Steinhaus moment of a family in
Bochner Lᵖ equals the Lᵖ norm of the pointwise Steinhaus moment. This lets estimates
on representatives pass to continuous inequalities on the Banach space itself.
-/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace TauCeti

variable {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X] [NormedSpace ℂ X]
  {μ : Measure α} [SFinite μ] {p : ℝ} {n : ℕ}

/-- The Steinhaus moment in Bochner Lᵖ, computed with any representatives of the inputs. -/
theorem ofReal_steinhausMoment_Lp [Fact (1 ≤ ENNReal.ofReal p)]
    (f : Fin n → Lp X (.ofReal p) μ) {g : Fin n → α → X} (hg : ∀ i, ⇑(f i) =ᵐ[μ] g i) :
    ENNReal.ofReal (steinhausMoment p f) =
      eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ g i x)) (.ofReal p) μ := by
  let Ω := Fin n → AddCircle (1 : ℝ)
  let r (i : Fin n) (ω : Ω) := ((ω i).toCircle : ℂ)
  have hr := independentPhases_addCircle (ι := Fin n)
  have hphase : eLpNorm (fun ω ↦ ∑ i, r i ω • f i) (.ofReal p) volume =
      ENNReal.ofReal (steinhausMoment p f) := by
    simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.comp_id] using
      hr.eLpNorm_sum_smul_eq_ofReal_steinhausMoment (Equiv.refl _) f p
  have hc (i) : Continuous (r i) := by unfold r; fun_prop
  have hm : AEStronglyMeasurable (fun z : α × Ω ↦ ∑ i, r i z.2 • f i z.1)
      (μ.prod volume) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (hc i).aestronglyMeasurable.comp_snd.smul
        (Lp.aestronglyMeasurable (f i)).comp_fst
  have hcont : Continuous (fun ω ↦ ∑ i, r i ω • f i) := by fun_prop
  refine hphase.symm.trans ?_
  rw [← eLpNorm_eNorm _ hcont.aestronglyMeasurable]
  simp_rw [Lp.eNorm_sum_smul_eq_eLpNorm f Finset.univ (fun i ↦ r i _)]
  rw [← eLpNorm_prod_eq_eLpNorm_eLpNorm_left hm, eLpNorm_prod_eq_eLpNorm_eLpNorm hm,
    ← eLpNorm_ofReal _ (.of_forall fun _ ↦ steinhausMoment_nonneg _)]
  apply eLpNorm_congr_ae
  filter_upwards [ae_all_iff.mpr hg] with x hx
  simp only [hx, Function.comp_apply]
  simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.comp_id] using
    hr.eLpNorm_sum_smul_eq_ofReal_steinhausMoment (Equiv.refl _) (fun i ↦ g i x) p

variable {ι Ω E : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A finite sum of elementary tensors with independent phases has norm equal to
the Steinhaus moment of the vectors in any enumeration. -/
theorem IndependentPhases.norm_sum_compLp_toSpanSingleton
    {r : ι → Ω → Circle} (hr : IndependentPhases ν r)
    {a : ι → Lp ℂ (.ofReal p) ν} (ha : ∀ i, ⇑(a i) =ᵐ[ν] fun ω ↦ (r i ω : ℂ))
    (x : ι → E) (s : Finset ι) {n : ℕ} (e : s ≃ Fin n) :
    ‖∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton ℂ (x i)).compLp (a i)‖ =
      steinhausMoment p (fun j ↦ x (e.symm j)) := by
  have he : ⇑(∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton ℂ (x i)).compLp (a i)) =ᵐ[ν]
      fun ω ↦ ∑ i : s, (r i ω : ℂ) • x i := by
    refine (Lp.coeFn_sum_toSpanSingleton_compLp s a x).trans ?_
    filter_upwards [(eventually_all_finset s).mpr (fun i _ ↦ ha i)] with ω hω
    rw [← Finset.sum_coe_sort s (fun i ↦ a i ω • x i)]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (· • x i) (hω i i.property)
  have hr' := hr.precomp (g := fun i : s ↦ i.val) Subtype.val_injective
  have H := hr'.eLpNorm_sum_smul_eq_ofReal_steinhausMoment e (fun i ↦ x i.val) p
  rw [Lp.norm_def, eLpNorm_congr_ae he, H, ENNReal.toReal_ofReal (steinhausMoment_nonneg _)]
  rfl

end TauCeti
