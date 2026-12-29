/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import TauCeti.MeasureTheory.Integral.Pettis.Uniqueness
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Data.ENNReal.Holder

/-!
# A unit vector at every point with vanishing Pettis set integrals

On a space with null singletons, send each point to its unit coordinate vector in `ℓᵖ`,
where `1 < p ≤ ∞`. Every continuous linear functional vanishes on all but countably many
of these vectors by `ContinuousLinearMap.memℓp_lp_single`. The resulting function is Pettis
integrable with all set integrals zero, yet its norm is identically one.

Thus the null set in scalar uniqueness for Pettis integrals really can depend on the
functional. Even a Hilbert target (`p = 2`) and a probability measure (Lebesgue measure on
the unit interval) do not allow the essential separability assumption to be dropped.
-/

public section

open MeasureTheory TauCeti TopologicalSpace
open scoped ENNReal

namespace MeasureTheory.Measure

/-- On any nonzero measure space with null singletons, a function taking values in the unit
sphere of `ℓᵖ` can have the same Pettis integrals as zero over every measurable set. No
separable set contains its values almost everywhere. -/
theorem exists_norm_eq_one_pettisIntegral_restrict_eq_zero
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [NullSingletonClass μ] [NeZero μ]
    (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) :
    ∃ f : α → lp (fun _ : α ↦ 𝕜) p, (∀ a, ‖f a‖ = 1) ∧ PettisIntegrable 𝕜 f μ ∧
      (∀ t, MeasurableSet t → pettisIntegral 𝕜 (μ.restrict t) f = 0) ∧
      ¬ ∃ t, IsSeparable t ∧ ∀ᵐ a ∂μ, f a ∈ t := by
  classical
  let f : α → lp (fun _ : α ↦ 𝕜) p := fun a ↦ lp.single p a 1
  have hnorm (a : α) : ‖f a‖ = 1 := (lp.norm_single (zero_lt_one.trans hp) a _).trans norm_one
  have htest (ℓ : StrongDual 𝕜 (lp (fun _ : α ↦ 𝕜) p)) :
      (fun a ↦ ℓ (f a)) =ᵐ[μ] 0 := by
    have hc := (ℓ.memℓp_lp_single (p := p.conjExponent)).countable_dsupport
      (ENNReal.conjExponent_ne_top hp)
    filter_upwards [hc.ae_notMem μ] with a ha
    exact not_ne_iff.mp ha
  have hf : PettisIntegrable 𝕜 f μ := by
    refine .of_forall_integrable (fun ℓ ↦ (integrable_zero _ _ _).congr (htest ℓ).symm)
      fun t _ ↦ ⟨0, fun ℓ ↦ ?_⟩
    rw [integral_congr_ae (ae_restrict_of_ae (htest ℓ))]
    simp
  have hzero : ∀ t, MeasurableSet t → pettisIntegral 𝕜 (μ.restrict t) f = 0 := by
    have heq := (hf.pettisVectorMeasure_eq_iff pettisIntegrable_zero).2 fun ℓ ↦ by
      simpa only [Pi.zero_apply, map_zero, Pi.zero_def] using htest ℓ
    intro t ht
    simpa only [ht.pettisVectorMeasure_apply, pettisIntegral_zero] using
      (VectorMeasure.ext_iff _ _).1 heq t ht
  refine ⟨f, hnorm, hf, hzero, fun hsep ↦ ?_⟩
  have heq := hf.ae_eq_of_forall_pettisIntegral_restrict_eq pettisIntegrable_zero
    (by simpa only [sub_zero] using hsep) fun t ht ↦ by rw [hzero t ht, pettisIntegral_zero]
  obtain ⟨a, ha⟩ := heq.exists
  simpa [ha] using hnorm a

end MeasureTheory.Measure
