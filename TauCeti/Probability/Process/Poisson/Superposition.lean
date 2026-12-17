/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Poisson.Filtered
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Independence.Filtration
import TauCeti.Probability.Process.Filtration.Natural

/-!
# Superposition of Poisson processes relative to filtrations

The sum of two Poisson processes of rates `α` and `β`, relative to independent filtrations `ℱ`
and `𝒢`, is a Poisson process of rate `α + β` relative to the join `ℱ ⊔ 𝒢`
(`IsFilteredPoissonProcess.add`). The join records the histories of both summands, so this is
stronger than the Poisson property of the sum for its own natural filtration, which follows by
`IsFilteredPoissonProcess.natural`. For processes given without filtrations, independence of the
two whole paths suffices, and the join is that of the two natural filtrations
(`IsFilteredPoissonProcess.add_of_indepFun`). Finite sums of Poisson processes relative to
independent filtrations are treated in `IsFilteredPoissonProcess.finsetSum`.

No path regularity is assumed, and zero rates are allowed.

## Main declarations

* `IsFilteredPoissonProcess.sup_of_indep`: a Poisson process relative to `ℱ` remains one, of the
  same rate, when `ℱ` is enlarged by an independent filtration.
* `IsFilteredPoissonProcess.add`, `add_of_indepFun`, `finsetSum`: superposition.
* `ProbabilityTheory.IndepFun.hasLaw_add_sub_add_poissonMeasure`: the increments of the sum of two
  independent natural-valued processes with Poisson increments are Poisson.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Theorem 3.3.
* P. E. Protter, *Stochastic Integration and Differential Equations*, second edition, Springer,
  2005, Chapter I, §3.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProbabilityTheory

/-- If `M` and `N` are natural-valued processes with independent paths, almost surely ordered at
the times `s` and `t`, whose increments from `s` to `t` are Poisson of parameters `a` and `b`, then
the increment of `M + N` from `s` to `t` is Poisson of parameter `a + b`. -/
theorem IndepFun.hasLaw_add_sub_add_poissonMeasure {T Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {M N : T → Ω → ℕ} {a b : ℝ≥0} {s t : T}
    (hMN : IndepFun (fun ω t ↦ M t ω) (fun ω t ↦ N t ω) P)
    (hMmono : ∀ᵐ ω ∂P, M s ω ≤ M t ω) (hNmono : ∀ᵐ ω ∂P, N s ω ≤ N t ω)
    (hM : HasLaw (fun ω ↦ M t ω - M s ω) Po(a) P)
    (hN : HasLaw (fun ω ↦ N t ω - N s ω) Po(b) P) :
    HasLaw (fun ω ↦ (M t ω + N t ω) - (M s ω + N s ω)) Po(a + b) P := by
  have hsub : Measurable fun f : T → ℕ ↦ f t - f s :=
    (measurable_pi_apply t).sub (measurable_pi_apply s)
  refine ((hMN.comp hsub hsub).hasLaw_add_poissonMeasure hM hN).congr ?_
  filter_upwards [hMmono, hNmono] with ω h₁ h₂
  simp only [Pi.add_apply, Function.comp_apply]
  omega

end ProbabilityTheory

namespace TauCeti.Probability.IsFilteredPoissonProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ 𝒢 : Filtration ℝ≥0 mΩ} {α β : ℝ≥0}
  {M N : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- The zero process is a Poisson process of rate zero relative to every filtration. -/
protected theorem zero [IsProbabilityMeasure P] : IsFilteredPoissonProcess ℱ 0 0 P where
  stronglyAdapted _ := stronglyMeasurable_zero
  eval_zero_ae_eq_zero := ae_of_all _ fun _ ↦ rfl
  hasLaw_sub s t _ := by
    rw [zero_mul, poissonMeasure_zero, Measure.map_dirac, Nat.cast_zero]
    exact hasLaw_dirac_of_ae_eq (ae_of_all _ fun _ ↦ sub_zero _)
  indep_sub s t _ := by
    simpa [Pi.zero_def] using indep_bot_left (ℱ s)

/-- A Poisson process relative to `ℱ` is a Poisson process of the same rate relative to the
enlargement `ℱ ⊔ 𝒢` of `ℱ` by a filtration `𝒢` independent of it. -/
theorem sup_of_indep (h : IsFilteredPoissonProcess ℱ α N P)
    (hind : Indep (⨆ t, ℱ t) (⨆ t, 𝒢 t) P) : IsFilteredPoissonProcess (ℱ ⊔ 𝒢) α N P where
  stronglyAdapted t := (h.stronglyAdapted t).mono ((le_sup_left : ℱ ≤ ℱ ⊔ 𝒢) t)
  eval_zero_ae_eq_zero := h.eval_zero_ae_eq_zero
  hasLaw_sub _ _ hst := h.hasLaw_sub hst
  indep_sub _ _ hst :=
    have := h.isProbabilityMeasure
    h.adapted.indep_comap_sub_sup hind (h.indep_sub hst)

/-- **Superposition of Poisson processes.** If `M` and `N` are Poisson processes of rates `α` and
`β` relative to independent filtrations `ℱ` and `𝒢`, then `M + N` is a Poisson process of rate
`α + β` relative to `ℱ ⊔ 𝒢`. -/
theorem add (hM : IsFilteredPoissonProcess ℱ α M P) (hN : IsFilteredPoissonProcess 𝒢 β N P)
    (hind : Indep (⨆ t, ℱ t) (⨆ t, 𝒢 t) P) :
    IsFilteredPoissonProcess (ℱ ⊔ 𝒢) (α + β) (M + N) P where
  stronglyAdapted := (hM.sup_of_indep hind).stronglyAdapted.add
    (sup_comm 𝒢 ℱ ▸ (hN.sup_of_indep hind.symm).stronglyAdapted)
  eval_zero_ae_eq_zero := by
    filter_upwards [hM.eval_zero_ae_eq_zero, hN.eval_zero_ae_eq_zero] with ω h₁ h₂
    simp [h₁, h₂]
  hasLaw_sub s t hst := by
    have hi : IndepFun (M t - M s) (N t - N s) P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le hind (hM.adapted.comap_sub_le_iSup s t)
        (hN.adapted.comap_sub_le_iSup s t)
    rw [add_mul, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact hi.hasLaw_add_map_cast_poissonMeasure (hM.hasLaw_sub hst) (hN.hasLaw_sub hst)
  indep_sub _ _ hst :=
    have := hM.isProbabilityMeasure
    hM.adapted.indep_comap_add_sub_add_sup hN.adapted hind (hM.indep_sub hst) (hN.indep_sub hst)

/-- **Superposition of independent Poisson processes.** If `M` and `N` are Poisson processes of
rates `α` and `β`, relative to any filtrations, and their whole paths are independent, then `M + N`
is a Poisson process of rate `α + β` relative to the joint history of `M` and `N`. -/
theorem add_of_indepFun (hM : IsFilteredPoissonProcess ℱ α M P)
    (hN : IsFilteredPoissonProcess 𝒢 β N P)
    (hMN : IndepFun (fun ω t ↦ M t ω) (fun ω t ↦ N t ω) P)
    (hMm : ∀ t, StronglyMeasurable (M t)) (hNm : ∀ t, StronglyMeasurable (N t)) :
    IsFilteredPoissonProcess (Filtration.natural M hMm ⊔ Filtration.natural N hNm) (α + β)
      (M + N) P :=
  (hM.natural hMm).add (hN.natural hNm) <| by
    rwa [Filtration.iSup_natural_eq_comap, Filtration.iSup_natural_eq_comap, ← IndepFun_iff_Indep]

/-- **Superposition of finitely many Poisson processes.** If the processes `N i` are Poisson of
rates `α i` relative to independent filtrations `ℱ i`, then `∑ i ∈ s, N i` is a Poisson process of
rate `∑ i ∈ s, α i` relative to the join of the filtrations `ℱ i` over `i ∈ s`. -/
theorem finsetSum {ι : Type*} {ℱ : ι → Filtration ℝ≥0 mΩ} {α : ι → ℝ≥0} {N : ι → ℝ≥0 → Ω → ℝ}
    [IsProbabilityMeasure P] (s : Finset ι)
    (hN : ∀ i ∈ s, IsFilteredPoissonProcess (ℱ i) (α i) (N i) P)
    (hind : iIndep (fun i ↦ ⨆ t, ℱ i t) P) :
    IsFilteredPoissonProcess (s.sup ℱ) (∑ i ∈ s, α i) (∑ i ∈ s, N i) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsFilteredPoissonProcess.zero
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha, Finset.sum_insert ha]
    refine (hN a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hN i (Finset.mem_insert_of_mem hi)) ?_
    have hle (t : ℝ≥0) : (s.sup ℱ) t ≤ ⨆ i ∈ s, ⨆ t, ℱ i t := by
      rw [Finset.apply_sup_eq_sup_comp (fun 𝒢 : Filtration ℝ≥0 mΩ ↦ 𝒢 t) (fun _ _ ↦ rfl) rfl,
        Finset.sup_eq_iSup]
      exact iSup₂_mono fun i _ ↦ le_iSup (ℱ i) t
    refine indep_of_indep_of_le (indep_iSup_of_disjoint (fun i ↦ iSup_le (ℱ i).le) hind
      (S := {a}) (T := s) (by simpa using ha)) (by simp) (iSup_le fun t ↦ by simpa using hle t)

end TauCeti.Probability.IsFilteredPoissonProcess
