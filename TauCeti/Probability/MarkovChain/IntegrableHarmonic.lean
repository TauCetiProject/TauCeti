/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Probability.MarkovChain.Harmonic
import TauCeti.Probability.MarkovChain.Invariant
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Integrable harmonic functions of an irreducible Markov chain

Under the stationary law, a harmonic function integrable against the invariant probability
gives an L¹-bounded martingale. Almost every path visits every state infinitely often, so
the martingale limit along a single such path determines the function everywhere.

## Main results

* `ProbabilityTheory.Kernel.Invariant.exists_eq_const_of_isHarmonic_of_integrable` proves
  constancy of integrable harmonic functions.
* `ProbabilityTheory.Kernel.Invariant.eq_integral_of_isHarmonic_of_integrable` identifies
  the constant with the stationary mean.
* `ProbabilityTheory.Kernel.Invariant.integrable_apply` shows that a `π`-integrable function is
  integrable for every transition law `κ y`.
* `ProbabilityTheory.Kernel.Invariant.exists_eq_add_const_of_sub_integral_eq` proves that two
  `π`-integrable solutions of the Poisson equation differ by a constant.
* `ProbabilityTheory.Kernel.Invariant.hasLiouvilleProperty` gives the bounded case.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press, 2019,
  §4.2 (Theorem 4.2.11, martingale convergence) and §5.5 (positive recurrence of countable chains).
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Proposition 14.12 and Corollary 14.13, pp. 478–479 (bounded harmonic functions and the Liouville
  property).
-/

public section

noncomputable section

open MeasureTheory Filter TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
  {π : Measure S} [IsProbabilityMeasure π] {u : S → ℝ}

/-- A harmonic function integrable against an invariant probability of an irreducible
chain is constant. Irreducibility for counting measure implies countability. -/
theorem Invariant.exists_eq_const_of_isHarmonic_of_integrable (hπ : κ.Invariant π)
    (hu : Integrable u π) (hharm : κ.IsHarmonic u) : ∃ c : ℝ, ∀ y, u y = c := by
  have := countable_of_isIrreducible_count (κ := κ)
  let P := markovChainLaw π κ
  have heval (n : ℕ) : MeasurePreserving (fun ω => ω n) P π :=
    ⟨measurable_pi_apply n, hπ.markovChainLaw_map_eval_of_stationary n⟩
  have hmart := hharm.martingale (measurable_of_countable u) π fun n =>
    (heval n).integrable_comp_of_integrable hu
  have hbdd : ⨆ n, eLpNorm (fun ω : ℕ → S => u (ω n)) 1 P < ∞ := by
    refine (iSup_le fun n => ?_).trans_lt (memLp_one_iff_integrable.mpr hu).eLpNorm_lt_top
    exact (eLpNorm_comp_measurePreserving hu.aestronglyMeasurable (heval n)).le
  obtain ⟨x⟩ := π.nonempty_of_neZero
  have hvisits := (hπ.isPositiveRecurrent x).isRecurrent.ae_forall_infinite_setOf_eq π
  obtain ⟨ω, hlim, hω⟩ :=
    ((hmart.submartingale.ae_tendsto_limitProcess hbdd).and hvisits).exists
  refine ⟨_, fun y => tendsto_nhds_unique_of_frequently_eq tendsto_const_nhds hlim ?_⟩
  exact (Nat.frequently_atTop_iff_infinite.mpr (hω y)).mono fun _ hn => congrArg u hn.symm

/-- Every value of an integrable harmonic function equals its stationary mean. -/
theorem Invariant.eq_integral_of_isHarmonic_of_integrable (hπ : κ.Invariant π)
    (hu : Integrable u π) (hharm : κ.IsHarmonic u) (y : S) : u y = ∫ z, u z ∂π := by
  obtain ⟨c, hc⟩ := hπ.exists_eq_const_of_isHarmonic_of_integrable hu hharm
  simp [hc]

omit [IsMarkovKernel κ] in
/-- A function integrable for an invariant probability `π` of an irreducible chain is integrable
for every transition law `κ y`, since `π {y} • κ y ≤ π` and `π {y} > 0`. -/
theorem Invariant.integrable_apply {E : Type*} [NormedAddCommGroup E] {f : S → E}
    (hπ : κ.Invariant π) (hf : Integrable f π) (y : S) : Integrable f (κ y) := by
  have hle : π {y} • κ y ≤ π := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    calc π {y} * κ y A = ∫⁻ _ in {y}, κ y A ∂π := by
          rw [MeasureTheory.setLIntegral_const, mul_comm]
      _ = ∫⁻ x in {y}, κ x A ∂π := setLIntegral_congr_fun (measurableSet_singleton y)
            fun x hx => by rw [Set.mem_singleton_iff.1 hx]
      _ ≤ ∫⁻ x, κ x A ∂π := setLIntegral_le_lintegral _ _
      _ = (κ ∘ₘ π) A := (Measure.bind_apply hA κ.aemeasurable).symm
      _ = π A := by rw [hπ.def]
  exact (integrable_smul_measure (hπ.apply_singleton_pos y).ne' (measure_ne_top π _)).1
    (hf.mono_measure hle)

/-- Two `π`-integrable solutions of the Poisson equation `g y - ∫ g ∂(κ y) = f y` differ by a
constant. -/
theorem Invariant.exists_eq_add_const_of_sub_integral_eq {v : S → ℝ} (hπ : κ.Invariant π)
    (hu : Integrable u π) (hv : Integrable v π)
    (hsub : ∀ y, u y - ∫ z, u z ∂κ y = v y - ∫ z, v z ∂κ y) :
    ∃ c : ℝ, ∀ y, u y = v y + c := by
  have hharm : κ.IsHarmonic (u - v) := isHarmonic_iff.2 fun y => by
    simp only [Pi.sub_apply]
    rw [integral_sub (hπ.integrable_apply hu y) (hπ.integrable_apply hv y)]
    linarith [hsub y]
  obtain ⟨c, hc⟩ := hπ.exists_eq_const_of_isHarmonic_of_integrable (hu.sub hv) hharm
  exact ⟨c, fun y => eq_add_of_sub_eq' (hc y)⟩

/-- An irreducible chain with an invariant probability has the Liouville property. -/
theorem Invariant.hasLiouvilleProperty (hπ : κ.Invariant π) : κ.HasLiouvilleProperty := by
  apply hasLiouvilleProperty_iff.mpr
  rintro f hf ⟨C, hC⟩ hharm x y
  have hi : Integrable f π := .of_mem_Icc _ _ hf.aemeasurable
    (ae_of_all _ fun z => abs_le.mp (hC z))
  obtain ⟨c, hc⟩ := hπ.exists_eq_const_of_isHarmonic_of_integrable hi hharm
  exact (hc x).trans (hc y).symm

end ProbabilityTheory.Kernel
