/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.FiniteFiltration
import Mathlib.MeasureTheory.Function.FactorsThrough
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Completion

/-!
# Predictable jump norms on finite fair-bit filtrations

A finite fair-bit filtration (`TauCeti.BinaryFiltrationThrough`) reveals one independent
fair bit at each positive time until its last split, and then stays flat. Its levels may
agree with the bit-prefix sigma-algebras only up to null sets. Such a filtration can live on
a finite probability space, which cannot carry an infinite independent fair-bit sequence.

Every martingale on a cover for it has jump norms that are almost everywhere strongly measurable
at the preceding level through its horizon: on a splitting step the two children carry opposite
differences, and on a flat step the difference already has a measurable version at the
earlier level. This supplies the predictable majorant for maximal
transform estimates on finite binary tests. Paley–Walsh filtrations are finite binary
filtrations through every horizon (`TauCeti.IsPaleyWalshFiltration.binaryFiltrationThrough`),
so the result covers them too.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§3.1 and 3.5, in particular Lemma 3.5.15.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace TauCeti

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A difference determined by a finite bit prefix, with conditional mean zero before
the last independent fair bit is revealed, has a norm that is almost everywhere strongly
measurable before that revelation. The measurability and mean-zero conditions may hold only
almost everywhere. -/
theorem aestronglyMeasurable_norm_of_condExp_eq_zero_fair_bit
    {r : ℕ → Ω → Bool} (n : ℕ)
    (hr : Measurable (bitPrefix r n)) (hn : Measurable (r n))
    (hind : IndepFun (bitPrefix r n) (r n) μ)
    (hfair : ∀ e, μ (r n ⁻¹' {e}) = 2⁻¹) {d : Ω → E}
    (hd : AEStronglyMeasurable[MeasurableSpace.comap (bitPrefix r (n + 1))
      inferInstance] d μ)
    (hzero : μ[d | MeasurableSpace.comap (bitPrefix r n) inferInstance] =ᵐ[μ] 0) :
    AEStronglyMeasurable[MeasurableSpace.comap (bitPrefix r n) inferInstance]
      (fun ω ↦ ‖d ω‖) μ := by
  -- The fair bit `r n` splits the space into two halves.
  have : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [← preimage_univ (f := r n), ← Finset.coe_univ,
      ← sum_measure_preimage_singleton _ fun e _ ↦ hn (measurableSet_singleton e),
      Fintype.sum_bool, hfair, hfair, ENNReal.inv_two_add_inv_two]
  obtain ⟨φ, -, hφ⟩ := hd.stronglyMeasurable_mk.exists_eq_measurable_comp
  have hdφ : d =ᵐ[μ] φ ∘ bitPrefix r (n + 1) := hd.ae_eq_mk.trans (.of_forall fun ω ↦ congrFun hφ ω)
  have hmean := condExp_comap_bitPrefix_succ_ae_eq n hr hn hind hfair φ
  have hsum : ∀ᵐ ω ∂μ, φ (Fin.snoc (bitPrefix r n ω) true) +
      φ (Fin.snoc (bitPrefix r n ω) false) = 0 := by
    filter_upwards [hmean, (condExp_congr_ae hdφ).symm.trans hzero] with ω h₁ h₂
    have h := h₁.symm.trans h₂
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  refine (StronglyMeasurable.of_discrete.comp_measurable (comap_measurable _)
    (f := fun e ↦ ‖φ (Fin.snoc e true)‖)).aestronglyMeasurable.congr ?_
  filter_upwards [hdφ, hsum] with ω hdω hs
  simp only [Function.comp_apply, bitPrefix_succ] at hdω
  simp only [Function.comp_apply]
  rw [hdω]
  cases r n ω
  · rw [eq_neg_of_add_eq_zero_right hs, norm_neg]
  · rfl

namespace BinaryFiltrationThrough

variable {F : Filtration ℤ m} {b : ℤ}

/-- Every jump through the horizon of a martingale on a cover for a finite binary filtration has a
norm that is almost everywhere strongly measurable at the preceding level, including after its
last split and at nonpositive times. The underlying probability space may be finite, the level
sigma-algebras need only agree with the bit prefixes up to null sets, and the levels after the
horizon are unrestricted. -/
theorem aestronglyMeasurable_norm_sub
    (hF : BinaryFiltrationThrough μ F b) {f : ℤ → Ω → E} (hf : MartingaleOnCover f F μ)
    {j : ℤ} (hj : j ≤ b) :
    AEStronglyMeasurable[F (j - 1)] (fun ω ↦ ‖f j ω - f (j - 1) ω‖) μ := by
  obtain ⟨N, r, -, hr, hind, hfair, hlevel⟩ := hF.exists_independent_bits
  have := hind.isProbabilityMeasure
  have hjj : j - 1 ≤ j := by omega
  have hj' : j - 1 ≤ b := hjj.trans hj
  let d : Ω → E := f j - f (j - 1)
  -- The levels through the horizon are integrable, so the jump has conditional mean zero.
  have hint {i : ℤ} (hi : i ≤ b) : Integrable (f i) μ :=
    memLp_one_iff_integrable.1 (hF.memLp_of_stronglyAdapted hf.stronglyAdapted hi 1)
  have hmean : μ[d | F (j - 1)] =ᵐ[μ] 0 := by
    filter_upwards [condExp_sub (m := F (j - 1)) (hint hj) (hint hj'),
      (hf.isRelativeCondExp hjj).ae_eq_condExp (hint hj)] with ω h₁ h₂
    rw [h₁, Pi.sub_apply, ← h₂, condExp_of_stronglyMeasurable (F.le _) (hf.stronglyAdapted _)
      (hint hj'), sub_self, Pi.zero_apply]
  -- Agreement of two sigma-algebras up to null sets is an inclusion into the completion of
  -- the other one, which does not change almost everywhere strong measurability.
  have hdm : AEStronglyMeasurable[MeasurableSpace.comap
      (bitPrefix r (min j.toNat N)) inferInstance] d μ :=
    MeasureTheory.aestronglyMeasurable_eventuallyMeasurableSpace_iff.mp
      (((hf.stronglyAdapted j).sub ((hf.stronglyAdapted (j - 1)).mono
        (F.mono hjj))).aestronglyMeasurable.mono (hlevel j hj).1)
  have hzero : μ[d | MeasurableSpace.comap (bitPrefix r (min (j - 1).toNat N))
      inferInstance] =ᵐ[μ] 0 :=
    (MeasureTheory.condExp_ae_eq_condExp_of_forall_exists_ae_eq (F.le (j - 1))
      (measurable_bitPrefix (fun k ↦ hr k)).comap_le (hlevel (j - 1) hj').1
      (hlevel (j - 1) hj').2).symm.trans hmean
  refine MeasureTheory.aestronglyMeasurable_eventuallyMeasurableSpace_iff.mp
    (AEStronglyMeasurable.mono (hlevel (j - 1) hj').2 ?_)
  by_cases hsplit : 0 < j ∧ j ≤ N
  · have hj₀ : 0 ≤ j - 1 := by omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hj₀
    have hnN : n < N := by omega
    have hcur : min j.toNat N = n + 1 := by omega
    have hprev : min (j - 1).toNat N = n := by omega
    rw [hcur] at hdm
    rw [hprev] at hzero ⊢
    exact aestronglyMeasurable_norm_of_condExp_eq_zero_fair_bit n
      (measurable_bitPrefix (fun i ↦ hr i)) (hr n)
      (indepFun_bitPrefix (fun i ↦ hr i) hind ⟨n, hnN⟩) (hfair n hnN) hdm hzero
  · have hflat : min j.toNat N = min (j - 1).toNat N := by omega
    rw [hflat] at hdm
    exact continuous_norm.comp_aestronglyMeasurable hdm

end BinaryFiltrationThrough

end TauCeti
