/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Coupling
import TauCeti.MeasureTheory.OptimalTransport.Kernel
import TauCeti.Probability.Kernel.Composition.MeasurePreserving

/-!
# Tensorization of quadratic transport bounds and Marton's inequality

A bound on the square of the mean cost in each coordinate yields a bound on the sum of
these squares, minimized over couplings of a product law with an arbitrary joint law.
The infimum is taken *outside* the sum and need not be attained. `sum_sq_transport_pi_le`
uses measurable selection of conditional couplings and the chain rule for relative entropy.
For the cost of disagreement, maximal coupling and Pinsker's inequality give the
one-coordinate bound, yielding `MeasureTheory.Measure.marton`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Lemma 8.13
  and Theorem 8.2.
* R. van Handel, *Probability in High Dimension*, Theorem 4.15.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace TauCeti

section Step

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y]
  {P : Measure Y} [IsProbabilityMeasure P] {w : Y × Y → ℝ≥0∞} {C ε : ℝ≥0∞}

/-- Select conditional couplings up to an additive error, then average the cost before
squaring. No regularity of the cost beyond measurability is required. -/
private theorem exists_kernel_sq_transport_le (hw : Measurable w)
    (h : ∀ ν : Measure Y, IsProbabilityMeasure ν →
      ⨅ π, ⨅ _ : IsCoupling π P ν, C * (∫⁻ z, w z ∂π) ^ 2 ≤ klDiv ν P)
    {μ : Measure X} [IsProbabilityMeasure μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    (hε : 0 < ε) :
    ∃ ξ : Kernel X (Y × Y), IsMarkovKernel ξ ∧ (∀ᵐ x ∂μ, IsCoupling (ξ x) P (κ x)) ∧
      C * (∫⁻ x, ∫⁻ z, w z ∂ξ x ∂μ) ^ 2 ≤ (∫⁻ x, klDiv (κ x) P ∂μ) + ε := by
  let R := fun x (π : Measure (Y × Y)) ↦ C * (∫⁻ z, w z ∂π) ^ 2 ≤ klDiv (κ x) P + ε
  have hR : MeasurableSet {p : X × ProbabilityMeasure (Y × Y) | R p.1 p.2.toMeasure} := by
    have hk : Measurable fun x ↦ klDiv (κ x) P := by
      simpa only [Kernel.const_apply] using κ.measurable_klDiv (Kernel.const X P)
    have hc : Measurable fun π : ProbabilityMeasure (Y × Y) ↦ ∫⁻ z, w z ∂π.toMeasure :=
      (Measure.measurable_lintegral hw).comp measurable_subtypeVal
    exact measurableSet_le (measurable_const.mul ((hc.comp measurable_snd).pow_const 2))
      ((hk.comp measurable_fst).add measurable_const)
  obtain ⟨ξ, hξ, hsel⟩ := (Kernel.const X P).exists_isCoupling_ae κ (μ := μ) hR (by
    refine .of_forall fun x ↦ ?_
    rw [Kernel.const_apply]
    by_cases htop : klDiv (κ x) P = ∞
    · exact ⟨_, isCoupling_prod P (κ x), by simp [R, htop]⟩
    have hlt := (h (κ x) inferInstance).trans_lt (ENNReal.lt_add_right htop hε.ne')
    simp only [iInf_lt_iff, exists_prop] at hlt
    obtain ⟨π, hπ, hcost⟩ := hlt
    exact ⟨π, hπ, hcost.le⟩)
  simp only [Kernel.const_apply] at hsel
  refine ⟨ξ, hξ, hsel.mono fun _ hx ↦ hx.1, ?_⟩
  have hj := rpow_lintegral_le_measure_univ_rpow_mul (μ := μ)
    (u := fun x ↦ ∫⁻ z, w z ∂ξ x) (r := 2) one_le_two
  simp only [measure_univ, ENNReal.one_rpow, one_mul, ENNReal.rpow_two] at hj
  refine (mul_le_mul_right hj C).trans ?_
  rw [← lintegral_const_mul C (hw.lintegral_kernel.pow_const 2)]
  refine (lintegral_mono_ae (hsel.mono fun _ hx ↦ hx.2)).trans_eq ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-- Extend a coupling of the first marginals, keeping it unchanged on the old coordinates.
The cost in the new coordinate is controlled by the conditional term in the chain rule. -/
private theorem exists_isCoupling_prod_sq_transport_le (hw : Measurable w)
    (h : ∀ ν : Measure Y, IsProbabilityMeasure ν →
      ⨅ π, ⨅ _ : IsCoupling π P ν, C * (∫⁻ z, w z ∂π) ^ 2 ≤ klDiv ν P)
    {μ ν : Measure X} [IsProbabilityMeasure ν]
    (κ : Kernel X Y) [IsMarkovKernel κ] {π : Measure (X × X)} (hπ : IsCoupling π μ ν)
    (hε : 0 < ε) :
    ∃ γ, IsCoupling γ (μ.prod P) (ν ⊗ₘ κ) ∧ γ.map (Prod.map Prod.fst Prod.fst) = π ∧
      C * (∫⁻ z, w (z.1.2, z.2.2) ∂γ) ^ 2 ≤ (∫⁻ x, klDiv (κ x) P ∂ν) + ε := by
  have := hπ.isProbabilityMeasure_of_right
  have := hπ.swap.isProbabilityMeasure_right
  obtain ⟨ξ, hξ, hcouple, hcost⟩ := exists_kernel_sq_transport_le hw h (μ := ν) κ hε
  let ρ := π ⊗ₘ ξ.comap Prod.snd measurable_snd
  have hae := hπ.measurePreserving_snd.quasiMeasurePreserving.ae hcouple
  have h₁ : MeasurePreserving (Prod.map Prod.fst Prod.fst) ρ (μ.prod P) := by
    rw [← Measure.compProd_const]
    refine hπ.measurePreserving_fst.compProd measurable_fst ?_
    filter_upwards [hae] with z hz
    rw [Kernel.comap_apply, Kernel.const_apply]
    exact hz.measurePreserving_fst
  have h₂ : MeasurePreserving (Prod.map Prod.snd Prod.snd) ρ (ν ⊗ₘ κ) :=
    hπ.measurePreserving_snd.compProd measurable_snd (hae.mono fun _ hz ↦ hz.measurePreserving_snd)
  refine ⟨_, isCoupling_map_prodMk_of_measurePreserving h₁ h₂, ?_, ?_⟩
  · rw [Measure.map_map (measurable_fst.prodMap measurable_fst)
      (h₁.measurable.prodMk h₂.measurable)]
    exact Measure.fst_compProd π _
  · have hm : Measurable fun z : (X × Y) × X × Y ↦ w (z.1.2, z.2.2) := by fun_prop
    rw [lintegral_map hm (h₁.measurable.prodMk h₂.measurable)]
    simp only [Prod.map_snd, Prod.mk.eta]
    have heq : ∫⁻ z, w z.2 ∂ρ = ∫⁻ x, ∫⁻ z, w z ∂ξ x ∂ν := by
      rw [Measure.lintegral_compProd (f := fun z ↦ w z.2) (hw.comp measurable_snd)]
      simp only [Kernel.comap_apply]
      exact hπ.lintegral_comp_snd hw.lintegral_kernel.aemeasurable
    rwa [heq]

/-- The induction step: the cost of the old coordinates depends only on their joint marginal. -/
private theorem sq_transport_prod_le (hw : Measurable w)
    (h : ∀ ν : Measure Y, IsProbabilityMeasure ν →
      ⨅ π, ⨅ _ : IsCoupling π P ν, C * (∫⁻ z, w z ∂π) ^ 2 ≤ klDiv ν P)
    {μ : Measure X} [IsFiniteMeasure μ] (Q : Measure (X × Y)) [IsProbabilityMeasure Q]
    (F : Measure (X × X) → ℝ≥0∞)
    (hF : ⨅ π, ⨅ _ : IsCoupling π μ Q.fst, F π ≤ klDiv Q.fst μ) :
    ⨅ γ, ⨅ _ : IsCoupling γ (μ.prod P) Q, F (γ.map (Prod.map Prod.fst Prod.fst)) +
      C * (∫⁻ z, w (z.1.2, z.2.2) ∂γ) ^ 2 ≤ klDiv Q (μ.prod P) := by
  have := nonempty_of_isProbabilityMeasure P
  have hchain := klDiv_compProd_eq_add_lintegral (μ := Q.fst) (ν := μ)
    (κ := Q.condKernel) (η := Kernel.const X P)
  simp only [Q.disintegrate Q.condKernel, Measure.compProd_const, Kernel.const_apply] at hchain
  rw [hchain]
  refine le_trans ?_ (add_le_add_left hF _)
  simp only [ENNReal.iInf_add]
  refine le_iInf₂ fun π hπ ↦ ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  obtain ⟨γ, hγ, hfst, hcost⟩ := exists_isCoupling_prod_sq_transport_le hw h Q.condKernel hπ
    (ENNReal.coe_pos.mpr hδ)
  rw [Q.disintegrate Q.condKernel] at hγ
  refine iInf₂_le_of_le γ hγ ?_
  rw [hfst, add_assoc]
  exact add_le_add_right hcost _

end Step

variable {ι : Type*} [fi : Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} {w : ∀ i, α i → α i → ℝ≥0∞} {C : ℝ≥0∞}

/-- Use a coupling in reindexed coordinates to bound the infimum in the original coordinates. -/
private theorem sum_sq_transport_le_map (hw : ∀ i, Measurable (Function.uncurry (w i)))
    {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {Q : Measure (∀ i, α i)}
    {e : X → ∀ i, α i} (hp : MeasurePreserving e μ (Measure.pi P)) (hq : MeasurePreserving e ν Q)
    {π : Measure (X × X)} (hπ : IsCoupling π μ ν) :
    ⨅ γ, ⨅ _ : IsCoupling γ (Measure.pi P) Q,
      C * ∑ i, (∫⁻ z, w i (z.1 i) (z.2 i) ∂γ) ^ 2 ≤
        C * ∑ i, (∫⁻ z, w i (e z.1 i) (e z.2 i) ∂π) ^ 2 := by
  have hγ := hπ.map hp.measurable hq.measurable
  rw [hp.map_eq, hq.map_eq] at hγ
  refine iInf₂_le_of_le _ hγ (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hm : Measurable fun z : (∀ i, α i) × (∀ i, α i) ↦ w i (z.1 i) (z.2 i) :=
    (hw i).comp ((measurable_pi_apply i).prodMap (measurable_pi_apply i))
  rw [lintegral_map hm (hp.measurable.prodMap hq.measurable)]
  simp only [Prod.map_fst, Prod.map_snd]

variable [∀ i, IsProbabilityMeasure (P i)] [∀ i, StandardBorelSpace (α i)]

/-- **Tensorization of quadratic transport inequalities.** If the squared mean cost of
transport from each factor is controlled by relative entropy, the same constant controls
the sum of the squared coordinate means for transport from the product. -/
theorem sum_sq_transport_pi_le (hw : ∀ i, Measurable (Function.uncurry (w i)))
    (h : ∀ i (ν : Measure (α i)), IsProbabilityMeasure ν →
      ⨅ π, ⨅ _ : IsCoupling π (P i) ν, C * (∫⁻ z, w i z.1 z.2 ∂π) ^ 2 ≤ klDiv ν (P i))
    (Q : Measure (∀ i, α i)) [IsProbabilityMeasure Q] :
    ⨅ π, ⨅ _ : IsCoupling π (Measure.pi P) Q,
      C * ∑ i, (∫⁻ z, w i (z.1 i) (z.2 i) ∂π) ^ 2 ≤ klDiv Q (Measure.pi P) := by
  revert α
  -- Make the family explicit so elaboration does not introduce it before induction.
  change ∀ (β : ι → Type _), _
  refine Fintype.induction_empty_option ?_ ?_ ?_ ι (h_fintype := fi)
  · -- Transfer the bound along a reindexing of the coordinates.
    intro I J _ f ih β _ p v _ _ hv h q _
    let := Fintype.ofEquiv J f.symm
    let e := MeasurableEquiv.piCongrLeft β f
    have hp := measurePreserving_piCongrLeft p f
    have hq : MeasurePreserving e (q.map e.symm) q := ⟨e.measurable, e.symm.map_symm_map⟩
    have hrec := ih (fun i ↦ β (f i)) (P := fun i ↦ p (f i)) (w := fun i ↦ v (f i))
      (fun i ↦ hv (f i)) (fun i ↦ h (f i)) (q.map e.symm)
    conv_rhs => rw [← hp.map_eq, ← hq.map_eq, Measure.klDiv_map_measurableEquiv]
    refine le_trans (le_iInf₂ fun π hπ ↦ ?_) hrec
    refine (sum_sq_transport_le_map hv hp hq hπ).trans_eq ?_
    rw [← Equiv.sum_comp f]
    simp only [MeasurableEquiv.piCongrLeft_apply_apply]
  · intro _ _ p _ _ _ _ _ q _
    exact iInf₂_le_of_le _ (isCoupling_prod (Measure.pi p) q) (by simp)
  · -- The `some` coordinates form the old block and `none` is the new coordinate.
    intro I _ ih β _ p v _ _ hv h q _
    let e := MeasurableEquiv.piOptionEquivProd β
    let μ := Measure.pi fun i ↦ p (some i)
    have hp : MeasurePreserving e.symm (μ.prod (p none)) (Measure.pi p) :=
      ⟨e.symm.measurable, Measure.pi_map_piOptionEquivProd p⟩
    have hq : MeasurePreserving e.symm (q.map e) q := ⟨e.symm.measurable, e.map_symm_map⟩
    have hrec := ih (fun i ↦ β (some i)) (P := fun i ↦ p (some i)) (w := fun i ↦ v (some i))
      (fun i ↦ hv (some i)) (fun i ↦ h (some i)) (q.map e).fst
    have hprod := sq_transport_prod_le (hv none) (h none) (q.map e)
      (fun π ↦ C * ∑ i, (∫⁻ z, v (some i) (z.1 i) (z.2 i) ∂π) ^ 2) hrec
    conv_rhs => rw [← hp.map_eq, ← hq.map_eq, Measure.klDiv_map_measurableEquiv]
    refine le_trans (le_iInf₂ fun γ hγ ↦ ?_) hprod
    refine (sum_sq_transport_le_map hv hp hq hγ).trans_eq ?_
    rw [Fintype.sum_option, mul_add, add_comm]
    simp only [e, MeasurableEquiv.piOptionEquivProd_symm_apply_some,
      MeasurableEquiv.piOptionEquivProd_symm_apply_none, Function.uncurry_apply_pair]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := measurable_pi_apply (X := fun j ↦ β (some j)) i
    rw [lintegral_map _ (measurable_fst.prodMap measurable_fst)]
    · simp only [Prod.map_fst, Prod.map_snd]
    · exact (hv (some i)).comp (hi.prodMap hi)

/-- **Marton's inequality.** The infimum of the sum of squared disagreement probabilities
between a product law and a joint law is at most half their relative entropy, with the
product law as reference. -/
theorem _root_.MeasureTheory.Measure.marton (Q : Measure (∀ i, α i)) [IsProbabilityMeasure Q] :
    ⨅ π, ⨅ _ : IsCoupling π (Measure.pi P) Q,
      ∑ i, π {z | z.1 i ≠ z.2 i} ^ 2 ≤ klDiv Q (Measure.pi P) / 2 := by
  let d := fun i ↦ {z : α i × α i | z.1 ≠ z.2}
  have hd (i) : MeasurableSet (d i) := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  let w := fun i (x y : α i) ↦ (d i).indicator (1 : α i × α i → ℝ≥0∞) (x, y)
  have hw (i) : Measurable (Function.uncurry (w i)) := measurable_one.indicator (hd i)
  rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
  simp only [ENNReal.mul_iInf_of_ne two_ne_zero ENNReal.ofNat_ne_top]
  refine le_trans ?_ (sum_sq_transport_pi_le (P := P) (C := 2) hw ?_ Q)
  · refine iInf₂_mono fun π _ ↦ le_of_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm : MeasurableSet {z : (∀ i, α i) × (∀ i, α i) | z.1 i ≠ z.2 i} :=
      (hd i).preimage ((measurable_pi_apply i).prodMap (measurable_pi_apply i))
    exact congrArg (· ^ 2) (lintegral_indicator_one (μ := π) hm).symm
  · intro i ν hν
    obtain ⟨π, hπ, hne⟩ :=
      (exists_isCoupling_measure_ne_eq (μ := P i) (ν := ν) (by simp)).1
    refine iInf₂_le_of_le π hπ ?_
    have heq : ∫⁻ z, w i z.1 z.2 ∂π = etvDist ν (P i) / 2 := by
      rw [etvDist_comm, ← hne]
      exact lintegral_indicator_one (hd i)
    rw [heq, ← ENNReal.mul_le_mul_iff_right (a := 2) two_ne_zero ENNReal.ofNat_ne_top,
      ← mul_assoc, ← sq, ← mul_pow, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
    exact etvDist_sq_le_two_mul_klDiv

end TauCeti
