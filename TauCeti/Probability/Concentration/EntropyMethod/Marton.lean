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
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Coupling
import TauCeti.MeasureTheory.OptimalTransport.Kernel

/-!
# Tensorization of quadratic transport bounds and Marton's inequality

For each factor and each target law, assume a bound on the infimum of the squared mean
cost over their couplings. The product bound takes the infimum over a single coupling of
the product law with an arbitrary joint law, with the sum of squared coordinate means
*inside* the infimum. The infimum need not be attained. `sum_sq_transport_pi_le`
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
  [StandardBorelSpace Y]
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
  obtain ⟨ξ, hξ, hsel⟩ := (Kernel.const X P).exists_ae_isCoupling_and κ (μ := μ) hR (by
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
  obtain ⟨hγ, hfst⟩ := hπ.compProd (κ := Kernel.const X P) (η := κ)
    (ξ := ξ.comap Prod.snd measurable_snd) (by
      filter_upwards [hπ.measurePreserving_snd.quasiMeasurePreserving.ae hcouple] with z hz
      rw [Kernel.comap_apply, Kernel.const_apply]
      exact hz)
  rw [Measure.compProd_const] at hγ
  refine ⟨_, hγ, hfst, ?_⟩
  have hm : Measurable fun z : (X × Y) × X × Y ↦ w (z.1.2, z.2.2) := by fun_prop
  rw [lintegral_map hm (by fun_prop)]
  simp only [Prod.mk.eta]
  rw [Measure.lintegral_compProd (f := fun z ↦ w z.2) (hw.comp measurable_snd)]
  simp only [Kernel.comap_apply]
  rwa [hπ.lintegral_comp_snd hw.lintegral_kernel.aemeasurable]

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

/-- The infimum of the scaled sum of squared mean costs over couplings of two target laws
is bounded by the same sum for the pulled-back costs under any one source coupling.
The costs need not be measurable: the one-sided change of variables suffices. -/
theorem IsCoupling.sum_sq_transport_le_map {X Y X' Y' : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
    {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y} {ι : Type*} [Fintype ι] {C : ℝ≥0∞}
    {μ' : Measure X'} {ν' : Measure Y'} {f : X → X'} {g : Y → Y'}
    (hπ : IsCoupling π μ ν) (hf : MeasurePreserving f μ μ') (hg : MeasurePreserving g ν ν')
    (w : ι → X' × Y' → ℝ≥0∞) :
    ⨅ γ, ⨅ _ : IsCoupling γ μ' ν', C * ∑ i, (∫⁻ z, w i z ∂γ) ^ 2 ≤
      C * ∑ i, (∫⁻ z, w i (f z.1, g z.2) ∂π) ^ 2 := by
  have hγ := hπ.map hf.measurable hg.measurable
  rw [hf.map_eq, hg.map_eq] at hγ
  refine iInf₂_le_of_le _ hγ (mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ ?_) C)
  exact pow_le_pow_left₀ (by positivity)
    (lintegral_map_le (w i) (hf.measurable.prodMap hg.measurable).aemeasurable) 2

variable {ι : Type*} [fi : Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} {w : ∀ i, α i → α i → ℝ≥0∞} {C : ℝ≥0∞}

variable [∀ i, IsProbabilityMeasure (P i)] [∀ i, StandardBorelSpace (α i)]

/-- **Tensorization of quadratic transport inequalities.** Suppose that for each factor and
each target law the infimum of `C` times the squared mean cost over their couplings is at most
the relative entropy of the target with respect to the factor. The same bound holds for the
infimum over a single coupling of the product law and `Q`, with the sum of squared coordinate
means inside the infimum. -/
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
    have hq : MeasurePreserving e (q.map e.symm) q := e.symm.measurePreserving_symm q
    have hrec := ih (fun i ↦ β (f i)) (P := fun i ↦ p (f i)) (w := fun i ↦ v (f i))
      (fun i ↦ hv (f i)) (fun i ↦ h (f i)) (q.map e.symm)
    conv_rhs => rw [← hp.map_eq, ← hq.map_eq, Measure.klDiv_map_measurableEquiv]
    refine le_trans (le_iInf₂ fun π hπ ↦ ?_) hrec
    refine (hπ.sum_sq_transport_le_map hp hq (fun i z ↦ v i (z.1 i) (z.2 i))).trans_eq ?_
    rw [← Equiv.sum_comp f]
    simp only [e, MeasurableEquiv.piCongrLeft_apply_apply]
  · intro _ _ p _ _ _ _ _ q _
    exact iInf₂_le_of_le _ (isCoupling_prod (Measure.pi p) q) (by simp)
  · -- The `some` coordinates form the old block and `none` is the new coordinate.
    intro I _ ih β _ p v _ _ hv h q _
    let e := MeasurableEquiv.piOptionEquivProd β
    have hp := measurePreserving_piOptionEquivProd_symm p
    have hq := e.measurePreserving_symm q
    have hrec := ih (fun i ↦ β (some i)) (P := fun i ↦ p (some i)) (w := fun i ↦ v (some i))
      (fun i ↦ hv (some i)) (fun i ↦ h (some i)) (q.map e).fst
    have hprod := sq_transport_prod_le (hv none) (h none) (q.map e)
      (fun π ↦ C * ∑ i, (∫⁻ z, v (some i) (z.1 i) (z.2 i) ∂π) ^ 2) hrec
    conv_rhs => rw [← hp.map_eq, ← hq.map_eq, Measure.klDiv_map_measurableEquiv]
    refine le_trans (le_iInf₂ fun γ hγ ↦ ?_) hprod
    refine (hγ.sum_sq_transport_le_map hp hq (fun i z ↦ v i (z.1 i) (z.2 i))).trans_eq ?_
    rw [Fintype.sum_option, mul_add, add_comm]
    simp only [e, MeasurableEquiv.piOptionEquivProd_symm_apply_some,
      MeasurableEquiv.piOptionEquivProd_symm_apply_none, Function.uncurry_apply_pair]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := measurable_pi_apply (X := fun j ↦ β (some j)) i
    rw [lintegral_map _ (measurable_fst.prodMap measurable_fst)]
    · simp only [Prod.map_fst, Prod.map_snd]
    · exact (hv (some i)).comp (hi.prodMap hi)

/-- **Marton's inequality.** Take the infimum over a single coupling of the product law and
`Q`, summing the squared coordinate disagreement probabilities inside the infimum. The result
is at most half the relative entropy of `Q` with respect to the product law. -/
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
    let f := Prod.map (fun x : ∀ j, α j ↦ x i) (fun x : ∀ j, α j ↦ x i)
    have hf : Measurable f := (measurable_pi_apply i).prodMap (measurable_pi_apply i)
    have heq := lintegral_indicator_const_comp (μ := π) hf (hd i) 1
    rw [one_mul] at heq
    exact congrArg (· ^ 2) heq.symm
  · intro i ν hν
    obtain ⟨π, hπ, hne⟩ :=
      (exists_isCoupling_measure_ne_eq (μ := P i) (ν := ν) (by simp)).1
    refine iInf₂_le_of_le π hπ ?_
    have heq : ∫⁻ z, w i z.1 z.2 ∂π = etvDist ν (P i) / 2 := by
      rw [etvDist_comm, ← hne]
      exact lintegral_indicator_one (hd i)
    rw [heq]
    apply (ENNReal.mul_le_mul_iff_right (a := 2) two_ne_zero ENNReal.ofNat_ne_top).mp
    calc
      _ = (2 * (etvDist ν (P i) / 2)) ^ 2 := by ring
      _ = etvDist ν (P i) ^ 2 := by rw [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
      _ ≤ 2 * klDiv ν (P i) := etvDist_sq_le_two_mul_klDiv

end TauCeti
