/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Covariance
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Probability.Cdf
import TauCeti.Probability.Moments.Covariance.Hoeffding

/-!
# Covariance and the concordance order

Two pairs of real random variables `(X, Y)` and `(X', Y')` with the same marginal laws are
compared in the concordance order by comparing their joint distribution functions pointwise:
`(X, Y)` is below `(X', Y')` when `P (X ≤ x, Y ≤ y) ≤ P' (X' ≤ x, Y' ≤ y)` for all `x` and `y`.

By Hoeffding's identity the difference of the two covariances is the integral over the plane of the
difference of the two joint distribution functions. Covariance is therefore monotone in the
concordance order, and strictly so: two comparable pairs with the same covariance have the same
joint law. The pairs may live on different probability spaces and their laws may have atoms.
Positive quadrant dependence of `(X, Y)` is the comparison with an independent pair with the same
margins.

## Main statements

* `ProbabilityTheory.IdentDistrib.covariance_sub_covariance_eq_integral`: the difference of the
  covariances of two pairs with the same margins is the integral of the difference of their joint
  distribution functions;
* `ProbabilityTheory.IdentDistrib.covariance_le_covariance`: covariance is monotone in the
  concordance order;
* `ProbabilityTheory.IdentDistrib.covariance_eq_covariance_iff`: for comparable pairs, equality of
  the covariances is equality of the joint laws.

## References

* A. H. Tchen, *Inequalities for distributions with given marginals*, Ann. Probab. 8 (1980),
  814-827, for the concordance order and the monotonicity of expectations in it.
* P. Embrechts, A. McNeil and D. Straumann, *Correlation and dependency in risk management:
  properties and pitfalls* (1998), proof of Theorem 4, p. 24, for the use of Hoeffding's identity
  to compare covariances for fixed margins.
-/

public section

open Filter MeasureTheory Set Topology

namespace ProbabilityTheory.IdentDistrib

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  {X Y : Ω → ℝ} {X' Y' : Ω' → ℝ}

/-- **Covariance difference for fixed margins.** If `(X, Y)` and `(X', Y')` have the same marginal
laws and all variables and products are integrable, then the difference of the joint distribution
functions is Lebesgue integrable on the plane, and its integral is the difference of the
covariances. -/
theorem covariance_sub_covariance_eq_integral [IsZeroOrProbabilityMeasure P]
    (hX : IdentDistrib X X' P P') (hY : IdentDistrib Y Y' P P') (iX : Integrable X P)
    (iY : Integrable Y P) (iXY : Integrable (X * Y) P) (iXY' : Integrable (X' * Y') P') :
    Integrable (fun p : ℝ × ℝ ↦ P'.real {ω | X' ω ≤ p.1 ∧ Y' ω ≤ p.2} -
      P.real {ω | X ω ≤ p.1 ∧ Y ω ≤ p.2}) ∧
    cov[X', Y'; P'] - cov[X, Y; P] = ∫ p : ℝ × ℝ, (P'.real {ω | X' ω ≤ p.1 ∧ Y' ω ≤ p.2} -
      P.real {ω | X ω ≤ p.1 ∧ Y ω ≤ p.2}) := by
  have huniv : P univ = P' univ := by simpa using hX.measure_mem_eq MeasurableSet.univ
  rcases eq_zero_or_isProbabilityMeasure P with rfl | _
  · obtain rfl : P' = 0 := Measure.measure_univ_eq_zero.1 (by simpa using huniv.symm)
    simp
  have : IsProbabilityMeasure P' := ⟨huniv ▸ measure_univ⟩
  have hF (x : ℝ) : P'.real {ω | X' ω ≤ x} = P.real {ω | X ω ≤ x} :=
    congrArg ENNReal.toReal (hX.measure_mem_eq (measurableSet_Iic (a := x))).symm
  have hG (y : ℝ) : P'.real {ω | Y' ω ≤ y} = P.real {ω | Y ω ≤ y} :=
    congrArg ENNReal.toReal (hY.measure_mem_eq (measurableSet_Iic (a := y))).symm
  obtain ⟨hint, heq⟩ := TauCeti.hoeffding_covariance iX iY iXY
  obtain ⟨hint', heq'⟩ :=
    TauCeti.hoeffding_covariance (hX.integrable_snd iX) (hY.integrable_snd iY) iXY'
  simp only [hF, hG] at hint' heq'
  refine ⟨(hint'.sub hint).congr (ae_of_all _ fun p ↦ sub_sub_sub_cancel_right _ _ _), ?_⟩
  rw [heq, heq', ← integral_sub hint' hint]
  simp only [sub_sub_sub_cancel_right]

/-- **Covariance is monotone in the concordance order.** If `(X, Y)` and `(X', Y')` have the same
marginal laws and the joint distribution function of `(X, Y)` is at most that of `(X', Y')`
everywhere, then `cov[X, Y; P] ≤ cov[X', Y'; P']`. -/
theorem covariance_le_covariance [IsZeroOrProbabilityMeasure P]
    (hX : IdentDistrib X X' P P') (hY : IdentDistrib Y Y' P P') (iX : Integrable X P)
    (iY : Integrable Y P) (iXY : Integrable (X * Y) P) (iXY' : Integrable (X' * Y') P')
    (h : ∀ x y, P.real {ω | X ω ≤ x ∧ Y ω ≤ y} ≤ P'.real {ω | X' ω ≤ x ∧ Y' ω ≤ y}) :
    cov[X, Y; P] ≤ cov[X', Y'; P'] := by
  rw [← sub_nonneg, (hX.covariance_sub_covariance_eq_integral hY iX iY iXY iXY').2]
  exact integral_nonneg fun p ↦ sub_nonneg.2 (h p.1 p.2)

/-- The increment of a joint distribution function is at most the sum of the increments of the
marginal distribution functions. -/
private theorem measureReal_le_and_le_le_add [IsFiniteMeasure P] (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) {a a' b b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') :
    P.real {ω | X ω ≤ a' ∧ Y ω ≤ b'} ≤ P.real {ω | X ω ≤ a ∧ Y ω ≤ b} +
      (P.real {ω | X ω ≤ a'} - P.real {ω | X ω ≤ a}) +
      (P.real {ω | Y ω ≤ b'} - P.real {ω | Y ω ≤ b}) := by
  have hsub : {ω | X ω ≤ a' ∧ Y ω ≤ b'} ⊆ {ω | X ω ≤ a ∧ Y ω ≤ b} ∪
      ({ω | X ω ≤ a'} \ {ω | X ω ≤ a}) ∪ ({ω | Y ω ≤ b'} \ {ω | Y ω ≤ b}) := by
    intro ω hω
    simp only [mem_union, Set.mem_sdiff, mem_ofPred_eq] at hω ⊢
    tauto
  have hinc {Z : Ω → ℝ} (hZ : AEMeasurable Z P) {c c' : ℝ} (hc : c ≤ c') :
      P.real {ω | Z ω ≤ c} + P.real ({ω | Z ω ≤ c'} \ {ω | Z ω ≤ c}) = P.real {ω | Z ω ≤ c'} := by
    have hcc : {ω | Z ω ≤ c} ⊆ {ω | Z ω ≤ c'} := fun ω hω ↦ le_trans hω hc
    have := measureReal_inter_add_sdiff₀ (μ := P) (s := {ω | Z ω ≤ c'})
      (nullMeasurableSet_le hZ (aemeasurable_const (b := c)))
    rwa [inter_eq_right.2 hcc] at this
  have h₁ := measureReal_mono (μ := P) hsub
  have h₂ := measureReal_union_le (μ := P) ({ω | X ω ≤ a ∧ Y ω ≤ b} ∪
    ({ω | X ω ≤ a'} \ {ω | X ω ≤ a})) ({ω | Y ω ≤ b'} \ {ω | Y ω ≤ b})
  have h₃ := measureReal_union_le (μ := P) {ω | X ω ≤ a ∧ Y ω ≤ b}
    ({ω | X ω ≤ a'} \ {ω | X ω ≤ a})
  linarith [hinc hX ha, hinc hY hb]

/-- Two comparable joint distribution functions with the same margins that agree Lebesgue-almost
everywhere on the plane agree everywhere, by right continuity. -/
private theorem measureReal_le_and_le_eq_of_ae_eq [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) [IsFiniteMeasure P']
    (h : ∀ x y, P.real {ω | X ω ≤ x ∧ Y ω ≤ y} ≤ P'.real {ω | X' ω ≤ x ∧ Y' ω ≤ y})
    (hae : ∀ᵐ p : ℝ × ℝ, P'.real {ω | X' ω ≤ p.1 ∧ Y' ω ≤ p.2} =
      P.real {ω | X ω ≤ p.1 ∧ Y ω ≤ p.2}) (x y : ℝ) :
    P.real {ω | X ω ≤ x ∧ Y ω ≤ y} = P'.real {ω | X' ω ≤ x ∧ Y' ω ≤ y} := by
  have hcdf {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (z : ℝ) :
      Tendsto (fun t ↦ P.real {ω | Z ω ≤ t}) (𝓝[>] z) (𝓝 (P.real {ω | Z ω ≤ z})) := by
    have hF : (fun t ↦ P.real {ω | Z ω ≤ t}) = cdf (P.map Z) :=
      funext fun t ↦ (P.cdf_map Z hZ t).symm
    have := ((cdf (P.map Z)).right_continuous z).mono Ioi_subset_Ici_self
    rwa [← hF] at this
  -- Approach the corner from its open upper quadrant, avoiding the exceptional null set.
  have hne : (𝓝[Ioi x ×ˢ Ioi y] (x, y) ⊓ ae volume).NeBot :=
    (isOpen_Ioi.prod isOpen_Ioi).neBot_nhdsWithin_inf_ae (by simp [closure_prod_eq])
  have hle : 𝓝[Ioi x ×ˢ Ioi y] (x, y) ⊓ ae volume ≤ 𝓝[>] x ×ˢ 𝓝[>] y :=
    inf_le_left.trans (nhdsWithin_prod_eq x y _ _).le
  have hlim : Tendsto (fun p : ℝ × ℝ ↦ P.real {ω | X ω ≤ x ∧ Y ω ≤ y} +
      (P.real {ω | X ω ≤ p.1} - P.real {ω | X ω ≤ x}) +
      (P.real {ω | Y ω ≤ p.2} - P.real {ω | Y ω ≤ y})) (𝓝[Ioi x ×ˢ Ioi y] (x, y) ⊓ ae volume)
      (𝓝 (P.real {ω | X ω ≤ x ∧ Y ω ≤ y})) := by
    have hx := ((hcdf hX x).comp (tendsto_fst.mono_left hle)).sub_const (P.real {ω | X ω ≤ x})
    have hy := ((hcdf hY y).comp (tendsto_snd.mono_left hle)).sub_const (P.real {ω | Y ω ≤ y})
    simpa using (hx.const_add (P.real {ω | X ω ≤ x ∧ Y ω ≤ y})).add hy
  refine (h x y).antisymm (ge_of_tendsto hlim ?_)
  filter_upwards [mem_inf_of_left self_mem_nhdsWithin, mem_inf_of_right hae] with p hp he
  calc P'.real {ω | X' ω ≤ x ∧ Y' ω ≤ y}
      ≤ P'.real {ω | X' ω ≤ p.1 ∧ Y' ω ≤ p.2} :=
        measureReal_mono fun ω hω ↦ ⟨hω.1.trans hp.1.le, hω.2.trans hp.2.le⟩
    _ = P.real {ω | X ω ≤ p.1 ∧ Y ω ≤ p.2} := he
    _ ≤ _ := measureReal_le_and_le_le_add hX hY hp.1.le hp.2.le

/-- **Covariance is strictly monotone in the concordance order.** Let `(X, Y)` and `(X', Y')` have
the same marginal laws, the joint distribution function of `(X, Y)` being at most that of
`(X', Y')` everywhere. Then the two covariances are equal exactly when the two pairs have the same
joint law. -/
theorem covariance_eq_covariance_iff [IsZeroOrProbabilityMeasure P]
    (hX : IdentDistrib X X' P P') (hY : IdentDistrib Y Y' P P') (iX : Integrable X P)
    (iY : Integrable Y P) (iXY : Integrable (X * Y) P) (iXY' : Integrable (X' * Y') P')
    (h : ∀ x y, P.real {ω | X ω ≤ x ∧ Y ω ≤ y} ≤ P'.real {ω | X' ω ≤ x ∧ Y' ω ≤ y}) :
    cov[X, Y; P] = cov[X', Y'; P'] ↔
      IdentDistrib (fun ω ↦ (X ω, Y ω)) (fun ω ↦ (X' ω, Y' ω)) P P' := by
  have mX := hX.aemeasurable_fst
  have mY := hY.aemeasurable_fst
  have mX' := hX.aemeasurable_snd
  have mY' := hY.aemeasurable_snd
  refine ⟨fun hcov ↦ ?_, fun hid ↦ ?_⟩
  · have huniv : P univ = P' univ := by simpa using hX.measure_mem_eq MeasurableSet.univ
    rcases eq_zero_or_isProbabilityMeasure P with rfl | _
    · obtain rfl : P' = 0 := Measure.measure_univ_eq_zero.1 (by simpa using huniv.symm)
      exact ⟨by fun_prop, by fun_prop, by simp⟩
    have : IsProbabilityMeasure P' := ⟨huniv ▸ measure_univ⟩
    obtain ⟨hint, heq⟩ := hX.covariance_sub_covariance_eq_integral hY iX iY iXY iXY'
    have hae := (integral_eq_zero_iff_of_nonneg
      (fun p : ℝ × ℝ ↦ sub_nonneg.2 (h p.1 p.2)) hint).1 (heq.symm.trans (sub_eq_zero.2 hcov.symm))
    have hcdf := measureReal_le_and_le_eq_of_ae_eq mX mY h
      (hae.mono fun p hp ↦ sub_eq_zero.1 hp)
    -- Read as vectors, the two pairs have the same mass on every lower orthant.
    have hv : AEMeasurable (fun ω ↦ ![X ω, Y ω]) P :=
      aemeasurable_pi_iff.2 (Fin.forall_fin_two.2 ⟨mX, mY⟩)
    have hv' : AEMeasurable (fun ω ↦ ![X' ω, Y' ω]) P' :=
      aemeasurable_pi_iff.2 (Fin.forall_fin_two.2 ⟨mX', mY'⟩)
    have hmap : IdentDistrib (fun ω ↦ ![X ω, Y ω]) (fun ω ↦ ![X' ω, Y' ω]) P P' := by
      refine ⟨hv, hv', Measure.ext_pi_of_Iic fun a ↦ ?_⟩
      rw [Measure.map_apply_of_aemeasurable hv measurableSet_Iic,
        Measure.map_apply_of_aemeasurable hv' measurableSet_Iic]
      simpa [preimage, Pi.le_def, Fin.forall_fin_two] using
        (measureReal_eq_measureReal_iff).1 (hcdf (a 0) (a 1))
    exact hmap.comp (u := fun v ↦ (v 0, v 1)) (by fun_prop)
  · rw [← covariance_map_fun (X := Prod.fst) (Y := Prod.snd) (Z := fun ω ↦ (X ω, Y ω))
        (by fun_prop) (by fun_prop) (by fun_prop), hid.map_eq,
      covariance_map_fun (by fun_prop) (by fun_prop) (by fun_prop)]

end ProbabilityTheory.IdentDistrib
