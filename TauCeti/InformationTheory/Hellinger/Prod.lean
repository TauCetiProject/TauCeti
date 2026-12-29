/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.InformationTheory.Hellinger.Integral
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.Prod

/-!
# The Hellinger integral of product measures

The Hellinger integral of order `α` is multiplicative over products of σ-finite measures, for
every real order `α`:
`hellingerIntegral α (P.prod P') (Q.prod Q') = hellingerIntegral α P Q * hellingerIntegral α P' Q'`
and `hellingerIntegral α (Measure.pi P) (Measure.pi Q) = ∏ i, hellingerIntegral α (P i) (Q i)`.

With the dominating measures `P + Q` on each factor, the density of a product is the product of
the densities, which are finite almost everywhere; so the power of a product is the product of the
powers, and the integral of a product of functions of separate coordinates is the product of the
integrals.

## Main results

* `TauCeti.hellingerIntegral_prod`: the Hellinger integral of binary products.
* `TauCeti.hellingerIntegral_pi`: the Hellinger integral of finite products, for dependent
  products.
* `TauCeti.mutuallySingular_prod_iff`: binary products of measures with s-finite second factors are
  mutually singular exactly when the first factors or the second factors are.
* `TauCeti.mutuallySingular_pi_iff`: finite products of σ-finite measures are mutually singular
  exactly when the factors are mutually singular at some coordinate.

The proofs adapt the earlier direct proofs of `TauCeti.hellingerAffinity_prod` and
`TauCeti.hellingerAffinity_pi`. The module `TauCeti.InformationTheory.Hellinger.Pi` derives those
affinity identities from the identities of this file.

## References

* Tim van Erven and Peter Harremoës, *Rényi divergence and Kullback-Leibler divergence*,
  arXiv:1206.2459, version 2 (2014), published in IEEE Transactions on Information Theory 60
  (2014): Theorem 28, (42), p. 15, for the additivity of the Rényi divergence that follows from
  these identities.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The Hellinger integral of order `α` of binary products of σ-finite measures is the product of
the Hellinger integrals, for every real `α`. -/
theorem hellingerIntegral_prod (α : ℝ) (P Q : Measure X) (P' Q' : Measure Y) [SigmaFinite P]
    [SigmaFinite Q] [SigmaFinite P'] [SigmaFinite Q'] :
    hellingerIntegral α (P.prod P') (Q.prod Q') =
      hellingerIntegral α P Q * hellingerIntegral α P' Q' := by
  have eP := Measure.prod_eq_withDensity_mul_rnDeriv
    (Measure.absolutelyContinuous_self_add P Q) (Measure.absolutelyContinuous_self_add P' Q')
  have eQ := Measure.prod_eq_withDensity_mul_rnDeriv
    (Measure.absolutelyContinuous_add_self P Q) (Measure.absolutelyContinuous_add_self P' Q')
  rw [hellingerIntegral_eq_lintegral_of_eq_withDensity eP eQ (by fun_prop) (by fun_prop),
    hellingerIntegral_def, hellingerIntegral_def, ← lintegral_prod_mul (by fun_prop) (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_prod_fst_and_snd
    ((P.rnDeriv_lt_top (P + Q)).and (Q.rnDeriv_lt_top (P + Q)))
    ((P'.rnDeriv_lt_top (P' + Q')).and (Q'.rnDeriv_lt_top (P' + Q')))] with z hz
  rw [ENNReal.mul_rpow_of_ne_top hz.1.1.ne hz.2.1.ne,
    ENNReal.mul_rpow_of_ne_top hz.1.2.ne hz.2.2.ne, mul_mul_mul_comm]

/-- The Hellinger integral of order `α` of finite products of σ-finite measures is the product of
the Hellinger integrals, for every real `α`. -/
theorem hellingerIntegral_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (α : ℝ) (P Q : ∀ i, Measure (X i)) [∀ i, SigmaFinite (P i)]
    [∀ i, SigmaFinite (Q i)] :
    hellingerIntegral α (Measure.pi P) (Measure.pi Q) = ∏ i, hellingerIntegral α (P i) (Q i) := by
  have eP := Measure.pi_eq_withDensity_prod_rnDeriv
    fun i ↦ Measure.absolutelyContinuous_self_add (P i) (Q i)
  have eQ := Measure.pi_eq_withDensity_prod_rnDeriv
    fun i ↦ Measure.absolutelyContinuous_add_self (P i) (Q i)
  have hm (R : ∀ i, Measure (X i)) :
      AEMeasurable (fun x : ∀ i, X i ↦ ∏ i, (R i).rnDeriv (P i + Q i) (x i))
        (Measure.pi fun i ↦ P i + Q i) :=
    (Finset.measurable_prod _ fun i _ ↦
      (Measure.measurable_rnDeriv _ _).comp (measurable_pi_apply i)).aemeasurable
  rw [hellingerIntegral_eq_lintegral_of_eq_withDensity eP eQ (hm P) (hm Q)]
  simp only [hellingerIntegral_def]
  rw [← lintegral_fintype_prod_eq_prod (fun i ↦ P i + Q i)
    (f := fun i y ↦ (P i).rnDeriv (P i + Q i) y ^ α * (Q i).rnDeriv (P i + Q i) y ^ (1 - α))
    fun i ↦ by fun_prop]
  refine lintegral_congr_ae ?_
  have hfin : ∀ᵐ x ∂Measure.pi (fun i ↦ P i + Q i), ∀ i,
      (P i).rnDeriv (P i + Q i) (x i) < ∞ ∧ (Q i).rnDeriv (P i + Q i) (x i) < ∞ :=
    Filter.eventually_all.2 fun i ↦ Measure.tendsto_eval_ae_ae.eventually
      (((P i).rnDeriv_lt_top _).and ((Q i).rnDeriv_lt_top _))
  filter_upwards [hfin] with x hx
  rw [← ENNReal.prod_rpow_of_ne_top fun i _ ↦ (hx i).1.ne,
    ← ENNReal.prod_rpow_of_ne_top fun i _ ↦ (hx i).2.ne, ← Finset.prod_mul_distrib]

/-- Binary products of measures with s-finite second factors are mutually singular exactly when the
first factors or the second factors are mutually singular. -/
@[simp]
theorem mutuallySingular_prod_iff {P Q : Measure X} {P' Q' : Measure Y} [SFinite P'] [SFinite Q'] :
    P.prod P' ⟂ₘ Q.prod Q' ↔ P ⟂ₘ Q ∨ P' ⟂ₘ Q' := by
  constructor
  · rintro ⟨s, hs, hP, hQ⟩
    rw [Measure.measure_prod_null hs] at hP
    rw [Measure.measure_prod_null hs.compl] at hQ
    refine or_iff_not_imp_right.2 fun h ↦ ?_
    -- The sections of `s` over a point cannot separate `P'` from `Q'`, so the points whose section
    -- is not `P'`-null separate `P` from `Q`.
    refine ⟨{x | P' (Prod.mk x ⁻¹' s) = 0}ᶜ,
      (measurable_measure_prodMk_left hs (measurableSet_singleton 0)).compl, hP, ?_⟩
    rw [compl_compl]
    refine measure_mono_null ?_ (ae_iff.1 hQ)
    exact fun x hx hx' ↦ h ⟨_, measurable_prodMk_left hs, hx, hx'⟩
  · rintro (⟨s, hs, hP, hQ⟩ | ⟨s, hs, hP, hQ⟩)
    · refine ⟨s ×ˢ Set.univ, hs.prod .univ, by simp [hP], ?_⟩
      simp [Set.compl_prod_eq_union, hQ]
    · refine ⟨Set.univ ×ˢ s, MeasurableSet.univ.prod hs, by simp [hP], ?_⟩
      simp [Set.compl_prod_eq_union, hQ]

/-- Finite products of σ-finite measures are mutually singular exactly when the two factors at some
coordinate are mutually singular. -/
@[simp]
theorem mutuallySingular_pi_iff {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {P Q : ∀ i, Measure (X i)} [∀ i, SigmaFinite (P i)]
    [∀ i, SigmaFinite (Q i)] : Measure.pi P ⟂ₘ Measure.pi Q ↔ ∃ i, P i ⟂ₘ Q i := by
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  simp only [← hellingerIntegral_eq_zero_iff h0 h1, hellingerIntegral_pi, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and]

end TauCeti
