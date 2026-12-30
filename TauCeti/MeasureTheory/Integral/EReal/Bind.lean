/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.MeasureTheory.Integral.EReal.Basic
import TauCeti.Data.EReal.Operations

/-!
# Integrals of extended-real functions against a mixture of measures

Let `μ` be a measure on `α`, let `m : α → Measure β` be a family of measures which is almost
everywhere measurable for `μ`, and let `f : β → [-∞, ∞]` be almost everywhere measurable for the
mixture `μ.bind m`. The integral of `f` against the mixture is compared here with the iterated
integral `∫ (∫ f d(m a)) dμ(a)`. For a Markov kernel `κ`, the mixture is the law `κ ∘ₘ μ` of the
output of `κ` for an input of law `μ`.

The two integrals are equal if the positive part or the negative part of `f` has finite integral
against the mixture. In general only one inequality holds: the integral of `f` against the mixture
is `-∞` as soon as its negative part has infinite integral, while the iterated integral may be
finite because of cancellations in the inner integrals.

## Main statements

* `MeasureTheory.erealIntegral_bind_le_of_ae_le`: an upper bound for the inner integrals gives an
  upper bound for the integral against the mixture. No integrability is needed, and the bound need
  not be measurable.
* `MeasureTheory.erealIntegral_bind_le`: the integral against the mixture is at most the iterated
  integral.
* `MeasureTheory.erealIntegral_bind`: they are equal if one of the two parts of `f` has finite
  integral against the mixture.
* `MeasureTheory.erealIntegral_prod_le`: the integral against a product measure, which is a mixture,
  is at most the iterated integral.
* `Measurable.erealIntegral_prod_right'`: measurability of the integral in the second variable of a
  function on a product.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2025 Gaëtan Serré:
file `Statlib/ForMathlib/MeasureTheory/Integral/EReal/Kernel.lean` by Gaëtan Serré and
Rémy Degenne, declarations `eintegral_bind` and `eintegral_comp_measure_le`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {m : α → Measure β} {f : β → EReal}

/-- Let `m` be almost everywhere measurable for `μ`, and `f` for the mixture `μ.bind m`. If the
integral of `f` against `m a` is at most `g a` for almost every `a`, then the integral of `f`
against the mixture is at most the integral of `g`. The function `g` need not be measurable. -/
theorem erealIntegral_bind_le_of_ae_le (hm : AEMeasurable m μ) (hf : AEMeasurable f (μ.bind m))
    {g : α → EReal} (h : ∀ᵐ a ∂μ, erealIntegral (m a) f ≤ g a) :
    erealIntegral (μ.bind m) f ≤ erealIntegral μ g := by
  have hf' : AEMeasurable (fun b ↦ (-f b).toENNReal) (μ.bind m) := hf.neg.ereal_toENNReal
  have hq : AEMeasurable (fun a ↦ ∫⁻ b, (-f b).toENNReal ∂m a) μ :=
    (Measure.aemeasurable_lintegral hf').comp_aemeasurable hm
  rw [erealIntegral_def, erealIntegral_def, Measure.lintegral_bind hm hf.ereal_toENNReal,
    Measure.lintegral_bind hm hf']
  by_cases hQ : ∫⁻ a, ∫⁻ b, (-f b).toENNReal ∂m a ∂μ = ∞
  · simp [hQ]
  -- The negative part of `g` is dominated by the integral of the negative part of `f`.
  have hneg : ∀ᵐ a ∂μ, (-g a).toENNReal ≤ ∫⁻ b, (-f b).toENNReal ∂m a := by
    filter_upwards [h] with a ha
    rw [EReal.toENNReal_le_iff, EReal.neg_le]
    refine le_trans ?_ ha
    rw [erealIntegral_def, sub_eq_add_neg]
    exact le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _)
  refine (EReal.coe_ennreal_sub_le_coe_ennreal_sub_iff
    (.inl (ne_top_of_le_ne_top hQ (lintegral_mono_ae hneg)))).2 ?_
  calc ∫⁻ a, ∫⁻ b, (f b).toENNReal ∂m a ∂μ + ∫⁻ a, (-g a).toENNReal ∂μ
      ≤ ∫⁻ a, (∫⁻ b, (f b).toENNReal ∂m a + (-g a).toENNReal) ∂μ := le_lintegral_add _ _
    _ ≤ ∫⁻ a, ((g a).toENNReal + ∫⁻ b, (-f b).toENNReal ∂m a) ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [h, hneg, ae_lt_top' hq hQ] with a ha hneg hfin
      rw [erealIntegral_def] at ha
      refine (EReal.coe_ennreal_sub_le_coe_ennreal_sub_iff
        (.inl (ne_top_of_le_ne_top hfin.ne hneg))).1 (ha.trans ?_)
      -- `g a` is the integral of the constant `g a` against a point mass.
      simpa [erealIntegral_def] using (erealIntegral_const (μ := Measure.dirac a) (g a)).ge
    _ = ∫⁻ a, (g a).toENNReal ∂μ + ∫⁻ a, ∫⁻ b, (-f b).toENNReal ∂m a ∂μ :=
      lintegral_add_right' _ hq

/-- Let `m` be almost everywhere measurable for `μ`, and `f` for the mixture `μ.bind m`. The
integral of `f` against the mixture is at most its iterated integral. The inequality may be strict
if both parts of `f` have infinite integral against the mixture; otherwise the two integrals are
equal (`MeasureTheory.erealIntegral_bind`). -/
theorem erealIntegral_bind_le (hm : AEMeasurable m μ) (hf : AEMeasurable f (μ.bind m)) :
    erealIntegral (μ.bind m) f ≤ erealIntegral μ (fun a ↦ erealIntegral (m a) f) :=
  erealIntegral_bind_le_of_ae_le hm hf (ae_of_all _ fun _ ↦ le_rfl)

/-- Let `m` be almost everywhere measurable for `μ`, and `f` for the mixture `μ.bind m`. The
integral of `f` against the mixture is its iterated integral, if the positive part or the negative
part of `f` has finite integral against the mixture. -/
theorem erealIntegral_bind (hm : AEMeasurable m μ) (hf : AEMeasurable f (μ.bind m))
    (hfin : ∫⁻ b, (f b).toENNReal ∂μ.bind m ≠ ∞ ∨ ∫⁻ b, (-f b).toENNReal ∂μ.bind m ≠ ∞) :
    erealIntegral (μ.bind m) f = erealIntegral μ (fun a ↦ erealIntegral (m a) f) := by
  refine (erealIntegral_bind_le hm hf).antisymm ?_
  by_cases hP : ∫⁻ b, (f b).toENNReal ∂μ.bind m = ∞
  · rw [erealIntegral_eq_top_iff.2 ⟨hP, hfin.resolve_left (not_not.2 hP)⟩]
    exact le_top
  have hP' : ∫⁻ a, ∫⁻ b, (f b).toENNReal ∂m a ∂μ ≠ ∞ := by
    rwa [← Measure.lintegral_bind hm hf.ereal_toENNReal]
  -- Apply the inequality to `-f`, whose integral is not `⊥`.
  have hneg {ν : Measure β} (hν : ∫⁻ b, (f b).toENNReal ∂ν ≠ ∞) :
      erealIntegral ν f = -erealIntegral ν (-f) := by
    have h : erealIntegral ν (-f) ≠ ⊥ := by simpa [erealIntegral_eq_bot_iff] using hν
    rw [← erealIntegral_neg h, neg_neg]
  have hle : erealIntegral μ (fun a ↦ erealIntegral (m a) f) ≤
      erealIntegral μ (-fun a ↦ erealIntegral (m a) (-f)) := by
    refine erealIntegral_mono_ae ?_
    have hp : AEMeasurable (fun a ↦ ∫⁻ b, (f b).toENNReal ∂m a) μ :=
      (Measure.aemeasurable_lintegral hf.ereal_toENNReal).comp_aemeasurable hm
    filter_upwards [ae_lt_top' hp hP'] with a ha
    exact (hneg ha.ne).le
  have hf_neg := erealIntegral_bind_le hm hf.neg
  have hbot : erealIntegral μ (fun a ↦ erealIntegral (m a) (-f)) ≠ ⊥ := by
    refine ne_bot_of_le_ne_bot ?_ hf_neg
    simpa [erealIntegral_eq_bot_iff] using hP
  rw [erealIntegral_neg hbot] at hle
  rw [hneg hP]
  exact hle.trans (EReal.neg_le_neg_iff.2 hf_neg)

/-- The integral in the second variable of a measurable function on a product is a measurable
function of the first variable. -/
theorem _root_.Measurable.erealIntegral_prod_right' {ν : Measure β} [SFinite ν]
    {f : α × β → EReal} (hf : Measurable f) :
    Measurable fun a ↦ erealIntegral ν (fun b ↦ f (a, b)) := by
  simp only [erealIntegral_def]
  fun_prop

/-- The integral of an almost everywhere measurable function `f` against a product measure is at
most its iterated integral. The inequality may be strict if both parts of `f` have infinite integral
against the product. -/
theorem erealIntegral_prod_le {ν : Measure β} [SFinite ν] {f : α × β → EReal}
    (hf : AEMeasurable f (μ.prod ν)) :
    erealIntegral (μ.prod ν) f ≤
      erealIntegral μ (fun a ↦ erealIntegral ν (fun b ↦ f (a, b))) := by
  rw [Measure.prod_eq_of_sfinite] at hf ⊢
  have hm : AEMeasurable (fun a : α ↦ ν.map (Prod.mk a)) μ :=
    Measurable.map_prodMk_left.aemeasurable
  refine erealIntegral_bind_le_of_ae_le hm hf ?_
  filter_upwards [hm.ae_of_bind hf] with a ha
  have ha' : AEMeasurable (fun z ↦ (-f z).toENNReal) (ν.map (Prod.mk a)) :=
    ha.neg.ereal_toENNReal
  rw [erealIntegral_def, erealIntegral_def,
    lintegral_map' ha.ereal_toENNReal measurable_prodMk_left.aemeasurable,
    lintegral_map' ha' measurable_prodMk_left.aemeasurable]

end MeasureTheory
