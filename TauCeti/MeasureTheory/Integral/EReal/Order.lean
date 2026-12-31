/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.EReal.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Data.EReal.PosNegPart
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Strict monotonicity and Fatou's lemma for integrals of extended-real functions

For `f : α → EReal`, `MeasureTheory.erealIntegral μ f` is the difference `∫⁻ f⁺ - ∫⁻ f⁻`, computed
in `EReal`. This file completes its order properties for almost everywhere measurable functions: two
such functions `f ≤ g` with the same finite integral agree almost everywhere, the integral of `f` is
strictly smaller if `f ≠ g` on a set of positive measure and the integrals are not both `⊥` or both
`⊤`, and Fatou's lemma holds along countably generated filters, for the limit superior of a family
with a common upper bound and for the limit inferior of a family with a common lower bound.

The bound `g` in Fatou's lemma is needed only eventually along the filter, and it need not be
integrable: for the limit superior only its positive part must have finite lower integral, and for
the limit inferior only its negative part. The functions of the family may have integral `⊥`,
respectively `⊤`. Measurability is assumed of the functions that are compared and of the members of
the family, but not of the bound `g`.

## Main statements

* `MeasureTheory.ae_eq_of_ae_le_of_erealIntegral_le`: if `f` and `g` are almost everywhere
  measurable, `f ≤ g` almost everywhere and the integral of `g` is at most that of `f`, both being
  finite, then `f = g` almost everywhere.
* `MeasureTheory.erealIntegral_strict_mono_of_ae_le_of_frequently_ae_lt`,
  `MeasureTheory.erealIntegral_strict_mono`: strict monotonicity, for almost everywhere measurable
  functions `f ≤ g` which differ on a set of positive measure, if the integrals are not both `⊥` or
  both `⊤`.
* `MeasureTheory.limsup_erealIntegral_le`, `MeasureTheory.erealIntegral_liminf_le`: Fatou's lemma
  for the limit superior and the limit inferior, along a countably generated filter, of almost
  everywhere measurable functions.

## Provenance

The statements of strict monotonicity and of Fatou's lemma for the limit superior are adapted from
Statlib (https://github.com/stat-lib/statlib), commit `8c95743db43600d829d675bf3f8675be65e1ef10`,
Apache 2.0, Copyright (c) 2025 Gaëtan Serré: file
`Statlib/ForMathlib/MeasureTheory/Integral/EReal/EIntegral.lean` by Gaëtan Serré and Rémy Degenne,
declarations `eintegral_strict_mono_ae` and `limsup_eintegral_le`.
-/

public section

open Filter
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → EReal}

/-- Let `f` and `g` be almost everywhere measurable. If `f ≤ g` almost everywhere and the integral
of `g` is at most the integral of `f`, then `f = g` almost everywhere, provided that the integrals
are finite. -/
theorem ae_eq_of_ae_le_of_erealIntegral_le (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hfg : f ≤ᵐ[μ] g) (hbot : erealIntegral μ f ≠ ⊥) (htop : erealIntegral μ g ≠ ⊤)
    (h : erealIntegral μ g ≤ erealIntegral μ f) : f =ᵐ[μ] g := by
  have hpos : (fun x ↦ (f x).toENNReal) ≤ᵐ[μ] fun x ↦ (g x).toENNReal :=
    hfg.mono fun _ hx ↦ EReal.toENNReal_le_toENNReal hx
  have hneg : (fun x ↦ (-g x).toENNReal) ≤ᵐ[μ] fun x ↦ (-f x).toENNReal :=
    hfg.mono fun _ hx ↦ EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 hx)
  -- All four lower integrals are finite, so the inequality between the integrals is one in `ℝ`.
  have hfn : ∫⁻ x, (-f x).toENNReal ∂μ ≠ ∞ := erealIntegral_eq_bot_iff.not.1 hbot
  have hgn : ∫⁻ x, (-g x).toENNReal ∂μ ≠ ∞ := ne_top_of_le_ne_top hfn (lintegral_mono_ae hneg)
  have hgp : ∫⁻ x, (g x).toENNReal ∂μ ≠ ∞ := fun hp ↦ htop (erealIntegral_eq_top_iff.2 ⟨hp, hgn⟩)
  have hfp : ∫⁻ x, (f x).toENNReal ∂μ ≠ ∞ := ne_top_of_le_ne_top hgp (lintegral_mono_ae hpos)
  have hpos_le := ENNReal.toReal_mono hgp (lintegral_mono_ae hpos)
  have hneg_le := ENNReal.toReal_mono hfn (lintegral_mono_ae hneg)
  rw [erealIntegral_def, erealIntegral_def, ← EReal.coe_ennreal_toReal hgp,
    ← EReal.coe_ennreal_toReal hgn, ← EReal.coe_ennreal_toReal hfp,
    ← EReal.coe_ennreal_toReal hfn] at h
  norm_cast at h
  have hpos_eq := ae_eq_of_ae_le_of_lintegral_le hpos hfp hg.ereal_toENNReal
    ((ENNReal.toReal_le_toReal hgp hfp).1 (by linarith))
  have hneg_eq := ae_eq_of_ae_le_of_lintegral_le hneg hgn hf.neg.ereal_toENNReal
    ((ENNReal.toReal_le_toReal hfn hgn).1 (by linarith))
  filter_upwards [hpos_eq, hneg_eq] with x hx hx'
  rw [← EReal.coe_toENNReal_sub_coe_toENNReal_neg (f x),
    ← EReal.coe_toENNReal_sub_coe_toENNReal_neg (g x), hx, hx']

/-- **Strict monotonicity of the integral.** Let `f` and `g` be almost everywhere measurable. If
`f ≤ g` almost everywhere and `f ≠ g` on a set of positive measure, then the integral of `f` is
strictly smaller than that of `g`, unless both are `⊤` or both are `⊥`. -/
theorem erealIntegral_strict_mono_of_ae_le_of_frequently_ae_lt (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) (hfi : erealIntegral μ f ≠ ⊤) (hgi : erealIntegral μ g ≠ ⊥)
    (hfg : f ≤ᵐ[μ] g) (h : ∃ᵐ x ∂μ, f x ≠ g x) : erealIntegral μ f < erealIntegral μ g := by
  by_contra! hle
  exact h ((ae_eq_of_ae_le_of_erealIntegral_le hf hg hfg (ne_bot_of_le_ne_bot hgi hle)
    (ne_top_of_le_ne_top hfi hle) hle).mono fun _ hx ↦ not_not.2 hx)

/-- If `f` and `g` are almost everywhere measurable and `f < g` almost everywhere, then the integral
of `f` is strictly smaller than that of `g`, unless the measure is zero or both integrals are `⊤` or
both are `⊥`. -/
theorem erealIntegral_strict_mono (hμ : μ ≠ 0) (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hfi : erealIntegral μ f ≠ ⊤) (hgi : erealIntegral μ g ≠ ⊥) (hfg : ∀ᵐ x ∂μ, f x < g x) :
    erealIntegral μ f < erealIntegral μ g := by
  have : NeZero μ := ⟨hμ⟩
  exact erealIntegral_strict_mono_of_ae_le_of_frequently_ae_lt hf hg hfi hgi
    (hfg.mono fun _ hx ↦ hx.le) (hfg.mono fun _ hx ↦ hx.ne).frequently

/-! ### Fatou's lemma -/

/-- **Fatou's lemma** for the limit superior of extended-real functions along a countably generated
filter. If the functions `f i` are almost everywhere measurable and, eventually along the filter,
bounded above by one function whose positive part has finite lower integral, then the limit superior
of their integrals is at most the integral of their limit superior. -/
theorem limsup_erealIntegral_le {ι : Type*} {u : Filter ι} [u.IsCountablyGenerated]
    {f : ι → α → EReal} (hf : ∀ i, AEMeasurable (f i) μ) (hfg : ∀ᶠ i in u, f i ≤ᵐ[μ] g)
    (hg : ∫⁻ x, (g x).toENNReal ∂μ ≠ ∞) :
    limsup (fun i ↦ erealIntegral μ (f i)) u ≤
      erealIntegral μ (fun x ↦ limsup (fun i ↦ f i x) u) := by
  rcases u.eq_or_neBot with rfl | _
  · simp
  have hpos := TauCeti.limsup_lintegral_toENNReal_le (u := u) hf hfg hg
  have hneg := TauCeti.lintegral_toENNReal_liminf_le (u := u) fun i ↦ (hf i).neg
  have hlim (x : α) : liminf (fun i ↦ -f i x) u = -limsup (fun i ↦ f i x) u :=
    EReal.liminf_neg
  simp only [Pi.neg_apply, hlim] at hneg
  have hbdd : limsup (fun i ↦ ∫⁻ x, (f i x).toENNReal ∂μ) u ≠ ∞ :=
    ne_top_of_le_ne_top hg (limsup_le_of_le (h := hfg.mono fun _ hi ↦
      lintegral_mono_ae (hi.mono fun _ hx ↦ EReal.toENNReal_le_toENNReal hx)))
  have hcoe := EReal.coe_ennreal_strictMono.monotone.map_limsup_of_continuousAt
    (fun i ↦ ∫⁻ x, (f i x).toENNReal ∂μ) (F := u) continuous_coe_ennreal_ereal.continuousAt
  have hcoe' := EReal.coe_ennreal_strictMono.monotone.map_liminf_of_continuousAt
    (fun i ↦ ∫⁻ x, (-f i x).toENNReal ∂μ) (F := u) continuous_coe_ennreal_ereal.continuousAt
  simp only [erealIntegral_def, sub_eq_add_neg]
  refine (EReal.limsup_add_le (.inl ?_) (.inl ?_)).trans (add_le_add ?_ ?_)
  · exact hcoe ▸ EReal.coe_ennreal_ne_bot _
  · exact hcoe ▸ EReal.coe_ennreal_eq_top_iff.not.2 hbdd
  · exact hcoe ▸ EReal.coe_ennreal_le_coe_ennreal_iff.2 hpos
  · exact EReal.limsup_neg.trans_le
      (EReal.neg_le_neg_iff.2 (hcoe' ▸ EReal.coe_ennreal_le_coe_ennreal_iff.2 hneg))

/-- **Fatou's lemma** for the limit inferior of extended-real functions along a countably generated
filter. If the functions `f i` are almost everywhere measurable and, eventually along the filter,
bounded below by one function whose negative part has finite lower integral, then the integral of
their limit inferior is at most the limit inferior of their integrals. -/
theorem erealIntegral_liminf_le {ι : Type*} {u : Filter ι} [u.IsCountablyGenerated]
    {f : ι → α → EReal} (hf : ∀ i, AEMeasurable (f i) μ) (hgf : ∀ᶠ i in u, g ≤ᵐ[μ] f i)
    (hg : ∫⁻ x, (-g x).toENNReal ∂μ ≠ ∞) :
    erealIntegral μ (fun x ↦ liminf (fun i ↦ f i x) u) ≤
      liminf (fun i ↦ erealIntegral μ (f i)) u := by
  -- For an uncountable index type the limit inferior need not be bounded below by `g` almost
  -- everywhere, but if its integral is `⊥` there is nothing to prove.
  by_cases hbot : erealIntegral μ (fun x ↦ liminf (fun i ↦ f i x) u) = ⊥
  · exact hbot ▸ bot_le
  have hneg : ∀ᶠ i in u, erealIntegral μ (-f i) = -erealIntegral μ (f i) :=
    hgf.mono fun _ hi ↦ erealIntegral_neg (.inr (ne_top_of_le_ne_top hg (lintegral_mono_ae
      (hi.mono fun _ hx ↦ EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 hx)))))
  -- Apply the lemma for the limit superior to `-f i`, which is eventually bounded above by `-g`.
  have h := limsup_erealIntegral_le (u := u) (f := fun i ↦ -f i) (g := -g) (fun i ↦ (hf i).neg)
    (hgf.mono fun _ hi ↦ hi.mono fun _ hx ↦ EReal.neg_le_neg_iff.2 hx) hg
  have hlim : (fun x ↦ limsup (fun i ↦ (-f i) x) u) = -fun x ↦ liminf (fun i ↦ f i x) u :=
    funext fun _ ↦ EReal.limsup_neg
  rw [limsup_congr hneg, hlim, erealIntegral_neg (.inr (erealIntegral_eq_bot_iff.not.1 hbot))] at h
  exact EReal.neg_le_neg_iff.1 (EReal.limsup_neg.symm.trans_le h)

end MeasureTheory
