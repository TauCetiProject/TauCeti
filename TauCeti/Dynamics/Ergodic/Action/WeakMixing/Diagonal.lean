/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Mixing
public import TauCeti.Dynamics.Ergodic.Action.WeakMixing.Basic
public import TauCeti.MeasureTheory.Group.Action
import TauCeti.Dynamics.Ergodic.Action.Koopman
import TauCeti.Dynamics.Ergodic.Action.TimeMap
import TauCeti.Dynamics.Ergodic.Action.WeakMixing.Koopman
import TauCeti.Dynamics.Ergodic.Action.WeakMixing.Product
import TauCeti.MeasureTheory.Group.ErgodicExtreme
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Weak mixing of real flows: the diagonal action, Cesàro means and time maps

Let `ℝ` act jointly measurably on `X`, preserving a probability measure `μ`. This file proves that
the following are equivalent.

1. The diagonal action of `ℝ` on `X × X` is ergodic for `μ × μ` (`TauCeti.WeakMixingVAdd`).
2. For all measurable `A`, `B`, the averages `T⁻¹ ∫₀ᵀ |μ(A ∩ (t +ᵥ ·)⁻¹' B) - μ(A) μ(B)| dt` tend
   to `0` (`MeasureTheory.Measure.IsWeaklyMixing`).
3. Every measurable eigenfunction of the flow is almost everywhere constant.
4. For one, equivalently for every, `t ≠ 0`, the time-`t` map is weakly mixing: its square
   `Prod.map (t +ᵥ ·) (t +ᵥ ·)` is ergodic for `μ × μ`.

The equivalence of 2 and 3, and the implication from 2 to 1, are in the sibling files
`WeakMixing.Koopman` and `WeakMixing.Product`. The equivalent condition that functions of integral
`0` have atomless spectral measures is in `WeakMixing.Spectral`.

* From 1 to 3: if `f (t +ᵥ x) = χ t * f x` with `|χ t| = 1`, then `f x * conj (f y)` is invariant
  under the diagonal action, hence constant, and by Fubini `f` is constant. The argument works for
  every action (`TauCeti.WeakMixingSMul.exists_ae_eq_const_of_ae_eq_mul`).
* From 2 to 4: let `B` be invariant under the time-`t` map. Then the correlation
  `s ↦ μ((s +ᵥ ·)⁻¹' B ∩ B)` is continuous and has period `t`. A continuous nonnegative periodic
  function whose averages tend to `0` vanishes, so the correlation is `μ(B)²` for every `s`; at
  `s = 0` this gives `μ(B) = μ(B)²`. So every time map with `t ≠ 0` is ergodic
  (`MeasureTheory.Measure.IsWeaklyMixing.ergodic_vadd`). Apply this to the diagonal flow, which is
  weakly mixing too (`MeasureTheory.Measure.IsWeaklyMixing.prod`).
* From 4 to 1: a set invariant under the flow is invariant under each of its time maps.

In contrast to weak mixing, ergodicity of a flow does not pass to its time maps: the time-`1` map of
the unit speed flow on `ℝ / ℤ` is the identity.

## Main results

* `MeasureTheory.Measure.IsWeaklyMixing.prod`: products of weakly mixing flows are weakly mixing.
* `TauCeti.weakMixingVAdd_real_iff_isWeaklyMixing` and
  `TauCeti.weakMixingVAdd_real_iff_tendsto_cesaro`: the equivalence of 1 and 2.
* `TauCeti.weakMixingVAdd_real_iff_forall_eigenfunction`: the equivalence of 1 and 3.
* `TauCeti.weakMixingVAdd_real_iff_ergodic_prodMap_vadd`,
  `TauCeti.weakMixingVAdd_real_iff_weakMixingSMul_iterateMulAct`: the equivalence of 1 and 4.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate

namespace TauCeti

/-! ### Eigenfunctions of a weakly mixing action -/

section SMul

variable {M X : Type*} [SMul M X] [MeasurableSpace X] {μ : Measure X}

omit [SMul M X] in
private theorem aestronglyMeasurable_fst_mul_conj_snd {f : X → ℂ}
    (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun p : X × X ↦ f p.1 * conj (f p.2)) (μ.prod μ) :=
  (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
    (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).star

omit [SMul M X] in
/-- If `f x * conj (f y)` is almost everywhere constant on `X × X`, then `f` is almost everywhere
constant. -/
private theorem exists_ae_eq_const_of_fst_mul_conj_snd [SFinite μ] {f : X → ℂ} {c : ℂ}
    (hc : (fun p : X × X ↦ f p.1 * conj (f p.2)) =ᵐ[μ.prod μ] Function.const _ c) :
    ∃ c : ℂ, f =ᵐ[μ] Function.const X c := by
  by_cases h0 : ∀ᵐ x ∂μ, f x = 0
  · exact ⟨0, h0⟩
  -- Fix a point `x` with `f x ≠ 0` for which `f x * conj (f y) = c` for almost every `y`.
  obtain ⟨x, hx, hxc⟩ := ((not_eventually.1 h0).and_eventually
    (Measure.ae_ae_of_ae_prod hc)).exists
  refine ⟨conj (c / f x), hxc.mono fun y hy ↦ ?_⟩
  rw [Function.const_apply, ← show f x * conj (f y) = c from hy, mul_div_cancel_left₀ _ hx,
    Complex.conj_conj]

/-- **Eigenfunctions of a weakly mixing action are constant.** If the diagonal action of `M` on
`X × X` is ergodic, and `f (m • x) = χ m * f x` for almost every `x`, with `‖χ m‖ = 1` for every
`m`, then `f` is almost everywhere constant. -/
@[to_additive exists_ae_eq_const_of_ae_eq_mul /-- **Eigenfunctions of a weakly mixing additive
action are constant.** If the diagonal action of `M` on `X × X` is ergodic, and
`f (m +ᵥ x) = χ m * f x` for almost every `x`, with `‖χ m‖ = 1` for every `m`, then `f` is almost
everywhere constant. -/]
theorem WeakMixingSMul.exists_ae_eq_const_of_ae_eq_mul [SFinite μ] (h : WeakMixingSMul M X μ)
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) {χ : M → ℂ} (hχ : ∀ m, ‖χ m‖ = 1)
    (heig : ∀ m : M, (fun x ↦ f (m • x)) =ᵐ[μ] fun x ↦ χ m * f x) :
    ∃ c : ℂ, f =ᵐ[μ] Function.const X c := by
  have : ErgodicSMul M (X × X) (μ.prod μ) := weakMixingSMul_iff.1 h
  -- `f x * conj (f y)` is invariant under the diagonal action, hence constant.
  obtain ⟨c, hc⟩ := ErgodicSMul.ae_eq_const_of_forall_ae_eq_comp_smul₀ M (μ := μ.prod μ)
    (aestronglyMeasurable_fst_mul_conj_snd hf).aemeasurable.nullMeasurable fun m ↦ by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (heig m),
        Measure.quasiMeasurePreserving_snd.ae (heig m)] with p h₁ h₂
      simp only [Function.comp_apply, Prod.smul_fst, Prod.smul_snd] at h₁ h₂ ⊢
      rw [h₁, h₂, map_mul, mul_mul_mul_comm, Complex.mul_conj', hχ]
      simp
  exact exists_ae_eq_const_of_fst_mul_conj_snd hc

end SMul

end TauCeti

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] {μ : Measure X}
  [IsProbabilityMeasure μ] [VAddInvariantMeasure ℝ X μ]

/-! ### Time maps of a weakly mixing flow -/

/-- A continuous nonnegative periodic function whose averages tend to `0` vanishes at `0`. -/
private theorem apply_zero_eq_zero_of_periodic {g : ℝ → ℝ} (hg : Continuous g) (hg₀ : ∀ s, 0 ≤ g s)
    {t : ℝ} (ht : 0 < t) (hper : Function.Periodic g t)
    (hlim : Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ s in (0 : ℝ)..T, g s) atTop (𝓝 0)) : g 0 = 0 := by
  -- The average over `n` periods is the average over one period.
  have hint : t⁻¹ * ∫ s in (0 : ℝ)..t, g s = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
      (hlim.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const ht))
    filter_upwards [eventually_ne_atTop 0] with n hn
    have h := hper.intervalIntegral_add_zsmul_eq n 0 fun a b ↦ hg.intervalIntegrable a b
    simp only [zero_add, zsmul_eq_mul, Int.cast_natCast] at h
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [Function.comp_apply, h]
    field_simp
  by_contra h0
  have hpos := intervalIntegral.integral_pos ht hg.continuousOn (fun s _ ↦ hg₀ s)
    ⟨0, left_mem_Icc.2 ht.le, (hg₀ 0).lt_of_ne' h0⟩
  exact (mul_pos (inv_pos.2 ht) hpos).ne' hint

/-- **Time maps of a weakly mixing flow are ergodic.** For a weakly mixing jointly measurable action
of `ℝ` preserving a probability measure, the map `(t +ᵥ ·)` is ergodic for every `t ≠ 0`. -/
theorem IsWeaklyMixing.ergodic_vadd (h : IsWeaklyMixing μ) {t : ℝ} (ht : t ≠ 0) :
    Ergodic (fun x : X ↦ t +ᵥ x) μ := by
  refine .of_preimage_eq (measurePreserving_vadd t μ) fun B hB hinv ↦ ?_
  -- The deviation of the correlation of `B` with itself is continuous and has period `t`.
  set g : ℝ → ℝ := fun s ↦ |μ.real ((fun x ↦ s +ᵥ x) ⁻¹' B ∩ B) - μ.real B * μ.real B| with hg
  have hcont : Continuous g := ((TauCeti.continuous_measureReal_preimage_vadd_inter μ hB hB
    (measure_ne_top _ _) (measure_ne_top _ _)).sub continuous_const).abs
  have hper : Function.Periodic g t := fun s ↦ by
    have hpre : (fun x : X ↦ (s + t) +ᵥ x) ⁻¹' B = (fun x ↦ s +ᵥ x) ⁻¹' B := by
      ext x
      rw [mem_preimage, mem_preimage, add_comm, add_vadd]
      exact Set.ext_iff.1 hinv (s +ᵥ x)
    simp only [hg, hpre]
  have hper' : Function.Periodic g |t| := by
    rcases abs_choice t with h | h <;> rw [h]
    exacts [hper, hper.neg]
  -- So it vanishes, and at time `0` this says that `μ B` is `0` or `1`.
  have h0 := apply_zero_eq_zero_of_periodic hcont (fun _ ↦ abs_nonneg _) (abs_pos.2 ht) hper'
    (isWeaklyMixing_def.1 h B B hB hB)
  simp only [hg, zero_vadd, preimage_id', inter_self, abs_eq_zero, sub_eq_zero] at h0
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ, prob_compl_eq_zero_iff hB]
  rcases eq_zero_or_one_of_sq_eq_self ((pow_two _).trans h0.symm) with h1 | h1
  · exact .inl ((measureReal_eq_zero_iff).1 h1)
  · exact .inr ((ENNReal.toReal_eq_one_iff _).1 h1)

end MeasureTheory.Measure

namespace TauCeti

open MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] {μ : Measure X}
  [IsProbabilityMeasure μ] [VAddInvariantMeasure ℝ X μ]

/-! ### The equivalences -/

/-- **Weak mixing of real flows: the diagonal action and Cesàro means.** For a jointly measurable
action of `ℝ` preserving a probability measure, the diagonal action on `X × X` is ergodic exactly
when the deviations `|μ((t +ᵥ ·)⁻¹' A ∩ B) - μ(A) μ(B)|` of the correlations of measurable sets tend
to `0` in Cesàro mean. -/
theorem weakMixingVAdd_real_iff_isWeaklyMixing : WeakMixingVAdd ℝ X μ ↔ IsWeaklyMixing μ := by
  refine ⟨fun h ↦ isWeaklyMixing_of_forall_eigenfunction fun f hf a heig ↦
    h.exists_ae_eq_const_of_ae_eq_mul hf (fun t ↦ ?_) heig, fun h ↦ ?_⟩
  · rw [show (2 * Real.pi * a * t * Complex.I : ℂ) = ((2 * Real.pi * a * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  · have := h.ergodicVAdd
    exact weakMixingVAdd_iff.2 h.ergodicVAdd_prod

/-- **Weak mixing of real flows as Cesàro decay of correlations.** For a jointly measurable action
of `ℝ` preserving a probability measure, the diagonal action on `X × X` is ergodic exactly when, for
all measurable sets `A` and `B`, `T⁻¹ ∫₀ᵀ |μ(A ∩ (t +ᵥ ·)⁻¹' B) - μ(A) μ(B)| dt → 0`. -/
theorem weakMixingVAdd_real_iff_tendsto_cesaro :
    WeakMixingVAdd ℝ X μ ↔ ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
        |μ.real (A ∩ (fun x ↦ t +ᵥ x) ⁻¹' B) - μ.real A * μ.real B|) atTop (𝓝 0) := by
  rw [weakMixingVAdd_real_iff_isWeaklyMixing, isWeaklyMixing_def, forall_comm]
  simp only [inter_comm, mul_comm (μ.real _) (μ.real _)]
  exact forall₂_congr fun A B ↦ ⟨fun h hB hA ↦ h hA hB, fun h hB hA ↦ h hA hB⟩

/-- **The eigenfunction criterion for weak mixing of real flows.** For a jointly measurable action
of `ℝ` preserving a probability measure, the diagonal action on `X × X` is ergodic exactly when
every a.e. strongly measurable `f : X → ℂ` with, for some `a` and every `t`,
`f (t +ᵥ x) = exp (2πiat) f x` for almost every `x`, is almost everywhere constant. -/
theorem weakMixingVAdd_real_iff_forall_eigenfunction :
    WeakMixingVAdd ℝ X μ ↔ ∀ f : X → ℂ, AEStronglyMeasurable f μ → ∀ a : ℝ,
      (∀ t : ℝ, (fun x ↦ f (t +ᵥ x)) =ᵐ[μ]
        fun x ↦ Complex.exp (2 * Real.pi * a * t * Complex.I) * f x) →
      ∃ c : ℂ, f =ᵐ[μ] Function.const X c :=
  weakMixingVAdd_real_iff_isWeaklyMixing.trans isWeaklyMixing_iff_forall_eigenfunction

end TauCeti

namespace MeasureTheory.Measure

variable {X Y : Type*} [MeasurableSpace X] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] {μ : Measure X}
  [IsProbabilityMeasure μ] [VAddInvariantMeasure ℝ X μ] [MeasurableSpace Y] [AddAction ℝ Y]
  [MeasurableVAdd₂ ℝ Y] {ν : Measure Y} [IsProbabilityMeasure ν] [VAddInvariantMeasure ℝ Y ν]

/-- **Products of weakly mixing flows are weakly mixing.** -/
theorem IsWeaklyMixing.prod (hμ : IsWeaklyMixing μ) (hν : IsWeaklyMixing ν) :
    IsWeaklyMixing (μ.prod ν) := by
  rw [← TauCeti.weakMixingVAdd_real_iff_isWeaklyMixing, TauCeti.weakMixingVAdd_iff]
  have := hν.ergodicVAdd
  have h₁ : ErgodicVAdd ℝ (X × Y) (μ.prod ν) := hμ.ergodicVAdd_prod
  have h₂ : ErgodicVAdd ℝ (Y × X × Y) (ν.prod (μ.prod ν)) := hν.ergodicVAdd_prod
  have h₃ : ErgodicVAdd ℝ (X × Y × X × Y) (μ.prod (ν.prod (μ.prod ν))) := hμ.ergodicVAdd_prod
  exact (TauCeti.IsFactorMapVAdd.of_map_vadd (M := ℝ)
    ((measurePreserving_prodAssoc μ ν (μ.prod ν)).symm _) fun _ _ ↦ rfl).ergodicVAdd

end MeasureTheory.Measure

namespace TauCeti

open MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] {μ : Measure X}
  [IsProbabilityMeasure μ] [VAddInvariantMeasure ℝ X μ]

/-! ### Weak mixing of the time maps -/

/-- **Weak mixing of a flow and of its time maps.** For a jointly measurable action of `ℝ`
preserving a probability measure and any `t ≠ 0`, the flow is weakly mixing exactly when its
time-`t` map is, in the sense that the square `Prod.map (t +ᵥ ·) (t +ᵥ ·)` is ergodic for
`μ × μ`. -/
theorem weakMixingVAdd_real_iff_ergodic_prodMap_vadd {t : ℝ} (ht : t ≠ 0) :
    WeakMixingVAdd ℝ X μ ↔
      Ergodic (Prod.map (fun x : X ↦ t +ᵥ x) fun x ↦ t +ᵥ x) (μ.prod μ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ weakMixingVAdd_iff.2 (ErgodicVAdd.of_ergodic_vadd t h)⟩
  rw [weakMixingVAdd_real_iff_isWeaklyMixing] at h
  exact (h.prod h).ergodic_vadd ht

/-- **Weak mixing of a flow and of its time maps.** For a jointly measurable action of `ℝ`
preserving a probability measure and any `t ≠ 0`, the flow is weakly mixing exactly when the action
of the iterates of its time-`t` map is. -/
theorem weakMixingVAdd_real_iff_weakMixingSMul_iterateMulAct {t : ℝ} (ht : t ≠ 0) :
    WeakMixingVAdd ℝ X μ ↔ WeakMixingSMul (IterateMulAct fun x : X ↦ t +ᵥ x) X μ :=
  (weakMixingVAdd_real_iff_ergodic_prodMap_vadd ht).trans
    (weakMixingSMul_iterateMulAct_iff (measurable_const_vadd t)).symm

end TauCeti
