/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Domain
public import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
public import TauCeti.Analysis.Sobolev.Trace.Extension

import TauCeti.Analysis.Sobolev.Translation
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# `W^{1,p}` functions have fractional Sobolev regularity

For `0 < s < 1` and `1 ≤ p < ∞`, a function of `W^{1,p}` has finite Gagliardo–Slobodeckij energy
of order `s`, on the whole space, on a half-space and on a bounded Lipschitz domain: there is `C`
with `‖u‖ₚ + [u]_{s,p,Ω} ≤ C ‖u‖_{W^{1,p}(Ω)}`, so `W^{1,p}(Ω) ⊆ W^{s,p}(Ω)`.

On the whole space, with `d` the dimension, the translation estimate
`‖u(· + h) - u‖ₚ ≤ ‖h‖ ‖∇u‖ₚ` (`TauCeti.W1p.eLpNorm_value_comp_add_sub_value_le_mul_enorm_gradient`)
and the triangle inequality `‖u(· + h) - u‖ₚ ≤ 2 ‖u‖ₚ` bound the energy, written as an integral
over the increments `h`, by

`[u]ᵖ_{s,p} ≤ I_{s,p} ‖u‖ᵖ_{W^{1,p}}`, where `I_{s,p} = ∫ min (‖h‖, 2) ᵖ / ‖h‖ ^ (d + s p) dh`

(`TauCeti.W1p.slobodeckijEnergy_value_le`). The constant `I_{s,p}` is finite for `0 < s < 1`.
Restricting to an open set `Ω` only decreases the energy, so the restriction to `Ω` of
`v ∈ W^{1,p}(ℝᵈ)` has energy at most `I_{s,p} ‖v‖ᵖ_{W^{1,p}}` on `Ω`
(`TauCeti.W1p.slobodeckijEnergy_value_le_of_restrictL_eq`). A domain with a bounded extension
operator `W^{1,p}(Ω) → W^{1,p}(ℝᵈ)` therefore satisfies `W^{1,p}(Ω) ⊆ W^{s,p}(Ω)`: the half-space,
by even reflection (`TauCeti.W1p.extendByReflectionL`), and every bounded Lipschitz domain
(`TauCeti.W1p.exists_extensionL_of_isLipschitzDomain`).

## Main statements

* `TauCeti.W1p.slobodeckijEnergy_value_le`: the energy bound `[u]ᵖ_{s,p} ≤ I_{s,p} ‖u‖ᵖ` on the
  whole space, for any additive Haar measure.
* `TauCeti.W1p.slobodeckijEnergy_value_le_of_restrictL_eq`: the same bound on an open set `Ω`
  for the restriction of a function on the whole space.
* `TauCeti.w1p_value_mem_fractionalSobolevSet_normalHalfSpace`: on the half-space,
  `W^{1,p} ⊆ W^{s,p}` with `‖u‖ₚ + [u]_{s,p} ≤ (1 + 2 I_{s,p} ^ (1 / p)) ‖u‖_{W^{1,p}}`.
* `TauCeti.w1p_value_mem_fractionalSobolevSet`: on a bounded Lipschitz domain,
  `W^{1,p}(Ω) ⊆ W^{s,p}(Ω)` with `‖u‖ₚ + [u]_{s,p,Ω} ≤ C ‖u‖_{W^{1,p}(Ω)}`.

## References

* E. Di Nezza, G. Palatucci and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev
  spaces*, Bull. Sci. Math. **136** (2012), 521–573, Proposition 2.2.
-/

public section

noncomputable section

open MeasureTheory Module TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

section WholeSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- The kernel `min (‖h‖, 2) ^ q / ‖h‖ ^ (d + s q)` has finite Haar integral for `0 < s < 1`
and `q > 0`. -/
private theorem lintegral_min_enorm_two_rpow_div_lt_top {s q : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hq : 0 < q) :
    ∫⁻ h, min ‖h‖ₑ 2 ^ q / ‖h‖ₑ ^ ((finrank ℝ E : ℝ) + s * q) ∂μ < ∞ := by
  simpa using lintegral_min_rpow_div_lt_top (mu := μ) hs0 hs1 hq 1 2

/-- **The energy of a `W^{1,p}` function on the whole space.** For an additive Haar measure on a
space of dimension `d` and `1 ≤ p < ∞`, every `u ∈ W^{1,p}` satisfies
`[u]ᵖ_{s,p} ≤ I_{s,p} ‖u‖ᵖ_{W^{1,p}}` with `I_{s,p} = ∫ min (‖h‖, 2) ᵖ / ‖h‖ ^ (d + s p) dh`,
which is finite for `0 < s < 1`. -/
theorem W1p.slobodeckijEnergy_value_le (hp : p ≠ ∞) (s : ℝ) (u : W1p μ ⊤ p) :
    slobodeckijEnergy μ s p (W1p.value u) ≤
      (∫⁻ h, min ‖h‖ₑ 2 ^ p.toReal / ‖h‖ₑ ^ ((finrank ℝ E : ℝ) + s * p.toReal) ∂μ) *
        ‖u‖ₑ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have htop := Measure.restrict_coe_opens_top μ
  set v := W1p.value u
  have hv : AEStronglyMeasurable v μ := (Lp.aestronglyMeasurable v).mono_measure htop.ge
  have hvu : eLpNorm v p μ ≤ ‖u‖ₑ :=
    calc eLpNorm v p μ = ‖v‖ₑ := by
          rw [Lp.eNorm_def]
          exact (congrArg (fun ν ↦ eLpNorm (⇑v) p ν) htop).symm
      _ ≤ ‖u‖ₑ := W1p.enorm_value_le u
  rw [slobodeckijEnergy_eq_lintegral_eLpNorm_rpow hp0 hp hv,
    ← lintegral_mul_const' _ _ (by finiteness)]
  refine lintegral_mono fun h ↦ ?_
  have hτ := measurePreserving_add_right μ h
  -- The translation estimate gives `‖h‖ ‖u‖`, the triangle inequality `2 ‖u‖`.
  have h₁ : eLpNorm (fun x ↦ v (x + h) - v x) p μ ≤ ‖u‖ₑ * ‖h‖ₑ := by
    refine (W1p.eLpNorm_value_comp_add_sub_value_le_mul_enorm_gradient h
      (W1p.mem_w1p0Submodule_top hp u)).trans ?_
    rw [mul_comm]
    gcongr
    exact W1p.enorm_gradient_le u
  have h₂ : eLpNorm (fun x ↦ v (x + h) - v x) p μ ≤ ‖u‖ₑ * 2 :=
    calc _ ≤ eLpNorm (fun x ↦ v (x + h)) p μ + eLpNorm v p μ :=
          eLpNorm_sub_le Fact.out
      _ = eLpNorm v p μ + eLpNorm v p μ := by
          rw [← eLpNorm_comp_measurePreserving hv hτ]
          rfl
      _ ≤ ‖u‖ₑ * 2 := by
          rw [mul_two]
          gcongr
  calc eLpNorm (fun x ↦ v (x + h) - v x) p μ ^ p.toReal /
        ‖h‖ₑ ^ ((finrank ℝ E : ℝ) + s * p.toReal) ≤
        (‖u‖ₑ * min ‖h‖ₑ 2) ^ p.toReal / ‖h‖ₑ ^ ((finrank ℝ E : ℝ) + s * p.toReal) := by
        gcongr
        rw [mul_min]
        exact le_min h₁ h₂
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, mul_div_assoc, mul_comm]

/-- **The energy of the restriction of a `W^{1,p}` function.** If `u ∈ W^{1,p}(Ω)` is the
restriction of `v ∈ W^{1,p}` on the whole space, then for `1 ≤ p < ∞`,
`[u]ᵖ_{s,p,Ω} ≤ I_{s,p} ‖v‖ᵖ_{W^{1,p}}` with the constant `I_{s,p}` of
`TauCeti.W1p.slobodeckijEnergy_value_le`. -/
theorem W1p.slobodeckijEnergy_value_le_of_restrictL_eq (hp : p ≠ ∞) (s : ℝ) {Ω : Opens E}
    {u : W1p μ Ω p} {v : W1p μ ⊤ p} (hvu : W1p.restrictL le_top v = u) :
    slobodeckijEnergy (μ.restrict Ω) s p (W1p.value u) ≤
      (∫⁻ h, min ‖h‖ₑ 2 ^ p.toReal / ‖h‖ₑ ^ ((finrank ℝ E : ℝ) + s * p.toReal) ∂μ) *
        ‖v‖ₑ ^ p.toReal := by
  subst hvu
  calc _ = slobodeckijEnergy (μ.restrict Ω) s p (W1p.value v) :=
        slobodeckijEnergy_congr_ae (W1p.value_restrictL_ae le_top v)
    _ ≤ slobodeckijEnergy μ s p (W1p.value v) :=
        slobodeckijEnergy_mono_measure Measure.restrict_le_self _ _ _
    _ ≤ _ := W1p.slobodeckijEnergy_value_le hp s v

/-- The norm form of `TauCeti.W1p.slobodeckijEnergy_value_le_of_restrictL_eq`: the restriction
`u` of `v` satisfies `‖u‖ₚ + [u]_{s,p,Ω} ≤ ‖u‖_{W^{1,p}(Ω)} + I_{s,p} ^ (1 / p) ‖v‖_{W^{1,p}}`. -/
private theorem enorm_value_add_slobodeckijEnergy_rpow_le_of_restrictL_eq (hp : p ≠ ∞) (s : ℝ)
    {Ω : Opens E} {u : W1p μ Ω p} {v : W1p μ ⊤ p} (hvu : W1p.restrictL le_top v = u) :
    ‖W1p.value u‖ₑ + slobodeckijEnergy (μ.restrict Ω) s p (W1p.value u) ^ (1 / p.toReal) ≤
      ‖u‖ₑ + (∫⁻ h, min ‖h‖ₑ 2 ^ p.toReal /
        ‖h‖ₑ ^ ((finrank ℝ E : ℝ) + s * p.toReal) ∂μ) ^ (1 / p.toReal) * ‖v‖ₑ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  gcongr
  · exact W1p.enorm_value_le u
  · calc _ ≤ ((∫⁻ h, min ‖h‖ₑ 2 ^ p.toReal /
            ‖h‖ₑ ^ ((finrank ℝ E : ℝ) + s * p.toReal) ∂μ) * ‖v‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow (W1p.slobodeckijEnergy_value_le_of_restrictL_eq hp s hvu)
            (by positivity)
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
            ENNReal.rpow_rpow_inv hq.ne']

end WholeSpace

section Domains

/-- **`W^{1,p}` of a half-space embeds in `W^{s,p}`.** For `0 < s < 1` and `1 ≤ p < ∞`, every
`u ∈ W^{1,p}` of the half-space `H = {x | a < x.fst}` of `ℝ × E` lies in `W^{s,p}(H)`, and
`‖u‖ₚ + [u]_{s,p,H} ≤ (1 + 2 I_{s,p} ^ (1 / p)) ‖u‖_{W^{1,p}(H)}`, where `I_{s,p}` is the constant
of `TauCeti.W1p.slobodeckijEnergy_value_le`; the even reflection extends `u` with norm at most
`2`. -/
theorem w1p_value_mem_fractionalSobolevSet_normalHalfSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (a : ℝ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p) :
    W1p.value u ∈ fractionalSobolevSet (normalHalfSpace a) s p ∧
      ‖W1p.value u‖ₑ + slobodeckijEnergy (volume.restrict (normalHalfSpace (E := E) a : Set _))
          s p (W1p.value u) ^ (1 / p.toReal) ≤
        (1 + 2 * (∫⁻ h : WithLp 2 (ℝ × E), min ‖h‖ₑ 2 ^ p.toReal /
          ‖h‖ₑ ^ ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + s * p.toReal)) ^ (1 / p.toReal)) *
          ‖u‖ₑ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hvu := W1p.restrictL_extendByReflectionL a u
  refine ⟨mem_fractionalSobolevSet_iff.2 (ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (lintegral_min_enorm_two_rpow_div_lt_top hs0 hs1 hq).ne (by finiteness))
    (W1p.slobodeckijEnergy_value_le_of_restrictL_eq hp s hvu)), ?_⟩
  · refine (enorm_value_add_slobodeckijEnergy_rpow_le_of_restrictL_eq hp s hvu).trans ?_
    have hT : ‖W1p.extendByReflectionL a u‖ₑ ≤ 2 * ‖u‖ₑ :=
      calc _ = ENNReal.ofReal ‖W1p.extendByReflectionL a u‖ := (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal (2 * ‖u‖) :=
            ENNReal.ofReal_le_ofReal (W1p.norm_extendByReflectionL_le a u)
        _ = 2 * ‖u‖ₑ := by rw [ENNReal.ofReal_mul zero_le_two, ofReal_norm, ENNReal.ofReal_ofNat]
    calc _ ≤ ‖u‖ₑ + (∫⁻ h : WithLp 2 (ℝ × E), min ‖h‖ₑ 2 ^ p.toReal /
          ‖h‖ₑ ^ ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + s * p.toReal)) ^ (1 / p.toReal) *
            (2 * ‖u‖ₑ) := by gcongr
      _ = _ := by ring

variable {F E' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **`W^{1,p}` of a bounded Lipschitz domain embeds in `W^{s,p}`.** For `0 < s < 1` and
`1 ≤ p < ∞`, every `u ∈ W^{1,p}(Ω)` lies in `W^{s,p}(Ω)`, and
`‖u‖ₚ + [u]_{s,p,Ω} ≤ C ‖u‖_{W^{1,p}(Ω)}` with `C` independent of `u`; one can take
`C = 1 + I_{s,p} ^ (1 / p) ‖T‖` for a bounded extension operator `T : W^{1,p}(Ω) → W^{1,p}(F)`,
with `I_{s,p}` the constant of `TauCeti.W1p.slobodeckijEnergy_value_le`. -/
theorem w1p_value_mem_fractionalSobolevSet {Ω : Opens F} (hΩ : (Ω : Set F).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (Ω : Set F)) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ u : W1p volume Ω p,
      W1p.value u ∈ fractionalSobolevSet Ω s p ∧
        ‖W1p.value u‖ₑ + slobodeckijEnergy (volume.restrict (Ω : Set F)) s p
            (W1p.value u) ^ (1 / p.toReal) ≤ C * ‖u‖ₑ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  obtain ⟨T, hT, -⟩ := W1p.exists_extensionL_of_isLipschitzDomain (mu := volume) (p := p) hΩ hb
  set I := ∫⁻ h : F, min ‖h‖ₑ 2 ^ p.toReal / ‖h‖ₑ ^ ((finrank ℝ F : ℝ) + s * p.toReal)
  have hI : I ≠ ∞ := (lintegral_min_enorm_two_rpow_div_lt_top hs0 hs1 hq).ne
  have hI' : I ^ (1 / p.toReal) ≠ ∞ := by finiteness
  refine ⟨1 + (I ^ (1 / p.toReal)).toNNReal * ‖T‖₊, fun u ↦ ?_⟩
  have hvu : W1p.restrictL le_top (T u) = u := congrArg (· u) hT
  refine ⟨mem_fractionalSobolevSet_iff.2 (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top hI (by finiteness))
    (W1p.slobodeckijEnergy_value_le_of_restrictL_eq hp s hvu)), ?_⟩
  refine (enorm_value_add_slobodeckijEnergy_rpow_le_of_restrictL_eq hp s hvu).trans ?_
  calc _ ≤ ‖u‖ₑ + I ^ (1 / p.toReal) * (‖T‖ₑ * ‖u‖ₑ) := by
        gcongr
        exact T.le_opENorm u
    _ = _ := by
        rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_toNNReal hI', ENNReal.coe_one,
          ← eNorm_eq_nnNorm]
        ring

end Domains

end TauCeti
