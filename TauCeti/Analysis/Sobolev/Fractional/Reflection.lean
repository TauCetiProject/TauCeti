/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Basic
public import TauCeti.Analysis.Sobolev.Trace.Reflection.Lp

import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Even reflection of fractional Sobolev functions across a hyperplane

Let `H = {x | a < x.fst}` be the open half-space `TauCeti.normalHalfSpace a` of the Euclidean
product `ℝ × E`, and `ρ (t, y) = (2a - t, y)` the reflection `TauCeti.normalReflection` in its
boundary hyperplane. The even reflection

`TauCeti.extendByReflectionLp 𝕜 a : Lᵖ(H) →L[𝕜] Lᵖ(ℝ × E)`

sends a class `u` on `H` to the class equal to `u` on `H` and to `u ∘ ρ` on the other side.

It is bounded for the Gagliardo–Slobodeckij energy: whenever `d + s p ≥ 0`,

`[E u]ᵖ_{s,p,ℝ × E} ≤ 4 [u]ᵖ_{s,p,H}`

(`TauCeti.slobodeckijEnergy_extendByReflectionLp_le`). The energy of `E u` splits over the four
products of the two sides. The pairs on the same side contribute `[u]ᵖ_{s,p,H}` each, since `ρ`
is an isometry preserving Lebesgue measure. A pair `(x, y)` on opposite sides, with `x ∈ H`,
contributes the integrand of `[u]ᵖ_{s,p,H}` at `(x, ρ y)` with the kernel taken at `x - y`
instead of `x - ρ y`, and `‖x - ρ y‖ ≤ ‖x - y‖` (`TauCeti.dist_normalReflection_le_dist`).
Together with the `Lᵖ` bound `TauCeti.norm_extendByReflectionLp_le` this shows that, for
`0 < s < 1` and `1 ≤ p < ∞`, even reflection is bounded from `W^{s,p}(H)` to `W^{s,p}(ℝ × E)`
(`TauCeti.enorm_add_slobodeckijEnergy_rpow_extendByReflectionLp_le`, whose energy inequality
holds more generally whenever `d + s p ≥ 0`).

Unlike extension by zero, which creates a jump across the hyperplane, the reflection extends
every `Lᵖ` class of finite energy on `H` to one of finite energy on `ℝ × E`. After flattening the
boundary by a bi-Lipschitz change of variables, it extends the pieces of a partition of unity
that meet the boundary of a Lipschitz domain; the interior pieces are extended by zero
(`TauCeti.slobodeckijEnergy_extendByZeroLpₗᵢ_le`).

## Main declarations

* `TauCeti.slobodeckijEnergy_extendByReflectionLp_le`: `[E u]ᵖ ≤ 4 [u]ᵖ_H`.
* `TauCeti.enorm_add_slobodeckijEnergy_rpow_extendByReflectionLp_le`: the bound
  `‖E u‖ₚ + [E u] ≤ 4 (‖u‖ₚ + [u]_H)`, stated for every `1 ≤ p` and `d + s p ≥ 0`; it is the
  bound for the fractional Sobolev norms when `0 < s < 1` and `p < ∞` (for `p = ∞` the energy
  terms are junk values).

## References

* E. Di Nezza, G. Palatucci and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev
  spaces*, Bull. Sci. Math. **136** (2012), 521–573, Lemma 5.2.
-/

public section

noncomputable section

open MeasureTheory Module Set
open scoped ENNReal

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X]

section Pointwise

/-- Pointwise domination behind `TauCeti.slobodeckijEnergy_extendByReflectionLp_le`. Off the
hyperplane, the energy integrand of the even reflection `g` of `f` at `(x, y)` is at most the sum
of the energy integrand of `f` on `H × H` at `(x, y)`, `(ρ x, ρ y)`, `(x, ρ y)` and `(ρ x, y)`:
exactly one of these pairs lies in `H × H`, and it is no farther apart than `(x, y)`. -/
private theorem enorm_sub_rpow_div_le_add {a q r : ℝ} (hr : 0 ≤ r) {f : WithLp 2 (ℝ × E) → X}
    {x y : WithLp 2 (ℝ × E)} (hx : x.fst ≠ a) (hy : y.fst ≠ a) :
    let H := (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))
    let ρ := normalReflection E a
    let k := (H ×ˢ H).indicator fun z : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) ↦
      ‖f z.1 - f z.2‖ₑ ^ q / ‖z.1 - z.2‖ₑ ^ r
    ‖(H.indicator f x + H.indicator f (ρ x)) - (H.indicator f y + H.indicator f (ρ y))‖ₑ ^ q /
        ‖x - y‖ₑ ^ r ≤
      k (x, y) + k (ρ x, ρ y) + k (x, ρ y) + k (ρ x, y) := by
  intro H ρ k
  -- If `g x = f x'` and `g y = f y'` with `x', y' ∈ H` and `‖x' - y'‖ ≤ ‖x - y‖`, then the
  -- integrand at `(x, y)` is at most `k (x', y')`.
  have key {x' y' : WithLp 2 (ℝ × E)} (hx' : x' ∈ H) (hy' : y' ∈ H)
      (hgx : H.indicator f x + H.indicator f (ρ x) = f x')
      (hgy : H.indicator f y + H.indicator f (ρ y) = f y') (hd : dist x' y' ≤ dist x y) :
      ‖(H.indicator f x + H.indicator f (ρ x)) - (H.indicator f y + H.indicator f (ρ y))‖ₑ ^ q /
          ‖x - y‖ₑ ^ r ≤ k (x', y') := by
    simp only [k]
    rw [hgx, hgy, indicator_of_mem (mk_mem_prod hx' hy')]
    gcongr
    rw [← eDist_eq_eNorm_sub, ← eDist_eq_eNorm_sub, edist_dist, edist_dist]
    exact ENNReal.ofReal_le_ofReal hd
  rcases hx.lt_or_gt with hxa | hxa <;> rcases hy.lt_or_gt with hya | hya
  · -- Both points below the hyperplane: reflect both.
    refine (key ((normalReflection_mem_normalHalfSpace_iff a x).2 hxa)
      ((normalReflection_mem_normalHalfSpace_iff a y).2 hya)
      (indicator_add_indicator_normalReflection_of_fst_lt hxa)
      (indicator_add_indicator_normalReflection_of_fst_lt hya)
      ((normalReflection E a).dist_map x y).le).trans ?_
    exact le_add_self.trans (le_self_add.trans le_self_add)
  · -- `x` below, `y` above: reflect `x`.
    have hy' : y ∈ H := (mem_normalHalfSpace a y).2 hya
    refine (key ((normalReflection_mem_normalHalfSpace_iff a x).2 hxa) hy'
      (indicator_add_indicator_normalReflection_of_fst_lt hxa)
      (indicator_add_indicator_normalReflection_of_mem hy') ?_).trans le_add_self
    rw [dist_comm, dist_comm x]
    exact dist_normalReflection_le_dist hya.le hxa.le
  · -- `x` above, `y` below: reflect `y`.
    have hx' : x ∈ H := (mem_normalHalfSpace a x).2 hxa
    refine (key hx' ((normalReflection_mem_normalHalfSpace_iff a y).2 hya)
      (indicator_add_indicator_normalReflection_of_mem hx')
      (indicator_add_indicator_normalReflection_of_fst_lt hya)
      (dist_normalReflection_le_dist hxa.le hya.le)).trans ?_
    exact le_add_self.trans le_self_add
  · -- Both points above the hyperplane.
    have hx' : x ∈ H := (mem_normalHalfSpace a x).2 hxa
    have hy' : y ∈ H := (mem_normalHalfSpace a y).2 hya
    refine (key hx' hy' (indicator_add_indicator_normalReflection_of_mem hx')
      (indicator_add_indicator_normalReflection_of_mem hy') le_rfl).trans ?_
    exact le_self_add.trans (le_self_add.trans le_self_add)

end Pointwise

section Energy

variable [MeasurableSpace E] [BorelSpace E] {s : ℝ} {p : ℝ≥0∞}

/-- **Energy of the even reflection of a function.** For strongly measurable `f` and
`d + s p ≥ 0`, the even reflection of `f` across `{a} × E` has at most four times the energy of
`f` on the half-space. -/
private theorem slobodeckijEnergy_indicator_add_indicator_normalReflection_le (a : ℝ)
    (hr : 0 ≤ (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + s * p.toReal) {f : WithLp 2 (ℝ × E) → X}
    (hf : StronglyMeasurable f) :
    slobodeckijEnergy volume s p (fun x ↦
        (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f x +
          (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f
            (normalReflection E a x)) ≤
      4 * slobodeckijEnergy (volume.restrict (normalHalfSpace (E := E) a : Set _)) s p f := by
  set H := (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))
  set ρ := normalReflection E a
  set q := p.toReal
  set r := (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + s * q
  set k := (H ×ˢ H).indicator fun z : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) ↦
    ‖f z.1 - f z.2‖ₑ ^ q / ‖z.1 - z.2‖ₑ ^ r
  have hH : MeasurableSet H := (normalHalfSpace (E := E) a).isOpen.measurableSet
  have hk : Measurable k := by
    refine Measurable.indicator ?_ (hH.prod hH)
    exact (((hf.comp_measurable measurable_fst).sub
      (hf.comp_measurable measurable_snd)).eNorm.pow_const q).div (by fun_prop)
  have hρ : MeasurePreserving ρ := measurePreserving_normalReflection a
  have hρm : Measurable ρ := hρ.measurable
  -- The hyperplane `{a} × E` is null, so almost every pair has both points off it.
  have hoff : ∀ᵐ x : WithLp 2 (ℝ × E), x.fst ≠ a :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_setOf_fst_eq (E := E) volume a)
  have hkH : ∫⁻ z, k z ∂volume.prod volume =
      slobodeckijEnergy (volume.restrict H) s p f := by
    rw [slobodeckijEnergy_def, Measure.prod_restrict, lintegral_indicator (hH.prod hH)]
  calc slobodeckijEnergy volume s p _
      ≤ ∫⁻ z, k z + k (Prod.map ρ ρ z) + k (Prod.map id ρ z) + k (Prod.map ρ id z)
          ∂volume.prod volume := by
        rw [slobodeckijEnergy_def]
        refine lintegral_mono_ae ?_
        filter_upwards [Measure.ae_prod_fst_and_snd hoff hoff] with z ⟨h1, h2⟩
        exact enorm_sub_rpow_div_le_add hr h1 h2
    _ = ∫⁻ z, k z ∂volume.prod volume + ∫⁻ z, k (Prod.map ρ ρ z) ∂volume.prod volume +
          ∫⁻ z, k (Prod.map id ρ z) ∂volume.prod volume +
          ∫⁻ z, k (Prod.map ρ id z) ∂volume.prod volume := by
        rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
          lintegral_add_left hk]
    _ = 4 * slobodeckijEnergy (volume.restrict H) s p f := by
        rw [(hρ.prod hρ).lintegral_comp hk, ((MeasurePreserving.id _).prod hρ).lintegral_comp hk,
          (hρ.prod (MeasurePreserving.id _)).lintegral_comp hk, hkH]
        ring

end Energy

section Operator

variable [MeasurableSpace E] [BorelSpace E] (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 X]
  [IsBoundedSMul 𝕜 X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable {s : ℝ}

/-- **Energy of the even reflection.** Whenever `d + s p ≥ 0`, where `d` is the dimension of
`ℝ × E`, the Gagliardo–Slobodeckij energy of the even reflection of `u` across `{a} × E` is at
most four times the energy of `u` on the half-space `{x | a < x.fst}`. -/
theorem slobodeckijEnergy_extendByReflectionLp_le (a : ℝ)
    (hr : 0 ≤ (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + s * p.toReal)
    (u : Lp X p (volume.restrict (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))))) :
    slobodeckijEnergy volume s p (extendByReflectionLp 𝕜 a u) ≤
      4 * slobodeckijEnergy (volume.restrict (normalHalfSpace (E := E) a : Set _)) s p u := by
  rw [slobodeckijEnergy_congr_ae (coeFn_extendByReflectionLp 𝕜 a u)]
  exact slobodeckijEnergy_indicator_add_indicator_normalReflection_le a hr (Lp.stronglyMeasurable u)

/-- **Even reflection is bounded on fractional Sobolev spaces.** Whenever `d + s p ≥ 0`, the
quantity `‖u‖ₚ + [u]_{s,p}` of the even reflection of `u` across `{a} × E` on the whole space is
at most four times that of `u` on the half-space `{x | a < x.fst}`. For `0 < s < 1` and
`1 ≤ p < ∞` this quantity is the fractional Sobolev norm of `W^{s,p}`. (For `p = ∞` the exponent
`1 / p.toReal` is `0`, and both energy terms are the junk value `1`.) -/
theorem enorm_add_slobodeckijEnergy_rpow_extendByReflectionLp_le (a : ℝ)
    (hr : 0 ≤ (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + s * p.toReal)
    (u : Lp X p (volume.restrict (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))))) :
    ‖extendByReflectionLp 𝕜 a u‖ₑ +
        slobodeckijEnergy volume s p (extendByReflectionLp 𝕜 a u) ^ (1 / p.toReal) ≤
      4 * (‖u‖ₑ + slobodeckijEnergy (volume.restrict (normalHalfSpace (E := E) a : Set _)) s p u ^
        (1 / p.toReal)) := by
  have hq : 0 ≤ 1 / p.toReal := one_div_nonneg.2 ENNReal.toReal_nonneg
  have hq1 : 1 / p.toReal ≤ 1 :=
    sub_nonneg.mp (ENNReal.one_sub_one_div_toReal_nonneg (Fact.out : 1 ≤ p))
  have hnorm : ‖extendByReflectionLp 𝕜 a u‖ₑ ≤ 4 * ‖u‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ((norm_extendByReflectionLp_le 𝕜 a u).trans ?_)
    gcongr
    norm_num
  have henergy : slobodeckijEnergy volume s p (extendByReflectionLp 𝕜 a u) ^ (1 / p.toReal) ≤
      4 * slobodeckijEnergy (volume.restrict (normalHalfSpace (E := E) a : Set _)) s p u ^
        (1 / p.toReal) := by
    refine (ENNReal.rpow_le_rpow (slobodeckijEnergy_extendByReflectionLp_le 𝕜 a hr u) hq).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq]
    gcongr
    exact ENNReal.rpow_le_self_of_one_le (by norm_num) hq1
  rw [mul_add]
  exact add_le_add hnorm henergy

end Operator

end TauCeti
