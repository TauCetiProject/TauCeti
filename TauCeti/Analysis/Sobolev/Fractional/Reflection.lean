/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Basic
public import TauCeti.Analysis.Sobolev.Trace.Reflection.Basic
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Even reflection of fractional Sobolev functions across a hyperplane

Let `H = {x | a < x.fst}` be the open half-space `TauCeti.normalHalfSpace a` of the Euclidean
product `ℝ × E`, and `ρ (t, y) = (2a - t, y)` the reflection `TauCeti.normalReflection` in its
boundary hyperplane. The even reflection of a function `u` on `H` is `u` on `H` and `u ∘ ρ` on the
other side. As an operator on classes it is the bounded linear map

`TauCeti.extendByReflectionLp 𝕜 a : Lᵖ(H; X) →L[𝕜] Lᵖ(ℝ × E; X)`,

a right inverse of restriction to `H` with norm at most `2`, defined for every `1 ≤ p ≤ ∞` and
every normed group `X` of values.

It is bounded for the Gagliardo–Slobodeckij energy as well: whenever `d + s p ≥ 0`,

`[E u]ᵖ_{s,p,ℝ × E} ≤ 4 [u]ᵖ_{s,p,H}`

(`TauCeti.slobodeckijEnergy_extendByReflectionLp_le`). The energy of `E u` splits over the four
products of the two sides. The pairs on the same side contribute `[u]ᵖ_{s,p,H}` each, since `ρ`
is an isometry preserving Lebesgue measure. A pair `(x, y)` on opposite sides, with `x ∈ H`,
contributes the integrand of `[u]ᵖ_{s,p,H}` at `(x, ρ y)` with the kernel taken at `x - y`
instead of `x - ρ y`, and `‖x - ρ y‖ ≤ ‖x - y‖` (`TauCeti.dist_normalReflection_le_dist`).
Together with the `Lᵖ` bound this shows that even reflection is bounded from `W^{s,p}(H)` to
`W^{s,p}(ℝ × E)` (`TauCeti.enorm_add_slobodeckijEnergy_rpow_extendByReflectionLp_le`).

Unlike extension by zero, which creates a jump across the hyperplane, the reflection extends
every function of finite energy. After flattening the boundary by a bi-Lipschitz change of
variables, it extends the pieces of a partition of unity that meet the boundary of a Lipschitz
domain; the interior pieces are extended by zero
(`TauCeti.slobodeckijEnergy_extendByZeroLpₗᵢ_le`).

## Main declarations

* `TauCeti.extendByReflectionLp`: the even reflection `Lᵖ(H) → Lᵖ(ℝ × E)`, with its value
  `TauCeti.coeFn_extendByReflectionLp`, the right-inverse property
  `TauCeti.coeFn_extendByReflectionLp_restrict` and the bound
  `TauCeti.norm_extendByReflectionLp_le`.
* `TauCeti.slobodeckijEnergy_extendByReflectionLp_le`: `[E u]ᵖ ≤ 4 [u]ᵖ_H`.
* `TauCeti.enorm_add_slobodeckijEnergy_rpow_extendByReflectionLp_le`: the bound
  `‖E u‖ₚ + [E u] ≤ 4 (‖u‖ₚ + [u]_H)` for the fractional Sobolev norms, `1 ≤ p`.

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

/-- The even reflection of `f` takes the value `f x` at a point `x` of the half-space. -/
private theorem indicator_add_indicator_normalReflection_of_mem {a : ℝ}
    {f : WithLp 2 (ℝ × E) → X} {x : WithLp 2 (ℝ × E)} (hx : x ∈ normalHalfSpace (E := E) a) :
    (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f x +
        (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f
          (normalReflection E a x) = f x := by
  rw [indicator_of_mem hx, indicator_of_notMem (normalReflection_notMem_normalHalfSpace hx),
    add_zero]

/-- The even reflection of `f` takes the value `f (ρ x)` at a point `x` with `x.fst < a`. -/
private theorem indicator_add_indicator_normalReflection_of_fst_lt {a : ℝ}
    {f : WithLp 2 (ℝ × E) → X} {x : WithLp 2 (ℝ × E)} (hx : x.fst < a) :
    (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f x +
        (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f
          (normalReflection E a x) = f (normalReflection E a x) := by
  rw [indicator_of_notMem (fun h ↦ ((mem_normalHalfSpace a x).1 h).not_gt hx),
    indicator_of_mem ((normalReflection_mem_normalHalfSpace_iff a x).2 hx), zero_add]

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

/-- **Even reflection across a hyperplane**, from `Lᵖ` of the half-space
`H = TauCeti.normalHalfSpace a` to `Lᵖ` of the whole space: a class `u` on `H` is sent to the
class equal to `u` on `H` and to `u ∘ ρ` on the other side, `ρ` being the reflection
`TauCeti.normalReflection` in `{a} × E`. It is the extension by zero of `u` plus its composite
with `ρ` (`TauCeti.extendByReflectionLp_apply`). -/
def extendByReflectionLp (a : ℝ) :
    Lp X p (volume.restrict (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))) →L[𝕜]
      Lp X p (volume : Measure (WithLp 2 (ℝ × E))) :=
  (ContinuousLinearMap.id 𝕜 (Lp X p (volume : Measure (WithLp 2 (ℝ × E)))) +
      (Lp.compMeasurePreservingₗᵢ 𝕜 (normalReflection E a)
        (measurePreserving_normalReflection a)).toContinuousLinearMap).comp
    (extendByZeroRestrict 𝕜 volume
      (normalHalfSpace (E := E) a).isOpen.measurableSet.nullMeasurableSet).toContinuousLinearMap

/-- The even reflection is the extension by zero plus its composite with the reflection. -/
theorem extendByReflectionLp_apply (a : ℝ)
    (u : Lp X p (volume.restrict (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))))) :
    extendByReflectionLp 𝕜 a u =
      extendByZeroRestrict 𝕜 volume
          (normalHalfSpace (E := E) a).isOpen.measurableSet.nullMeasurableSet u +
        Lp.compMeasurePreservingₗᵢ 𝕜 (normalReflection E a) (measurePreserving_normalReflection a)
          (extendByZeroRestrict 𝕜 volume
            (normalHalfSpace (E := E) a).isOpen.measurableSet.nullMeasurableSet u) :=
  (rfl)

/-- The even reflection of `u` is `u` on the half-space and `u ∘ ρ` on the other side, almost
everywhere. -/
theorem coeFn_extendByReflectionLp (a : ℝ)
    (u : Lp X p (volume.restrict (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))))) :
    extendByReflectionLp 𝕜 a u =ᵐ[volume] fun x ↦
      (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator u x +
        (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator u
          (normalReflection E a x) := by
  have hρ := measurePreserving_normalReflection (E := E) a
  have hZ := coeFn_extendByZeroRestrict 𝕜
    (normalHalfSpace (E := E) a).isOpen.measurableSet.nullMeasurableSet u
  set Z := extendByZeroRestrict 𝕜 volume
    (normalHalfSpace (E := E) a).isOpen.measurableSet.nullMeasurableSet u
  rw [extendByReflectionLp_apply]
  filter_upwards [Lp.coeFn_add Z (Lp.compMeasurePreservingₗᵢ 𝕜 (normalReflection E a) hρ Z), hZ,
    Lp.coeFn_compMeasurePreserving Z hρ, hρ.quasiMeasurePreserving.ae_eq_comp hZ]
    with x h1 h2 h3 h4
  simp only [Function.comp_apply] at h3 h4
  rw [h1, Pi.add_apply, h2, Lp.compMeasurePreservingₗᵢ_apply, h3, h4]

/-- **The even reflection extends.** On the half-space, the even reflection of `u` is `u`
almost everywhere: it is a right inverse of restriction. -/
theorem coeFn_extendByReflectionLp_restrict (a : ℝ)
    (u : Lp X p (volume.restrict (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))))) :
    extendByReflectionLp 𝕜 a u =ᵐ[volume.restrict (normalHalfSpace (E := E) a : Set _)] u := by
  have hH := (normalHalfSpace (E := E) a).isOpen.measurableSet
  filter_upwards [ae_restrict_of_ae (coeFn_extendByReflectionLp 𝕜 a u), ae_restrict_mem hH]
    with x h hx
  rw [h, indicator_add_indicator_normalReflection_of_mem hx]

/-- The even reflection at most doubles the `Lᵖ` norm. -/
theorem norm_extendByReflectionLp_le (a : ℝ)
    (u : Lp X p (volume.restrict (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))))) :
    ‖extendByReflectionLp 𝕜 a u‖ ≤ 2 * ‖u‖ := by
  rw [extendByReflectionLp_apply]
  refine (norm_add_le _ _).trans_eq ?_
  simp only [LinearIsometry.norm_map, two_mul]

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
fractional Sobolev norm `‖u‖ₚ + [u]_{s,p}` of the even reflection of `u` across `{a} × E` on
the whole space is at most four times that of `u` on the half-space `{x | a < x.fst}`. (For
`p = ∞` the exponent `1 / p.toReal` is `0`, and both energy terms are the junk value `1`.) -/
theorem enorm_add_slobodeckijEnergy_rpow_extendByReflectionLp_le (a : ℝ)
    (hr : 0 ≤ (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + s * p.toReal)
    (u : Lp X p (volume.restrict (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))))) :
    ‖extendByReflectionLp 𝕜 a u‖ₑ +
        slobodeckijEnergy volume s p (extendByReflectionLp 𝕜 a u) ^ (1 / p.toReal) ≤
      4 * (‖u‖ₑ + slobodeckijEnergy (volume.restrict (normalHalfSpace (E := E) a : Set _)) s p u ^
        (1 / p.toReal)) := by
  have hq : 0 ≤ 1 / p.toReal := one_div_nonneg.2 ENNReal.toReal_nonneg
  have hq1 : 1 / p.toReal ≤ 1 := by
    rcases eq_or_ne p ∞ with rfl | hp
    · simp
    · exact div_le_one_of_le₀ (by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p))
        ENNReal.toReal_nonneg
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
    calc (4 : ℝ≥0∞) ^ (1 / p.toReal) ≤ 4 ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hq1
      _ = 4 := ENNReal.rpow_one 4
  rw [mul_add]
  exact add_le_add hnorm henergy

end Operator

end TauCeti
