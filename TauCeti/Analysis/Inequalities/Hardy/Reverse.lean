/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Hardy
import TauCeti.MeasureTheory.Integral.HolderEquality
import TauCeti.MeasureTheory.Integral.Lebesgue.Cumulative
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Reversed Hardy inequalities for `0 < p < 1`

For `0 < p < 1` Hardy's inequalities hold with the inequality sign reversed. For a real `ε` and
`f ≥ 0` on `(0, ∞)`:

* if `ε < 1 - 1/p`,
  `(1 - 1/p - ε)^(-p) ∫₀^∞ f^p x^(εp) dx ≤ ∫₀^∞ (∫₀ˣ f)^p x^(p(ε - 1)) dx`;
* if `ε > 1 - 1/p`,
  `(ε - 1 + 1/p)^(-p) ∫₀^∞ f^p x^(εp) dx ≤ ∫₀^∞ (∫ₓ^∞ f)^p x^(p(ε - 1)) dx`.

Both are strict when `0 < ∫₀^∞ f^p x^(εp) dx < ∞`, and neither constant can be raised. Since
`1 - 1/p < 0`, the unweighted case `ε = 0` falls under the second inequality: it concerns the tails
`∫ₓ^∞ f`, and its constant is `(p / (1 - p))^p`. For `p ≥ 1` the inequalities point the other way,
with the same constants (`TauCeti.hardy_rpow_weight_le`, `TauCeti.hardy_tail_rpow_weight_le`). At
`p = 1` both are equalities by Tonelli's theorem, so the non-strict forms include `p = 1` and the
strict ones do not.

## Main results

* `TauCeti.hardy_reverse_rpow_weight_le`, `TauCeti.hardy_reverse_rpow_weight_lt`,
  `TauCeti.hardy_reverse_rpow_weight_sharp`: the reversed inequality for the integrals `∫₀ˣ f`,
  its strict form, and the optimality of its constant.
* `TauCeti.hardy_reverse_tail_rpow_weight_le`, `TauCeti.hardy_reverse_tail_rpow_weight_lt`,
  `TauCeti.hardy_reverse_tail_rpow_weight_sharp`: the same for the tails `∫ₓ^∞ f`.
* `TauCeti.hardy_rpow_weight_one_eq`, `TauCeti.hardy_tail_rpow_weight_one_eq`: the equalities at
  `p = 1`, with no measurability hypothesis.
* `TauCeti.hardy_reverse_le`, `TauCeti.hardy_reverse_lt`, `TauCeti.hardy_reverse_sharp`: the
  unweighted case, with the constant `(p / (1 - p))^p`.

## Method

Put `a = ε + 1/p`, and let `S x` be the set `(0, x]` or `[x, ∞)` over which `f` is integrated.
Hölder's inequality for the exponents `p` and `1 - p` gives
`∫_{S x} f^p t^(-(1 - p) a) dt ≤ (∫_{S x} f)^p (∫_{S x} t^(-a) dt)^(1 - p)`,
a lower bound for `(∫_{S x} f)^p`. Integrating it against the power of `x` that the second factor
leaves, and exchanging the integrals, gives the inequality. Equality would make `f` a multiple of
`t ^ (-a)` on some `S x`, and then `∫_{S x} f^p t^(εp) dt` would be a positive multiple of
`∫_{S x} dt / t = ∞`. The optimality of the constants comes from the truncated powers
`TauCeti.exists_hardy_rpow_weight_eq` and `TauCeti.exists_hardy_tail_rpow_weight_eq`.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 337, p. 251, for the unweighted inequality.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TauCeti

/-! ### Hölder's inequality over the sections of a region -/

/-- Hölder's inequality `∫ f^p w^(1 - p) ≤ (∫ f)^p (∫ w)^(1 - p)` for `0 < p < 1` is strict unless
`f` is a multiple of `w`; that possibility is excluded by the infinite integral of `w^p v`. -/
private theorem lintegral_rpow_mul_rpow_one_sub_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f w v : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hw : AEMeasurable w μ) (hw0 : ∫⁻ a, w a ∂μ ≠ 0) (hw1 : ∫⁻ a, w a ∂μ ≠ ⊤)
    (hG0 : ∫⁻ a, f a ^ p * w a ^ (1 - p) ∂μ ≠ 0) (hG1 : ∫⁻ a, f a ^ p * w a ^ (1 - p) ∂μ ≠ ⊤)
    (hfv : ∫⁻ a, f a ^ p * v a ∂μ ≠ ⊤) (hwv : ∫⁻ a, w a ^ p * v a ∂μ = ⊤) :
    ∫⁻ a, f a ^ p * w a ^ (1 - p) ∂μ < (∫⁻ a, f a ∂μ) ^ p * (∫⁻ a, w a ∂μ) ^ (1 - p) := by
  have hq0 : 0 < 1 - p := sub_pos.2 hp1
  have hle := ENNReal.lintegral_mul_norm_pow_le hf hw hp0.le hq0.le (add_sub_cancel p 1)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hF0 : ∫⁻ a, f a ∂μ ≠ 0 := fun h ↦ hG0 <| by
    rw [heq, h, ENNReal.zero_rpow_of_pos hp0, zero_mul]
  have hWq : (∫⁻ a, w a ∂μ) ^ (1 - p) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hw0) hw1).ne'
  have hF1 : ∫⁻ a, f a ∂μ ≠ ⊤ := fun h ↦ hG1 <| by
    rw [heq, h, ENNReal.top_rpow_of_pos hp0, ENNReal.top_mul hWq]
  obtain ⟨c, hc, hfc⟩ :=
    (lintegral_rpow_mul_rpow_one_sub_eq_iff hf hw hp0 hp1 hF0 hF1 hw0 hw1).1 heq
  have hcp0 : (c : ℝ≥0∞) ^ p ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.coe_pos.2 hc) ENNReal.coe_ne_top).ne'
  refine hfv ?_
  calc ∫⁻ a, f a ^ p * v a ∂μ = ∫⁻ a, (c : ℝ≥0∞) ^ p * (w a ^ p * v a) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hfc] with a ha
        rw [ha, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_assoc]
    _ = ⊤ := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top), hwv,
          ENNReal.mul_top hcp0]

/-- The weight that Hölder's inequality against `t ^ (-a)` leaves in front of `(∫ f)^p`. -/
private theorem ofReal_rpow_mul_ofReal_rpow_mul_rpow {p a θ x : ℝ} (hp1 : p ≤ 1) (hθ : 0 < θ)
    (hx : 0 < x) :
    ENNReal.ofReal (θ ^ (1 - p)) * ENNReal.ofReal (x ^ (a - 2)) *
        ENNReal.ofReal (x ^ (1 - a) / θ) ^ (1 - p) = ENNReal.ofReal (x ^ (p * a - 1 - p)) := by
  have hxa : 0 ≤ x ^ (1 - a) := Real.rpow_nonneg hx.le _
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.2 hp1),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    Real.div_rpow hxa hθ.le, ← Real.rpow_mul hx.le]
  congr 1
  calc θ ^ (1 - p) * x ^ (a - 2) * (x ^ ((1 - a) * (1 - p)) / θ ^ (1 - p))
      = x ^ (a - 2) * x ^ ((1 - a) * (1 - p)) := by
        field_simp
    _ = x ^ (p * a - 1 - p) := by
        rw [← Real.rpow_add hx]
        ring_nf

/-- The data on which both reversed Hardy inequalities rest: a region of `(0, ∞)²` with sections
`S x` and `T t`, over which the powers used in Hölder's inequality have the integrals they have for
`S x = (0, x]`, `θ = 1 - a` and for `S x = [x, ∞)`, `θ = a - 1`. -/
private structure IsHardyRegion (S T : ℝ → Set ℝ) (a θ : ℝ) : Prop where
  pos : 0 < θ
  left_subset : ∀ x, 0 < x → S x ⊆ Ioi 0
  right_subset : ∀ t, 0 < t → T t ⊆ Ioi 0
  mem_iff : ∀ x t, 0 < x → 0 < t → (t ∈ S x ↔ x ∈ T t)
  measurableSet : MeasurableSet {z : ℝ × ℝ | z.2 ∈ S z.1}
  measurable_setLIntegral : ∀ g : ℝ → ℝ≥0∞, Measurable fun x ↦ ∫⁻ t in S x, g t
  left_rpow : ∀ x, 0 < x →
    ∫⁻ t in S x, ENNReal.ofReal (t ^ (-a)) = ENNReal.ofReal (x ^ (1 - a) / θ)
  right_rpow : ∀ t, 0 < t →
    ∫⁻ x in T t, ENNReal.ofReal (x ^ (a - 2)) = ENNReal.ofReal (t ^ (a - 1) / θ)
  left_inv : ∀ x, 0 < x → ∫⁻ t in S x, ENNReal.ofReal (t ^ (-1 : ℝ)) = ⊤

/-- The lower bound for `(∫_{S x} f)^p x^(p a - 1 - p)` given by Hölder's inequality. -/
private noncomputable def holderBound (S : ℝ → Set ℝ) (p a θ : ℝ) (f : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (θ ^ (1 - p)) * ENNReal.ofReal (x ^ (a - 2)) *
    ∫⁻ t in S x, f t ^ p * ENNReal.ofReal (t ^ (-a)) ^ (1 - p)

namespace IsHardyRegion

variable {S T : ℝ → Set ℝ} {p a θ : ℝ} {f : ℝ → ℝ≥0∞}

private theorem measurable_holderBound (h : IsHardyRegion S T a θ) :
    Measurable (holderBound S p a θ f) :=
  ((measurable_id.pow_const _).ennreal_ofReal.const_mul _).mul (h.measurable_setLIntegral _)

private theorem holderBound_le (h : IsHardyRegion S T a θ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) {x : ℝ} (hx : 0 < x) :
    holderBound S p a θ f x ≤
      (∫⁻ t in S x, f t) ^ p * ENNReal.ofReal (x ^ (p * a - 1 - p)) := by
  rw [holderBound, ← ofReal_rpow_mul_ofReal_rpow_mul_rpow hp1 h.pos hx, ← h.left_rpow x hx,
    mul_left_comm]
  gcongr
  exact ENNReal.lintegral_mul_norm_pow_le (hf.mono_set (h.left_subset x hx))
    (measurable_id.pow_const _).ennreal_ofReal.aemeasurable hp0.le (sub_nonneg.2 hp1)
    (add_sub_cancel p 1)

/-- Hölder's inequality is strict wherever its left-hand side is finite and nonzero: equality would
make `f` a multiple of `t ^ (-a)` on `S x`, over which `1 / t` is not integrable. -/
private theorem holderBound_lt (h : IsHardyRegion S T a θ) (hp0 : 0 < p) (hp1 : p < 1)
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hf1 : ∫⁻ t in Ioi 0, f t ^ p * ENNReal.ofReal (t ^ (p * a - 1)) ≠ ⊤) {x : ℝ} (hx : 0 < x)
    (h0 : holderBound S p a θ f x ≠ 0) (h1 : holderBound S p a θ f x ≠ ⊤) :
    holderBound S p a θ f x <
      (∫⁻ t in S x, f t) ^ p * ENNReal.ofReal (x ^ (p * a - 1 - p)) := by
  have hK0 : ENNReal.ofReal (θ ^ (1 - p)) * ENNReal.ofReal (x ^ (a - 2)) ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos h.pos _)).ne'
      (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hx _)).ne'
  have hθ := h.pos
  rw [holderBound] at h0 h1 ⊢
  rw [← ofReal_rpow_mul_ofReal_rpow_mul_rpow hp1.le h.pos hx, ← h.left_rpow x hx, mul_left_comm]
  refine ENNReal.mul_lt_mul_right hK0
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_
  refine lintegral_rpow_mul_rpow_one_sub_lt hp0 hp1 (hf.mono_set (h.left_subset x hx))
    (measurable_id.pow_const _).ennreal_ofReal.aemeasurable ?_ ?_ (right_ne_zero_of_mul h0)
    (fun htop ↦ h1 (by rw [htop, ENNReal.mul_top hK0]))
    (v := fun t ↦ ENNReal.ofReal (t ^ (p * a - 1)))
    (ne_top_of_le_ne_top hf1 (lintegral_mono_set (h.left_subset x hx))) ?_
  · rw [h.left_rpow x hx]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  · rw [h.left_rpow x hx]
    exact ENNReal.ofReal_ne_top
  · rw [← h.left_inv x hx]
    refine setLIntegral_congr_fun (h.measurableSet.preimage measurable_prodMk_left) fun t ht ↦ ?_
    have ht0 : 0 < t := h.left_subset x hx ht
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ← Real.rpow_mul ht0.le,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht0]
    ring_nf

/-- Tonelli's theorem over the region, in terms of its sections `S x` and `T t`. -/
private theorem setLIntegral_mul_setLIntegral (h : IsHardyRegion S T a θ) {g w : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (Ioi 0)))
    (hw : AEMeasurable w (volume.restrict (Ioi 0))) :
    ∫⁻ x in Ioi 0, w x * ∫⁻ t in S x, g t = ∫⁻ t in Ioi 0, g t * ∫⁻ x in T t, w x := by
  have hT (t : ℝ) (ht : 0 < t) : {x | t ∈ S x} ∩ Ioi 0 = T t := by
    ext x
    exact ⟨fun hx ↦ (h.mem_iff x t hx.2 ht).1 hx.1, fun hx ↦
      ⟨(h.mem_iff x t (h.right_subset t ht hx) ht).2 hx, h.right_subset t ht hx⟩⟩
  refine Eq.trans ?_ ((lintegral_mul_setLIntegral_eq (R := fun x t ↦ t ∈ S x) h.measurableSet
    hg hw).trans ?_)
  · refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    simp only [ofPred_mem_eq, Measure.restrict_restrict_of_subset (h.left_subset x hx)]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hm : MeasurableSet {x | t ∈ S x} := h.measurableSet.preimage measurable_prodMk_right
    rw [lintegral_indicator hm, Measure.restrict_restrict' measurableSet_Ioi, hT t ht,
      mul_comm]

/-- Integrating the lower bounds given by Hölder's inequality produces the constant `θ ^ (-p)`. -/
private theorem setLIntegral_holderBound (h : IsHardyRegion S T a θ) (hp1 : p ≤ 1)
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    ∫⁻ x in Ioi 0, holderBound S p a θ f x =
      ENNReal.ofReal (θ ^ (-p)) * ∫⁻ t in Ioi 0, f t ^ p * ENNReal.ofReal (t ^ (p * a - 1)) := by
  have hθ := h.pos
  simp_rw [holderBound, mul_assoc (ENNReal.ofReal (θ ^ (1 - p)))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    h.setLIntegral_mul_setLIntegral (w := fun x ↦ ENNReal.ofReal (x ^ (a - 2)))
      (g := fun t ↦ f t ^ p * ENNReal.ofReal (t ^ (-a)) ^ (1 - p)) (by fun_prop) (by fun_prop),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have hta : 0 ≤ t ^ (-a) := Real.rpow_nonneg ht.le _
  have key : θ ^ (1 - p) * ((t ^ (-a)) ^ (1 - p) * (t ^ (a - 1) / θ)) =
      θ ^ (-p) * t ^ (p * a - 1) := by
    rw [← Real.rpow_mul ht.le, sub_eq_neg_add 1 p, Real.rpow_add_one hθ.ne',
      show p * a - 1 = -a * (-p + 1) + (a - 1) by ring, Real.rpow_add ht]
    field_simp
  rw [h.right_rpow t ht, ENNReal.ofReal_rpow_of_nonneg hta (sub_nonneg.2 hp1)]
  calc _ = f t ^ p * (ENNReal.ofReal (θ ^ (1 - p)) *
        (ENNReal.ofReal ((t ^ (-a)) ^ (1 - p)) * ENNReal.ofReal (t ^ (a - 1) / θ))) := by ring
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), key,
        ENNReal.ofReal_mul (by positivity)]
      ring

private theorem hardy_le (h : IsHardyRegion S T a θ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    ENNReal.ofReal (θ ^ (-p)) * ∫⁻ t in Ioi 0, f t ^ p * ENNReal.ofReal (t ^ (p * a - 1)) ≤
      ∫⁻ x in Ioi 0, (∫⁻ t in S x, f t) ^ p * ENNReal.ofReal (x ^ (p * a - 1 - p)) := by
  rw [← h.setLIntegral_holderBound hp1 hf]
  exact setLIntegral_mono' measurableSet_Ioi fun x hx ↦ h.holderBound_le hp0 hp1 hf hx

private theorem hardy_lt (h : IsHardyRegion S T a θ) (hp0 : 0 < p) (hp1 : p < 1)
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hf0 : ∫⁻ t in Ioi 0, f t ^ p * ENNReal.ofReal (t ^ (p * a - 1)) ≠ 0)
    (hf1 : ∫⁻ t in Ioi 0, f t ^ p * ENNReal.ofReal (t ^ (p * a - 1)) ≠ ⊤) :
    ENNReal.ofReal (θ ^ (-p)) * ∫⁻ t in Ioi 0, f t ^ p * ENNReal.ofReal (t ^ (p * a - 1)) <
      ∫⁻ x in Ioi 0, (∫⁻ t in S x, f t) ^ p * ENNReal.ofReal (x ^ (p * a - 1 - p)) := by
  have hbound := h.setLIntegral_holderBound hp1.le hf
  have hfin : ∫⁻ x in Ioi 0, holderBound S p a θ f x ≠ ⊤ :=
    hbound ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf1
  rw [← hbound]
  refine lintegral_strict_mono_of_ae_le_of_frequently_ae_lt
    (((h.measurable_setLIntegral f).pow_const p).mul
      (measurable_id.pow_const _).ennreal_ofReal).aemeasurable hfin ?_ fun hae ↦ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact h.holderBound_le hp0 hp1.le hf hx
  · -- Otherwise the lower bounds vanish almost everywhere, and so does their integral.
    refine mul_ne_zero (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos h.pos _)).ne' hf0
      (hbound ▸ (lintegral_eq_zero_iff h.measurable_holderBound).2 ?_)
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioi,
      ae_lt_top h.measurable_holderBound hfin] with x hx hx0 hxtop
    by_contra hne
    exact hx (h.holderBound_lt hp0 hp1 hf hf1 hx0 hne hxtop.ne).ne

end IsHardyRegion

/-! ### The two regions -/

private theorem isHardyRegion_Ioc {a : ℝ} (ha : a < 1) :
    IsHardyRegion (Ioc 0) Ici a (1 - a) where
  pos := sub_pos.2 ha
  left_subset _ _ := Ioc_subset_Ioi_self
  right_subset _ ht := Ici_subset_Ioi.2 ht
  mem_iff _ _ _ ht := ⟨fun h ↦ h.2, fun h ↦ ⟨ht, h⟩⟩
  measurableSet := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst)
  measurable_setLIntegral g := (monotone_setLIntegral_Ioc g 0).measurable
  left_rpow x hx := by
    rw [lintegral_ofReal_rpow_Ioc (by linarith) hx.le]
    ring_nf
  right_rpow t ht := by
    rw [lintegral_ofReal_rpow_Ici_of_lt (by linarith) ht, neg_div, ← div_neg]
    ring_nf
  left_inv x hx := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, lintegral_ofReal_rpow_Ioo_eq_top le_rfl hx]

private theorem isHardyRegion_Ici {a : ℝ} (ha : 1 < a) :
    IsHardyRegion Ici (Ioc 0) a (a - 1) where
  pos := sub_pos.2 ha
  left_subset _ hx := Ici_subset_Ioi.2 hx
  right_subset _ _ := Ioc_subset_Ioi_self
  mem_iff _ _ hx _ := ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
  measurableSet := measurableSet_le measurable_fst measurable_snd
  measurable_setLIntegral _ :=
    Antitone.measurable fun _ _ h ↦ lintegral_mono_set (Ici_subset_Ici.2 h)
  left_rpow x hx := by
    rw [lintegral_ofReal_rpow_Ici_of_lt (by linarith) hx, neg_div, ← div_neg]
    ring_nf
  right_rpow t ht := by
    rw [lintegral_ofReal_rpow_Ioc (by linarith) ht.le]
    ring_nf
  left_inv x _ := by simpa only [Real.rpow_neg_one] using lintegral_Ici_ofReal_inv_eq_top x

/-- With `a = ε + 1/p`, the powers `x ^ (p a - 1)` and `x ^ (p a - 1 - p)` are the weights of the
Hardy inequalities. -/
private theorem weight_exponents {p : ℝ} (hp0 : 0 < p) (ε : ℝ) :
    p * (ε + p⁻¹) - 1 = ε * p ∧ p * (ε + p⁻¹) - 1 - p = p * (ε - 1) := by
  constructor <;> field_simp <;> ring

/-! ### Measurable minorants, for the equalities at `p = 1` -/

/-- Every `f : ℝ → ℝ≥0∞` has a measurable minorant with the same integral over every set and the
same integral over `(0, ∞)` against a power weight. -/
private theorem exists_measurable_le_setLIntegral_eq_and_mul_rpow (f : ℝ → ℝ≥0∞) (ε : ℝ) :
    ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ s, ∫⁻ x in s, g x = ∫⁻ x in s, f x) ∧
      ∫⁻ x in Ioi 0, g x * ENNReal.ofReal (x ^ ε) =
        ∫⁻ x in Ioi 0, f x * ENNReal.ofReal (x ^ ε) := by
  have hw (h : ℝ → ℝ≥0∞) := lintegral_withDensity_eq_lintegral_mul_non_measurable
    (volume.restrict (Ioi 0)) (f := fun x ↦ ENNReal.ofReal (x ^ ε)) (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) h
  simp only [Pi.mul_apply, mul_comm (ENNReal.ofReal _)] at hw
  -- The maximum of a minorant for the first property and one for the second has both.
  obtain ⟨g₁, hg₁, hg₁f, h₁⟩ := exists_measurable_le_forall_setLIntegral_eq volume f
  obtain ⟨g₂, hg₂, hg₂f, h₂⟩ := exists_measurable_le_lintegral_eq
    (μ := (volume.restrict (Ioi 0)).withDensity fun x ↦ ENNReal.ofReal (x ^ ε)) f
  rw [hw, hw] at h₂
  have hle : g₁ ⊔ g₂ ≤ f := sup_le hg₁f hg₂f
  refine ⟨g₁ ⊔ g₂, hg₁.sup hg₂, fun s ↦ (lintegral_mono hle).antisymm ?_, le_antisymm ?_ ?_⟩
  · exact (h₁ s).trans_le (lintegral_mono (le_sup_left : g₁ ≤ g₁ ⊔ g₂))
  · gcongr with x
    exact hle x
  · rw [h₂]
    gcongr with x
    exact (le_sup_right : g₂ ≤ g₁ ⊔ g₂) x

/-! ### The reversed inequalities -/

/-- **Hardy's inequality with a power weight, reversed.** For `0 < p ≤ 1`, `ε < 1 - 1/p` and an
almost everywhere measurable `f ≥ 0` on `(0, ∞)`,
`(1 - 1/p - ε)^(-p) ∫₀^∞ f^p x^(εp) dx ≤ ∫₀^∞ (∫₀ˣ f)^p x^(p(ε - 1)) dx`. For `p ≥ 1` the
inequality points the other way (`TauCeti.hardy_rpow_weight_le`). -/
theorem hardy_reverse_rpow_weight_le {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : ε < 1 - p⁻¹)
    {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    ENNReal.ofReal ((1 - p⁻¹ - ε) ^ (-p)) *
        ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) ≤
      ∫⁻ x in Ioi 0, (∫⁻ t in Ioc 0 x, f t) ^ p * ENNReal.ofReal (x ^ (p * (ε - 1))) := by
  obtain ⟨h1, h2⟩ := weight_exponents hp0 ε
  rw [← h1, ← h2, show 1 - p⁻¹ - ε = 1 - (ε + p⁻¹) by ring]
  exact (isHardyRegion_Ioc (by linarith)).hardy_le hp0 hp1 hf

/-- **Hardy's inequality with a power weight is an equality at `p = 1`**: for `ε < 0` and every
`f ≥ 0` on `(0, ∞)`, measurable or not,
`∫₀^∞ (∫₀ˣ f) x^(ε - 1) dx = (-ε)⁻¹ ∫₀^∞ f x^ε dx`. -/
theorem hardy_rpow_weight_one_eq {ε : ℝ} (hε : ε < 0) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi 0, (∫⁻ t in Ioc 0 x, f t) * ENNReal.ofReal (x ^ (ε - 1)) =
      ENNReal.ofReal (-ε)⁻¹ * ∫⁻ x in Ioi 0, f x * ENNReal.ofReal (x ^ ε) := by
  have hε' : ε < 1 - (1 : ℝ)⁻¹ := by simpa using hε
  obtain ⟨g, hg, hgf, hgw⟩ := exists_measurable_le_setLIntegral_eq_and_mul_rpow f ε
  simpa [Real.rpow_neg_one, hgf, hgw] using
    (hardy_rpow_weight_le le_rfl hε' hg.aemeasurable).antisymm
      (hardy_reverse_rpow_weight_le one_pos le_rfl hε' hg.aemeasurable)

/-- **The reversed Hardy inequality with a power weight is strict** for `0 < p < 1`, `ε < 1 - 1/p`
and `f ≥ 0` with `0 < ∫₀^∞ f^p x^(εp) dx < ∞`: the strict form of
`TauCeti.hardy_reverse_rpow_weight_le`. At `p = 1` equality always holds. -/
theorem hardy_reverse_rpow_weight_lt {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hε : ε < 1 - p⁻¹)
    {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hf0 : ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) ≠ 0)
    (hf1 : ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) ≠ ⊤) :
    ENNReal.ofReal ((1 - p⁻¹ - ε) ^ (-p)) *
        ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) <
      ∫⁻ x in Ioi 0, (∫⁻ t in Ioc 0 x, f t) ^ p * ENNReal.ofReal (x ^ (p * (ε - 1))) := by
  obtain ⟨h1, h2⟩ := weight_exponents hp0 ε
  rw [← h1] at hf0 hf1 ⊢
  rw [← h2, show 1 - p⁻¹ - ε = 1 - (ε + p⁻¹) by ring]
  exact (isHardyRegion_Ioc (by linarith)).hardy_lt hp0 hp1 hf hf0 hf1

/-- **The constant of the reversed Hardy inequality with a power weight cannot be raised**: for
`p > 0`, `ε < 1 - 1/p` and every `c > (1 - 1/p - ε)^(-p)` there is a measurable `f` with
`∫₀^∞ f^p x^(εp) dx < ∞` and
`∫₀^∞ (∫₀ˣ f)^p x^(p(ε - 1)) dx < c ∫₀^∞ f^p x^(εp) dx`.
For `p ≤ 1`, together with `TauCeti.hardy_reverse_rpow_weight_le`, the constant is best
possible. -/
theorem hardy_reverse_rpow_weight_sharp {p ε : ℝ} (hp : 0 < p) (hε : ε < 1 - p⁻¹) {c : ℝ≥0∞}
    (hc : ENNReal.ofReal ((1 - p⁻¹ - ε) ^ (-p)) < c) :
    ∃ f : ℝ → ℝ≥0∞, Measurable f ∧
      ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) ≠ ⊤ ∧
      ∫⁻ x in Ioi 0, (∫⁻ t in Ioc 0 x, f t) ^ p * ENNReal.ofReal (x ^ (p * (ε - 1))) <
        c * ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) := by
  obtain ⟨δ, hcδ, hδ⟩ := (((tendsto_ofReal_add_rpow_one_sub_div (by linarith) p).eventually
    (eventually_lt_nhds hc)).and self_mem_nhdsWithin).exists
  obtain ⟨f, hf, h0, h1, hfeq⟩ := exists_hardy_rpow_weight_eq hp hε hδ
  exact ⟨f, hf, h1, hfeq ▸ ENNReal.mul_lt_mul_left h0 h1 hcδ⟩

/-- **The tail form of Hardy's inequality with a power weight, reversed.** For `0 < p ≤ 1`,
`ε > 1 - 1/p` and an almost everywhere measurable `f ≥ 0` on `(0, ∞)`,
`(ε - 1 + 1/p)^(-p) ∫₀^∞ f^p x^(εp) dx ≤ ∫₀^∞ (∫ₓ^∞ f)^p x^(p(ε - 1)) dx`. For `p ≥ 1` the
inequality points the other way (`TauCeti.hardy_tail_rpow_weight_le`). -/
theorem hardy_reverse_tail_rpow_weight_le {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 1 - p⁻¹ < ε)
    {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    ENNReal.ofReal ((ε - 1 + p⁻¹) ^ (-p)) *
        ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) ≤
      ∫⁻ x in Ioi 0, (∫⁻ t in Ici x, f t) ^ p * ENNReal.ofReal (x ^ (p * (ε - 1))) := by
  obtain ⟨h1, h2⟩ := weight_exponents hp0 ε
  rw [← h1, ← h2, show ε - 1 + p⁻¹ = ε + p⁻¹ - 1 by ring]
  exact (isHardyRegion_Ici (by linarith)).hardy_le hp0 hp1 hf

/-- **The tail form of Hardy's inequality with a power weight is an equality at `p = 1`**: for
`ε > 0` and every `f ≥ 0` on `(0, ∞)`, measurable or not,
`∫₀^∞ (∫ₓ^∞ f) x^(ε - 1) dx = ε⁻¹ ∫₀^∞ f x^ε dx`. -/
theorem hardy_tail_rpow_weight_one_eq {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi 0, (∫⁻ t in Ici x, f t) * ENNReal.ofReal (x ^ (ε - 1)) =
      ENNReal.ofReal ε⁻¹ * ∫⁻ x in Ioi 0, f x * ENNReal.ofReal (x ^ ε) := by
  have hε' : 1 - (1 : ℝ)⁻¹ < ε := by simpa using hε
  obtain ⟨g, hg, hgf, hgw⟩ := exists_measurable_le_setLIntegral_eq_and_mul_rpow f ε
  simpa [Real.rpow_neg_one, hgf, hgw] using
    (hardy_tail_rpow_weight_le le_rfl hε' hg.aemeasurable).antisymm
      (hardy_reverse_tail_rpow_weight_le one_pos le_rfl hε' hg.aemeasurable)

/-- **The tail form of the reversed Hardy inequality with a power weight is strict** for
`0 < p < 1`, `ε > 1 - 1/p` and `f ≥ 0` with `0 < ∫₀^∞ f^p x^(εp) dx < ∞`: the strict form of
`TauCeti.hardy_reverse_tail_rpow_weight_le`. At `p = 1` equality always holds. -/
theorem hardy_reverse_tail_rpow_weight_lt {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hε : 1 - p⁻¹ < ε)
    {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hf0 : ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) ≠ 0)
    (hf1 : ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) ≠ ⊤) :
    ENNReal.ofReal ((ε - 1 + p⁻¹) ^ (-p)) *
        ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) <
      ∫⁻ x in Ioi 0, (∫⁻ t in Ici x, f t) ^ p * ENNReal.ofReal (x ^ (p * (ε - 1))) := by
  obtain ⟨h1, h2⟩ := weight_exponents hp0 ε
  rw [← h1] at hf0 hf1 ⊢
  rw [← h2, show ε - 1 + p⁻¹ = ε + p⁻¹ - 1 by ring]
  exact (isHardyRegion_Ici (by linarith)).hardy_lt hp0 hp1 hf hf0 hf1

/-- **The constant of the tail form of the reversed Hardy inequality with a power weight cannot be
raised**: for `p > 0`, `ε > 1 - 1/p` and every `c > (ε - 1 + 1/p)^(-p)` there is a measurable `f`
with `∫₀^∞ f^p x^(εp) dx < ∞` and
`∫₀^∞ (∫ₓ^∞ f)^p x^(p(ε - 1)) dx < c ∫₀^∞ f^p x^(εp) dx`.
For `p ≤ 1`, together with `TauCeti.hardy_reverse_tail_rpow_weight_le`, the constant is best
possible. -/
theorem hardy_reverse_tail_rpow_weight_sharp {p ε : ℝ} (hp : 0 < p) (hε : 1 - p⁻¹ < ε) {c : ℝ≥0∞}
    (hc : ENNReal.ofReal ((ε - 1 + p⁻¹) ^ (-p)) < c) :
    ∃ f : ℝ → ℝ≥0∞, Measurable f ∧
      ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) ≠ ⊤ ∧
      ∫⁻ x in Ioi 0, (∫⁻ t in Ici x, f t) ^ p * ENNReal.ofReal (x ^ (p * (ε - 1))) <
        c * ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) := by
  obtain ⟨δ, hcδ, hδ⟩ := (((tendsto_ofReal_add_rpow_one_sub_div (by linarith) p).eventually
    (eventually_lt_nhds hc)).and self_mem_nhdsWithin).exists
  obtain ⟨f, hf, h0, h1, hfeq⟩ := exists_hardy_tail_rpow_weight_eq hp hε hδ
  exact ⟨f, hf, h1, hfeq ▸ ENNReal.mul_lt_mul_left h0 h1 hcδ⟩

/-- The two forms of the constant in the reversed Hardy inequality. -/
private theorem zero_sub_one_add_inv_rpow_neg {p : ℝ} (hp0 : 0 < p) :
    (0 - 1 + p⁻¹) ^ (-p) = (p / (1 - p)) ^ p := by
  rw [Real.rpow_neg_eq_inv_rpow, show 0 - 1 + p⁻¹ = (1 - p) / p by field_simp; ring, inv_div]

/-- The unweighted left-hand side is the case `ε = 0` of the weighted one. -/
private theorem setLIntegral_Ioi_div_rpow_eq (p : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi 0, ((∫⁻ t in Ioi x, f t) / ENNReal.ofReal x) ^ p =
      ∫⁻ x in Ioi 0, (∫⁻ t in Ici x, f t) ^ p * ENNReal.ofReal (x ^ (p * (0 - 1))) := by
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [ENNReal.div_ofReal_rpow_of_pos hx, setLIntegral_congr Ioi_ae_eq_Ici, zero_sub, mul_neg_one]

/-- **The reversed Hardy inequality** (Hardy–Littlewood–Pólya, Theorem 337): for `0 < p < 1` and
an almost everywhere measurable `f ≥ 0` on `(0, ∞)`,
`(p / (1 - p))^p ∫₀^∞ f^p dx ≤ ∫₀^∞ ((∫ₓ^∞ f) / x)^p dx`. This is the case `ε = 0` of
`TauCeti.hardy_reverse_tail_rpow_weight_le`. -/
theorem hardy_reverse_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    ENNReal.ofReal ((p / (1 - p)) ^ p) * ∫⁻ x in Ioi 0, f x ^ p ≤
      ∫⁻ x in Ioi 0, ((∫⁻ t in Ioi x, f t) / ENNReal.ofReal x) ^ p := by
  have h := hardy_reverse_tail_rpow_weight_le (ε := 0) hp0 hp1.le
    (by linarith [(one_lt_inv₀ hp0).2 hp1]) hf
  simpa only [zero_sub_one_add_inv_rpow_neg hp0, setLIntegral_Ioi_div_rpow_eq, zero_mul,
    Real.rpow_zero, ENNReal.ofReal_one, mul_one] using h

/-- **The reversed Hardy inequality is strict** (Hardy–Littlewood–Pólya, Theorem 337): for
`0 < p < 1` and `f ≥ 0` with `0 < ∫₀^∞ f^p dx < ∞`,
`(p / (1 - p))^p ∫₀^∞ f^p dx < ∫₀^∞ ((∫ₓ^∞ f) / x)^p dx`. This is the case `ε = 0` of
`TauCeti.hardy_reverse_tail_rpow_weight_lt`. -/
theorem hardy_reverse_lt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hf0 : ∫⁻ x in Ioi 0, f x ^ p ≠ 0) (hf1 : ∫⁻ x in Ioi 0, f x ^ p ≠ ⊤) :
    ENNReal.ofReal ((p / (1 - p)) ^ p) * ∫⁻ x in Ioi 0, f x ^ p <
      ∫⁻ x in Ioi 0, ((∫⁻ t in Ioi x, f t) / ENNReal.ofReal x) ^ p := by
  have h := hardy_reverse_tail_rpow_weight_lt (ε := 0) hp0 hp1
    (by linarith [(one_lt_inv₀ hp0).2 hp1]) hf
  simp only [zero_sub_one_add_inv_rpow_neg hp0, zero_mul, Real.rpow_zero, ENNReal.ofReal_one,
    mul_one] at h
  exact (h hf0 hf1).trans_eq (setLIntegral_Ioi_div_rpow_eq p f).symm

/-- **The constant of the reversed Hardy inequality cannot be raised**: for `0 < p < 1` and every
`c > (p / (1 - p))^p` there is a measurable `f` with `∫₀^∞ f^p dx < ∞` and
`∫₀^∞ ((∫ₓ^∞ f) / x)^p dx < c ∫₀^∞ f^p dx`. Together with `TauCeti.hardy_reverse_le`,
`(p / (1 - p))^p` is the best constant. This is the case `ε = 0` of
`TauCeti.hardy_reverse_tail_rpow_weight_sharp`. -/
theorem hardy_reverse_sharp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {c : ℝ≥0∞}
    (hc : ENNReal.ofReal ((p / (1 - p)) ^ p) < c) :
    ∃ f : ℝ → ℝ≥0∞, Measurable f ∧ ∫⁻ x in Ioi 0, f x ^ p ≠ ⊤ ∧
      ∫⁻ x in Ioi 0, ((∫⁻ t in Ioi x, f t) / ENNReal.ofReal x) ^ p <
        c * ∫⁻ x in Ioi 0, f x ^ p := by
  obtain ⟨f, hf, hfin, hlt⟩ := hardy_reverse_tail_rpow_weight_sharp (ε := 0) hp0
    (by linarith [(one_lt_inv₀ hp0).2 hp1]) (by rwa [zero_sub_one_add_inv_rpow_neg hp0])
  simp only [zero_mul, Real.rpow_zero, ENNReal.ofReal_one, mul_one] at hfin hlt
  exact ⟨f, hf, hfin, (setLIntegral_Ioi_div_rpow_eq p f).trans_lt hlt⟩

end TauCeti
