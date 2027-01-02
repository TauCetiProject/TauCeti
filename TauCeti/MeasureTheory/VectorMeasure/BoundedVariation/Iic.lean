/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation.Gaps
public import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.VectorMeasure.Variation.Basic
import TauCeti.Topology.Order.Cadlag

/-!
# The Stieltjes measure of a function up to a point

Let `ι` be a linear order with a bottom element `⊥`, for instance `ℕ` or `ℝ≥0`, and let `f : ι → F`
be a right-continuous function of locally bounded variation with values in a Banach space. The
Stieltjes measure `df` is in general not a vector measure on `ι`, since its variation may be
infinite: think of `f = id` on `ℝ≥0`. This file defines the measure `df` up to `t` as the vector
measure `TauCeti.stieltjesMeasureIic f t`, the Stieltjes vector measure of `f` stopped at `t`. It
has finite variation, and it is carried by `(⊥, t]`.

The index need not be densely ordered. On `ℕ` the measure up to `n` gives mass `f k - f (k - 1)` to
each `k` in `(0, n]`, so that discrete and continuous time are treated together.

For a right-continuous `f` this is the finite-horizon measure `BoundedVariationOn.vectorMeasureIcc`
of `f` on `[⊥, t]` (`BoundedVariationOn.stieltjesMeasureIic_eq_vectorMeasureIcc`). The latter takes
a proof of bounded variation as an argument, while `stieltjesMeasureIic f t` is defined for every
function `f`.

## Main definitions

* `TauCeti.stieltjesMeasureIic f t`: the Stieltjes vector measure of `s ↦ f (min s t)`, and `0` if
  that function does not have bounded variation.

## Main results

* `BoundedVariationOn.stieltjesMeasureIic_eq_vectorMeasureIcc`: the measure up to `t` is the
  finite-horizon Stieltjes measure on `[⊥, t]`.
* `LocallyBoundedVariationOn.stieltjesMeasureIic_Ioc`: the mass of `(a, b]` is
  `f (min b t) - f (min a t)`. There is no mass at `⊥`
  (`LocallyBoundedVariationOn.stieltjesMeasureIic_singleton_bot`).
* `LocallyBoundedVariationOn.restrict_Iic_stieltjesMeasureIic_of_le`: for `s ≤ t`, the measure up
  to `t` restricted to `Iic s` is the measure up to `s`.
* `TauCeti.stieltjesMeasureIic_comp_min`: the measure up to `t` of `f` stopped at `a` is the measure
  of `f` up to `min t a`.
* `LocallyBoundedVariationOn.variation_stieltjesMeasureIic_Ioc` and
  `LocallyBoundedVariationOn.variation_stieltjesMeasureIic_univ`: the variation of the measure on
  `(a, b]` is the variation of `f` on `[min a t, min b t]`, and its total variation is the variation
  of `f` on `Iic t`.
* `LocallyBoundedVariationOn.stieltjesMeasureIic_add`, `TauCeti.stieltjesMeasureIic_neg`,
  `TauCeti.stieltjesMeasureIic_const_smul`, `TauCeti.stieltjesMeasureIic_add_const`,
  `TauCeti.stieltjesMeasureIic_const`: linearity in `f`.
* `BoundedVariationOn.stieltjesMeasureIic_continuousLinearMap_comp`: composing `f` with a
  continuous linear map pushes forward the values of the measure.
* `Monotone.stieltjesMeasureIic_eq_toSignedMeasure`: for a nondecreasing real function, the measure
  up to `t` is the restriction to `Iic t` of the positive Stieltjes measure.
* `TauCeti.stieltjesMeasureIic_nat_singleton`: the masses of the points of `ℕ`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §2 and §15.1.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter III, §4.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/FiniteVariation/StieltjesIntegral.lean` by Rémy Degenne, declaration
`stieltjesMeasureIic` and the lemmas about it, except those on jumps and on continuous linear maps.
The results on linearity, on `Ioi t` and on `Iic t` are proved here without assuming that `f` is
right-continuous.
-/

public section

open Filter Function MeasureTheory MeasureTheory.VectorMeasure Set TauCeti
open scoped ENNReal Topology

variable {ι F : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι]
  [NormedAddCommGroup F] [CompleteSpace F] {f g : ι → F} {s t a b : ι}

namespace TauCeti

open scoped Classical in
/-- The Stieltjes vector measure of `f` up to `t`. It is the Stieltjes vector measure of the
function `s ↦ f (min s t)`, that is of `f` stopped at `t`, and it is `0` if that function does not
have bounded variation. For a right-continuous function of locally bounded variation it gives mass
`f (min b t) - f (min a t)` to `(a, b]`, see
`LocallyBoundedVariationOn.stieltjesMeasureIic_Ioc`. -/
noncomputable def stieltjesMeasureIic (f : ι → F) (t : ι) : VectorMeasure ι F :=
  if h : BoundedVariationOn (fun s ↦ f (min s t)) univ then h.stieltjesMeasure else 0

/-- The measure of `f` up to `t` is the Stieltjes vector measure of `f` stopped at `t` when the
latter has bounded variation. -/
theorem stieltjesMeasureIic_of_boundedVariationOn
    (h : BoundedVariationOn (fun s ↦ f (min s t)) univ) :
    stieltjesMeasureIic f t = h.stieltjesMeasure :=
  dite_eq_left h

/-- The measure of `f` up to `t` is zero when `f` stopped at `t` does not have bounded
variation. -/
theorem stieltjesMeasureIic_of_not_boundedVariationOn
    (h : ¬ BoundedVariationOn (fun s ↦ f (min s t)) univ) :
    stieltjesMeasureIic f t = 0 :=
  dite_eq_right h

/-- The Stieltjes vector measure of a function up to `t` has finite variation. -/
instance isFiniteMeasure_variation_stieltjesMeasureIic :
    IsFiniteMeasure (stieltjesMeasureIic f t).variation := by
  by_cases h : BoundedVariationOn (fun s ↦ f (min s t)) univ
  · rw [stieltjesMeasureIic_of_boundedVariationOn h]
    infer_instance
  · rw [stieltjesMeasureIic_of_not_boundedVariationOn h, variation_zero]
    infer_instance

/-- The measure up to `t` only depends on the values of the function on `Iic t`. -/
theorem stieltjesMeasureIic_congr (h : EqOn f g (Iic t)) :
    stieltjesMeasureIic f t = stieltjesMeasureIic g t := by
  have h' : (fun s ↦ f (min s t)) = fun s ↦ g (min s t) := funext fun s ↦ h (min_le_right s t)
  unfold stieltjesMeasureIic
  rw [h']

/-- The measure up to `t` of `f` stopped at `a` is the measure of `f` up to `min t a`. -/
theorem stieltjesMeasureIic_comp_min (f : ι → F) (a t : ι) :
    stieltjesMeasureIic (fun s ↦ f (min s a)) t = stieltjesMeasureIic f (min t a) := by
  have h : (fun s ↦ f (min (min s t) a)) = fun s ↦ f (min s (min t a)) := by simp only [min_assoc]
  unfold stieltjesMeasureIic
  rw [h]

/-- The Stieltjes vector measure of `f` up to `t` is carried by `Iic t`. -/
@[simp]
theorem restrict_Iic_stieltjesMeasureIic (f : ι → F) (t : ι) :
    (stieltjesMeasureIic f t).restrict (Iic t) = stieltjesMeasureIic f t := by
  by_cases h : BoundedVariationOn (fun s ↦ f (min s t)) univ
  swap
  · rw [stieltjesMeasureIic_of_not_boundedVariationOn h, restrict_zero]
  rw [stieltjesMeasureIic_of_boundedVariationOn h]
  -- the stopped function is constant from `t` on
  have h_rightLim {x : ι} (hx : t ≤ x) : (fun s ↦ f (min s t)).rightLim x = f t := by
    refine (ContinuousWithinAt.rightLim_eq ?_).trans (by rw [min_eq_right hx])
    exact continuousWithinAt_const.congr (fun y hy ↦ by rw [min_eq_right (hx.trans hy)])
      (by rw [min_eq_right hx])
  refine ext_of_Ioc (fun a b hab ↦ ?_) ?_
  · rw [restrict_apply _ measurableSet_Iic measurableSet_Ioc, Ioc_inter_Iic,
      h.stieltjesMeasure_Ioc hab]
    rcases le_total a t with hat | hta
    · rw [h.stieltjesMeasure_Ioc (le_min hab hat)]
      rcases le_total b t with hbt | htb
      · rw [min_eq_left hbt]
      · rw [min_eq_right htb, h_rightLim htb, h_rightLim le_rfl]
    · rw [Ioc_eq_empty_of_le ((min_le_right b t).trans hta), VectorMeasure.empty,
        h_rightLim hta, h_rightLim (hta.trans hab), sub_self]
  · rw [restrict_apply _ measurableSet_Iic measurableSet_botSet,
      inter_eq_left.2 (show botSet ⊆ Iic t from fun x hx ↦ hx t)]

/-- The variation of the Stieltjes vector measure of `f` up to `t` vanishes on `Ioi t`. -/
@[simp]
theorem variation_stieltjesMeasureIic_Ioi (f : ι → F) (t : ι) :
    (stieltjesMeasureIic f t).variation (Ioi t) = 0 := by
  rw [← compl_Iic]
  exact (restrict_eq_self_iff_variation_compl_eq_zero measurableSet_Iic).1
    (restrict_Iic_stieltjesMeasureIic f t)

/-! ### Linearity in the function -/

/-- The Stieltjes vector measure of a constant function is zero. -/
@[simp]
theorem stieltjesMeasureIic_const (c : F) (t : ι) : stieltjesMeasureIic (fun _ ↦ c) t = 0 := by
  by_cases h : BoundedVariationOn (fun _ : ι ↦ c) univ
  · exact (stieltjesMeasureIic_of_boundedVariationOn h).trans h.stieltjesMeasure_const
  · exact stieltjesMeasureIic_of_not_boundedVariationOn h

/-- The Stieltjes vector measure of `f` up to the bottom element is zero. -/
@[simp]
theorem stieltjesMeasureIic_bot [OrderBot ι] (f : ι → F) : stieltjesMeasureIic f ⊥ = 0 :=
  (stieltjesMeasureIic_congr fun _ hs ↦ congrArg f (le_bot_iff.1 hs)).trans
    (stieltjesMeasureIic_const (f ⊥) ⊥)

/-- The Stieltjes vector measure of the zero function is zero. -/
@[simp]
theorem stieltjesMeasureIic_zero (t : ι) : stieltjesMeasureIic (0 : ι → F) t = 0 :=
  stieltjesMeasureIic_const 0 t

/-- The Stieltjes vector measure of a scalar multiple of `f` is the multiple of that of `f`. -/
@[simp]
theorem stieltjesMeasureIic_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] (c : 𝕜)
    (f : ι → F) (t : ι) : stieltjesMeasureIic (c • f) t = c • stieltjesMeasureIic f t := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, zero_smul, stieltjesMeasureIic_zero]
  by_cases hf : BoundedVariationOn (fun s ↦ f (min s t)) univ
  · have hcf : BoundedVariationOn (c • fun s ↦ f (min s t)) univ :=
      (lipschitzWith_smul c).comp_boundedVariationOn hf
    rw [stieltjesMeasureIic_of_boundedVariationOn hf, ← hf.stieltjesMeasure_const_smul hcf]
    exact stieltjesMeasureIic_of_boundedVariationOn hcf
  · rw [stieltjesMeasureIic_of_not_boundedVariationOn hf, smul_zero]
    refine stieltjesMeasureIic_of_not_boundedVariationOn fun hcf ↦ hf ?_
    simpa [Function.comp_def, hc] using (lipschitzWith_smul c⁻¹).comp_boundedVariationOn hcf

/-- The Stieltjes vector measure of `-f` is the opposite of that of `f`. -/
@[simp]
theorem stieltjesMeasureIic_neg (f : ι → F) (t : ι) :
    stieltjesMeasureIic (-f) t = -stieltjesMeasureIic f t := by
  by_cases hf : BoundedVariationOn (fun s ↦ f (min s t)) univ
  · rw [stieltjesMeasureIic_of_boundedVariationOn hf, ← hf.stieltjesMeasure_neg]
    exact stieltjesMeasureIic_of_boundedVariationOn hf.neg
  · rw [stieltjesMeasureIic_of_not_boundedVariationOn hf, neg_zero]
    refine stieltjesMeasureIic_of_not_boundedVariationOn fun h ↦ hf ?_
    simpa [Pi.neg_def] using h.neg

/-- Adding a constant to a function does not change its Stieltjes vector measure. -/
@[simp]
theorem stieltjesMeasureIic_add_const (f : ι → F) (c : F) (t : ι) :
    stieltjesMeasureIic (fun s ↦ f s + c) t = stieltjesMeasureIic f t := by
  have hc : BoundedVariationOn (fun _ : ι ↦ c) univ := by simp [BoundedVariationOn]
  by_cases hf : BoundedVariationOn (fun s ↦ f (min s t)) univ
  · rw [stieltjesMeasureIic_of_boundedVariationOn hf,
      ← add_zero hf.stieltjesMeasure, ← hc.stieltjesMeasure_const, ← hf.stieltjesMeasure_add hc]
    exact stieltjesMeasureIic_of_boundedVariationOn (hf.add hc)
  · rw [stieltjesMeasureIic_of_not_boundedVariationOn hf]
    refine stieltjesMeasureIic_of_not_boundedVariationOn fun h ↦ hf ?_
    simpa [Pi.sub_def] using h.sub hc

end TauCeti

/-- If `f` has bounded variation on `[⊥, t]` and is right-continuous at `⊥`, then its Stieltjes
vector measure up to `t` is its finite-horizon Stieltjes vector measure on `[⊥, t]`. -/
theorem BoundedVariationOn.stieltjesMeasureIic_eq_vectorMeasureIcc [OrderBot ι]
    (hf : BoundedVariationOn f (Icc ⊥ t)) (hf_bot : ContinuousWithinAt f (Icc ⊥ t) ⊥) :
    stieltjesMeasureIic f t = hf.vectorMeasureIcc bot_le := by
  have h : IccExtend bot_le (f ∘ Subtype.val : Icc ⊥ t → F) = fun s ↦ f (min s t) :=
    funext fun s ↦ by simp [IccExtend_apply, min_comm]
  have h_bv := (boundedVariationOn_IccExtend_iff bot_le).2 hf
  rw [hf.vectorMeasureIcc_eq_stieltjesMeasure_IccExtend bot_le hf_bot,
    stieltjesMeasureIic_of_boundedVariationOn (h ▸ h_bv)]
  simp only [h]

/-- The Stieltjes vector measure of `L ∘ f` up to `t`, for a continuous linear map `L`, is the
image by `L` of that of `f`, when `f` stopped at `t` has bounded variation. No right continuity is
needed. -/
theorem BoundedVariationOn.stieltjesMeasureIic_continuousLinearMap_comp {𝕜 F' : Type*}
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    [CompleteSpace F']
    (hf : BoundedVariationOn (fun s ↦ f (min s t)) univ) (L : F →L[𝕜] F') :
    stieltjesMeasureIic (fun s ↦ L (f s)) t = mapRangeL L (stieltjesMeasureIic f t) := by
  have hLf : BoundedVariationOn (fun s ↦ L (f (min s t))) univ :=
    L.lipschitzWith.comp_boundedVariationOn hf
  rw [stieltjesMeasureIic_of_boundedVariationOn hf,
    stieltjesMeasureIic_of_boundedVariationOn (f := fun s ↦ L (f s)) hLf,
    mapRangeL_eq_mapRange]
  exact hf.stieltjesMeasure_addMonoidHom_comp (L : F →+ F') L.continuous hLf

namespace LocallyBoundedVariationOn

section OrderBot

variable [OrderBot ι]

private lemma stieltjesMeasureIic_eq_vectorMeasureIcc (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) (t : ι) :
    stieltjesMeasureIic f t = BoundedVariationOn.vectorMeasureIcc (f := f) (a := ⊥) (b := t)
      (by simpa using hf ⊥ t (mem_univ _) (mem_univ _)) bot_le :=
  BoundedVariationOn.stieltjesMeasureIic_eq_vectorMeasureIcc _
    ((isRightContinuous_iff_continuousWithinAt_Ici.1 hf_rc ⊥).mono Icc_subset_Ici_self)

/-- The Stieltjes vector measure up to `t` of a function `f` of locally bounded variation is the
Stieltjes vector measure of `f` stopped at `t`. -/
theorem stieltjesMeasureIic_eq (hf : LocallyBoundedVariationOn f univ) (t : ι) :
    stieltjesMeasureIic f t = (hf.boundedVariationOn_comp_min t).stieltjesMeasure :=
  stieltjesMeasureIic_of_boundedVariationOn _

/-- The Stieltjes vector measure is additive in the function. -/
theorem stieltjesMeasureIic_add (hf : LocallyBoundedVariationOn f univ)
    (hg : LocallyBoundedVariationOn g univ) (t : ι) :
    stieltjesMeasureIic (f + g) t = stieltjesMeasureIic f t + stieltjesMeasureIic g t := by
  rw [hf.stieltjesMeasureIic_eq, hg.stieltjesMeasureIic_eq,
    ← BoundedVariationOn.stieltjesMeasure_add]
  exact stieltjesMeasureIic_of_boundedVariationOn _

/-- The Stieltjes vector measure of a difference is the difference of the measures. -/
theorem stieltjesMeasureIic_sub (hf : LocallyBoundedVariationOn f univ)
    (hg : LocallyBoundedVariationOn g univ) (t : ι) :
    stieltjesMeasureIic (f - g) t = stieltjesMeasureIic f t - stieltjesMeasureIic g t := by
  rw [sub_eq_add_neg, hf.stieltjesMeasureIic_add hg.neg, stieltjesMeasureIic_neg, sub_eq_add_neg]

/-! ### Masses and variation of intervals -/

/-- The Stieltjes vector measure of `f` up to `t` gives mass `f (min b t) - f (min a t)` to
`(a, b]`. -/
@[simp]
theorem stieltjesMeasureIic_Ioc (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) (hab : a ≤ b) :
    stieltjesMeasureIic f t (Ioc a b) = f (min b t) - f (min a t) := by
  rw [hf.stieltjesMeasureIic_eq,
    BoundedVariationOn.stieltjesMeasure_Ioc_of_isRightContinuous _ (hf_rc.comp_min_const t) hab]

/-- The Stieltjes vector measure of `f` up to `t` gives no mass to the bottom element. -/
@[simp]
theorem stieltjesMeasureIic_singleton_bot (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) : stieltjesMeasureIic f t {⊥} = 0 := by
  rw [hf.stieltjesMeasureIic_eq_vectorMeasureIcc hf_rc,
    BoundedVariationOn.vectorMeasureIcc_singleton_left]

/-- The Stieltjes vector measure of `f` up to `t` gives no mass to `botSet`. -/
@[simp]
theorem stieltjesMeasureIic_botSet (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) : stieltjesMeasureIic f t botSet = 0 := by
  rw [botSet_eq_singleton_of_isBot isBot_bot, hf.stieltjesMeasureIic_singleton_bot hf_rc]

/-- The variation of the Stieltjes vector measure of `f` up to `t` on `(a, b]` is the variation of
`f` on `[min a t, min b t]`. -/
theorem variation_stieltjesMeasureIic_Ioc (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) :
    (stieltjesMeasureIic f t).variation (Ioc a b) = eVariationOn f (Icc (min a t) (min b t)) := by
  rw [hf.stieltjesMeasureIic_eq,
    BoundedVariationOn.variation_stieltjesMeasure_Ioc_of_isRightContinuous _
      (hf_rc.comp_min_const t), eVariationOn.comp_min_Icc]

/-- The variation of the Stieltjes vector measure of `f` up to `t` gives no mass to the bottom
element. -/
theorem variation_stieltjesMeasureIic_singleton_bot (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) : (stieltjesMeasureIic f t).variation {⊥} = 0 := by
  rw [variation_apply_singleton, hf.stieltjesMeasureIic_singleton_bot hf_rc, eNorm_zero]

/-- The Stieltjes vector measure of `f` up to `t` is carried by `(⊥, t]`. -/
theorem restrict_Ioc_bot_stieltjesMeasureIic (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) :
    (stieltjesMeasureIic f t).restrict (Ioc ⊥ t) = stieltjesMeasureIic f t := by
  rw [hf.stieltjesMeasureIic_eq_vectorMeasureIcc hf_rc,
    BoundedVariationOn.vectorMeasureIcc_restrict]

/-- The variation of the Stieltjes vector measure of `f` up to `t` vanishes outside `(⊥, t]`. -/
@[simp]
theorem variation_stieltjesMeasureIic_compl_Ioc_bot (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) : (stieltjesMeasureIic f t).variation (Ioc ⊥ t)ᶜ = 0 :=
  (restrict_eq_self_iff_variation_compl_eq_zero measurableSet_Ioc).1
    (hf.restrict_Ioc_bot_stieltjesMeasureIic hf_rc)

/-- The variation of the Stieltjes vector measure of `f` up to `t` is carried by `(⊥, t]`. -/
theorem ae_mem_Ioc_variation_stieltjesMeasureIic (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) : ∀ᵐ s ∂(stieltjesMeasureIic f t).variation, s ∈ Ioc ⊥ t :=
  hf.variation_stieltjesMeasureIic_compl_Ioc_bot hf_rc

/-- For `s ≤ t`, the restriction to `Iic s` of the Stieltjes vector measure of `f` up to `t` is the
Stieltjes vector measure of `f` up to `s`. -/
theorem restrict_Iic_stieltjesMeasureIic_of_le (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) (hst : s ≤ t) :
    (stieltjesMeasureIic f t).restrict (Iic s) = stieltjesMeasureIic f s := by
  have h_inter : Iic s ∩ Ioc ⊥ t = Ioc ⊥ s := by grind
  rw [← hf.restrict_Ioc_bot_stieltjesMeasureIic hf_rc (t := t),
    restrict_restrict _ measurableSet_Iic measurableSet_Ioc, h_inter,
    hf.stieltjesMeasureIic_eq_vectorMeasureIcc hf_rc,
    hf.stieltjesMeasureIic_eq_vectorMeasureIcc hf_rc]
  exact BoundedVariationOn.vectorMeasureIcc_restrict_Ioc _ bot_le
    (fun x _ ↦ (isRightContinuous_iff_continuousWithinAt_Ici.1 hf_rc x).mono Icc_subset_Ici_self)
    ⟨le_rfl, bot_le⟩ ⟨bot_le, hst⟩ bot_le

/-- The total variation of the Stieltjes vector measure of `f` up to `t` is the variation of `f` on
`Iic t`. -/
theorem variation_stieltjesMeasureIic_univ (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) :
    (stieltjesMeasureIic f t).variation univ = eVariationOn f (Iic t) := by
  rw [← hf.restrict_Ioc_bot_stieltjesMeasureIic hf_rc, variation_restrict measurableSet_Ioc,
    Measure.restrict_apply_univ, hf.variation_stieltjesMeasureIic_Ioc hf_rc,
    min_eq_left bot_le, min_self, Icc_bot]

/-- A strongly measurable function which is bounded on `(⊥, t]` is integrable with respect to the
Stieltjes vector measure of `f` up to `t`. -/
theorem integrable_stieltjesMeasureIic_of_norm_le {E : Type*} [NormedAddCommGroup E] {v : ι → E}
    (hf : LocallyBoundedVariationOn f univ) (hf_rc : IsRightContinuous f)
    (hv : AEStronglyMeasurable v (stieltjesMeasureIic f t).variation) {K : ℝ}
    (hK : ∀ s ∈ Ioc ⊥ t, ‖v s‖ ≤ K) : (stieltjesMeasureIic f t).Integrable v :=
  ⟨hv, .of_bounded ((hf.ae_mem_Ioc_variation_stieltjesMeasureIic hf_rc).mono hK)⟩

/-- A function which is integrable with respect to the Stieltjes vector measure of `f` up to `t` is
integrable with respect to the measure up to any `s ≤ t`. -/
theorem integrable_stieltjesMeasureIic_of_le {E : Type*} [NormedAddCommGroup E] {v : ι → E}
    (hf : LocallyBoundedVariationOn f univ) (hf_rc : IsRightContinuous f) (hst : s ≤ t)
    (hv : (stieltjesMeasureIic f t).Integrable v) : (stieltjesMeasureIic f s).Integrable v := by
  rw [← hf.restrict_Iic_stieltjesMeasureIic_of_le hf_rc hst]
  exact hv.restrict

end OrderBot

end LocallyBoundedVariationOn

/-! ### Nondecreasing functions and functions on `ℕ` -/

/-- For a nondecreasing right-continuous real function `f`, the Stieltjes vector measure of `f` up
to `t` is the restriction to `Iic t` of the positive Stieltjes measure of `f`. -/
theorem Monotone.stieltjesMeasureIic_eq_toSignedMeasure [OrderBot ι] {f : ι → ℝ} (hf : Monotone f)
    (hf_rc : IsRightContinuous f) (t : ι) :
    stieltjesMeasureIic f t = ((stieltjesMeasureOfMono f).restrict (Iic t)).toSignedMeasure := by
  have hf_bv : LocallyBoundedVariationOn f univ := (hf.monotoneOn univ).locallyBoundedVariationOn
  have h := Measure.restrict_congr_set (Iic_ae_eq_Ioc_bot_stieltjesMeasureOfMono f t)
  rw [hf.stieltjesMeasureOfMono_eq_toMeasure hf_rc] at h
  rw [hf_bv.stieltjesMeasureIic_eq_vectorMeasureIcc hf_rc,
    BoundedVariationOn.vectorMeasureIcc_eq_toSignedMeasure_sub _ _
      (StieltjesFunction.ofMonotone hf hf_rc) 0 (by simp)]
  simp [hf.stieltjesMeasureOfMono_eq_toMeasure hf_rc, h]

/-- On `ℕ`, the Stieltjes vector measure of `f` up to `n` gives mass `f k - f (k - 1)` to each
`k ≤ n`. For `k = 0` this mass is `0`. -/
@[simp]
theorem TauCeti.stieltjesMeasureIic_nat_singleton (f : ℕ → F) {k n : ℕ} (hkn : k ≤ n) :
    stieltjesMeasureIic f n {k} = f k - f (k - 1) := by
  have hf := locallyBoundedVariationOn_of_locallyFiniteOrder f univ
  have hf_rc : IsRightContinuous f := (continuous_of_discreteTopology (f := f)).isRightContinuous
  rcases k with - | k
  · simpa using hf.stieltjesMeasureIic_singleton_bot hf_rc (t := n)
  · rw [← (Order.covBy_add_one k).Ioc_eq, hf.stieltjesMeasureIic_Ioc hf_rc (Nat.le_add_right k 1),
      min_eq_left hkn, min_eq_left ((Nat.le_add_right k 1).trans hkn), Nat.add_sub_cancel]

/-- On `ℕ`, every function is integrable with respect to every Stieltjes vector measure up to
`n`. -/
theorem TauCeti.integrable_stieltjesMeasureIic_nat {E : Type*} [NormedAddCommGroup E] (v : ℕ → E)
    (f : ℕ → F) (n : ℕ) : (stieltjesMeasureIic f n).Integrable v := by
  obtain ⟨K, hK⟩ := ((finite_Ioc ⊥ n).image fun s ↦ ‖v s‖).bddAbove
  have hf := locallyBoundedVariationOn_of_locallyFiniteOrder f univ
  exact hf.integrable_stieltjesMeasureIic_of_norm_le
    (continuous_of_discreteTopology (f := f)).isRightContinuous
    StronglyMeasurable.of_discrete.aestronglyMeasurable fun s hs ↦ hK (mem_image_of_mem _ hs)
