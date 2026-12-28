/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.ConullFlow.Basic
import TauCeti.MeasureTheory.Constructions.Polish.MeasurableCurve
import TauCeti.MeasureTheory.Constructions.Polish.NullModification
import TauCeti.MeasureTheory.Group.Action.CountableOrbit
import TauCeti.MeasureTheory.Measure.Prod.AESection

/-!
# Point realization of flows given almost everywhere

Let `T t : X → X`, for `t : ℝ`, be a jointly measurable family of measure-preserving maps of a
standard Borel space with an s-finite measure `μ`, such that `T (s + t) = T s ∘ T t` almost
everywhere for each `s` and `t`; this implies that `T 0 = id` almost everywhere. The exceptional
sets may depend on `s` and `t`, so the group law may fail along every orbit. Mackey's point
realization theorem for `ℝ`, `TauCeti.exists_conullFlow_realization`, gives a conull flow `Φ` with
`Φ t = T t` almost everywhere for every `t`.

## Proof

* Encode `x` by the curve `t ↦ T t x`, up to equality almost everywhere, as a point `J x` of a
  standard Borel space `C` (`TauCeti.exists_measurable_eq_vadd_iff_ae_eq`). There is an
  action of `ℝ` on `C`, and `J (T t x) = t +ᵥ J x` for almost every `x`.
* The map `J` is injective on the conull set `B` of those `x` with `T (-u) (T u x) = x` for almost
  every `u`, since the curve determines such a point. So `J` identifies `B` with a measurable
  conull subset `J '' B` of `C`, for the image measure. This subset need not be invariant.
* If `J '' B` is uncountable, then it is measurably equivalent to all of `C` by a map that
  fixes almost every point (`MeasurableSet.exists_measurableEquiv_ae_eq`). Hence the flow on
  `C` can be transported to `B`.
* If `J '' B` is countable, then almost every point of `C` is fixed, since the action has no
  other countable orbits, and the identity of `X` is a flow over the one on `C`.

The last two steps are the general statement `TauCeti.exists_conullFlow_comp_timeMap_ae_eq`: a flow
on `C` that preserves the image of `μ` pulls back along `J` to a conull flow on `X`.

It is not enough to correct the values of `T t x` for fixed `x` and to discard a null set. For
example, let `X = ℝ \ {0}`, and let `T t x = x + t` except that `T (-x) x = 1`. For every `x` and
`t`, the value of `T (t - u) (T u x)` is `T t x` for almost every `u`, so nothing is corrected. But
`T 1 (T (-x) x) = 2` and `T (1 - x) x = 1`, so the group law fails at every `x`. The realization has
to use a null set of `X` to make room for the missing point.

For the extent to which `Φ` is unique see
`TauCeti.ConullFlow.exists_measurableEquiv_of_forall_ae_eq` in
`TauCeti.Dynamics.Ergodic.ConullFlow.Uniqueness`.

## References

* G. W. Mackey, *Point realizations of transformation groups*, Illinois J. Math. 6 (1962), 327–335.
-/

public section

open MeasureTheory Set Function

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

section Pullback

variable {C : Type*} [MeasurableSpace C] [AddAction ℝ C] {J : X → C} {B : Set X}

/-- If the image measure of `μ` is concentrated on a countable set, then almost every point of the
image is a fixed point, so the identity is a flow on `X` over the given one. -/
private theorem exists_conullFlow_comp_timeMap_ae_eq_of_countable [MeasurableSingletonClass C]
    [MeasurableVAdd₂ ℝ C] [VAddInvariantMeasure ℝ C (μ.map J)] (hJ : Measurable J) {W : Set C}
    (hW : W.Countable) (hW0 : ∀ᵐ y ∂μ.map J, y ∈ W) :
    ∃ Φ : ConullFlow μ, ∀ t, ∀ᵐ x ∂μ, J (Φ.timeMap t x) = t +ᵥ J x := by
  have h : ∀ᵐ y ∂μ.map J, ∀ᵐ u : ℝ, u +ᵥ y ∈ W :=
    (Measure.ae_ae_comm ((measurable_snd.vadd measurable_fst) hW.measurableSet)).2
      (ae_of_all _ fun u ↦ (measurePreserving_vadd u (μ.map J)).quasiMeasurePreserving.ae hW0)
  have hid : Measurable (uncurry fun (_ : ℝ) (x : X) ↦ x) := measurable_snd
  refine ⟨.ofFamily univ .univ (by simp) (fun _ x ↦ x) hid (fun _ ↦ .id μ)
    (fun _ ↦ mapsTo_univ _ _) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl), fun t ↦ ?_⟩
  filter_upwards [ae_of_ae_map hJ.aemeasurable h] with x hx
  rw [ConullFlow.timeMap_ofFamily _ _ _ _ _ _ _ _ _ t (mem_univ x),
    vadd_eq_self_of_ae_vadd_mem_countable hW hx t]

/-- If the image of the conull set `B` is uncountable, then `B` can be identified with all of `C`,
by a map that agrees with `J` almost everywhere, and the flow on `C` transported to `B`. -/
private theorem exists_conullFlow_comp_timeMap_ae_eq_of_not_countable [StandardBorelSpace C]
    [MeasurableVAdd₂ ℝ C] [VAddInvariantMeasure ℝ C (μ.map J)] (hJ : Measurable J)
    (hB : MeasurableSet B) (hB0 : μ Bᶜ = 0) (hJB : MeasurableEmbedding (B.domRestrict J))
    (hW : ¬ (range (B.domRestrict J)).Countable)
    (hW0 : ∀ᵐ y ∂μ.map J, y ∈ range (B.domRestrict J)) :
    ∃ Φ : ConullFlow μ, ∀ t, ∀ᵐ x ∂μ, J (Φ.timeMap t x) = t +ᵥ J x := by
  obtain ⟨ρ, hρ⟩ := hJB.measurableSet_range.exists_measurableEquiv_ae_eq hW hW0
  let e : B ≃ᵐ C := hJB.equivRange.trans ρ.symm
  have he_apply (b : B) : e b = ρ.symm (hJB.equivRange b) := by
    rw [MeasurableEquiv.coe_trans, comp_apply]
  have he_symm (c : C) : e.symm c = hJB.equivRange.symm (ρ c) := by
    rw [MeasurableEquiv.trans_symm, MeasurableEquiv.symm_symm, MeasurableEquiv.coe_trans,
      comp_apply]
  have hrange (b : B) : (hJB.equivRange b : C) = J b := by
    simp only [hJB.equivRange_apply, domRestrict_apply]
  have hJe (c : C) : J (e.symm c) = ρ c := by
    rw [he_symm, ← hrange, MeasurableEquiv.apply_symm_apply]
  have heJ : ∀ᵐ x ∂μ, ∀ hx : x ∈ B, e ⟨x, hx⟩ = J x := by
    filter_upwards [ae_of_ae_map hJ.aemeasurable hρ] with x hx hxB
    rw [he_apply, ρ.symm_apply_eq]
    exact Subtype.ext ((hrange ⟨x, hxB⟩).trans hx.symm)
  have he : MeasurePreserving e (μ.comap (↑)) (μ.map J) := by
    have hval : MeasurePreserving ((↑) : B → X) (μ.comap (↑)) μ :=
      ⟨measurable_subtypeVal, Measure.map_comap_subtype_coe_eq_self μ hB hB0⟩
    have hJe : J ∘ (↑) =ᵐ[μ.comap ((↑) : B → X)] e :=
      (hval.quasiMeasurePreserving.ae heJ).mono fun x hx ↦ (hx x.property).symm
    exact ((hJ.measurePreserving μ).comp hval).congr e.measurable hJe
  refine ⟨.ofMeasurableEquiv B hB hB0 e he, fun t ↦ ?_⟩
  have hρt : ∀ᵐ x ∂μ, (ρ (t +ᵥ J x) : C) = t +ᵥ J x := ae_of_ae_map hJ.aemeasurable
    ((measurePreserving_vadd t (μ.map J)).quasiMeasurePreserving.ae hρ)
  filter_upwards [mem_ae_iff.2 hB0, heJ, hρt] with x hxB hex hx
  rw [ConullFlow.timeMap_ofMeasurableEquiv _ _ _ _ _ t hxB, hex hxB, hJe, hx]

/-- **Pulling back a flow along a map that is injective almost everywhere.** Let `μ` be an s-finite
measure on a standard Borel space `X`, let `ℝ` act measurably on a standard Borel space `C`, and let
`J : X → C` be a measurable map that is injective on a measurable conull set, such that the action
preserves the image of `μ`. Then there is a conull flow on `X` which `J` maps to the action on `C`,
almost everywhere for each time. The image of the conull set need not be invariant. -/
theorem exists_conullFlow_comp_timeMap_ae_eq [StandardBorelSpace X] [StandardBorelSpace C]
    [MeasurableVAdd₂ ℝ C] [VAddInvariantMeasure ℝ C (μ.map J)] (hJ : Measurable J)
    (hB : MeasurableSet B) (hB0 : μ Bᶜ = 0) (hinj : InjOn J B) :
    ∃ Φ : ConullFlow μ, ∀ t, ∀ᵐ x ∂μ, J (Φ.timeMap t x) = t +ᵥ J x := by
  have := hB.standardBorel
  have hJB : MeasurableEmbedding (B.domRestrict J) :=
    (hJ.comp measurable_subtypeVal).measurableEmbedding (injOn_iff_injective.1 hinj)
  have hW0 : ∀ᵐ y ∂μ.map J, y ∈ range (B.domRestrict J) := by
    refine (ae_map_iff hJ.aemeasurable hJB.measurableSet_range).2 ?_
    filter_upwards [mem_ae_iff.2 hB0] with x hx using ⟨⟨x, hx⟩, rfl⟩
  by_cases hW : (range (B.domRestrict J)).Countable
  · exact exists_conullFlow_comp_timeMap_ae_eq_of_countable hJ hW hW0
  · exact exists_conullFlow_comp_timeMap_ae_eq_of_not_countable hJ hB hB0 hJB hW hW0

end Pullback

/-- **Point realization** (Mackey's theorem for `ℝ`). Let `T` be a jointly measurable family of
measure-preserving maps of a standard Borel space with an s-finite measure `μ`. If
`T (s + t) = T s ∘ T t` almost everywhere for each `s` and `t`, then there is a flow `Φ` defined on
a conull set such that `Φ t = T t` almost everywhere for every `t`. It is not necessary to assume
that `T 0 = id` almost everywhere, since this follows. -/
theorem exists_conullFlow_realization [StandardBorelSpace X] {T : ℝ → X → X}
    (hT : Measurable (uncurry T)) (hTμ : ∀ t, MeasurePreserving (T t) μ μ)
    (hadd : ∀ s t, T (s + t) =ᵐ[μ] T s ∘ T t) :
    ∃ Φ : ConullFlow μ, ∀ t, Φ.timeMap t =ᵐ[μ] T t := by
  have hT' {Z : Type _} [MeasurableSpace Z] {f : Z → ℝ} {g : Z → X} (hf : Measurable f)
      (hg : Measurable g) : Measurable fun z ↦ T (f z) (g z) := hT.comp (hf.prodMk hg)
  -- `T 0` fixes almost every point of its image, by `hadd 0 0`, and it preserves `μ`.
  have hzero : ∀ᵐ x ∂μ, T 0 x = x := by
    rw [← (hTμ 0).map_eq]
    refine (ae_map_iff (hTμ 0).aemeasurable
      (measurableSet_eq_fun (hTμ 0).measurable measurable_id')).2 ?_
    filter_upwards [hadd 0 0] with x hx
    rw [← comp_apply (f := T 0), ← hx, add_zero]
  -- Encode the points of `X` by their orbits.
  obtain ⟨C, _, _, _, _, J, hJ, hJT⟩ := exists_measurable_eq_vadd_iff_ae_eq
    (γ := fun x t ↦ T t x) (hT' measurable_snd measurable_fst)
  have hJvadd (t : ℝ) : ∀ᵐ x ∂μ, J (T t x) = t +ᵥ J x := by
    have hm : MeasurableSet {p : X × ℝ | T p.2 (T t p.1) = T (p.2 + t) p.1} :=
      measurableSet_eq_fun (hT' measurable_snd (hT' measurable_const measurable_fst))
        (hT' (measurable_snd.add_const t) measurable_fst)
    have h : ∀ᵐ x ∂μ, ∀ᵐ v : ℝ, T v (T t x) = T (v + t) x :=
      (Measure.ae_ae_comm hm).2 (ae_of_all _ fun v ↦ (hadd v t).symm)
    filter_upwards [h] with x hx using (hJT _ _ _).2 hx
  have hν : VAddInvariantMeasure ℝ C (μ.map J) := by
    refine ⟨fun t A hA ↦ ?_⟩
    have ht : J ∘ T t =ᵐ[μ] (t +ᵥ ·) ∘ J := hJvadd t
    rw [← Measure.map_apply (measurable_const_vadd t) hA,
      Measure.map_map (measurable_const_vadd t) hJ,
      ← Measure.map_congr ht, ← Measure.map_map hJ (hTμ t).measurable, (hTμ t).map_eq]
  -- The points that are determined by their orbits.
  let B : Set X := {x | ∀ᵐ u : ℝ, T (-u) (T u x) = x}
  have hBm : MeasurableSet {p : X × ℝ | T (-p.2) (T p.2 p.1) = p.1} :=
    measurableSet_eq_fun (hT' measurable_snd.neg (hT' measurable_snd measurable_fst))
      measurable_fst
  have hB0 : ∀ᵐ x ∂μ, x ∈ B := by
    refine (Measure.ae_ae_comm hBm).2 (ae_of_all _ fun u ↦ ?_)
    filter_upwards [hadd (-u) u, hzero] with x hx hx0
    rw [← comp_apply (f := T (-u)), ← hx, neg_add_cancel, hx0]
  have hJinj : InjOn J B := fun x hx y hy hxy ↦ by
    have h : ∀ᵐ v : ℝ, T v x = T v y := by
      simpa only [add_zero] using (hJT y x 0).1 (hxy.trans (zero_vadd ℝ _).symm)
    obtain ⟨v, hv, hvx, hvy⟩ := (h.and (hx.and hy)).exists
    rw [← hvx, hv, hvy]
  obtain ⟨Φ, hΦ⟩ := exists_conullFlow_comp_timeMap_ae_eq hJ (measurableSet_setOfPred_ae hBm)
    (mem_ae_iff.1 hB0) hJinj
  refine ⟨Φ, fun t ↦ ?_⟩
  filter_upwards [hΦ t, hJvadd t, (Φ.measurePreserving_timeMap t).quasiMeasurePreserving.ae hB0,
    (hTμ t).quasiMeasurePreserving.ae hB0] with x h₁ h₂ hΦB hTB
    using hJinj hΦB hTB (h₁.trans h₂.symm)

end TauCeti
