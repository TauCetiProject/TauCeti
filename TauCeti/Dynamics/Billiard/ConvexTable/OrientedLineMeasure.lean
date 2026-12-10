/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.OrientedLine
public import TauCeti.Dynamics.Billiard.ConvexTable.PhaseMeasure
public import TauCeti.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The phase measure of a convex table on the space of oriented lines

An oriented line of the plane is a pair `(e, c) ∈ Circle × ℝ` (`TauCeti.orientedLineSet`), and the
space of oriented lines carries the measure `dθ ⊗ dc`, the product of the arclength measure
`TauCeti.circleArcLength` with Lebesgue measure. This file proves that for a convex table `γ` of
class `C¹` the oriented-line map `Λ(s, δ) = (exp(iδ) τ(s), exp(iδ) τ(s) × γ(s))` carries the phase
measure `μ_A = ds ⊗ sin δ dδ` to the restriction of `dθ ⊗ dc` to the lines meeting the interior of
the region `Ω` bounded by `γ`:

* `TauCeti.ConvexTable.map_addCircleOrientedLine_phaseMeasure`: the pushforward of
  `TauCeti.phaseMeasure ℓ` by `Λ` on `AddCircle ℓ × ℝ`;
* `TauCeti.ConvexTable.measurePreserving_orientedLineHomeomorph`: the homeomorphism `Λ` from the
  phase cylinder onto the lines meeting the interior (`TauCeti.ConvexTable.orientedLineHomeomorph`)
  is measure preserving;
* `TauCeti.measurePreserving_orientedLineReversal`: reversing the orientation of lines,
  `(e, c) ↦ (−e, −c)`, preserves `dθ ⊗ dc` on the lines meeting an open set.

Together with the identity `T = I ∘ Λ⁻¹ ∘ R ∘ Λ` for the billiard ball map
(`TauCeti.ConvexTable.billiardHomeomorph`), these give invariance of `μ_A` with no derivative of
the billiard map, so for tables of class `C¹`.

The proof uses no derivative of `Λ` in the base point either. For a fixed base point `s`, the
direction `e = exp(iδ) τ(s)` is a rotation of `δ`, and `sin δ = τ(s) × e`
(`TauCeti.lintegral_Ioo_sin_mul_circleExp_mul`). After exchanging the integrals, for a fixed
direction `e` the offset `s ↦ e × γ(s)` has derivative `e × τ(s) = −sin δ`. On the parameters
where it is negative it is injective, because `Λ` is
(`TauCeti.ConvexTable.orientedLine_eq_orientedLine_iff`), and its image is the set of offsets of
the lines of direction `e` meeting the interior, since every such line is the line of its entry
state (`TauCeti.ConvexTable.exists_orientedLine_eq`). The one-dimensional change of variables
`MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul` concludes.

## References

* M. Bialy and A. E. Mironov, *The Birkhoff–Poritsky conjecture for centrally-symmetric billiard
  tables*, Ann. of Math. 196 (2022), Section 2.
-/

public section

noncomputable section

open Function Set MeasureTheory Complex
open scoped ComplexConjugate ENNReal

namespace TauCeti

/-- **Reversing lines preserves `dθ ⊗ dc`.** For an open set `U ⊆ ℂ`, the reversal
`(e, c) ↦ (−e, −c)` of the oriented lines meeting `U` (`TauCeti.orientedLineReversal`) preserves
the restriction of `dθ ⊗ dc` to them. -/
theorem measurePreserving_orientedLineReversal {U : Set ℂ} (hU : IsOpen U) :
    MeasurePreserving (orientedLineReversal U)
      ((circleArcLength.prod volume).comap Subtype.val)
      ((circleArcLength.prod volume).comap Subtype.val) := by
  have hS := (isOpen_setOf_orientedLineSet_inter_nonempty hU).measurableSet
  have hB : MeasurableEmbedding
      (Subtype.val : {p : Circle × ℝ // (orientedLineSet p ∩ U).Nonempty} → Circle × ℝ) :=
    MeasurableEmbedding.subtypeVal hS
  have hmap : ((circleArcLength.prod volume).comap
      (Subtype.val : {p : Circle × ℝ // (orientedLineSet p ∩ U).Nonempty} → Circle × ℝ)).map
        Subtype.val = (circleArcLength.prod volume).restrict
          {p | (orientedLineSet p ∩ U).Nonempty} :=
    map_comap_subtypeVal hS _
  have hneg : MeasurePreserving (Neg.neg : Circle × ℝ → Circle × ℝ)
      (circleArcLength.prod volume) (circleArcLength.prod volume) := by
    have hn : (Neg.neg : Circle × ℝ → Circle × ℝ) = Prod.map ((-1 : Circle) * ·) Neg.neg :=
      funext fun p => Prod.ext (neg_one_mul p.1).symm rfl
    rw [hn]
    exact (measurePreserving_mul_left circleArcLength (-1)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hR := (orientedLineReversal U).continuous.measurable
  have hcomm : Subtype.val ∘ orientedLineReversal U = Neg.neg ∘ Subtype.val :=
    funext (coe_orientedLineReversal_apply U)
  have hS' : Neg.neg ⁻¹' {p : Circle × ℝ | (orientedLineSet p ∩ U).Nonempty} =
      {p | (orientedLineSet p ∩ U).Nonempty} :=
    ext fun _ => neg_mem_setOf_orientedLineSet_inter_nonempty_iff
  have hres := (hneg.restrict_preimage hS).map_eq
  rw [hS'] at hres
  refine ⟨hR, ?_⟩
  rw [← hB.comap_map (Measure.map _ _), Measure.map_map hB.measurable hR, hcomm,
    ← Measure.map_map hneg.measurable hB.measurable, hmap, hres, ← hmap, hB.comap_map]

namespace ConvexTable

attribute [local instance] Complex.finrank_real_complex_fact

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-- The oriented line `Λ(s, δ)` is the line through `γ(s)` in the direction `exp(iδ) τ(s)`. -/
private theorem orientedLine_eq_mk (s δ : ℝ) :
    T.orientedLine s δ =
      (Circle.exp δ * T.tangent s, (conj ((Circle.exp δ * T.tangent s : Circle) : ℂ) * T s).im) :=
  by rw [orientedLine_def, orientedLineThrough_def]

/-- The weight `τ(s) × e` is minus the derivative `e × τ(s)` of the offset `s ↦ e × γ(s)`. -/
private theorem im_conj_deriv_mul (e : Circle) (s : ℝ) :
    (conj (deriv T s) * e).im = -(conj (e : ℂ) * deriv T s).im := by
  have h : conj (conj (deriv T s) * e) = conj (e : ℂ) * deriv T s := by
    rw [map_mul, conj_conj, mul_comm]
  rw [← h, conj_im, neg_neg]

/-- A base point `s` at which the offset `s ↦ e × γ(s)` is decreasing is the base point of a state
`(s, δ)` with `0 < δ < π` and direction `e`, whose line is `(e, e × γ(s))`. -/
private theorem exists_orientedLine_eq_of_im_neg {e : Circle} {s : ℝ}
    (hs : (conj (e : ℂ) * deriv T s).im < 0) :
    ∃ δ ∈ Ioo 0 Real.pi, T.orientedLine s δ = (e, (conj (e : ℂ) * T s).im) := by
  obtain ⟨δ, hδ, hΛ⟩ :=
    T.exists_orientedLine_eq_orientedLineThrough (e := e) (by rw [T.im_conj_deriv_mul]; linarith)
  exact ⟨δ, hδ, by rw [hΛ, orientedLineThrough_def]⟩

/-- On the base points where the offset `s ↦ e × γ(s)` is decreasing, it is injective modulo `ℓ`:
two such base points with the same offset give the same oriented line, and `Λ` is injective. -/
private theorem injOn_im_conj_mul (e : Circle) :
    InjOn (fun s => (conj (e : ℂ) * T s).im)
      ({s | (conj (e : ℂ) * deriv T s).im < 0} ∩ Ioc 0 ℓ) := by
  intro s₁ hs₁ s₂ hs₂ h₁₂
  obtain ⟨δ₁, hδ₁, hΛ₁⟩ := T.exists_orientedLine_eq_of_im_neg hs₁.1
  obtain ⟨δ₂, hδ₂, hΛ₂⟩ := T.exists_orientedLine_eq_of_im_neg hs₂.1
  have hΛ : T.orientedLine s₁ δ₁ = T.orientedLine s₂ δ₂ := by
    rw [hΛ₁, hΛ₂]
    exact Prod.ext rfl h₁₂
  have hmod := ((T.orientedLine_eq_orientedLine_iff hδ₁ (Ioo_subset_Icc_self hδ₂)).1 hΛ).1
  have hIoc {s : ℝ} (hs : s ∈ Ioc 0 ℓ) : s ∈ Ioc 0 (0 + ℓ) := by rwa [zero_add]
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (hIoc hs₁.2) (hIoc hs₂.2)).1 hmod

/-- The offsets `e × γ(s)` of the base points where `s ↦ e × γ(s)` is decreasing are the offsets
`c` of the lines `(e, c)` meeting the interior of `Ω`. -/
private theorem image_im_conj_mul (e : Circle) :
    (fun s => (conj (e : ℂ) * T s).im) '' ({s | (conj (e : ℂ) * deriv T s).im < 0} ∩ Ioc 0 ℓ) =
      {c | (orientedLineSet (e, c) ∩ interior T.region).Nonempty} := by
  refine Subset.antisymm ?_ fun c hc => ?_
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨δ, hδ, hΛ⟩ := T.exists_orientedLine_eq_of_im_neg hs.1
    rw [mem_ofPred_eq, ← hΛ]
    exact T.orientedLineSet_orientedLine_inter_interior_nonempty hδ
  -- A line meeting the interior is the line of its entry state; move the base point into `(0, ℓ]`.
  obtain ⟨s, δ, hδ, hΛ⟩ := T.exists_orientedLine_eq hc
  set s' := toIocMod (Fact.out : 0 < ℓ) 0 s
  have hs' : s' ∈ Ioc 0 ℓ := by simpa using toIocMod_mem_Ioc (Fact.out : 0 < ℓ) 0 s
  have hΛ' : T.orientedLine s' δ = (e, c) := by
    rw [← hΛ]
    exact (T.periodic_orientedLine δ).sub_zsmul_eq _
  rw [orientedLine_eq_mk, Prod.mk.injEq] at hΛ'
  obtain ⟨hdir, hoff⟩ := hΛ'
  refine ⟨s', ⟨?_, hs'⟩, by rw [← hoff, hdir]⟩
  -- The weight `τ(s') × e` is `sin δ > 0`.
  have hw : (conj (deriv T s') * e).im = Real.sin δ := by
    rw [← hdir, ← coe_tangent, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
      mul_comm (Circle.exp δ), inv_mul_cancel_left, Circle.coe_exp, exp_ofReal_mul_I_im]
  rw [mem_ofPred_eq, ← neg_pos, ← T.im_conj_deriv_mul, hw]
  exact Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2

/-- **The fibre of a direction.** For a fixed direction `e`, integrating `F(e × γ(s))` over a
period against the weight `(τ(s) × e)⁺` is integrating `F` over the offsets `c` of the lines
`(e, c)` meeting the interior of `Ω`. -/
private theorem lintegral_Ioc_ofReal_mul (e : Circle) (F : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioc 0 ℓ, ENNReal.ofReal (conj (deriv T s) * e).im * F (conj (e : ℂ) * T s).im =
      ∫⁻ c in {c | (orientedLineSet (e, c) ∩ interior T.region).Nonempty}, F c := by
  set h : ℝ → ℝ := fun s => (conj (e : ℂ) * T s).im
  set h' : ℝ → ℝ := fun s => (conj (e : ℂ) * deriv T s).im
  have hh' : Continuous h' := continuous_im.comp (continuous_const.mul T.continuous_deriv)
  have hneg : MeasurableSet {s | h' s < 0} := measurableSet_lt hh'.measurable measurable_const
  have hderiv (s : ℝ) : HasDerivAt h (h' s) s :=
    imCLM.hasFDerivAt.comp_hasDerivAt s ((T.hasDerivAt s).const_mul _)
  -- The weight `(τ(s) × e)⁺ = (−h' s)⁺` vanishes off the set where `h` is decreasing.
  calc ∫⁻ s in Ioc 0 ℓ, ENNReal.ofReal (conj (deriv T s) * e).im * F (h s)
      = ∫⁻ s in {s | h' s < 0} ∩ Ioc 0 ℓ, ENNReal.ofReal |h' s| * F (h s) := by
        rw [← Measure.restrict_restrict hneg, ← lintegral_indicator hneg]
        refine lintegral_congr fun s => ?_
        rw [T.im_conj_deriv_mul]
        by_cases hs : h' s < 0
        · rw [indicator_of_mem hs, abs_of_neg hs]
        · rw [indicator_of_notMem hs, ENNReal.ofReal_of_nonpos (neg_nonpos.2 (not_lt.1 hs)),
            zero_mul]
    _ = ∫⁻ c in h '' ({s | h' s < 0} ∩ Ioc 0 ℓ), F c :=
        (lintegral_image_eq_lintegral_abs_deriv_mul (hneg.inter measurableSet_Ioc)
          (fun s _ => (hderiv s).hasDerivWithinAt) (T.injOn_im_conj_mul e) F).symm
    _ = _ := by rw [T.image_im_conj_mul e]

/-- Integrating `f ∘ Λ` against the phase measure `μ_A = ds ⊗ sin δ dδ` is integrating `f` against
`dθ ⊗ dc` over the lines meeting the interior of the region `Ω`. -/
private theorem lintegral_phaseMeasure_comp_addCircleOrientedLine {f : Circle × ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f (T.addCircleOrientedLine x) ∂phaseMeasure ℓ =
      ∫⁻ p in {p | (orientedLineSet p ∩ interior T.region).Nonempty}, f p
        ∂circleArcLength.prod volume := by
  set L := {p : Circle × ℝ | (orientedLineSet p ∩ interior T.region).Nonempty}
  have hL : MeasurableSet L := T.isOpen_setOf_orientedLineSet_inter_interior_nonempty.measurableSet
  have hcont : Continuous fun q : ℝ × Circle => (conj (q.2 : ℂ) * T q.1).im :=
    continuous_im.comp ((continuous_conj.comp (continuous_subtypeVal.comp continuous_snd)).mul
      (T.continuous.comp continuous_fst))
  -- For each base point, the angle integral is an integral over directions.
  have hfibre (s : ℝ) : ∫⁻ δ in Ioo 0 Real.pi,
      ENNReal.ofReal (Real.sin δ) * f (T.addCircleOrientedLine ((s : AddCircle ℓ), δ)) =
        ∫⁻ e, ENNReal.ofReal (conj (deriv T s) * e).im * f (e, (conj (e : ℂ) * T s).im)
          ∂circleArcLength := by
    have h := lintegral_Ioo_sin_mul_circleExp_mul (T.tangent s)
      (H := fun e => f (e, (conj (e : ℂ) * T s).im))
      (hf.comp (measurable_id.prodMk (hcont.comp (continuous_const.prodMk
        continuous_id)).measurable))
    rw [coe_tangent] at h
    simp_rw [addCircleOrientedLine_mk, orientedLine_eq_mk]
    exact h
  have hmeas : Measurable fun q : ℝ × Circle =>
      ENNReal.ofReal (conj (deriv T q.1) * q.2).im * f (q.2, (conj (q.2 : ℂ) * T q.1).im) :=
    (continuous_im.comp ((continuous_conj.comp (T.continuous_deriv.comp continuous_fst)).mul
      (continuous_subtypeVal.comp continuous_snd))).measurable.ennreal_ofReal.mul
      (hf.comp (measurable_snd.prodMk hcont.measurable))
  rw [lintegral_phaseMeasure ℓ (f := fun x => f (T.addCircleOrientedLine x))
      (hf.comp T.addCircleOrientedLine.continuous.measurable).aemeasurable,
    ← AddCircle.lintegral_preimage (T := ℓ) 0, zero_add]
  simp_rw [hfibre]
  rw [lintegral_lintegral_swap hmeas.aemeasurable, ← lintegral_indicator hL,
    lintegral_prod _ ((hf.indicator hL).aemeasurable)]
  refine lintegral_congr fun e => ?_
  rw [T.lintegral_Ioc_ofReal_mul e fun c => f (e, c)]
  refine (lintegral_indicator (f := fun c => f (e, c)) (measurable_prodMk_left hL)).symm.trans ?_
  exact lintegral_congr fun c => indicator_comp_right (Prod.mk e)

/-- **`Λ` carries the phase measure to `dθ ⊗ dc`.** For a convex table of class `C¹`, the
pushforward of the phase measure `μ_A = ds ⊗ sin δ dδ` by the oriented-line map `Λ` is the
restriction of `dθ ⊗ dc` to the oriented lines meeting the interior of the region `Ω`. -/
theorem map_addCircleOrientedLine_phaseMeasure :
    (phaseMeasure ℓ).map T.addCircleOrientedLine =
      (circleArcLength.prod volume).restrict
        {p | (orientedLineSet p ∩ interior T.region).Nonempty} :=
  Measure.ext_of_lintegral _ fun f hf => by
    rw [lintegral_map hf T.addCircleOrientedLine.continuous.measurable,
      T.lintegral_phaseMeasure_comp_addCircleOrientedLine hf]

/-- **The oriented-line homeomorphism is measure preserving.** For a convex table of class `C¹`,
the homeomorphism `Λ` from the phase cylinder `AddCircle ℓ × (0, π)` onto the oriented lines
meeting the interior of `Ω` (`TauCeti.ConvexTable.orientedLineHomeomorph`) carries the phase
measure `TauCeti.phaseMeasureOn ℓ` to `dθ ⊗ dc`. -/
theorem measurePreserving_orientedLineHomeomorph :
    MeasurePreserving T.orientedLineHomeomorph (phaseMeasureOn ℓ)
      ((circleArcLength.prod volume).comap Subtype.val) := by
  have hL := T.isOpen_setOf_orientedLineSet_inter_interior_nonempty.measurableSet
  have hB : MeasurableEmbedding (Subtype.val :
      {p : Circle × ℝ // (orientedLineSet p ∩ interior T.region).Nonempty} → Circle × ℝ) :=
    MeasurableEmbedding.subtypeVal hL
  have hmap : ((circleArcLength.prod volume).comap (Subtype.val :
      {p : Circle × ℝ // (orientedLineSet p ∩ interior T.region).Nonempty} → Circle × ℝ)).map
        Subtype.val = (circleArcLength.prod volume).restrict
          {p | (orientedLineSet p ∩ interior T.region).Nonempty} :=
    map_comap_subtypeVal hL _
  have hι := measurePreserving_prodMap_val_phaseMeasureOn (ℓ := ℓ)
  have hΛ := T.orientedLineHomeomorph.continuous.measurable
  have hcomm : Subtype.val ∘ T.orientedLineHomeomorph =
      T.addCircleOrientedLine ∘ Prod.map id Subtype.val :=
    funext T.coe_orientedLineHomeomorph_apply
  refine ⟨hΛ, ?_⟩
  rw [← hB.comap_map (Measure.map _ _), Measure.map_map hB.measurable hΛ, hcomm,
    ← Measure.map_map T.addCircleOrientedLine.continuous.measurable hι.measurable, hι.map_eq,
    map_addCircleOrientedLine_phaseMeasure, ← hmap, hB.comap_map]

end ConvexTable

end TauCeti
