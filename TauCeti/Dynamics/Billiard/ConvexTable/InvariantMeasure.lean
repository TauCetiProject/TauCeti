/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.Comparison
public import TauCeti.Dynamics.Billiard.ConvexTable.Exit
public import TauCeti.Dynamics.Billiard.ConvexTable.OrientedLineMeasure
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# The billiard ball map of a convex table preserves `sin δ dδ ds`

Let `γ` be a convex table of perimeter `ℓ` and `T = γ.billiardMap` its billiard map on
`AddCircle ℓ × ℝ` in the coordinates `(s, δ)` (`TauCeti.ConvexTable.billiardMap`). This file
proves:

* `TauCeti.ConvexTable.measurable_billiardMap`: the total map is measurable, for every table of
  class `C¹`. Off the phase cylinder `A = AddCircle ℓ × (0, π)` its values carry no meaning, but
  its exit parameter is explicit there (`TauCeti.ConvexTable.billiardLift_fst_eq_ite`): `s` when
  `sin δ < 0`, the junk value `0` when `cos δ = -1`, and otherwise the continuous exit parameter
  `TauCeti.ConvexTable.exitParam`;
* `TauCeti.measurePreserving_cosPhaseHomeomorph`: `Ψ(s, δ) = (s, cos δ)` carries the phase measure
  `TauCeti.phaseMeasureOn ℓ` read on `A` to `ds ⊗ dv` on `AddCircle ℓ × (-1, 1)`;
* `TauCeti.measurePreserving_phaseReversal`: the time reversal `I(s, δ) = (s, π − δ)` preserves the
  phase measure on `A`;
* `TauCeti.ConvexTable.measurePreserving_billiardHomeomorph` and
  `TauCeti.ConvexTable.measurePreserving_billiardMap`: for every table of class `C¹`, the billiard
  ball map preserves the phase measure `μ_A = ds ⊗ sin δ dδ` (`TauCeti.phaseMeasure`), on `A` and
  as a self-map of `AddCircle ℓ × ℝ`.

The proof needs no derivative of the billiard map, which for a table of class `C¹` need not be
differentiable. The billiard ball map is `T = I ∘ Λ⁻¹ ∘ R ∘ Λ`
(`TauCeti.ConvexTable.billiardHomeomorph`), where `Λ` sends a state to its oriented line and `R`
reverses the orientation of lines. The map `Λ` carries `μ_A` to the measure `dθ ⊗ dc` on the
oriented lines meeting the table (`TauCeti.ConvexTable.measurePreserving_orientedLineHomeomorph`),
which `R` preserves (`TauCeti.measurePreserving_orientedLineReversal`), and `I` preserves `μ_A`.

## References

* M. Bialy and A. E. Mironov, *The Birkhoff–Poritsky conjecture for centrally-symmetric billiard
  tables*, Ann. of Math. 196 (2022), Section 2.
-/

public section

noncomputable section

open Function Set MeasureTheory Complex Filter Topology
open scoped ComplexConjugate

namespace TauCeti

namespace ConvexTable

attribute [local instance] Complex.finrank_real_complex_fact

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-! ### Measurability -/

/-- **The billiard lift is measurable** on `ℝ × ℝ`. -/
theorem measurable_billiardLift : Measurable T.billiardLift := by
  have h₁ : Measurable fun p : ℝ × ℝ => (T.billiardLift p).1 := by
    have he : (fun p : ℝ × ℝ => (T.billiardLift p).1) = fun p =>
        if 0 < Real.sin p.2 ∨ Real.cos p.2 = 1 then T.exitParam p.1 p.2
        else if Real.cos p.2 = -1 then 0 else p.1 :=
      funext fun p => T.billiardLift_fst_eq_ite p.1 p.2
    rw [he]
    have hsin : Measurable fun p : ℝ × ℝ => Real.sin p.2 := by fun_prop
    have hcos : Measurable fun p : ℝ × ℝ => Real.cos p.2 := by fun_prop
    refine Measurable.ite ((measurableSet_lt measurable_const hsin).union
        (measurableSet_eq_fun hcos measurable_const)) T.continuous_exitParam.measurable
      (Measurable.ite (measurableSet_eq_fun hcos measurable_const) measurable_const
        measurable_fst)
  refine h₁.prodMk ?_
  have he : (fun p : ℝ × ℝ => (T.billiardLift p).2) = fun p =>
      Real.arccos (conj (exp (p.2 * I) * deriv T p.1) * deriv T (T.billiardLift p).1).re :=
    funext fun p => T.billiardLift_snd_eq_arccos p.1 p.2
  rw [he]
  have hd : Measurable (deriv T) := T.continuous_deriv.measurable
  have := hd.comp h₁
  fun_prop

/-- **The billiard map is measurable** on `AddCircle ℓ × ℝ`, for every table of class `C¹`. -/
theorem measurable_billiardMap : Measurable T.billiardMap := by
  have hI : Measurable fun x : AddCircle ℓ => (AddCircle.equivIco ℓ 0 x : ℝ) :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco ℓ 0).measurable
  have hq := T.measurable_billiardLift.comp (hI.prodMap measurable_id)
  rw [show T.billiardMap = _ from funext T.billiardMap_def]
  exact (measurable_quotient_mk''.comp (measurable_fst.comp hq)).prodMk
    (measurable_snd.comp hq)

/-! ### The invariant measure -/

end ConvexTable

variable {ℓ : ℝ} [Fact (0 < ℓ)]

/-- **The phase measure in the coordinate `v = cos δ`.** The homeomorphism `Ψ(s, δ) = (s, cos δ)`
of the phase cylinder carries `TauCeti.phaseMeasureOn ℓ` to the product of the Haar measure of
`AddCircle ℓ` with Lebesgue measure on `(-1, 1)`. -/
theorem measurePreserving_cosPhaseHomeomorph :
    MeasurePreserving (cosPhaseHomeomorph ℓ) (phaseMeasureOn ℓ)
      ((volume : Measure (AddCircle ℓ)).prod (volume.comap Subtype.val)) := by
  set ν := (volume : Measure (AddCircle ℓ)).prod
    ((volume : Measure ℝ).comap ((↑) : Ioo (-1 : ℝ) 1 → ℝ))
  have hA := measurePreserving_prodMap_val_phaseMeasureOn (ℓ := ℓ)
  have hB : MeasurableEmbedding (Prod.map (id : AddCircle ℓ → AddCircle ℓ)
      ((↑) : Ioo (-1 : ℝ) 1 → ℝ)) :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtypeVal measurableSet_Ioo)
  have hΨ : Measurable (cosPhaseHomeomorph ℓ) := (cosPhaseHomeomorph ℓ).continuous.measurable
  have hcos : Measurable (Prod.map (id : AddCircle ℓ → AddCircle ℓ) Real.cos) :=
    measurable_id.prodMap Real.continuous_cos.measurable
  have hcomm : Prod.map id Subtype.val ∘ cosPhaseHomeomorph ℓ =
      Prod.map id Real.cos ∘ Prod.map id Subtype.val :=
    funext fun x => Prod.ext (cosPhaseHomeomorph_apply_fst ℓ x)
      (coe_cosPhaseHomeomorph_apply_snd ℓ x)
  have hν : ν.map (Prod.map id Subtype.val) =
      (volume : Measure (AddCircle ℓ)).prod (volume.restrict (Ioo (-1) 1)) := by
    rw [(measurePreserving_prodMap_subtype_coe (volume : Measure (AddCircle ℓ)) volume
      (measurableSet_Ioo (a := (-1 : ℝ)) (b := 1))).map_eq, ← Measure.prod_restrict,
      Measure.restrict_univ]
  refine ⟨hΨ, ?_⟩
  rw [← hB.comap_map ((phaseMeasureOn ℓ).map (cosPhaseHomeomorph ℓ)),
    Measure.map_map hB.measurable hΨ, hcomm, ← Measure.map_map hcos hA.measurable, hA.map_eq,
    map_cos_phaseMeasure, ← hν, hB.comap_map]

/-- **The phase measure is invariant under time reversal.** The time reversal
`I(s, δ) = (s, π − δ)` of the phase cylinder (`TauCeti.phaseReversal`) preserves
`TauCeti.phaseMeasureOn ℓ`. -/
theorem measurePreserving_phaseReversal :
    MeasurePreserving (phaseReversal ℓ) (phaseMeasureOn ℓ) (phaseMeasureOn ℓ) := by
  have hι := measurePreserving_prodMap_val_phaseMeasureOn (ℓ := ℓ)
  have hB : MeasurableEmbedding (Prod.map (id : AddCircle ℓ → AddCircle ℓ)
      ((↑) : Ioo 0 Real.pi → ℝ)) :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtypeVal measurableSet_Ioo)
  have hI := (phaseReversal ℓ).continuous.measurable
  have hcomm : Prod.map id Subtype.val ∘ phaseReversal ℓ =
      Prod.map id (fun δ => Real.pi - δ) ∘ Prod.map id Subtype.val :=
    funext fun x => Prod.ext (phaseReversal_apply_fst ℓ x) (coe_phaseReversal_apply_snd ℓ x)
  refine ⟨hI, ?_⟩
  rw [← hB.comap_map (Measure.map _ _), Measure.map_map hB.measurable hI, hcomm,
    ← Measure.map_map (measurePreserving_pi_sub_phaseMeasure ℓ).measurable hι.measurable,
    hι.map_eq, map_pi_sub_phaseMeasure, ← hι.map_eq, hB.comap_map]

namespace ConvexTable

attribute [local instance] Complex.finrank_real_complex_fact

variable {k : ℕ∞} (T : ConvexTable k ℓ)

/-- **The billiard ball map preserves `sin δ dδ ds` on the phase cylinder**, for every table of
class `C¹`: it preserves `TauCeti.phaseMeasureOn ℓ`. -/
theorem measurePreserving_billiardHomeomorph :
    MeasurePreserving T.billiardHomeomorph (phaseMeasureOn ℓ) (phaseMeasureOn ℓ) := by
  have hΛ := T.measurePreserving_orientedLineHomeomorph
  have hR := measurePreserving_orientedLineReversal (isOpen_interior (s := T.region))
  have hΛ' := hΛ.symm T.orientedLineHomeomorph.toMeasurableEquiv
  rw [Homeomorph.toMeasurableEquiv_symm_coe] at hΛ'
  -- `T = I ∘ Λ⁻¹ ∘ R ∘ Λ`, since `I ∘ T` reverses oriented lines and `I` is an involution.
  have hT : ⇑T.billiardHomeomorph = phaseReversal ℓ ∘ T.orientedLineHomeomorph.symm ∘
      orientedLineReversal (interior T.region) ∘ T.orientedLineHomeomorph := funext fun x => by
    have h : T.orientedLineHomeomorph (phaseReversal ℓ (T.billiardHomeomorph x)) =
        orientedLineReversal (interior T.region) (T.orientedLineHomeomorph x) :=
      Subtype.ext (by rw [T.coe_orientedLineHomeomorph_phaseReversal_billiardHomeomorph,
        coe_orientedLineReversal_apply])
    simp only [Function.comp_apply, ← h, Homeomorph.symm_apply_apply, phaseReversal_phaseReversal]
  rw [hT]
  exact measurePreserving_phaseReversal.comp (hΛ'.comp (hR.comp hΛ))

/-- **The billiard ball map preserves `sin δ dδ ds`.** For every table of class `C¹`, the
billiard map `T` of `AddCircle ℓ × ℝ` preserves the phase measure `μ_A = ds ⊗ sin δ dδ`. -/
theorem measurePreserving_billiardMap :
    MeasurePreserving T.billiardMap (phaseMeasure ℓ) (phaseMeasure ℓ) := by
  have hι := measurePreserving_prodMap_val_phaseMeasureOn (ℓ := ℓ)
  have hT := T.measurePreserving_billiardHomeomorph
  refine ⟨T.measurable_billiardMap, ?_⟩
  have hcomm : T.billiardMap ∘ Prod.map id Subtype.val =
      Prod.map id Subtype.val ∘ T.billiardHomeomorph :=
    funext fun x => (T.coe_billiardHomeomorph_apply x).symm
  rw [← hι.map_eq, Measure.map_map T.measurable_billiardMap hι.measurable, hcomm,
    ← Measure.map_map hι.measurable hT.measurable, hT.map_eq]

end ConvexTable

end TauCeti
