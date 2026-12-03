/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.Comparison
public import TauCeti.Dynamics.Billiard.ConvexTable.Exit
public import TauCeti.Dynamics.Billiard.ConvexTable.PhaseMeasure
public import TauCeti.Dynamics.Billiard.Measure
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
* `TauCeti.ConvexTable.measurePreserving_billiardHomeomorph` and
  `TauCeti.ConvexTable.measurePreserving_billiardMap`: for a table of class `C²`, the billiard
  ball map preserves the phase measure `μ_A = ds ⊗ sin δ dδ` (`TauCeti.phaseMeasure`), on `A` and
  as a self-map of `AddCircle ℓ × ℝ`.

The proof for `C²` tables reads the area preservation
`TauCeti.StrictConvexBilliardTable.measurePreserving_billiardMap` of the billiard map in the
coordinates `(s, cos δ)` through the conjugacy `T = Ψ⁻¹ ∘ β ∘ Ψ`
(`TauCeti.ConvexTable.billiardHomeomorph_eq_trans`). Tables of class `C¹` need the route through
oriented lines instead.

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
  have hg : Measurable fun p : ℝ × ℝ =>
      (conj (exp (p.2 * I) * deriv T p.1) * deriv T (T.billiardLift p).1).re := by
    refine Complex.measurable_re.comp (Measurable.mul ?_ (hd.comp h₁))
    exact Complex.continuous_conj.measurable.comp
      ((Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp measurable_snd).mul_const
        I)).mul (hd.comp measurable_fst))
  exact Real.continuous_arccos.measurable.comp hg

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

namespace ConvexTable

attribute [local instance] Complex.finrank_real_complex_fact

variable {k : ℕ∞} (T : ConvexTable k ℓ)

/-- **The billiard ball map preserves `sin δ dδ ds` on the phase cylinder**, for a table of
class `C²`: it preserves `TauCeti.phaseMeasureOn ℓ`. -/
theorem measurePreserving_billiardHomeomorph (hk : 2 ≤ k) :
    MeasurePreserving T.billiardHomeomorph (phaseMeasureOn ℓ) (phaseMeasureOn ℓ) := by
  have hΨ := measurePreserving_cosPhaseHomeomorph (ℓ := ℓ)
  have hβ := T.toStrictConvexBilliardTable.measurePreserving_billiardMap
    (by simpa using T.differentiable_deriv hk)
  have hΨ' := hΨ.symm (cosPhaseHomeomorph ℓ).toMeasurableEquiv
  rw [← StrictConvexBilliardTable.coe_billiardHomeomorph] at hβ
  rw [Homeomorph.toMeasurableEquiv_symm_coe] at hΨ'
  convert hΨ'.comp (hβ.comp hΨ) using 1
  funext x
  exact (cosPhaseHomeomorph ℓ).eq_symm_apply.2 (T.cosPhaseHomeomorph_billiardHomeomorph x)

/-- **The billiard ball map preserves `sin δ dδ ds`.** For a table of class `C²`, the billiard
map `T` of `AddCircle ℓ × ℝ` preserves the phase measure `μ_A = ds ⊗ sin δ dδ`. -/
theorem measurePreserving_billiardMap (hk : 2 ≤ k) :
    MeasurePreserving T.billiardMap (phaseMeasure ℓ) (phaseMeasure ℓ) := by
  have hι := measurePreserving_prodMap_val_phaseMeasureOn (ℓ := ℓ)
  have hT := T.measurePreserving_billiardHomeomorph hk
  refine ⟨T.measurable_billiardMap, ?_⟩
  have hcomm : T.billiardMap ∘ Prod.map id Subtype.val =
      Prod.map id Subtype.val ∘ T.billiardHomeomorph :=
    funext fun x => (T.coe_billiardHomeomorph_apply x).symm
  rw [← hι.map_eq, Measure.map_map T.measurable_billiardMap hι.measurable, hcomm,
    ← Measure.map_map hι.measurable hT.measurable, hT.map_eq]

end ConvexTable

end TauCeti
