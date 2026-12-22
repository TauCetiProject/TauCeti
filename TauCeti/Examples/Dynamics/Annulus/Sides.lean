/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Annulus.Sides
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Order.Interval.Set.OrdConnected
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected

/-!
# Examples for the sides of a rotational invariant curve

Checks for `TauCeti.IsRotationalInvariantCurve`, `TauCeti.lowerSide` and `TauCeti.upperSide`.

* A horizontal circle `{y = c}` that a self-map of an annulus maps onto itself is a rotational
  invariant curve, with lower side `{y < c}` and upper side `{c < y}`.
* A small circle around a point of the annulus is not a rotational invariant curve of any map.
* The union of two horizontal circles is not a Jordan curve, so it is not a rotational invariant
  curve.
* Invariance of the sides needs a homeomorphism: the folding map `(x, y) ↦ (x, min (3y + 2) |y|)` of
  `AddCircle 1 × (-1, 1)` is continuous, preserves both ends and maps `{y = 0}` onto itself, but it
  sends a point of the lower side of `{y = 0}` into the upper side.
-/

public section

noncomputable section

open Set Filter Topology

namespace TauCeti.Examples.AnnulusSides

section Horizontal

variable {ℓ : ℝ} {Y : Type*} [LinearOrder Y] [TopologicalSpace Y] [OrderTopology Y] {j : Y ↪o ℝ}
  {f : AddCircle ℓ × Y → AddCircle ℓ × Y} {c : Y}

/-- A horizontal circle that is mapped onto itself is a rotational invariant curve. -/
theorem isRotationalInvariantCurve_horizontal (hℓ : ℓ ≠ 0)
    (hf : f '' {z | z.2 = c} = {z | z.2 = c}) :
    IsRotationalInvariantCurve f {z : AddCircle ℓ × Y | z.2 = c} := by
  let e := (AddCircle.homeomorphCircle hℓ).symm
  refine .of_injective hf ⟨fun u ↦ (e u, c), by fun_prop⟩
    (fun u v h ↦ e.injective (congrArg Prod.fst h)) ?_ fun h ↦ ?_
  · ext z
    exact ⟨by rintro ⟨u, rfl⟩; rfl, fun hz ↦ ⟨e.symm z.1, Prod.ext (e.apply_symm_apply _) hz.symm⟩⟩
  · -- composing with the projection to the circle factor would make the circle contractible
    refine Circle.not_contractibleSpace ((contractible_iff_id_nullhomotopic _).2 ?_)
    convert h.comp_right (⟨fun z ↦ e.symm z.1, by fun_prop⟩ : C(AddCircle ℓ × Y, Circle)) using 1
    ext1 u
    exact (e.symm_apply_apply u).symm

/-- The lower side of the horizontal circle at height `c` is `{y < c}`. -/
theorem lowerSide_horizontal (hℓ : ℓ ≠ 0) (hj : (range j).OrdConnected) (hc : ¬ IsMin c)
    (hc' : ¬ IsMax c) : lowerSide {z : AddCircle ℓ × Y | z.2 = c} = {z | z.2 < c} := by
  have hC : IsRotationalInvariantCurve id {z : AddCircle ℓ × Y | z.2 = c} :=
    isRotationalInvariantCurve_horizontal hℓ (image_id _)
  have h := hC.isSidePair_lowerSide_upperSide hℓ hj (by rintro z rfl; exact hc)
    (by rintro z rfl; exact hc')
  ext z
  refine ⟨fun hz ↦ ?_, fun hz ↦ mem_lowerSide_of_forall_lt fun w hw ↦ hw.symm ▸ hz⟩
  rcases lt_trichotomy z.2 c with h1 | h1 | h1
  · exact h1
  · exact absurd h1 (Set.disjoint_left.1 h.disjoint_left hz)
  · exact absurd (mem_upperSide_of_forall_lt fun w hw ↦ hw.symm ▸ h1)
      (Set.disjoint_left.1 h.disjoint hz)

/-- The upper side of the horizontal circle at height `c` is `{c < y}`. -/
theorem upperSide_horizontal (hℓ : ℓ ≠ 0) (hj : (range j).OrdConnected) (hc : ¬ IsMin c)
    (hc' : ¬ IsMax c) : upperSide {z : AddCircle ℓ × Y | z.2 = c} = {z | c < z.2} := by
  have hC : IsRotationalInvariantCurve id {z : AddCircle ℓ × Y | z.2 = c} :=
    isRotationalInvariantCurve_horizontal hℓ (image_id _)
  have h := hC.isSidePair_lowerSide_upperSide hℓ hj (by rintro z rfl; exact hc)
    (by rintro z rfl; exact hc')
  have h1 := h.compl_left
  rw [lowerSide_horizontal hℓ hj hc hc'] at h1
  ext z
  refine ⟨fun hz ↦ lt_of_le_of_ne ?_ ?_,
    fun hz ↦ mem_upperSide_of_forall_lt fun w hw ↦ hw.symm ▸ hz⟩
  · exact not_lt.1 (h1.symm.subset (Or.inl hz))
  · exact fun hzc ↦ Set.disjoint_left.1 h.disjoint_right hz hzc.symm

end Horizontal

/-- The hypotheses are met by the open annulus over `ℝ` itself. -/
example (c : ℝ) : lowerSide {z : AddCircle (1 : ℝ) × ℝ | z.2 = c} = {z | z.2 < c} :=
  lowerSide_horizontal (j := RelEmbedding.refl _) one_ne_zero (by simpa using ordConnected_univ)
    (not_isMin c) (not_isMax c)

/-- The union of two horizontal circles is not a Jordan curve, since it is not connected. -/
example : ¬ IsJordanCurve {z : AddCircle (1 : ℝ) × ℝ | z.2 = 0 ∨ z.2 = 1} := by
  intro h
  have := (h.isConnected.isPreconnected.image _ continuous_snd.continuousOn).ordConnected.out
    (mem_image_of_mem Prod.snd (show ((0 : AddCircle (1 : ℝ)), (0 : ℝ)) ∈ _ from Or.inl rfl))
    (mem_image_of_mem Prod.snd (show ((0 : AddCircle (1 : ℝ)), (1 : ℝ)) ∈ _ from Or.inr rfl))
    (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  obtain ⟨z, hz | hz, hz'⟩ := this <;> norm_num [hz] at hz'

/-- The circle of radius `1/4` around `(0, 0)` in the annulus `AddCircle 1 × ℝ`. -/
def smallCircle : C(Circle, AddCircle (1 : ℝ) × ℝ) :=
  ⟨fun u ↦ (((u : ℂ).re / 4 : ℝ), (u : ℂ).im / 4),
    ((AddCircle.continuous_mk' 1).comp (by fun_prop)).prodMk (by fun_prop)⟩

theorem injective_smallCircle : Function.Injective smallCircle := by
  intro u v h
  have h1 : (((u : ℂ).re / 4 : ℝ) : AddCircle (1 : ℝ)) = ((v : ℂ).re / 4 : ℝ) := congrArg Prod.fst h
  have h2 : (u : ℂ).im / 4 = (v : ℂ).im / 4 := congrArg Prod.snd h
  have hmem : ∀ w : Circle, (w : ℂ).re / 4 ∈ Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := fun w ↦ by
    have := abs_le.1 ((Complex.abs_re_le_norm (w : ℂ)).trans_eq w.norm_coe)
    constructor <;> linarith [this.1, this.2]
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have h3 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem u) (hmem v)).1 h1
  exact Circle.ext (Complex.ext (by linarith) (by linarith))

/-- A small circle around a point of the annulus lifts to the strip `ℝ × ℝ`, so it is
null-homotopic. -/
theorem nullhomotopic_smallCircle : smallCircle.Nullhomotopic :=
  ((id_nullhomotopic (ℝ × ℝ)).comp_left (⟨fun u : Circle ↦ ((u : ℂ).re / 4, (u : ℂ).im / 4),
    by fun_prop⟩ : C(Circle, ℝ × ℝ))).comp_right (⟨fun p ↦ ((p.1 : AddCircle (1 : ℝ)), p.2),
      ((AddCircle.continuous_mk' 1).comp continuous_fst).prodMk continuous_snd⟩ :
      C(ℝ × ℝ, AddCircle (1 : ℝ) × ℝ))

/-- A small circle around a point of the annulus is not a rotational invariant curve. -/
theorem not_isRotationalInvariantCurve_smallCircle
    (f : AddCircle (1 : ℝ) × ℝ → AddCircle (1 : ℝ) × ℝ) :
    ¬ IsRotationalInvariantCurve f (range smallCircle) := by
  intro h
  let e : range smallCircle ≃ₜ Circle :=
    (smallCircle.continuous.isClosedEmbedding injective_smallCircle).isEmbedding.toHomeomorph.symm
  refine h.not_nullhomotopic e ?_
  convert nullhomotopic_smallCircle using 1
  ext1 u
  simp [e]

/-- The folding map `y ↦ min (3y + 2) |y|` of `(-1, 1)`, piecewise linear through `(-1, -1)`,
`(-1/2, 1/2)`, `(0, 0)` and `(1, 1)`. -/
def foldHeight (y : Ioo (-1 : ℝ) 1) : Ioo (-1 : ℝ) 1 :=
  ⟨min (3 * y + 2) |(y : ℝ)|,
    lt_min (by linarith [y.property.1]) (by linarith [abs_nonneg (y : ℝ)]),
    (min_le_right _ _).trans_lt (abs_lt.2 y.property)⟩

theorem coe_foldHeight (y : Ioo (-1 : ℝ) 1) :
    (foldHeight y : ℝ) = min (3 * (y : ℝ) + 2) |(y : ℝ)| :=
  (rfl)

/-- The folding map `(x, y) ↦ (x, min (3y + 2) |y|)` of the open annulus `AddCircle 1 × (-1, 1)`. -/
def fold (z : AddCircle (1 : ℝ) × Ioo (-1 : ℝ) 1) : AddCircle (1 : ℝ) × Ioo (-1 : ℝ) 1 :=
  (z.1, foldHeight z.2)

/-- The height `0` in `(-1, 1)`. -/
def zeroHeight : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num⟩

theorem continuous_fold : Continuous fold :=
  continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _)

/-- The folding map preserves the lower end. -/
theorem tendsto_fold_atBot : Tendsto (fun z ↦ (fold z).2) (comap Prod.snd atBot) atBot := by
  refine tendsto_atBot.2 fun b ↦ ?_
  filter_upwards [tendsto_comap.eventually (Iic_mem_atBot (⟨((b : ℝ) - 2) / 3,
    by linarith [b.property.1], by linarith [b.property.2]⟩ : Ioo (-1 : ℝ) 1))] with z hz
  have hz' : (z.2 : ℝ) ≤ ((b : ℝ) - 2) / 3 := hz
  exact Subtype.coe_le_coe.1 ((min_le_left _ _).trans (by linarith))

/-- The folding map preserves the upper end. -/
theorem tendsto_fold_atTop : Tendsto (fun z ↦ (fold z).2) (comap Prod.snd atTop) atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [tendsto_comap.eventually (Ici_mem_atTop b),
    tendsto_comap.eventually (Ici_mem_atTop zeroHeight)] with z hz hz0
  have hz' : (b : ℝ) ≤ z.2 := hz
  have hz0' : (0 : ℝ) ≤ z.2 := hz0
  exact Subtype.coe_le_coe.1 (le_min (by linarith) (hz'.trans (le_abs_self _)))

/-- The circle `{y = 0}` is a rotational invariant curve of the folding map. -/
theorem isRotationalInvariantCurve_fold :
    IsRotationalInvariantCurve fold {z | z.2 = zeroHeight} := by
  have h0 : foldHeight zeroHeight = zeroHeight := by
    ext
    simp [coe_foldHeight, zeroHeight]
  refine isRotationalInvariantCurve_horizontal one_ne_zero (Subset.antisymm ?_ ?_)
  · rintro _ ⟨z, hz, rfl⟩
    exact (congrArg foldHeight hz).trans h0
  · exact fun z hz ↦ ⟨z, hz, Prod.ext rfl ((congrArg foldHeight hz).trans (h0.trans hz.symm))⟩

/-- **Invariance of the sides needs a homeomorphism.** The folding map sends the point `(0, -1/2)`
of the lower side of its invariant curve `{y = 0}` to the point `(0, 1/2)` of the upper side. -/
theorem exists_mem_lowerSide_fold_mem_upperSide :
    ∃ z ∈ lowerSide {z : AddCircle (1 : ℝ) × Ioo (-1 : ℝ) 1 | z.2 = zeroHeight},
      fold z ∈ upperSide {z : AddCircle (1 : ℝ) × Ioo (-1 : ℝ) 1 | z.2 = zeroHeight} := by
  refine ⟨(0, ⟨-1 / 2, by norm_num⟩), mem_lowerSide_of_forall_lt fun c hc ↦ ?_,
    mem_upperSide_of_forall_lt fun c hc ↦ ?_⟩
  · rw [show c.2 = zeroHeight from hc]
    exact Subtype.coe_lt_coe.1 (by norm_num [zeroHeight])
  · rw [show c.2 = zeroHeight from hc]
    refine Subtype.coe_lt_coe.1 ?_
    norm_num [zeroHeight, fold, coe_foldHeight]

/-- The folding map does not map the lower side of its invariant curve `{y = 0}` into itself. -/
theorem not_mapsTo_fold_lowerSide :
    ¬ MapsTo fold (lowerSide {z | z.2 = zeroHeight}) (lowerSide {z | z.2 = zeroHeight}) := by
  intro h
  obtain ⟨z, hz, hz'⟩ := exists_mem_lowerSide_fold_mem_upperSide
  have hj : (range (OrderEmbedding.subtype (· ∈ Ioo (-1 : ℝ) 1))).OrdConnected := by
    rw [OrderEmbedding.coe_subtype, Subtype.range_coe]
    exact ordConnected_Ioo
  exact Set.disjoint_left.1 (isRotationalInvariantCurve_fold.isSidePair_lowerSide_upperSide
    one_ne_zero hj (fun _ _ ↦ not_isMin _) (fun _ _ ↦ not_isMax _)).disjoint (h hz) hz'

end TauCeti.Examples.AnnulusSides
