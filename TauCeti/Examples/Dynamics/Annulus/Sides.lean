/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Annulus.Sides
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Examples for the sides of a rotational invariant curve

Checks for `TauCeti.IsRotationalInvariantCurve`, `TauCeti.lowerSide` and `TauCeti.upperSide`.

* The hypotheses of `TauCeti.lowerSide_horizontal` are met by the annulus `AddCircle 1 × ℝ`: there
  the lower side of the horizontal circle `{y = c}` is `{y < c}`.
* In `AddCircle 1 × [0, 1]`, the hypotheses of
  `TauCeti.IsRotationalInvariantCurve.nonempty_homeomorph_lowerSide_addCircle_prod_Ico` are met by
  `{y = 1/2}`, whose lower side is `{y < 1/2}`; so this region, with the lower boundary circle, is a
  half-open annulus.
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

/-- The hypotheses are met by the open annulus over `ℝ` itself. -/
example (c : ℝ) : lowerSide {z : AddCircle (1 : ℝ) × ℝ | z.2 = c} = {z | z.2 < c} :=
  lowerSide_horizontal (j := RelEmbedding.refl _) one_ne_zero (by simpa using ordConnected_univ)
    (not_isMin c) (not_isMax c)

/-- The region `{y < 1/2}` of `AddCircle 1 × [0, 1]` is a half-open annulus. -/
example : Nonempty ({z : AddCircle (1 : ℝ) × Icc (0 : ℝ) 1 | (z.2 : ℝ) < 1 / 2} ≃ₜ
    AddCircle (1 : ℝ) × Ico (0 : ℝ) 1) := by
  let c : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  have hj : (range (OrderEmbedding.subtype (· ∈ Icc (0 : ℝ) 1))).OrdConnected := by
    rw [OrderEmbedding.coe_subtype, Subtype.range_coe]
    exact ordConnected_Icc
  have hmin : ¬ IsMin c := not_isMin_iff.2 ⟨⟨0, by norm_num⟩, Subtype.mk_lt_mk.2 (by norm_num)⟩
  have hmax : ¬ IsMax c := not_isMax_iff.2 ⟨⟨1, by norm_num⟩, Subtype.mk_lt_mk.2 (by norm_num)⟩
  have hC : IsRotationalInvariantCurve id {z : AddCircle (1 : ℝ) × Icc (0 : ℝ) 1 | z.2 = c} :=
    isRotationalInvariantCurve_horizontal one_ne_zero (image_id _)
  have h := hC.nonempty_homeomorph_lowerSide_addCircle_prod_Ico one_ne_zero hj
    (fun z hz ↦ (mem_ofPred.1 hz).symm ▸ hmin) (fun z hz ↦ (mem_ofPred.1 hz).symm ▸ hmax)
  rwa [lowerSide_horizontal one_ne_zero hj hmin hmax] at h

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
  ⟨fun u ↦ (((u : ℂ).re / 4 : ℝ), (u : ℂ).im / 4), by
    -- stated so that the continuity proof has the type of the field, for `ContinuousMap.coe_mk`
    have h : Continuous fun u : Circle ↦ ((((u : ℂ).re / 4 : ℝ) : AddCircle (1 : ℝ)),
        (u : ℂ).im / 4) :=
      ((AddCircle.continuous_mk' 1).comp (by fun_prop)).prodMk (by fun_prop)
    exact h⟩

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
theorem nullhomotopic_smallCircle : smallCircle.Nullhomotopic := by
  have hq : Continuous fun p : ℝ × ℝ ↦ ((p.1 : AddCircle (1 : ℝ)), p.2) :=
    ((AddCircle.continuous_mk' 1).comp continuous_fst).prodMk continuous_snd
  convert ((id_nullhomotopic (ℝ × ℝ)).comp_left (⟨fun u : Circle ↦ ((u : ℂ).re / 4, (u : ℂ).im / 4),
    by fun_prop⟩ : C(Circle, ℝ × ℝ))).comp_right (⟨_, hq⟩ : C(ℝ × ℝ, AddCircle (1 : ℝ) × ℝ))
    using 1
  ext1 u
  simp [smallCircle]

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
  have hz' : (z.2 : ℝ) ≤ ((b : ℝ) - 2) / 3 := Subtype.coe_le_coe.2 (mem_Iic.1 hz)
  exact Subtype.coe_le_coe.1 ((min_le_left _ _).trans (by linarith))

/-- The folding map preserves the upper end. -/
theorem tendsto_fold_atTop : Tendsto (fun z ↦ (fold z).2) (comap Prod.snd atTop) atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [tendsto_comap.eventually (Ici_mem_atTop b),
    tendsto_comap.eventually (Ici_mem_atTop zeroHeight)] with z hz hz0
  have hz' : (b : ℝ) ≤ z.2 := Subtype.coe_le_coe.2 (mem_Ici.1 hz)
  have hz0' : (0 : ℝ) ≤ z.2 := by simpa [zeroHeight] using Subtype.coe_le_coe.2 (mem_Ici.1 hz0)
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
