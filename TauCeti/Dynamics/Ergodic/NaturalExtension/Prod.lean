/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.NaturalExtension.HistoryLaw

/-!
# Natural extensions of products

A compatible backward history of the product map `Prod.map T S` is a pair of compatible histories
of `T` and of `S`, read coordinatewise. This file builds that correspondence as an
everywhere-defined measurable equivalence `TauCeti.naturalExtensionProdEquiv`, which intertwines
the forward and backward maps of histories and the present projections. If `T` and `S` preserve
probabilities `μ` and `ν` on standard Borel spaces, it carries the history law of `μ.prod ν` to
the product of the history laws (`TauCeti.measurePreserving_naturalExtensionProdEquiv`): the
natural extension of a product is the product of the natural extensions,
`(T × S)~ ≅ T~ × S~`.

## Main definitions

* `TauCeti.naturalExtensionProdEquiv`: histories of `Prod.map T S` as pairs of histories.

## Main results

* `TauCeti.naturalExtensionProdEquiv_forward`, `TauCeti.naturalExtensionProdEquiv_backward`,
  `TauCeti.naturalExtensionProjection_naturalExtensionProdEquiv`, and their `_symm` versions:
  compatibility with the forward and backward maps and with the present projections.
* `TauCeti.measurePreserving_naturalExtensionProdEquiv`: the history law of a product is the
  product of the history laws.
-/

public section

open MeasureTheory

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {T : X → X} {S : Y → Y}

/-- **Histories of a product are pairs of histories.** A compatible history of `Prod.map T S`
corresponds to the pair of its coordinatewise histories of `T` and of `S`. -/
def naturalExtensionProdEquiv :
    NaturalExtensionSpace (Prod.map T S) ≃ᵐ NaturalExtensionSpace T × NaturalExtensionSpace S where
  toFun x :=
    (⟨fun k ↦ (x.val k).1, mem_naturalExtensionHistories.2 fun k ↦
        congrArg Prod.fst (mem_naturalExtensionHistories.1 x.property k)⟩,
      ⟨fun k ↦ (x.val k).2, mem_naturalExtensionHistories.2 fun k ↦
        congrArg Prod.snd (mem_naturalExtensionHistories.1 x.property k)⟩)
  invFun p := ⟨fun k ↦ (p.1.val k, p.2.val k), mem_naturalExtensionHistories.2 fun k ↦
    Prod.ext (mem_naturalExtensionHistories.1 p.1.property k)
      (mem_naturalExtensionHistories.1 p.2.property k)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    refine Measurable.prodMk (Measurable.subtype_mk (measurable_pi_iff.2 fun k ↦ ?_))
      (Measurable.subtype_mk (measurable_pi_iff.2 fun k ↦ ?_))
    · simpa only [naturalExtensionCoordinate_eq_eval] using
        (measurable_naturalExtensionCoordinate (T := Prod.map T S) k).fst
    · simpa only [naturalExtensionCoordinate_eq_eval] using
        (measurable_naturalExtensionCoordinate (T := Prod.map T S) k).snd
  measurable_invFun := by
    refine Measurable.subtype_mk (measurable_pi_iff.2 fun k ↦ Measurable.prodMk ?_ ?_)
    · simpa only [Function.comp_def, naturalExtensionCoordinate_eq_eval] using
        (measurable_naturalExtensionCoordinate (T := T) k).comp measurable_fst
    · simpa only [Function.comp_def, naturalExtensionCoordinate_eq_eval] using
        (measurable_naturalExtensionCoordinate (T := S) k).comp measurable_snd

/-- The first coordinate history reads the first components. -/
@[simp]
theorem naturalExtensionCoordinate_naturalExtensionProdEquiv_fst
    (x : NaturalExtensionSpace (Prod.map T S)) (k : ℕ) :
    naturalExtensionCoordinate k (naturalExtensionProdEquiv x).1 =
      (naturalExtensionCoordinate k x).1 := by
  rw [naturalExtensionCoordinate_eq_eval, naturalExtensionCoordinate_eq_eval]
  rfl

/-- The second coordinate history reads the second components. -/
@[simp]
theorem naturalExtensionCoordinate_naturalExtensionProdEquiv_snd
    (x : NaturalExtensionSpace (Prod.map T S)) (k : ℕ) :
    naturalExtensionCoordinate k (naturalExtensionProdEquiv x).2 =
      (naturalExtensionCoordinate k x).2 := by
  rw [naturalExtensionCoordinate_eq_eval, naturalExtensionCoordinate_eq_eval]
  rfl

/-- The inverse pairs the coordinates of the two histories. -/
@[simp]
theorem naturalExtensionCoordinate_naturalExtensionProdEquiv_symm
    (p : NaturalExtensionSpace T × NaturalExtensionSpace S) (k : ℕ) :
    naturalExtensionCoordinate k (naturalExtensionProdEquiv.symm p) =
      (naturalExtensionCoordinate k p.1, naturalExtensionCoordinate k p.2) := by
  rw [naturalExtensionCoordinate_eq_eval, naturalExtensionCoordinate_eq_eval,
    naturalExtensionCoordinate_eq_eval]
  rfl

/-- The correspondence intertwines the forward maps of histories. -/
@[simp]
theorem naturalExtensionProdEquiv_forward (x : NaturalExtensionSpace (Prod.map T S)) :
    naturalExtensionProdEquiv (naturalExtensionForward x) =
      Prod.map naturalExtensionForward naturalExtensionForward (naturalExtensionProdEquiv x) := by
  refine Prod.ext (naturalExtensionSpace_ext fun k ↦ ?_) (naturalExtensionSpace_ext fun k ↦ ?_) <;>
    cases k <;> simp

/-- The correspondence intertwines the backward maps of histories. -/
@[simp]
theorem naturalExtensionProdEquiv_backward (x : NaturalExtensionSpace (Prod.map T S)) :
    naturalExtensionProdEquiv (naturalExtensionBackward x) =
      Prod.map naturalExtensionBackward naturalExtensionBackward (naturalExtensionProdEquiv x) := by
  refine Prod.ext (naturalExtensionSpace_ext fun k ↦ ?_) (naturalExtensionSpace_ext fun k ↦ ?_) <;>
    simp

/-- The present of a history of `Prod.map T S` is the pair of the presents of its coordinate
histories. -/
theorem naturalExtensionProjection_naturalExtensionProdEquiv
    (x : NaturalExtensionSpace (Prod.map T S)) :
    Prod.map naturalExtensionProjection naturalExtensionProjection (naturalExtensionProdEquiv x) =
      naturalExtensionProjection x := by
  ext <;> simp

/-- The inverse correspondence intertwines the forward maps of histories. -/
@[simp]
theorem naturalExtensionForward_naturalExtensionProdEquiv_symm
    (p : NaturalExtensionSpace T × NaturalExtensionSpace S) :
    naturalExtensionForward (naturalExtensionProdEquiv.symm p) =
      naturalExtensionProdEquiv.symm
        (Prod.map naturalExtensionForward naturalExtensionForward p) := by
  rw [MeasurableEquiv.eq_symm_apply, naturalExtensionProdEquiv_forward,
    MeasurableEquiv.apply_symm_apply]

/-- The inverse correspondence intertwines the backward maps of histories. -/
@[simp]
theorem naturalExtensionBackward_naturalExtensionProdEquiv_symm
    (p : NaturalExtensionSpace T × NaturalExtensionSpace S) :
    naturalExtensionBackward (naturalExtensionProdEquiv.symm p) =
      naturalExtensionProdEquiv.symm
        (Prod.map naturalExtensionBackward naturalExtensionBackward p) := by
  rw [MeasurableEquiv.eq_symm_apply, naturalExtensionProdEquiv_backward,
    MeasurableEquiv.apply_symm_apply]

/-- The present of the history paired from two histories is the pair of their presents. -/
theorem naturalExtensionProjection_naturalExtensionProdEquiv_symm
    (p : NaturalExtensionSpace T × NaturalExtensionSpace S) :
    naturalExtensionProjection (naturalExtensionProdEquiv.symm p) =
      Prod.map naturalExtensionProjection naturalExtensionProjection p := by
  rw [← naturalExtensionProjection_naturalExtensionProdEquiv, MeasurableEquiv.apply_symm_apply]

variable [StandardBorelSpace X] [StandardBorelSpace Y] {μ : Measure X} {ν : Measure Y}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **The natural extension of a product is the product of the natural extensions.** If `T` and
`S` preserve probabilities `μ` and `ν` on standard Borel spaces, the correspondence
`naturalExtensionProdEquiv` carries the history law of `Prod.map T S` with `μ.prod ν` to the
product of the history laws of `T` and of `S`. -/
theorem measurePreserving_naturalExtensionProdEquiv (hT : MeasurePreserving T μ μ)
    (hS : MeasurePreserving S ν ν) :
    MeasurePreserving naturalExtensionProdEquiv (naturalExtensionHistoryLaw (hT.prod hS))
      ((naturalExtensionHistoryLaw hT).prod (naturalExtensionHistoryLaw hS)) := by
  let e : NaturalExtensionSpace (Prod.map T S) ≃ᵐ
      NaturalExtensionSpace T × NaturalExtensionSpace S := naturalExtensionProdEquiv
  let P := (naturalExtensionHistoryLaw hT).prod (naturalExtensionHistoryLaw hS)
  have hB : naturalExtensionBackward ∘ e.symm =
      e.symm ∘ Prod.map naturalExtensionBackward naturalExtensionBackward :=
    funext naturalExtensionBackward_naturalExtensionProdEquiv_symm
  have h₀ : naturalExtensionProjection ∘ e.symm =
      Prod.map naturalExtensionProjection naturalExtensionProjection :=
    funext naturalExtensionProjection_naturalExtensionProdEquiv_symm
  have hlaw : P.map e.symm = naturalExtensionHistoryLaw (hT.prod hS) := by
    refine eq_naturalExtensionHistoryLaw_of_backward (hT.prod hS)
      ⟨measurable_naturalExtensionBackward, ?_⟩ ⟨measurable_naturalExtensionProjection, ?_⟩
    · rw [Measure.map_map measurable_naturalExtensionBackward e.symm.measurable, hB,
        ← Measure.map_map e.symm.measurable
          (measurable_naturalExtensionBackward.prodMap measurable_naturalExtensionBackward),
        ((measurePreserving_naturalExtensionBackward hT).prod
          (measurePreserving_naturalExtensionBackward hS)).map_eq]
    · rw [Measure.map_map measurable_naturalExtensionProjection e.symm.measurable, h₀,
        ((measurePreserving_naturalExtensionProjection hT).prod
          (measurePreserving_naturalExtensionProjection hS)).map_eq]
  rw [← hlaw]
  simpa only [MeasurableEquiv.symm_symm] using e.symm.measurePreserving_symm P

end TauCeti
