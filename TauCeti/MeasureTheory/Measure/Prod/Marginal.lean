/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Prod

/-!
# First marginals: restriction, pullback and finiteness

The first marginal of a measure on `α × β` commutes with restriction to a set of first coordinates
and with pullback along a measurable embedding of the first factor. It can fail to inherit
finiteness properties of the measure; this file provides instances for cases in which it is finite
on compact sets or σ-finite.

* `MeasureTheory.Measure.fst_restrict_preimage_fst`: the first marginal of `ρ.restrict (π ⁻¹' s)`,
  for the first projection `π`, is `ρ.fst.restrict s`.
* `MeasurableEmbedding.fst_comap_prodMap_id`: the first marginal of the pullback of `ρ` along
  `f × id` is the pullback of `ρ.fst` along `f`.

* `MeasureTheory.Measure.isFiniteMeasureOnCompacts_fst`: the first marginal of a measure that is
  finite on compact sets need not be finite on compact sets, since the cylinder over a compact set
  need not be compact. It is when `β` is compact.
* `MeasureTheory.Measure.sigmaFinite_fst_restrict`, `MeasureTheory.Measure.sigmaFinite_fst_smul`,
  `MeasureTheory.Measure.sigmaFinite_fst_add`: if the first marginal of a measure is σ-finite, then
  so are those of its restrictions and of its finite multiples; if those of two measures are
  σ-finite, then so is that of their sum.
-/

public section

open scoped NNReal

namespace MeasureTheory.Measure

/-- If `β` is compact, then the first marginal of a measure on `α × β` that is finite on compact
sets is finite on compact sets. -/
instance isFiniteMeasureOnCompacts_fst {α β : Type*} [TopologicalSpace α] [R1Space α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace β] [CompactSpace β]
    [MeasurableSpace β] {μ : Measure (α × β)} [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts μ.fst :=
  isFiniteMeasureOnCompacts_fst_iff.2 fun _ hK ↦ (hK.prod isCompact_univ).measure_lt_top

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The first marginal of the restriction of `ρ` to the pairs with first coordinate in a measurable
set `s` is the restriction of the first marginal of `ρ` to `s`. -/
@[simp]
theorem fst_restrict_preimage_fst (ρ : Measure (α × β)) {s : Set α} (hs : MeasurableSet s) :
    (ρ.restrict (Prod.fst ⁻¹' s)).fst = ρ.fst.restrict s := by
  rw [fst, fst, restrict_map measurable_fst hs]

/-- If the first marginal of `ρ` is σ-finite, then so is that of its restriction to any set. -/
instance sigmaFinite_fst_restrict (ρ : Measure (α × β)) [SigmaFinite ρ.fst] (s : Set (α × β)) :
    SigmaFinite (ρ.restrict s).fst :=
  sigmaFinite_of_le ρ.fst (fst_mono restrict_le_self)

/-- If the first marginal of `ρ` is σ-finite, then so is that of any finite multiple of `ρ`. -/
instance sigmaFinite_fst_smul (ρ : Measure (α × β)) [SigmaFinite ρ.fst] (c : ℝ≥0) :
    SigmaFinite (c • ρ).fst := by
  rw [fst_smul]
  infer_instance

/-- If the first marginals of `ρ` and `σ` are σ-finite, then so is that of `ρ + σ`. -/
instance sigmaFinite_fst_add (ρ σ : Measure (α × β)) [SigmaFinite ρ.fst] [SigmaFinite σ.fst] :
    SigmaFinite (ρ + σ).fst := by
  rw [fst_add]
  infer_instance

end MeasureTheory.Measure

/-- The first marginal of the pullback of a measure on `γ × β` along `f × id`, for a measurable
embedding `f : α → γ`, is the pullback of its first marginal along `f`. -/
theorem MeasurableEmbedding.fst_comap_prodMap_id {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {f : α → γ} (hf : MeasurableEmbedding f)
    (ρ : MeasureTheory.Measure (γ × β)) :
    (ρ.comap (Prod.map f _root_.id)).fst = ρ.fst.comap f := by
  ext s hs
  rw [MeasureTheory.Measure.fst_apply hs, (hf.prodMap .id).comap_apply, hf.comap_apply,
    MeasureTheory.Measure.fst_apply (hf.measurableSet_image' hs), ← Set.prod_univ, ← Set.prod_univ,
    Set.prodMap_image_prod, Set.image_id]
