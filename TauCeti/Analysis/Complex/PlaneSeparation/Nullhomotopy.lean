/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.FilledHull
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Complex.PlaneSeparation.Basic

/-!
# Filled hulls of nullhomotopic embeddings

The filled hull of the range of a continuous injection from a compact space into a planar set
lies in that set if the map is nullhomotopic there
(`TauCeti.filledHull_range_subset_of_nullhomotopic`).

Subtracting an omitted point sends the nullhomotopy into the punctured plane. Lifting through
the complex exponential from the constant end gives a logarithm on the domain, which descends
to the range along the embedding. The criterion
`TauCeti.hasContinuousLogOn_sub_iff_notMem_filledHull` then excludes the omitted point from the
filled hull.
-/

public section

open Function Set Topology

namespace TauCeti

/-- If a continuous injection from a compact space into `Z ⊆ ℂ` is nullhomotopic in `Z`,
the filled hull of its complex range lies in `Z`. -/
theorem filledHull_range_subset_of_nullhomotopic {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {Z : Set ℂ} {c : C(X, Z)} (hc : Injective c) (hnull : c.Nullhomotopic) :
    filledHull (range (Subtype.val ∘ c)) ⊆ Z := by
  intro p hp
  by_contra hpZ
  let translate : C(Z, {z : ℂ // z ≠ 0}) :=
    ⟨fun z ↦ ⟨(z : ℂ) - p, sub_ne_zero.mpr fun h ↦ hpZ (h ▸ z.property)⟩,
      (continuous_subtypeVal.sub continuous_const).subtype_mk _⟩
  obtain ⟨w, hw⟩ := hnull.comp_right translate
  obtain ⟨H⟩ := hw.symm
  let start := ContinuousMap.const X (Complex.log (w : ℂ))
  have hstart (x : X) : H (0, x) = ⟨Complex.exp (start x), Complex.exp_ne_zero _⟩ := by
    rw [H.apply_zero, ContinuousMap.const_apply]
    exact Subtype.ext (Complex.exp_log w.property).symm
  let lift := Complex.isCoveringMap_exp.liftHomotopy H.toContinuousMap start hstart
  let L : X → ℂ := fun x ↦ lift (1, x)
  have hL : Continuous L := lift.continuous.comp (continuous_const.prodMk continuous_id)
  let f : X → ℂ := Subtype.val ∘ c
  have hf : Continuous f := continuous_subtypeVal.comp c.continuous
  have hfinj : Injective f := Subtype.val_injective.comp hc
  have hK := isCompact_range hf
  let logOnRange : ℂ → ℂ := Function.extend f L (fun _ ↦ 0)
  refine (hasContinuousLogOn_sub_iff_notMem_filledHull hK.isClosed hK.isBounded).mp
    (hasContinuousLogOn_iff.mpr ⟨logOnRange, ?_, ?_⟩) hp
  · have hfe := (hf.isClosedEmbedding hfinj).isEmbedding
    rw [← image_univ, hfe.isInducing.continuousOn_image_iff]
    simpa only [logOnRange, Function.extend_comp hfinj] using hL.continuousOn (s := univ)
  · rintro _ ⟨x, rfl⟩
    have hx := congr_fun
      (Complex.isCoveringMap_exp.liftHomotopy_lifts H.toContinuousMap start hstart) (1, x)
    have hLexp : Complex.exp (L x) = f x - p :=
      congrArg Subtype.val (hx.trans (H.apply_one x))
    simpa only [logOnRange, hfinj.extend_apply] using hLexp

end TauCeti
