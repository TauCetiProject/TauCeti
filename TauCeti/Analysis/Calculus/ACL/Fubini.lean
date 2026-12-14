/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ACL.Basic
public import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# `ACL` maps through the faces of a box

Let `Q = Π_j [a_j, b_j]` be a closed coordinate box in `ℝⁿ⁺¹` and `i` a coordinate. A property `P`
of points of `ℝⁿ⁺¹` that depends only on the coordinates other than the `i`-th holds at almost
every point of `Q` exactly when it holds at the points of `Q` over almost every point of the face
`Π_{j ≠ i} [a_j, b_j]`, for the `n`-dimensional measure, provided `aᵢ < bᵢ`
(`TauCeti.ae_restrict_coordinateBox_iff_ae_face`). The proof splits off the `i`-th coordinate
with Fubini's theorem (`MeasureTheory.volume_preserving_piFinSuccAbove`): the exceptional set in
`Q` is the product of `[aᵢ, bᵢ]` with the exceptional set in the face, and the product measure of
a product set is the product of the measures, with no measurability assumption. The splitting is
the volume-preserving measurable equivalence `TauCeti.euclideanSpaceEquivProd i : ℝⁿ⁺¹ ≃ ℝ × ℝⁿ`
(`TauCeti.measurePreserving_euclideanSpaceEquivProd`), from
`TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace`.
Consequently two boxes with the same sides in every direction but the `i`-th, both nondegenerate
in the `i`-th direction, have the same almost-everywhere statements for such a property
(`TauCeti.ae_restrict_coordinateBox_iff_of_face`).

The line function of `u` through `x` in the `i`-th direction is such a property of `x`, so the
condition of `TauCeti.IsACLOn` is equivalent to the classical one of Martio, Rickman and Väisälä:
for every box and every `i`, the line function is absolutely continuous on the segment through
almost every point of the face (`TauCeti.ae_absolutelyContinuousOnInterval_lineFunction_iff`,
`TauCeti.isACLOn_iff_ae_face`).

For a measurable property no such dependence is needed: the coordinates
`((x_j)_{j ≠ i}, xᵢ)` carry the volume on the box to the product of the volumes on the face and on
`[aᵢ, bᵢ]` (`TauCeti.map_restrict_coordinateBox`), so an almost-everywhere statement on the box is
one along almost every segment through almost every point of the face
(`TauCeti.ae_ae_of_ae_restrict_coordinateBox`, `TauCeti.ae_restrict_coordinateBox_of_ae_ae`).

## References

* O. Martio, S. Rickman, J. Väisälä, *Definitions for quasiregular mappings*,
  Ann. Acad. Sci. Fenn. Ser. A I 448 (1969), Definition 2.16.
-/

public section

open MeasureTheory Set

noncomputable section

namespace TauCeti

variable {n : ℕ}

/-- **Fubini for the faces of a box.** Let `P` be a property of points of `ℝⁿ⁺¹` that depends
only on the coordinates other than the `i`-th. If `aᵢ < bᵢ`, then `P` holds at almost every point
of the box `Π_j [a_j, b_j]` iff, for almost every `y` in the face `Π_{j ≠ i} [a_j, b_j]`, it holds
at the point with `i`-th coordinate `t₀` and the other coordinates `y`, for any fixed `t₀`. -/
theorem ae_restrict_coordinateBox_iff_ae_face {a b : Fin (n + 1) → ℝ} {i : Fin (n + 1)}
    (hab : a i < b i) {P : EuclideanSpace ℝ (Fin (n + 1)) → Prop}
    (hP : ∀ x (t : ℝ), P (x + (t - x i) • EuclideanSpace.single i 1) ↔ P x) (t₀ : ℝ) :
    (∀ᵐ x ∂volume.restrict (coordinateBox a b), P x) ↔
      ∀ᵐ y ∂volume.restrict (Icc (fun k ↦ a (i.succAbove k)) (fun k ↦ b (i.succAbove k))),
        P (WithLp.toLp 2 (i.insertNth t₀ y)) := by
  set face : Set (Fin n → ℝ) := Icc (fun k ↦ a (i.succAbove k)) (fun k ↦ b (i.succAbove k))
  set B : Set (Fin n → ℝ) := {y | ¬P (WithLp.toLp 2 (i.insertNth t₀ y))} ∩ face
  -- The exceptional set in the box is the product of `[aᵢ, bᵢ]` with the one in the face.
  have hpre : (euclideanSpaceEquivProd i).symm ⁻¹' ({x | ¬P x} ∩ coordinateBox a b) =
      Icc (a i) (b i) ×ˢ B := by
    ext ⟨t, y⟩
    simp only [mem_preimage, euclideanSpaceEquivProd_symm_apply, mem_inter_iff, mem_ofPred_eq,
      toLp_insertNth_mem_coordinateBox_iff, mem_prod, B, face]
    rw [EuclideanSpace.toLp_insertNth_eq_add_sub_smul_single i t₀ t y, hP]
    tauto
  have hvol : volume ({x | ¬P x} ∩ coordinateBox a b) = ENNReal.ofReal (b i - a i) * volume B := by
    rw [← (measurePreserving_euclideanSpaceEquivProd i).symm.measure_preimage_equiv, hpre,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  rw [ae_iff, Measure.restrict_apply' (measurableSet_coordinateBox a b), ae_iff,
    Measure.restrict_apply' measurableSet_Icc, hvol]
  simp [not_le.2 hab, B, face]

/-- **Fubini across a common face.** Two boxes with the same sides in every direction but the
`i`-th, both nondegenerate in that direction (`aᵢ < bᵢ` and `a'ᵢ < b'ᵢ`), have, for a property `P`
depending only on the coordinates other than the `i`-th, the same almost-everywhere statements. -/
theorem ae_restrict_coordinateBox_iff_of_face {a b a' b' : Fin (n + 1) → ℝ}
    {i : Fin (n + 1)} (hab : a i < b i) (hab' : a' i < b' i) (ha : ∀ j ≠ i, a' j = a j)
    (hb : ∀ j ≠ i, b' j = b j) {P : EuclideanSpace ℝ (Fin (n + 1)) → Prop}
    (hP : ∀ x (t : ℝ), P (x + (t - x i) • EuclideanSpace.single i 1) ↔ P x) :
    (∀ᵐ x ∂volume.restrict (coordinateBox a b), P x) ↔
      ∀ᵐ x ∂volume.restrict (coordinateBox a' b'), P x := by
  rw [ae_restrict_coordinateBox_iff_ae_face hab hP 0,
    ae_restrict_coordinateBox_iff_ae_face hab' hP 0]
  have h₁ : (fun k ↦ a' (i.succAbove k)) = fun k ↦ a (i.succAbove k) :=
    funext fun k ↦ ha _ (Fin.succAbove_ne i k)
  have h₂ : (fun k ↦ b' (i.succAbove k)) = fun k ↦ b (i.succAbove k) :=
    funext fun k ↦ hb _ (Fin.succAbove_ne i k)
  rw [h₁, h₂]

/-- **Line functions through the faces of a box.** If `aᵢ < bᵢ`, the line function of `u` in the
`i`-th direction is absolutely continuous on `[aᵢ, bᵢ]` through almost every point of the box
`Π_j [a_j, b_j]` iff it is so through almost every point of the face `Π_{j ≠ i} [a_j, b_j]`,
placed at any fixed `i`-th coordinate `t₀`. -/
theorem ae_absolutelyContinuousOnInterval_lineFunction_iff {F : Type*} [NormedAddCommGroup F]
    (u : EuclideanSpace ℝ (Fin (n + 1)) → F) {a b : Fin (n + 1) → ℝ} {i : Fin (n + 1)}
    (hab : a i < b i) (t₀ : ℝ) :
    (∀ᵐ x ∂volume.restrict (coordinateBox a b),
        AbsolutelyContinuousOnInterval (lineFunction u x i) (a i) (b i)) ↔
      ∀ᵐ y ∂volume.restrict (Icc (fun k ↦ a (i.succAbove k)) (fun k ↦ b (i.succAbove k))),
        AbsolutelyContinuousOnInterval (lineFunction u (WithLp.toLp 2 (i.insertNth t₀ y)) i)
          (a i) (b i) :=
  ae_restrict_coordinateBox_iff_ae_face hab
    (fun x t ↦ by rw [lineFunction_add_smul_single]) t₀

/-- **The classical form of `ACL`.** A map is `ACL` on `Ω ⊆ ℝⁿ⁺¹` iff it is continuous on `Ω` and,
for every closed coordinate box `Π_j [a_j, b_j] ⊆ Ω` with `a_j < b_j` and every `i`, its line
function in the `i`-th direction is absolutely continuous on `[aᵢ, bᵢ]` through almost every point
of the face `Π_{j ≠ i} [a_j, b_j]`, placed at `i`-th coordinate `aᵢ`. -/
theorem isACLOn_iff_ae_face {F : Type*} [NormedAddCommGroup F]
    {u : EuclideanSpace ℝ (Fin (n + 1)) → F} {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    IsACLOn u Ω ↔ ContinuousOn u Ω ∧ ∀ a b : Fin (n + 1) → ℝ, (∀ j, a j < b j) →
      coordinateBox a b ⊆ Ω → ∀ i,
        ∀ᵐ y ∂volume.restrict (Icc (fun k ↦ a (i.succAbove k)) (fun k ↦ b (i.succAbove k))),
          AbsolutelyContinuousOnInterval
            (lineFunction u (WithLp.toLp 2 (i.insertNth (a i) y)) i) (a i) (b i) := by
  refine ⟨fun hu ↦ ⟨hu.continuousOn, fun a b hab hQ i ↦
    (ae_absolutelyContinuousOnInterval_lineFunction_iff u (hab i) (a i)).1
      (hu.ae_absolutelyContinuousOnInterval a b hab hQ i)⟩, fun ⟨hc, h⟩ ↦ ⟨hc, fun a b hab hQ i ↦
    (ae_absolutelyContinuousOnInterval_lineFunction_iff u (hab i) (a i)).2 (h a b hab hQ i)⟩⟩

/-- The coordinates `(x_j)_{j ≠ i}` of a point `x` of `ℝⁿ⁺¹`, its projection to the face
orthogonal to the `i`-th basis vector, depend smoothly on `x`. -/
theorem contDiff_removeNth_ofLp (i : Fin (n + 1)) {k : WithTop ℕ∞} :
    ContDiff ℝ k fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ i.removeNth (WithLp.ofLp x) :=
  contDiff_pi.2 fun j ↦ by
    simpa [Fin.removeNth] using (EuclideanSpace.proj (𝕜 := ℝ) (i.succAbove j)).contDiff

/-- The line function of `f` in the `i`-th direction through the point with `i`-th coordinate
`t₀` and remaining coordinates `y` is `t ↦ f` at the point with `i`-th coordinate `t` and remaining
coordinates `y`. -/
theorem lineFunction_toLp_insertNth {F : Type*} (f : EuclideanSpace ℝ (Fin (n + 1)) → F)
    (i : Fin (n + 1)) (y : Fin n → ℝ) (t₀ : ℝ) :
    lineFunction f (WithLp.toLp 2 (i.insertNth t₀ y)) i =
      fun t ↦ f ((euclideanSpaceEquivProd i).symm (t, y)) := by
  funext t
  rw [lineFunction_apply, euclideanSpaceEquivProd_symm_apply,
    EuclideanSpace.toLp_insertNth_eq_add_sub_smul_single i t₀ t y]

/-- Over a point `y` of the face `Π_{j ≠ i} [a_j, b_j]`, the cut-off of `f` to the box, read along
the segment through `y` in the `i`-th direction, is the cut-off of `t ↦ f(t, y)` to the side
`[aᵢ, bᵢ]`. -/
theorem indicator_coordinateBox_euclideanSpaceEquivProd_symm {M : Type*} [Zero M]
    {a b : Fin (n + 1) → ℝ} {i : Fin (n + 1)} {y : Fin n → ℝ}
    (hy : y ∈ Icc (fun k ↦ a (i.succAbove k)) (fun k ↦ b (i.succAbove k)))
    (f : EuclideanSpace ℝ (Fin (n + 1)) → M) (t : ℝ) :
    (coordinateBox a b).indicator f ((euclideanSpaceEquivProd i).symm (t, y)) =
      (Icc (a i) (b i)).indicator (fun t ↦ f ((euclideanSpaceEquivProd i).symm (t, y))) t := by
  by_cases ht : t ∈ Icc (a i) (b i)
  · rw [indicator_of_mem ht, indicator_of_mem]
    rw [euclideanSpaceEquivProd_symm_apply, toLp_insertNth_mem_coordinateBox_iff]
    exact ⟨ht, hy⟩
  · rw [indicator_of_notMem ht, indicator_of_notMem]
    rw [euclideanSpaceEquivProd_symm_apply, toLp_insertNth_mem_coordinateBox_iff]
    exact fun h ↦ ht h.1

/-- **Fubini's theorem on a box.** The coordinates `((x_j)_{j ≠ i}, xᵢ)` of a point of the box
`Π_j [a_j, b_j]` carry its volume to the product of the volumes of the face `Π_{j ≠ i} [a_j, b_j]`
and of the side `[aᵢ, bᵢ]`. -/
theorem map_restrict_coordinateBox (a b : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (volume.restrict (coordinateBox a b)).map
        ((euclideanSpaceEquivProd i).trans MeasurableEquiv.prodComm) =
      (volume.restrict (Icc (fun k ↦ a (i.succAbove k)) (fun k ↦ b (i.succAbove k)))).prod
        (volume.restrict (Icc (a i) (b i))) := by
  set e := (euclideanSpaceEquivProd i).trans MeasurableEquiv.prodComm
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    (Measure.measurePreserving_swap).comp (measurePreserving_euclideanSpaceEquivProd i)
  have hpre : e ⁻¹' (Icc (fun k ↦ a (i.succAbove k)) (fun k ↦ b (i.succAbove k)) ×ˢ
      Icc (a i) (b i)) = coordinateBox a b := by
    ext x
    simp [e, MeasurableEquiv.prodComm, mem_coordinateBox, Fin.forall_iff_succAbove i, and_comm,
      Pi.le_def, forall_and, Fin.removeNth]
  rw [Measure.prod_restrict, ← hmp.map_eq,
    Measure.restrict_map e.measurable (measurableSet_Icc.prod measurableSet_Icc), hpre]

/-- **Fubini's theorem on a box, almost everywhere.** A property holding at almost every point of
the box `Π_j [a_j, b_j]` holds, over almost every point `y` of the face `Π_{j ≠ i} [a_j, b_j]`, at
almost every point of the segment through `y` in the `i`-th direction. -/
theorem ae_ae_of_ae_restrict_coordinateBox {a b : Fin (n + 1) → ℝ} (i : Fin (n + 1))
    {P : EuclideanSpace ℝ (Fin (n + 1)) → Prop}
    (h : ∀ᵐ x ∂volume.restrict (coordinateBox a b), P x) :
    ∀ᵐ y ∂volume.restrict (Icc (fun k ↦ a (i.succAbove k)) (fun k ↦ b (i.succAbove k))),
      ∀ᵐ t ∂volume.restrict (Icc (a i) (b i)), P ((euclideanSpaceEquivProd i).symm (t, y)) := by
  set e := (euclideanSpaceEquivProd i).trans MeasurableEquiv.prodComm
  have : ∀ᵐ q ∂(volume.restrict (coordinateBox a b)).map e, P (e.symm q) :=
    e.measurableEmbedding.ae_map_iff.2 (by simpa using h)
  rw [map_restrict_coordinateBox] at this
  simpa only [e, euclideanSpaceEquivProd_trans_prodComm_symm_apply] using
    Measure.ae_ae_of_ae_prod this

/-- **Fubini's theorem on a box, almost everywhere, conversely.** A measurable property holding,
over almost every point `y` of the face `Π_{j ≠ i} [a_j, b_j]`, at almost every point of the
segment through `y` in the `i`-th direction, holds at almost every point of the box
`Π_j [a_j, b_j]`. -/
theorem ae_restrict_coordinateBox_of_ae_ae {a b : Fin (n + 1) → ℝ} {i : Fin (n + 1)}
    {P : EuclideanSpace ℝ (Fin (n + 1)) → Prop} (hP : MeasurableSet {x | P x})
    (h : ∀ᵐ y ∂volume.restrict (Icc (fun k ↦ a (i.succAbove k)) (fun k ↦ b (i.succAbove k))),
      ∀ᵐ t ∂volume.restrict (Icc (a i) (b i)), P ((euclideanSpaceEquivProd i).symm (t, y))) :
    ∀ᵐ x ∂volume.restrict (coordinateBox a b), P x := by
  set e := (euclideanSpaceEquivProd i).trans MeasurableEquiv.prodComm
  have : ∀ᵐ q ∂(volume.restrict (coordinateBox a b)).map e, P (e.symm q) := by
    rw [map_restrict_coordinateBox,
      Measure.ae_prod_iff_ae_ae (p := fun q ↦ P (e.symm q)) (hP.preimage e.symm.measurable)]
    simpa only [e, euclideanSpaceEquivProd_trans_prodComm_symm_apply] using h
  simpa using e.measurableEmbedding.ae_map_iff.1 this

end TauCeti
