/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Cell.Width
public import TauCeti.Topology.CWComplex.Abstract.FiberwiseCell.Reattachment.Inv
public import TauCeti.Topology.Homotopy.Homotopic.Rel

/-!
# Reattaching Morse cells along a homotopy of characteristic maps

Passing a critical level `c` of a Morse function attaches one cell at each critical point on the
level (`TauCeti.morseCellAttachment`), but the attaching maps depend on the chosen normal-form
charts. This file compares the attachments built from two chart families `φ₀` and `φ₁` with the
same indices, following Milnor's Lemma 3.6.

Write `M_a = {f ≤ a}`, `χⱼ i : (D^{k i}, ∂D^{k i}) → (M_{c+ε}, M_{c-ε})` for the characteristic
maps of the cells and `αⱼ i` for their attaching maps. Suppose given, for each chart index `i`, a
self-map `h i` of the pair `(D^{k i}, ∂D^{k i})` and a homotopy of maps of pairs
`K i : χ₁ i ≃ χ₀ i ∘ h i`, that is, a homotopy whose restriction `H i` to the boundary sphere stays
in the lower sublevel `M_{c-ε}`. Then `H i` is a homotopy from `α₁ i` to `α₀ i ∘ h i`, and the
*reattachment map*

`E : M_{c-ε} ∪_{α₁} ⨆ᵢ D^{k i} → M_{c-ε} ∪_{α₀} ⨆ᵢ D^{k i}`

(`TauCeti.morseCellReattachment`) is the identity on `M_{c-ε}`, sends a point `x` of the disc of
`i` with `‖x‖ ≤ 1/2` to the point `h i (2x)` of the disc of `i`, and sends a point with
`1/2 ≤ ‖x‖` to the point `H i (2 - 2‖x‖, x/‖x‖)` of `M_{c-ε}`. These pieces agree on the seam
`‖x‖ = 1/2`, because `H i (1, ·) = α₀ i ∘ h i` and `h i` preserves the boundary sphere, and on the
attaching sphere `‖x‖ = 1`, because `H i (0, ·) = α₁ i`. It is the fiberwise reattachment map
`TauCeti.fiberwiseCellReattachment` over a point. When `0 < ε`, any self-map `h i` of the
disc admitting such a homotopy `K i` preserves the boundary sphere: at the end of `K i` the sphere
is sent by `χ₀ i ∘ h i` into `M_{c-ε}`, which `χ₀ i` meets exactly on the sphere.

Composed with the handle-to-cell comparison `Φ₀ : M_{c-ε} ∪_{α₀} ⨆ᵢ D^{k i} → M_{c+ε}`
(`TauCeti.morseCellComparison`), the map `E` reads `K i` along the map
`x ↦ (τ x, ρ x)` from the disc to the cylinder `I × D^{k i}`, where `τ x = 1` and `ρ x = 2x` for
`‖x‖ ≤ 1/2` and `τ x = 2 - 2‖x‖` and `ρ x = x/‖x‖` for `1/2 ≤ ‖x‖`. On the boundary sphere this
map is `x ↦ (0, x)`, so the straight-line homotopy to `x ↦ (0, x)` in the convex cylinder fixes
the boundary sphere. Through `K i`, it gives a homotopy from `Φ₀ ∘ E` to `Φ₁` relative to the
lower sublevel (`TauCeti.homotopicRel_morseCellReattachment_comp_morseCellComparison`), which is
the homotopy `TauCeti.fiberwiseCellReattachmentHomotopy` over a point.

Consequently, if `g₀` is a left homotopy inverse of `Φ₀` relative to the lower sublevel, then `E`
is homotopic to `g₀ ∘ Φ₁` relative to the lower sublevel. Milnor's cell attachment theorem supplies
homotopy inverses of the comparison maps, relative to the lower sublevel, for every admissible
width, at which the targets of the charts contain the closed negative-coordinate discs of radius
`√ε` (`TauCeti.exists_morseCellAttachment_homotopyEquiv`). From this:

* `E` is a homotopy equivalence whose homotopy inverse and both homotopies fix the lower sublevel;
* the relative homotopy class of `E` does not depend on the homotopies `K i`;
* for three chart families the reattachment maps compose up to homotopy relative to the lower
  sublevel.

When every `h i` is a linear isometry `e i` of the disc, as for the polar factors of the
transitions of two Morse charts, no (left) homotopy inverse of `Φ₀` is needed: the reattachment
map of the inverse isometries `(e i)⁻¹` and of the reversed homotopies
`(t, x) ↦ K i (1 - t, (e i)⁻¹ x)` is a homotopy inverse of `E` relative to the lower sublevel. This
is the inverse `TauCeti.fiberwiseCellReattachmentInv` of a fiberwise reattachment map over a point.
Then `E` is a homotopy equivalence relative to `M_{c-ε}` with no smoothness of `f`, compactness of
the band or charts around its critical points.

## Main definitions

* `TauCeti.morseCellReattachment`: the reattachment map
  `M_{c-ε} ∪_{α₁} ⨆ᵢ D^{k i} → M_{c-ε} ∪_{α₀} ⨆ᵢ D^{k i}` of a family of homotopies of pairs
  `χ₁ i ≃ χ₀ i ∘ h i`.

## Main results

* `TauCeti.homotopicRel_morseCellReattachment_comp_morseCellComparison`: `Φ₀ ∘ E` is homotopic to
  `Φ₁` relative to the lower sublevel.
* `TauCeti.homotopicRel_morseCellReattachment_of_homotopicRel_comp`: for a left homotopy inverse
  `g₀` of `Φ₀`, `E` is homotopic to `g₀ ∘ Φ₁` relative to the lower sublevel.
* `TauCeti.homotopicRel_morseCellReattachment_morseCellReattachment_of_homotopicRel_comp`: two
  reattachment maps between the same attachments are homotopic relative to the lower sublevel,
  provided `Φ₀` has a left homotopy inverse.
* `TauCeti.homotopicRel_morseCellReattachment_comp_morseCellReattachment_of_homotopicRel_comp`:
  reattachment maps compose up to homotopy relative to the lower sublevel, provided `Φ₀` has a left
  homotopy inverse.
* `TauCeti.exists_homotopicRel_morseCellReattachment_comp`: **Milnor's Lemma 3.6 for Morse
  cells.** For chart families at an admissible width, the reattachment map is a homotopy
  equivalence relative to the lower sublevel.
* `TauCeti.exists_homotopicRel_morseCellReattachment_comp_of_linearIsometryEquiv`: when the
  self-maps of the discs are linear isometries, the reattachment map is a homotopy equivalence
  relative to the lower sublevel, with no hypothesis on the comparison maps.
* `TauCeti.homotopicRel_morseCellReattachment_morseCellReattachment`: for chart
  families at an admissible width, the relative homotopy class of the reattachment map does not
  depend on the homotopies of characteristic maps.
* `TauCeti.homotopicRel_morseCellReattachment_comp_morseCellReattachment`: for chart
  families at an admissible width, reattachment maps compose up to homotopy relative to the lower
  sublevel.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Lemma 3.6 and Remark 3.3.
-/

public section

noncomputable section

open Function Set Metric Topology CategoryTheory
open scoped ContDiff Manifold

universe u

namespace TauCeti

variable {M : Type u} [TopologicalSpace M] {n : ℕ} {ι : Type u} {f : M → ℝ} {c ε : ℝ}

section Fiberwise

/-! The cell attachment of a chart family is the fiberwise cell attachment over a point, with the
lower sublevel `M_{c-ε}` viewed inside the upper sublevel `M_{c+ε}`. -/

variable (φ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (k : ι → ℕ)
  (hk : ∀ i, k i ≤ n) (hε : 0 ≤ ε)
  (hdisc : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ i).target)
  (hf : ∀ i, ∀ y ∈ (φ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ i y j ^ 2)

/-- The inclusion of the lower sublevel `M_{c-ε}` over a point, into `PUnit × M_{c-ε}` with
`M_{c-ε}` viewed inside `M_{c+ε}`. -/
private def morseFiberwiseBase :
    C({x | f x ≤ c - ε}, PUnit.{u + 1} × {y : {x | f x ≤ c + ε} | f y ≤ c - ε}) :=
  (ContinuousMap.const _ PUnit.unit).prodMk
    (sublevelInclusionHomeomorph f (c - ε) (c + ε) (by linarith)).toContinuousMap

/-- The projection of `PUnit × M_{c-ε}`, with `M_{c-ε}` viewed inside `M_{c+ε}`, to the lower
sublevel `M_{c-ε}`: the inverse of `TauCeti.morseFiberwiseBase`. -/
private def morseFiberwiseBaseInv :
    C(PUnit.{u + 1} × {y : {x | f x ≤ c + ε} | f y ≤ c - ε}, {x | f x ≤ c - ε}) :=
  (sublevelInclusionHomeomorph f (c - ε) (c + ε) (by linarith)).symm.toContinuousMap.comp
    ContinuousMap.snd

private theorem morseFiberwiseBase_apply (x : {x | f x ≤ c - ε}) :
    morseFiberwiseBase hε x =
      (PUnit.unit, sublevelInclusionHomeomorph f (c - ε) (c + ε) (by linarith) x) :=
  rfl

private theorem morseFiberwiseBaseInv_morseFiberwiseBase (p : PUnit.{u + 1})
    (x : {x | f x ≤ c - ε}) : morseFiberwiseBaseInv hε (p, (morseFiberwiseBase hε x).2) = x :=
  Homeomorph.symm_apply_apply _ x

private theorem coe_morseFiberwiseBaseInv (p : PUnit.{u + 1})
    (y : {y : {x | f x ≤ c + ε} | f y ≤ c - ε}) :
    (morseFiberwiseBaseInv hε (p, y) : M) = y :=
  coe_sublevelInclusionHomeomorph_symm_apply f _ y

/-- The attaching maps of the cells of `φ`, as families over a point: the attaching family of `φ`
viewed as a constant family of charts. -/
private abbrev morseFiberwiseAttachingMap :=
  morseFamilyAttachingMap (fun (_ : PUnit.{u + 1}) ↦ φ) k hk hε (fun _ ↦ hdisc) (fun _ ↦ hf)
    (continuousOn_symm_const φ hdisc)

/-- The characteristic maps of the cells of `φ`, as families over a point: the characteristic
family of `φ` viewed as a constant family of charts. -/
private abbrev morseFiberwiseCharacteristicMap :=
  morseFamilyCharacteristicMap (fun (_ : PUnit.{u + 1}) ↦ φ) k hk hε (fun _ ↦ hdisc)
    (fun _ ↦ hf) (continuousOn_symm_const φ hdisc)

private theorem morseFiberwiseBaseInv_morseFiberwiseAttachingMap (i : ι) (p q : PUnit.{u + 1})
    (s : TopCat.diskBoundary.{u} (k i)) :
    morseFiberwiseBaseInv hε (q, morseFiberwiseAttachingMap φ k hk hε hdisc hf i (p, s)) =
      (φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i) s := by
  rw [morseFamilyAttachingMap_const_apply]
  exact Homeomorph.symm_apply_apply _ _

/-- The map from the cell attachment of `φ` to the fiberwise cell attachment over a point. -/
private def morseCellAttachmentToFiberwise :
    morseCellAttachment φ k hk hε hdisc hf ⟶
      fiberwiseCellAttachment (morseFiberwiseAttachingMap φ k hk hε hdisc hf) :=
  morseCellAttachmentDesc φ k hk hε hdisc hf
    (TopCat.ofHom (morseFiberwiseBase hε) ≫ fiberwiseCellAttachmentIncl _)
    (fun i ↦ TopCat.ofHom (ContinuousMap.const _ PUnit.unit |>.prodMk (ContinuousMap.id _)) ≫
      fiberwiseCellAttachmentCell _ i) fun i ↦ by
    ext s
    refine ((fiberwiseCellAttachmentCell_diskBoundaryInclusion _ i PUnit.unit s).trans ?_).symm
    rw [morseFamilyAttachingMap_const_apply, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, TopCat.ofHom_apply, morseFiberwiseBase_apply]

/-- The map from the fiberwise cell attachment over a point to the cell attachment of `φ`. -/
private def morseCellAttachmentOfFiberwise :
    fiberwiseCellAttachment (morseFiberwiseAttachingMap φ k hk hε hdisc hf) ⟶
      morseCellAttachment φ k hk hε hdisc hf :=
  fiberwiseCellAttachmentDesc _
    (TopCat.ofHom (morseFiberwiseBaseInv hε) ≫ morseCellAttachmentIncl φ k hk hε hdisc hf)
    (fun i ↦ TopCat.ofHom ContinuousMap.snd ≫ morseCellAttachmentCell φ k hk hε hdisc hf i)
    fun i p s ↦ by
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, TopCat.ofHom_apply,
        TopCat.ofHom_apply, ContinuousMap.snd_apply,
        morseFiberwiseBaseInv_morseFiberwiseAttachingMap]
      exact (morseCellAttachmentIncl_morseAttachingMap φ k hk hdisc hf hε i s).symm

private theorem morseCellAttachmentToFiberwise_morseCellAttachmentIncl (x : {x | f x ≤ c - ε}) :
    morseCellAttachmentToFiberwise φ k hk hε hdisc hf
        (morseCellAttachmentIncl φ k hk hε hdisc hf x) =
      fiberwiseCellAttachmentIncl _ (morseFiberwiseBase hε x) :=
  ConcreteCategory.congr_hom (morseCellAttachmentIncl_desc _ _ _ _ _ _ _ _ _) x

private theorem morseCellAttachmentToFiberwise_morseCellAttachmentCell (i : ι)
    (w : TopCat.disk.{u} (k i)) :
    morseCellAttachmentToFiberwise φ k hk hε hdisc hf
        (morseCellAttachmentCell φ k hk hε hdisc hf i w) =
      fiberwiseCellAttachmentCell _ i (PUnit.unit, w) :=
  ConcreteCategory.congr_hom (morseCellAttachmentCell_desc _ _ _ _ _ _ _ _ _ i) w

private theorem morseCellAttachmentOfFiberwise_fiberwiseCellAttachmentIncl
    (x : PUnit.{u + 1} × {y : {x | f x ≤ c + ε} | f y ≤ c - ε}) :
    morseCellAttachmentOfFiberwise φ k hk hε hdisc hf (fiberwiseCellAttachmentIncl _ x) =
      morseCellAttachmentIncl φ k hk hε hdisc hf (morseFiberwiseBaseInv hε x) :=
  ConcreteCategory.congr_hom (fiberwiseCellAttachmentIncl_desc _ _ _ _) x

private theorem morseCellAttachmentOfFiberwise_fiberwiseCellAttachmentCell (i : ι)
    (x : PUnit.{u + 1} × TopCat.disk.{u} (k i)) :
    morseCellAttachmentOfFiberwise φ k hk hε hdisc hf (fiberwiseCellAttachmentCell _ i x) =
      morseCellAttachmentCell φ k hk hε hdisc hf i x.2 :=
  ConcreteCategory.congr_hom (fiberwiseCellAttachmentCell_desc _ _ _ _ i) x

private theorem morseCellAttachmentOfFiberwise_morseCellAttachmentToFiberwise
    (y : morseCellAttachment φ k hk hε hdisc hf) :
    morseCellAttachmentOfFiberwise φ k hk hε hdisc hf
      (morseCellAttachmentToFiberwise φ k hk hε hdisc hf y) = y := by
  obtain ⟨x, rfl⟩ | hy :=
    (range_morseCellAttachmentIncl_union_iUnion_range_morseCellAttachmentCell φ k hk hdisc hf
      hε).symm ▸ mem_univ y
  · rw [morseCellAttachmentToFiberwise_morseCellAttachmentIncl,
      morseCellAttachmentOfFiberwise_fiberwiseCellAttachmentIncl,
      morseFiberwiseBaseInv_morseFiberwiseBase]
  · obtain ⟨i, w, rfl⟩ := mem_iUnion.1 hy
    rw [morseCellAttachmentToFiberwise_morseCellAttachmentCell,
      morseCellAttachmentOfFiberwise_fiberwiseCellAttachmentCell]

private theorem morseCellAttachmentToFiberwise_morseCellAttachmentOfFiberwise
    (y : fiberwiseCellAttachment (morseFiberwiseAttachingMap φ k hk hε hdisc hf)) :
    morseCellAttachmentToFiberwise φ k hk hε hdisc hf
      (morseCellAttachmentOfFiberwise φ k hk hε hdisc hf y) = y := by
  refine fiberwiseCellAttachment_induction _ (fun x ↦ ?_) (fun i x ↦ ?_) y
  · rw [morseCellAttachmentOfFiberwise_fiberwiseCellAttachmentIncl,
      morseCellAttachmentToFiberwise_morseCellAttachmentIncl, morseFiberwiseBase_apply]
    exact congrArg _ (Prod.ext rfl (Homeomorph.apply_symm_apply _ x.2))
  · rw [morseCellAttachmentOfFiberwise_fiberwiseCellAttachmentCell,
      morseCellAttachmentToFiberwise_morseCellAttachmentCell]

@[reassoc]
private theorem morseCellAttachmentOfFiberwise_comp_morseCellAttachmentToFiberwise :
    morseCellAttachmentOfFiberwise φ k hk hε hdisc hf ≫
        morseCellAttachmentToFiberwise φ k hk hε hdisc hf = 𝟙 _ := by
  ext y
  exact morseCellAttachmentToFiberwise_morseCellAttachmentOfFiberwise φ k hk hε hdisc hf y

/-- A self-map of the fiberwise cell attachment over a point which is homotopic to the identity
relative to the lower sublevel, read on the cell attachment of `φ`, is homotopic to the identity
relative to the lower sublevel. -/
private theorem homotopicRel_morseCellAttachmentToFiberwise_comp_comp
    {F : fiberwiseCellAttachment (morseFiberwiseAttachingMap φ k hk hε hdisc hf) ⟶
      fiberwiseCellAttachment (morseFiberwiseAttachingMap φ k hk hε hdisc hf)}
    (hF : F.hom.HomotopicRel (ContinuousMap.id _)
      (range (fiberwiseCellAttachmentIncl (morseFiberwiseAttachingMap φ k hk hε hdisc hf)))) :
    (morseCellAttachmentToFiberwise φ k hk hε hdisc hf ≫ F ≫
        morseCellAttachmentOfFiberwise φ k hk hε hdisc hf).hom.HomotopicRel (ContinuousMap.id _)
      (range (morseCellAttachmentIncl φ k hk hε hdisc hf)) := by
  have h := ((hF.comp_continuousMap (morseCellAttachmentOfFiberwise φ k hk hε hdisc hf).hom).precomp
    (morseCellAttachmentToFiberwise φ k hk hε hdisc hf).hom).mono
    (T := range (morseCellAttachmentIncl φ k hk hε hdisc hf)) (by
      rintro _ ⟨x, rfl⟩
      exact ⟨_, (morseCellAttachmentToFiberwise_morseCellAttachmentIncl _ _ _ _ _ _ x).symm⟩)
  convert h using 1
  exact ContinuousMap.ext fun y ↦
    (morseCellAttachmentOfFiberwise_morseCellAttachmentToFiberwise φ k hk hε hdisc hf y).symm

/-- The comparison map of `φ` is the comparison map of the fiberwise cell attachment over a point,
read in `M_{c+ε}`. -/
private theorem morseCellComparison_morseCellAttachmentOfFiberwise
    (y : fiberwiseCellAttachment (morseFiberwiseAttachingMap φ k hk hε hdisc hf)) :
    morseCellComparison φ k hk hε hdisc hf (morseCellAttachmentOfFiberwise φ k hk hε hdisc hf y) =
      (fiberwiseCellComparison _ (morseFiberwiseCharacteristicMap φ k hk hε hdisc hf)
        (morseFamilyCharacteristicMap_diskBoundaryInclusion (P := PUnit.{u + 1}) _ k hk hε _ _ _)
        y).2 := by
  refine fiberwiseCellAttachment_induction _ (fun x ↦ ?_) (fun i x ↦ ?_) y
  · rw [morseCellAttachmentOfFiberwise_fiberwiseCellAttachmentIncl,
      fiberwiseCellComparison_fiberwiseCellAttachmentIncl]
    exact Subtype.ext ((coe_morseCellComparison_morseCellAttachmentIncl _ _ _ _ _ hε _).trans
      (coe_morseFiberwiseBaseInv hε x.1 x.2))
  · rw [morseCellAttachmentOfFiberwise_fiberwiseCellAttachmentCell,
      fiberwiseCellComparison_fiberwiseCellAttachmentCell]
    rw [morseFamilyCharacteristicMap_apply]
    exact ConcreteCategory.congr_hom
      (morseCellAttachmentCell_comp_morseCellComparison φ k hk hdisc hf hε i) x.2

end Fiberwise

section Reattachment

open unitInterval

variable (φ₀ φ₁ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (k : ι → ℕ)
  (hk : ∀ i, k i ≤ n) (hε : 0 ≤ ε)
  (hdisc₀ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ₀ i).target)
  (hdisc₁ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ₁ i).target)
  (hf₀ : ∀ i, ∀ y ∈ (φ₀ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ₀ i y j ^ 2)
  (hf₁ : ∀ i, ∀ y ∈ (φ₁ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ₁ i y j ^ 2)
  (h : ∀ i, TopCat.disk.{u} (k i) ⟶ TopCat.disk.{u} (k i))
  (hh : ∀ i, MapsTo (h i) (range (TopCat.diskBoundaryInclusion (k i)))
    (range (TopCat.diskBoundaryInclusion (k i))))
  (K : ∀ i, ((φ₁ i).morseCharacteristicMap (hk i) hε (hdisc₁ i) (hf₁ i)).hom.Homotopy
    (h i ≫ (φ₀ i).morseCharacteristicMap (hk i) hε (hdisc₀ i) (hf₀ i)).hom)
  (hK : ∀ i t (s : TopCat.diskBoundary.{u} (k i)),
    f (K i (t, TopCat.diskBoundaryInclusion (k i) s)) ≤ c - ε)

/-- The homotopy `K i : χ₁ i ≃ χ₀ i ∘ h i`, as a family over a point. -/
private def morseFiberwiseHomotopy (i : ι) :
    (morseFiberwiseCharacteristicMap φ₁ k hk hε hdisc₁ hf₁ i).Homotopy
      ((morseFiberwiseCharacteristicMap φ₀ k hk hε hdisc₀ hf₀ i).comp
        (ContinuousMap.fst.prodMk ((h i).hom.comp ContinuousMap.snd))) :=
  ((K i).compContinuousMap ContinuousMap.snd).cast
    (ContinuousMap.ext fun q ↦ (morseFamilyCharacteristicMap_apply (fun _ ↦ φ₁) k hk hε
      (fun _ ↦ hdisc₁) (fun _ ↦ hf₁) (continuousOn_symm_const φ₁ hdisc₁) i q).symm)
    (ContinuousMap.ext fun q ↦ (morseFamilyCharacteristicMap_apply (fun _ ↦ φ₀) k hk hε
      (fun _ ↦ hdisc₀) (fun _ ↦ hf₀) (continuousOn_symm_const φ₀ hdisc₀) i (q.1, h i q.2)).symm)

private theorem morseFiberwiseHomotopy_apply (i : ι) (t : I)
    (x : PUnit.{u + 1} × TopCat.disk.{u} (k i)) :
    morseFiberwiseHomotopy φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h K i (t, x) = K i (t, x.2) :=
  rfl

include hK in
/-- The homotopies `K i`, as families over a point, keep the boundary spheres in `M_{c-ε}`. -/
private theorem morseFiberwiseHomotopy_mem (i : ι) (t : I) (p : PUnit.{u + 1})
    (s : TopCat.diskBoundary.{u} (k i)) :
    morseFiberwiseHomotopy φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h K i
        (t, (p, TopCat.diskBoundaryInclusion (k i) s)) ∈
      {y : {x | f x ≤ c + ε} | f y ≤ c - ε} := by
  rw [morseFiberwiseHomotopy_apply]
  exact hK i t s

include hh in
/-- The self-maps `h i` of the disc pairs, as families over a point, preserve the boundary
spheres. -/
private theorem mapsTo_morseFiberwise (i : ι) (p : PUnit.{u + 1}) :
    MapsTo (fun w ↦ ((h i).hom.comp ContinuousMap.snd) (p, w))
      (range (TopCat.diskBoundaryInclusion (k i))) (range (TopCat.diskBoundaryInclusion (k i))) :=
  fun _ hw ↦ hh i hw

/-- The reattachment map over a point, between the fiberwise cell attachments of `φ₁` and `φ₀`. -/
private def morseFiberwiseReattachment :
    fiberwiseCellAttachment (morseFiberwiseAttachingMap φ₁ k hk hε hdisc₁ hf₁) ⟶
      fiberwiseCellAttachment (morseFiberwiseAttachingMap φ₀ k hk hε hdisc₀ hf₀) :=
  fiberwiseCellReattachment (morseFiberwiseAttachingMap φ₀ k hk hε hdisc₀ hf₀)
    (morseFiberwiseAttachingMap φ₁ k hk hε hdisc₁ hf₁)
    (morseFiberwiseCharacteristicMap φ₀ k hk hε hdisc₀ hf₀)
    (morseFiberwiseCharacteristicMap φ₁ k hk hε hdisc₁ hf₁)
    (morseFamilyCharacteristicMap_diskBoundaryInclusion (P := PUnit.{u + 1}) _ k hk hε _ _ _)
    (morseFamilyCharacteristicMap_diskBoundaryInclusion (P := PUnit.{u + 1}) _ k hk hε _ _ _)
    (fun i ↦ (h i).hom.comp ContinuousMap.snd) (mapsTo_morseFiberwise k h hh)
    (morseFiberwiseHomotopy φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h K)
    (morseFiberwiseHomotopy_mem φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h K hK)

/-- The inverse over a point of the reattachment map along linear isometries `e i` of the discs:
the reattachment map of the inverse isometries and of the reversed homotopies. -/
private def morseFiberwiseReattachmentInv
    (e : ∀ i, EuclideanSpace ℝ (Fin (k i)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k i)))
    (he : ∀ i w, ((h i w).down : EuclideanSpace ℝ (Fin (k i))) = e i w.down) :
    fiberwiseCellAttachment (morseFiberwiseAttachingMap φ₀ k hk hε hdisc₀ hf₀) ⟶
      fiberwiseCellAttachment (morseFiberwiseAttachingMap φ₁ k hk hε hdisc₁ hf₁) :=
  fiberwiseCellReattachmentInv (morseFiberwiseAttachingMap φ₀ k hk hε hdisc₀ hf₀)
    (morseFiberwiseAttachingMap φ₁ k hk hε hdisc₁ hf₁)
    (morseFiberwiseCharacteristicMap φ₀ k hk hε hdisc₀ hf₀)
    (morseFiberwiseCharacteristicMap φ₁ k hk hε hdisc₁ hf₁)
    (morseFamilyCharacteristicMap_diskBoundaryInclusion (P := PUnit.{u + 1}) _ k hk hε _ _ _)
    (morseFamilyCharacteristicMap_diskBoundaryInclusion (P := PUnit.{u + 1}) _ k hk hε _ _ _)
    (fun i ↦ (h i).hom.comp ContinuousMap.snd)
    (morseFiberwiseHomotopy φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h K)
    (morseFiberwiseHomotopy_mem φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h K hK) (fun i _ ↦ e i)
    (fun i _ w ↦ he i w)

private theorem morseFiberwiseReattachmentInv_fiberwiseCellAttachmentIncl
    (e : ∀ i, EuclideanSpace ℝ (Fin (k i)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k i)))
    (he : ∀ i w, ((h i w).down : EuclideanSpace ℝ (Fin (k i))) = e i w.down)
    (x : PUnit.{u + 1} × {y : {x | f x ≤ c + ε} | f y ≤ c - ε}) :
    morseFiberwiseReattachmentInv φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h K hK e he
        (fiberwiseCellAttachmentIncl _ x) = fiberwiseCellAttachmentIncl _ x :=
  fiberwiseCellReattachmentInv_fiberwiseCellAttachmentIncl _ _ _ _ _ _ _ _ _ _ _ x

/-- **The reattachment map** `E : M_{c-ε} ∪_{α₁} ⨆ᵢ D^{k i} → M_{c-ε} ∪_{α₀} ⨆ᵢ D^{k i}` of a
family of self-maps `h i` of the disc pairs `(D^{k i}, ∂D^{k i})` and of homotopies of maps of pairs
`K i : χ₁ i ≃ χ₀ i ∘ h i` between the characteristic maps of the cells of the chart families `φ₁`
and `φ₀`. It is the identity on the lower sublevel `M_{c-ε}`; on the disc of `i` it sends `x` to
the point `h i (2x)` of the disc of `i` when `‖x‖ ≤ 1/2`, and to the point
`K i (2 - 2‖x‖, x/‖x‖)` of `M_{c-ε}` when `1/2 ≤ ‖x‖`. It is the fiberwise reattachment map
`TauCeti.fiberwiseCellReattachment` over a point. -/
def morseCellReattachment : morseCellAttachment φ₁ k hk hε hdisc₁ hf₁ ⟶
    morseCellAttachment φ₀ k hk hε hdisc₀ hf₀ :=
  morseCellAttachmentToFiberwise φ₁ k hk hε hdisc₁ hf₁ ≫
    morseFiberwiseReattachment φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h hh K hK ≫
      morseCellAttachmentOfFiberwise φ₀ k hk hε hdisc₀ hf₀

/-- The reattachment map sends a point of the lower sublevel to itself. -/
@[simp]
theorem morseCellReattachment_morseCellAttachmentIncl (x : {x | f x ≤ c - ε}) :
    morseCellReattachment φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h hh K hK
        (morseCellAttachmentIncl φ₁ k hk hε hdisc₁ hf₁ x) =
      morseCellAttachmentIncl φ₀ k hk hε hdisc₀ hf₀ x := by
  rw [morseCellReattachment, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    morseCellAttachmentToFiberwise_morseCellAttachmentIncl, morseFiberwiseReattachment,
    fiberwiseCellReattachment_fiberwiseCellAttachmentIncl,
    morseCellAttachmentOfFiberwise_fiberwiseCellAttachmentIncl,
    morseFiberwiseBaseInv_morseFiberwiseBase]

/-- The reattachment map is the identity on the lower sublevel. -/
@[reassoc (attr := simp)]
theorem morseCellAttachmentIncl_comp_morseCellReattachment :
    morseCellAttachmentIncl φ₁ k hk hε hdisc₁ hf₁ ≫
        morseCellReattachment φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h hh K hK =
      morseCellAttachmentIncl φ₀ k hk hε hdisc₀ hf₀ := by
  ext x
  exact morseCellReattachment_morseCellAttachmentIncl φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h hh K
    hK x

/-- On the disc of radius `1/2` of the cell of `i`, the reattachment map is `x ↦ h i (2x)`, read in
the cell of `i`. -/
theorem morseCellReattachment_morseCellAttachmentCell_of_norm_le (i : ι)
    {w v : TopCat.disk.{u} (k i)} (hw : ‖w.down.val‖ ≤ 1 / 2) (hv : v.down.val =
        (2 : ℝ) • w.down.val) :
    morseCellReattachment φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h hh K hK
        (morseCellAttachmentCell φ₁ k hk hε hdisc₁ hf₁ i w) =
      morseCellAttachmentCell φ₀ k hk hε hdisc₀ hf₀ i (h i v) := by
  rw [morseCellReattachment, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    morseCellAttachmentToFiberwise_morseCellAttachmentCell, morseFiberwiseReattachment,
    fiberwiseCellReattachment_fiberwiseCellAttachmentCell_of_norm_le (hw := hw) (hv := hv),
    morseCellAttachmentOfFiberwise_fiberwiseCellAttachmentCell, ContinuousMap.comp_apply,
    ContinuousMap.snd_apply]

/-- Outside the disc of radius `1/2` of the cell of `i`, the reattachment map is
`x ↦ K i (2 - 2‖x‖, x/‖x‖)`, read in the lower sublevel. -/
theorem morseCellReattachment_morseCellAttachmentCell_of_le_norm (i : ι)
    {w : TopCat.disk.{u} (k i)} (hw : 1 / 2 ≤ ‖w.down.val‖) {t : I}
    (ht : (t : ℝ) = 2 - 2 * ‖w.down.val‖) {s : TopCat.diskBoundary.{u} (k i)}
    (hs : s.down.val = ‖w.down.val‖⁻¹ • w.down.val) :
    morseCellReattachment φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h hh K hK
        (morseCellAttachmentCell φ₁ k hk hε hdisc₁ hf₁ i w) =
      morseCellAttachmentIncl φ₀ k hk hε hdisc₀ hf₀
        ⟨K i (t, TopCat.diskBoundaryInclusion (k i) s), hK i t s⟩ := by
  rw [morseCellReattachment, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    morseCellAttachmentToFiberwise_morseCellAttachmentCell, morseFiberwiseReattachment,
    fiberwiseCellReattachment_fiberwiseCellAttachmentCell_of_le_norm (hw := hw) (ht := ht)
      (hs := hs),
    morseCellAttachmentOfFiberwise_fiberwiseCellAttachmentIncl]
  refine congrArg _ (Subtype.ext ?_)
  rw [coe_morseFiberwiseBaseInv, Subtype.coe_mk, morseFiberwiseHomotopy_apply]

/-- **`Φ₀ ∘ E` is homotopic to `Φ₁` relative to the lower sublevel.** The reattachment map followed
by the handle-to-cell comparison `Φ₀` is homotopic to the handle-to-cell comparison `Φ₁`, by a
homotopy fixing the lower sublevel `M_{c-ε}`: the homotopy
`TauCeti.fiberwiseCellReattachmentHomotopy` over a point. -/
theorem homotopicRel_morseCellReattachment_comp_morseCellComparison :
    (morseCellReattachment φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h hh K hK ≫
        morseCellComparison φ₀ k hk hε hdisc₀ hf₀).hom.HomotopicRel
      (morseCellComparison φ₁ k hk hε hdisc₁ hf₁).hom
      (range (morseCellAttachmentIncl φ₁ k hk hε hdisc₁ hf₁)) := by
  have hF := ((ContinuousMap.HomotopicRel.comp_continuousMap
    ⟨fiberwiseCellReattachmentHomotopy (morseFiberwiseAttachingMap φ₀ k hk hε hdisc₀ hf₀)
      (morseFiberwiseAttachingMap φ₁ k hk hε hdisc₁ hf₁)
      (morseFiberwiseCharacteristicMap φ₀ k hk hε hdisc₀ hf₀)
      (morseFiberwiseCharacteristicMap φ₁ k hk hε hdisc₁ hf₁)
      (morseFamilyCharacteristicMap_diskBoundaryInclusion (P := PUnit.{u + 1}) _ k hk hε _ _ _)
      (morseFamilyCharacteristicMap_diskBoundaryInclusion (P := PUnit.{u + 1}) _ k hk hε _ _ _)
      (fun i ↦ (h i).hom.comp ContinuousMap.snd) (mapsTo_morseFiberwise k h hh)
      (morseFiberwiseHomotopy φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h K)
      (morseFiberwiseHomotopy_mem φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h K hK)⟩
      ContinuousMap.snd).precomp
    (morseCellAttachmentToFiberwise φ₁ k hk hε hdisc₁ hf₁).hom).mono
    (T := range (morseCellAttachmentIncl φ₁ k hk hε hdisc₁ hf₁)) (by
      rintro _ ⟨x, rfl⟩
      exact ⟨_, (morseCellAttachmentToFiberwise_morseCellAttachmentIncl _ _ _ _ _ _ x).symm⟩)
  convert hF using 1 <;> refine ContinuousMap.ext fun y ↦ ?_
  · exact morseCellComparison_morseCellAttachmentOfFiberwise φ₀ k hk hε hdisc₀ hf₀ _
  · conv_lhs => rw [← morseCellAttachmentOfFiberwise_morseCellAttachmentToFiberwise φ₁ k hk hε
      hdisc₁ hf₁ y]
    exact morseCellComparison_morseCellAttachmentOfFiberwise φ₁ k hk hε hdisc₁ hf₁ _

/-- For a left homotopy inverse `g₀` of the handle-to-cell comparison `Φ₀`, relative to the lower
sublevel, the reattachment map is homotopic to `g₀ ∘ Φ₁` relative to the lower sublevel. -/
theorem homotopicRel_morseCellReattachment_of_homotopicRel_comp
    (g₀ : C(TopCat.of {x | f x ≤ c + ε}, morseCellAttachment φ₀ k hk hε hdisc₀ hf₀))
    (hg₀ : (g₀.comp (morseCellComparison φ₀ k hk hε hdisc₀ hf₀).hom).HomotopicRel
      (ContinuousMap.id _) (range (morseCellAttachmentIncl φ₀ k hk hε hdisc₀ hf₀))) :
    (morseCellReattachment φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h hh K hK).hom.HomotopicRel
      (g₀.comp (morseCellComparison φ₁ k hk hε hdisc₁ hf₁).hom)
      (range (morseCellAttachmentIncl φ₁ k hk hε hdisc₁ hf₁)) := by
  -- `E ≃ g₀ ∘ Φ₀ ∘ E ≃ g₀ ∘ Φ₁`, the first homotopy fixing the lower sublevel since `E` does.
  have hE := (ContinuousMap.HomotopicRel.precomp hg₀
    (morseCellReattachment φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h hh K hK).hom).mono
      (T := range (morseCellAttachmentIncl φ₁ k hk hε hdisc₁ hf₁)) (by
        rintro _ ⟨x, rfl⟩
        exact ⟨x, (morseCellReattachment_morseCellAttachmentIncl φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀
          hf₁ h hh K hK x).symm⟩)
  exact hE.symm.trans ((homotopicRel_morseCellReattachment_comp_morseCellComparison φ₀ φ₁ k hk hε
    hdisc₀ hdisc₁ hf₀ hf₁ h hh K hK).comp_continuousMap g₀)

/-- **The reattachment map does not depend on the homotopy of characteristic maps.** Two
reattachment maps between the same attachments, built from any self-maps of the disc pairs and any
homotopies of maps of pairs, are homotopic relative to the lower sublevel, provided the target
handle-to-cell comparison `Φ₀` has a left homotopy inverse relative to the lower sublevel. -/
theorem homotopicRel_morseCellReattachment_morseCellReattachment_of_homotopicRel_comp
    (h' : ∀ i, TopCat.disk.{u} (k i) ⟶ TopCat.disk.{u} (k i))
    (hh' : ∀ i, MapsTo (h' i) (range (TopCat.diskBoundaryInclusion (k i)))
      (range (TopCat.diskBoundaryInclusion (k i))))
    (K' : ∀ i, ((φ₁ i).morseCharacteristicMap (hk i) hε (hdisc₁ i) (hf₁ i)).hom.Homotopy
      (h' i ≫ (φ₀ i).morseCharacteristicMap (hk i) hε (hdisc₀ i) (hf₀ i)).hom)
    (hK' : ∀ i t (s : TopCat.diskBoundary.{u} (k i)),
      f (K' i (t, TopCat.diskBoundaryInclusion (k i) s)) ≤ c - ε)
    (g₀ : C(TopCat.of {x | f x ≤ c + ε}, morseCellAttachment φ₀ k hk hε hdisc₀ hf₀))
    (hg₀ : (g₀.comp (morseCellComparison φ₀ k hk hε hdisc₀ hf₀).hom).HomotopicRel
      (ContinuousMap.id _) (range (morseCellAttachmentIncl φ₀ k hk hε hdisc₀ hf₀))) :
    (morseCellReattachment φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h hh K hK).hom.HomotopicRel
      (morseCellReattachment φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h' hh' K' hK').hom
      (range (morseCellAttachmentIncl φ₁ k hk hε hdisc₁ hf₁)) :=
  (homotopicRel_morseCellReattachment_of_homotopicRel_comp φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h hh
    K hK g₀ hg₀).trans (homotopicRel_morseCellReattachment_of_homotopicRel_comp φ₀ φ₁ k hk hε hdisc₀
      hdisc₁ hf₀ hf₁ h' hh' K' hK' g₀ hg₀).symm

end Reattachment

section Comparison

variable (φ₀ φ₁ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (k : ι → ℕ)
  (hk : ∀ i, k i ≤ n) (hε : 0 ≤ ε)
  (hdisc₀ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ₀ i).target)
  (hdisc₁ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ₁ i).target)
  (hf₀ : ∀ i, ∀ y ∈ (φ₀ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ₀ i y j ^ 2)
  (hf₁ : ∀ i, ∀ y ∈ (φ₁ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ₁ i y j ^ 2)

/-- A map `g₁` from `M_{c+ε}` to the attachment of `φ₁` which is the identity on the lower
sublevel sends the image under `Φ₀` of a point of the lower sublevel back to that point. -/
private theorem apply_morseCellComparison_morseCellAttachmentIncl
    {g₁ : C(TopCat.of {x | f x ≤ c + ε}, morseCellAttachment φ₁ k hk hε hdisc₁ hf₁)}
    (hg₁ : ∀ x : {x | f x ≤ c - ε}, g₁ (sublevelInclusion f (c - ε) (c + ε) (by linarith) x) =
      morseCellAttachmentIncl φ₁ k hk hε hdisc₁ hf₁ x) (x : {x | f x ≤ c - ε}) :
    g₁ (morseCellComparison φ₀ k hk hε hdisc₀ hf₀
        (morseCellAttachmentIncl φ₀ k hk hε hdisc₀ hf₀ x)) =
      morseCellAttachmentIncl φ₁ k hk hε hdisc₁ hf₁ x := by
  rw [morseCellComparison_morseCellAttachmentIncl, hg₁ x]

/-- If `Φ₁ ∘ g₁` is homotopic to the identity relative to the lower sublevel, then for any `g₀` the
map `g₀ ∘ Φ₁ ∘ g₁ ∘ Φ₂` is homotopic to `g₀ ∘ Φ₂` relative to the lower sublevel, for every third
chart family `φ₂`. -/
private theorem homotopicRel_comp_morseCellComparison_comp
    (φ₂ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (hdisc₂ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ₂ i).target)
    (hf₂ : ∀ i, ∀ y ∈ (φ₂ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ₂ i y j ^ 2)
    (g₀ : C(TopCat.of {x | f x ≤ c + ε}, morseCellAttachment φ₀ k hk hε hdisc₀ hf₀))
    (g₁ : C(TopCat.of {x | f x ≤ c + ε}, morseCellAttachment φ₁ k hk hε hdisc₁ hf₁))
    (hΦ₁ : ((morseCellComparison φ₁ k hk hε hdisc₁ hf₁).hom.comp g₁).HomotopicRel
      (ContinuousMap.id _) {x | f x ≤ c - ε}) :
    (g₀.comp ((morseCellComparison φ₁ k hk hε hdisc₁ hf₁).hom.comp
        (g₁.comp (morseCellComparison φ₂ k hk hε hdisc₂ hf₂).hom))).HomotopicRel
      (g₀.comp (morseCellComparison φ₂ k hk hε hdisc₂ hf₂).hom)
      (range (morseCellAttachmentIncl φ₂ k hk hε hdisc₂ hf₂)) := by
  refine ((ContinuousMap.HomotopicRel.precomp hΦ₁
    (morseCellComparison φ₂ k hk hε hdisc₂ hf₂).hom).mono ?_).comp_continuousMap g₀
  rintro _ ⟨x, rfl⟩
  rw [mem_preimage, mem_ofPred_eq, coe_morseCellComparison_morseCellAttachmentIncl]
  exact x.property

/-- **Reattachment maps compose up to homotopy.** For three chart families `φ₀`, `φ₁`, `φ₂` and
reattachment maps `E₀₁`, `E₁₂`, `E₀₂` between their attachments, `E₀₁ ∘ E₁₂` is homotopic to `E₀₂`
relative to the lower sublevel, provided `Φ₀` has a left homotopy inverse relative to the lower
sublevel. -/
theorem homotopicRel_morseCellReattachment_comp_morseCellReattachment_of_homotopicRel_comp
    (φ₂ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (hdisc₂ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ₂ i).target)
    (hf₂ : ∀ i, ∀ y ∈ (φ₂ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ₂ i y j ^ 2)
    (h₀₁ : ∀ i, TopCat.disk.{u} (k i) ⟶ TopCat.disk.{u} (k i))
    (hh₀₁ : ∀ i, MapsTo (h₀₁ i) (range (TopCat.diskBoundaryInclusion (k i)))
      (range (TopCat.diskBoundaryInclusion (k i))))
    (K₀₁ : ∀ i, ((φ₁ i).morseCharacteristicMap (hk i) hε (hdisc₁ i) (hf₁ i)).hom.Homotopy
      (h₀₁ i ≫ (φ₀ i).morseCharacteristicMap (hk i) hε (hdisc₀ i) (hf₀ i)).hom)
    (hK₀₁ : ∀ i t (s : TopCat.diskBoundary.{u} (k i)),
      f (K₀₁ i (t, TopCat.diskBoundaryInclusion (k i) s)) ≤ c - ε)
    (h₁₂ : ∀ i, TopCat.disk.{u} (k i) ⟶ TopCat.disk.{u} (k i))
    (hh₁₂ : ∀ i, MapsTo (h₁₂ i) (range (TopCat.diskBoundaryInclusion (k i)))
      (range (TopCat.diskBoundaryInclusion (k i))))
    (K₁₂ : ∀ i, ((φ₂ i).morseCharacteristicMap (hk i) hε (hdisc₂ i) (hf₂ i)).hom.Homotopy
      (h₁₂ i ≫ (φ₁ i).morseCharacteristicMap (hk i) hε (hdisc₁ i) (hf₁ i)).hom)
    (hK₁₂ : ∀ i t (s : TopCat.diskBoundary.{u} (k i)),
      f (K₁₂ i (t, TopCat.diskBoundaryInclusion (k i) s)) ≤ c - ε)
    (h₀₂ : ∀ i, TopCat.disk.{u} (k i) ⟶ TopCat.disk.{u} (k i))
    (hh₀₂ : ∀ i, MapsTo (h₀₂ i) (range (TopCat.diskBoundaryInclusion (k i)))
      (range (TopCat.diskBoundaryInclusion (k i))))
    (K₀₂ : ∀ i, ((φ₂ i).morseCharacteristicMap (hk i) hε (hdisc₂ i) (hf₂ i)).hom.Homotopy
      (h₀₂ i ≫ (φ₀ i).morseCharacteristicMap (hk i) hε (hdisc₀ i) (hf₀ i)).hom)
    (hK₀₂ : ∀ i t (s : TopCat.diskBoundary.{u} (k i)),
      f (K₀₂ i (t, TopCat.diskBoundaryInclusion (k i) s)) ≤ c - ε)
    (g₀ : C(TopCat.of {x | f x ≤ c + ε}, morseCellAttachment φ₀ k hk hε hdisc₀ hf₀))
    (hg₀ : (g₀.comp (morseCellComparison φ₀ k hk hε hdisc₀ hf₀).hom).HomotopicRel
      (ContinuousMap.id _) (range (morseCellAttachmentIncl φ₀ k hk hε hdisc₀ hf₀))) :
    (morseCellReattachment φ₁ φ₂ k hk hε hdisc₁ hdisc₂ hf₁ hf₂ h₁₂ hh₁₂ K₁₂ hK₁₂ ≫
        morseCellReattachment φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h₀₁ hh₀₁ K₀₁
          hK₀₁).hom.HomotopicRel
      (morseCellReattachment φ₀ φ₂ k hk hε hdisc₀ hdisc₂ hf₀ hf₂ h₀₂ hh₀₂ K₀₂ hK₀₂).hom
      (range (morseCellAttachmentIncl φ₂ k hk hε hdisc₂ hf₂)) := by
  -- `E₀₁ ∘ E₁₂ ≃ g₀ ∘ Φ₁ ∘ E₁₂ ≃ g₀ ∘ Φ₂ ≃ E₀₂`.
  have h₁ := ((homotopicRel_morseCellReattachment_of_homotopicRel_comp φ₀ φ₁ k hk hε hdisc₀ hdisc₁
    hf₀ hf₁ h₀₁ hh₀₁ K₀₁ hK₀₁ g₀ hg₀).precomp
      (morseCellReattachment φ₁ φ₂ k hk hε hdisc₁ hdisc₂ hf₁ hf₂ h₁₂ hh₁₂ K₁₂ hK₁₂).hom).mono
      (T := range (morseCellAttachmentIncl φ₂ k hk hε hdisc₂ hf₂)) (by
        rintro _ ⟨x, rfl⟩
        exact ⟨x, (morseCellReattachment_morseCellAttachmentIncl φ₁ φ₂ k hk hε hdisc₁ hdisc₂ hf₁
          hf₂ h₁₂ hh₁₂ K₁₂ hK₁₂ x).symm⟩)
  exact h₁.trans (((homotopicRel_morseCellReattachment_comp_morseCellComparison φ₁ φ₂ k hk hε hdisc₁
    hdisc₂ hf₁ hf₂ h₁₂ hh₁₂ K₁₂ hK₁₂).comp_continuousMap g₀).trans
      (homotopicRel_morseCellReattachment_of_homotopicRel_comp φ₀ φ₂ k hk hε hdisc₀ hdisc₂ hf₀ hf₂
        h₀₂ hh₀₂ K₀₂ hK₀₂ g₀ hg₀).symm)

variable (h : ∀ i, TopCat.disk.{u} (k i) ⟶ TopCat.disk.{u} (k i))
  (hh : ∀ i, MapsTo (h i) (range (TopCat.diskBoundaryInclusion (k i)))
    (range (TopCat.diskBoundaryInclusion (k i))))
  (K : ∀ i, ((φ₁ i).morseCharacteristicMap (hk i) hε (hdisc₁ i) (hf₁ i)).hom.Homotopy
    (h i ≫ (φ₀ i).morseCharacteristicMap (hk i) hε (hdisc₀ i) (hf₀ i)).hom)
  (hK : ∀ i t (s : TopCat.diskBoundary.{u} (k i)),
    f (K i (t, TopCat.diskBoundaryInclusion (k i) s)) ≤ c - ε)

/-- **The reattachment map is a homotopy equivalence relative to the lower sublevel.** Let `g₀`
be a left homotopy inverse of `Φ₀` relative to the lower sublevel, and let `g₁` be a homotopy
inverse of `Φ₁` which is the identity on the lower sublevel, with `g₁ ∘ Φ₁` and `Φ₁ ∘ g₁` homotopic
to the identities relative to the lower sublevel. Then the reattachment map `E` has a homotopy
inverse `E'` which is the identity on the lower sublevel, with `E' ∘ E` and `E ∘ E'` homotopic to
the identities relative to the lower sublevel. The inverse is `g₁ ∘ Φ₀`. -/
theorem exists_homotopicRel_morseCellReattachment_comp_of_homotopicRel_comp
    (g₀ : C(TopCat.of {x | f x ≤ c + ε}, morseCellAttachment φ₀ k hk hε hdisc₀ hf₀))
    (hg₀ : (g₀.comp (morseCellComparison φ₀ k hk hε hdisc₀ hf₀).hom).HomotopicRel
      (ContinuousMap.id _) (range (morseCellAttachmentIncl φ₀ k hk hε hdisc₀ hf₀)))
    (g₁ : C(TopCat.of {x | f x ≤ c + ε}, morseCellAttachment φ₁ k hk hε hdisc₁ hf₁))
    (hg₁ : ∀ x : {x | f x ≤ c - ε}, g₁ (sublevelInclusion f (c - ε) (c + ε) (by linarith) x) =
      morseCellAttachmentIncl φ₁ k hk hε hdisc₁ hf₁ x)
    (hg₁Φ₁ : (g₁.comp (morseCellComparison φ₁ k hk hε hdisc₁ hf₁).hom).HomotopicRel
      (ContinuousMap.id _) (range (morseCellAttachmentIncl φ₁ k hk hε hdisc₁ hf₁)))
    (hΦ₁ : ((morseCellComparison φ₁ k hk hε hdisc₁ hf₁).hom.comp g₁).HomotopicRel
      (ContinuousMap.id _) {x | f x ≤ c - ε}) :
    ∃ E' : morseCellAttachment φ₀ k hk hε hdisc₀ hf₀ ⟶ morseCellAttachment φ₁ k hk hε hdisc₁ hf₁,
      morseCellAttachmentIncl φ₀ k hk hε hdisc₀ hf₀ ≫ E' =
          morseCellAttachmentIncl φ₁ k hk hε hdisc₁ hf₁ ∧
        (morseCellReattachment φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h hh K hK ≫ E').hom.HomotopicRel
          (ContinuousMap.id _) (range (morseCellAttachmentIncl φ₁ k hk hε hdisc₁ hf₁)) ∧
        (E' ≫ morseCellReattachment φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h hh K hK).hom.HomotopicRel
          (ContinuousMap.id _) (range (morseCellAttachmentIncl φ₀ k hk hε hdisc₀ hf₀)) := by
  have hE := homotopicRel_morseCellReattachment_of_homotopicRel_comp φ₀ φ₁ k hk hε hdisc₀ hdisc₁
    hf₀ hf₁ h hh K hK g₀ hg₀
  refine ⟨morseCellComparison φ₀ k hk hε hdisc₀ hf₀ ≫ TopCat.ofHom g₁, ?_, ?_, ?_⟩
  · ext x
    exact apply_morseCellComparison_morseCellAttachmentIncl φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁
      hg₁ x
  · -- `g₁ ∘ Φ₀ ∘ E ≃ g₁ ∘ Φ₁ ≃ id`.
    exact ((homotopicRel_morseCellReattachment_comp_morseCellComparison φ₀ φ₁ k hk hε hdisc₀ hdisc₁
      hf₀ hf₁ h hh K hK).comp_continuousMap g₁).trans hg₁Φ₁
  · -- `E ∘ g₁ ∘ Φ₀ ≃ g₀ ∘ Φ₁ ∘ g₁ ∘ Φ₀ ≃ g₀ ∘ Φ₀ ≃ id`.
    refine ((hE.precomp (g₁.comp (morseCellComparison φ₀ k hk hε hdisc₀ hf₀).hom)).mono
      (T := range (morseCellAttachmentIncl φ₀ k hk hε hdisc₀ hf₀)) ?_).trans
      ((homotopicRel_comp_morseCellComparison_comp φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ φ₀ hdisc₀
        hf₀ g₀ g₁ hΦ₁).trans hg₀)
    rintro _ ⟨x, rfl⟩
    exact ⟨x, (apply_morseCellComparison_morseCellAttachmentIncl φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀
      hf₁ hg₁ x).symm⟩

variable (e : ∀ i, EuclideanSpace ℝ (Fin (k i)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k i)))
  (he : ∀ i w, ((h i w).down : EuclideanSpace ℝ (Fin (k i))) = e i w.down)

private theorem homotopicRel_morseFiberwiseReattachment_comp_morseFiberwiseReattachmentInv :
    (morseFiberwiseReattachment φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h hh K hK ≫
        morseFiberwiseReattachmentInv φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h K hK e
          he).hom.HomotopicRel (ContinuousMap.id _)
      (range (fiberwiseCellAttachmentIncl (morseFiberwiseAttachingMap φ₁ k hk hε hdisc₁ hf₁))) := by
  obtain ⟨G, -⟩ := exists_homotopyRel_fiberwiseCellReattachment_comp_fiberwiseCellReattachmentInv
      (morseFiberwiseAttachingMap φ₀ k hk hε hdisc₀ hf₀)
      (morseFiberwiseAttachingMap φ₁ k hk hε hdisc₁ hf₁)
      (morseFiberwiseCharacteristicMap φ₀ k hk hε hdisc₀ hf₀)
      (morseFiberwiseCharacteristicMap φ₁ k hk hε hdisc₁ hf₁)
      (morseFamilyCharacteristicMap_diskBoundaryInclusion (P := PUnit.{u + 1}) _ k hk hε _ _ _)
      (morseFamilyCharacteristicMap_diskBoundaryInclusion (P := PUnit.{u + 1}) _ k hk hε _ _ _)
      (fun i ↦ (h i).hom.comp ContinuousMap.snd) (mapsTo_morseFiberwise k h hh)
      (morseFiberwiseHomotopy φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h K)
      (morseFiberwiseHomotopy_mem φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h K hK) (fun i _ ↦ e i)
      (fun i _ w ↦ he i w)
  exact ⟨G⟩

private theorem homotopicRel_morseFiberwiseReattachmentInv_comp_morseFiberwiseReattachment :
    (morseFiberwiseReattachmentInv φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h K hK e he ≫
        morseFiberwiseReattachment φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h hh K hK).hom.HomotopicRel
      (ContinuousMap.id _)
      (range (fiberwiseCellAttachmentIncl (morseFiberwiseAttachingMap φ₀ k hk hε hdisc₀ hf₀))) := by
  obtain ⟨G, -⟩ := exists_homotopyRel_fiberwiseCellReattachmentInv_comp_fiberwiseCellReattachment
      (morseFiberwiseAttachingMap φ₀ k hk hε hdisc₀ hf₀)
      (morseFiberwiseAttachingMap φ₁ k hk hε hdisc₁ hf₁)
      (morseFiberwiseCharacteristicMap φ₀ k hk hε hdisc₀ hf₀)
      (morseFiberwiseCharacteristicMap φ₁ k hk hε hdisc₁ hf₁)
      (morseFamilyCharacteristicMap_diskBoundaryInclusion (P := PUnit.{u + 1}) _ k hk hε _ _ _)
      (morseFamilyCharacteristicMap_diskBoundaryInclusion (P := PUnit.{u + 1}) _ k hk hε _ _ _)
      (fun i ↦ (h i).hom.comp ContinuousMap.snd) (mapsTo_morseFiberwise k h hh)
      (morseFiberwiseHomotopy φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h K)
      (morseFiberwiseHomotopy_mem φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h K hK) (fun i _ ↦ e i)
      (fun i _ w ↦ he i w)
  exact ⟨G⟩

include e he in
/-- **Reattachment along isometries of the discs is a homotopy equivalence relative to the lower
sublevel.** Suppose that each self-map `h i` of the disc is a linear isometry `e i`, as for the
polar factors of the transitions in Milnor's comparison of two charts, for which
`TauCeti.exists_homotopy_morseCharacteristicMap_polarFactor` supplies the homotopies `K i`. Then
the reattachment map
`E` has a homotopy inverse `E'` which is the identity on the lower sublevel, with `E' ∘ E` and
`E ∘ E'` homotopic to the identities relative to the lower sublevel. The inverse is the
reattachment map of the inverse isometries `(e i)⁻¹` and of the reversed homotopies
`(t, x) ↦ K i (1 - t, (e i)⁻¹ x)`, the inverse `TauCeti.fiberwiseCellReattachmentInv` over a point.
Unlike `TauCeti.exists_homotopicRel_morseCellReattachment_comp_of_homotopicRel_comp`, this needs no
homotopy inverse of the handle-to-cell comparisons, so Milnor's cell attachment theorem and its
hypotheses (smoothness, a compact band, charts covering its critical points) do not enter. -/
theorem exists_homotopicRel_morseCellReattachment_comp_of_linearIsometryEquiv :
    ∃ E' : morseCellAttachment φ₀ k hk hε hdisc₀ hf₀ ⟶ morseCellAttachment φ₁ k hk hε hdisc₁ hf₁,
      morseCellAttachmentIncl φ₀ k hk hε hdisc₀ hf₀ ≫ E' =
          morseCellAttachmentIncl φ₁ k hk hε hdisc₁ hf₁ ∧
        (morseCellReattachment φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h hh K hK ≫ E').hom.HomotopicRel
          (ContinuousMap.id _) (range (morseCellAttachmentIncl φ₁ k hk hε hdisc₁ hf₁)) ∧
        (E' ≫ morseCellReattachment φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h hh K hK).hom.HomotopicRel
          (ContinuousMap.id _) (range (morseCellAttachmentIncl φ₀ k hk hε hdisc₀ hf₀)) := by
  refine ⟨morseCellAttachmentToFiberwise φ₀ k hk hε hdisc₀ hf₀ ≫
    morseFiberwiseReattachmentInv φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h K hK e he ≫
      morseCellAttachmentOfFiberwise φ₁ k hk hε hdisc₁ hf₁, ?_, ?_, ?_⟩
  · ext x
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      morseCellAttachmentToFiberwise_morseCellAttachmentIncl,
      morseFiberwiseReattachmentInv_fiberwiseCellAttachmentIncl,
      morseCellAttachmentOfFiberwise_fiberwiseCellAttachmentIncl,
      morseFiberwiseBaseInv_morseFiberwiseBase]
  · have hE := homotopicRel_morseCellAttachmentToFiberwise_comp_comp φ₁ k hk hε hdisc₁ hf₁
      (homotopicRel_morseFiberwiseReattachment_comp_morseFiberwiseReattachmentInv φ₀ φ₁ k hk hε
        hdisc₀ hdisc₁ hf₀ hf₁ h hh K hK e he)
    simp only [morseCellReattachment, Category.assoc,
      morseCellAttachmentOfFiberwise_comp_morseCellAttachmentToFiberwise_assoc] at hE ⊢
    exact hE
  · have hE := homotopicRel_morseCellAttachmentToFiberwise_comp_comp φ₀ k hk hε hdisc₀ hf₀
      (homotopicRel_morseFiberwiseReattachmentInv_comp_morseFiberwiseReattachment φ₀ φ₁ k hk hε
        hdisc₀ hdisc₁ hf₀ hf₁ h hh K hK e he)
    simp only [morseCellReattachment, Category.assoc,
      morseCellAttachmentOfFiberwise_comp_morseCellAttachmentToFiberwise_assoc] at hE ⊢
    exact hE

end Comparison

section Smooth

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [FiniteDimensional ℝ E] [I.Boundaryless]
  [IsManifold I ∞ M] [T2Space M]

/-- **Milnor's Lemma 3.6 for Morse cells.** Let `f` be smooth and let `ψ₀`, `ψ₁` be two families of
normal-form charts with the same indices `k i`, each with pairwise disjoint sources, targets
containing the closed negative-coordinate disc of radius `√ε`, and sources covering the critical
points of the compact band `f⁻¹[c - ε, c + ε]`. Given self-maps `h i` of the discs and homotopies
of maps of pairs `K i : χ₁ i ≃ χ₀ i ∘ h i` between the characteristic maps of the cells, the
reattachment map `E : M_{c-ε} ∪_{α₁} ⨆ᵢ D^{k i} → M_{c-ε} ∪_{α₀} ⨆ᵢ D^{k i}` is a homotopy
equivalence relative to the lower sublevel: it has a homotopy inverse which is the identity on
`M_{c-ε}`, and both composites are homotopic to the identities relative to `M_{c-ε}`. The maps
`h i` need not be given as maps of pairs: since `0 < ε`, the homotopies `K i` force them to
preserve the boundary spheres
(`TauCeti.mapsTo_range_diskBoundaryInclusion_of_homotopy_morseCharacteristicMap`). -/
theorem exists_homotopicRel_morseCellReattachment_comp [Finite ι] (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (ψ₀ ψ₁ : ι → PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞)
    (hψ₀ : Pairwise (Disjoint on fun i ↦ (ψ₀ i).source))
    (hψ₁ : Pairwise (Disjoint on fun i ↦ (ψ₁ i).source)) (k : ι → ℕ) (hk : ∀ i, k i ≤ n)
    (hε : 0 < ε)
    (hdisc₀ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (ψ₀ i).target)
    (hdisc₁ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (ψ₁ i).target)
    (hf₀ : ∀ i, ∀ y ∈ (ψ₀ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ₀ i y j ^ 2)
    (hf₁ : ∀ i, ∀ y ∈ (ψ₁ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ₁ i y j ^ 2)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε) (c + ε)))
    (hcrit₀ : criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ ⋃ i, (ψ₀ i).source)
    (hcrit₁ : criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ ⋃ i, (ψ₁ i).source)
    (h : ∀ i, TopCat.disk.{u} (k i) ⟶ TopCat.disk.{u} (k i))
    (K : ∀ i, ((ψ₁ i).toOpenPartialHomeomorph.morseCharacteristicMap (hk i) hε.le
        (hdisc₁ i)
        (hf₁ i)).hom.Homotopy
      (h i ≫ (ψ₀ i).toOpenPartialHomeomorph.morseCharacteristicMap (hk i) hε.le
        (hdisc₀ i)
        (hf₀ i)).hom)
    (hK : ∀ i t (s : TopCat.diskBoundary.{u} (k i)),
      f (K i (t, TopCat.diskBoundaryInclusion (k i) s)) ≤ c - ε) :
    ∃ E' : morseCellAttachment (fun i ↦ (ψ₀ i).toOpenPartialHomeomorph) k hk hε.le
        hdisc₀
        hf₀ ⟶
      morseCellAttachment (fun i ↦ (ψ₁ i).toOpenPartialHomeomorph) k hk hε.le
        hdisc₁
        hf₁,
      morseCellAttachmentIncl (fun i ↦ (ψ₀ i).toOpenPartialHomeomorph) k hk hε.le
          hdisc₀
          hf₀ ≫ E' =
        morseCellAttachmentIncl (fun i ↦ (ψ₁ i).toOpenPartialHomeomorph) k hk hε.le
          hdisc₁
          hf₁ ∧
      (morseCellReattachment (fun i ↦ (ψ₀ i).toOpenPartialHomeomorph)
          (fun i ↦ (ψ₁ i).toOpenPartialHomeomorph) k hk hε.le
          hdisc₀
          hdisc₁
          hf₀ hf₁ h
          (fun i ↦ mapsTo_range_diskBoundaryInclusion_of_homotopy_morseCharacteristicMap (hk i) hε
            (hdisc₀ i)
            (hf₀ i) (K i) (hK i))
          K hK ≫ E').hom.HomotopicRel (ContinuousMap.id _)
        (range (morseCellAttachmentIncl (fun i ↦ (ψ₁ i).toOpenPartialHomeomorph) k hk hε.le
          hdisc₁
          hf₁)) ∧
      (E' ≫ morseCellReattachment (fun i ↦ (ψ₀ i).toOpenPartialHomeomorph)
          (fun i ↦ (ψ₁ i).toOpenPartialHomeomorph) k hk hε.le
          hdisc₀
          hdisc₁
          hf₀ hf₁ h
          (fun i ↦ mapsTo_range_diskBoundaryInclusion_of_homotopy_morseCharacteristicMap (hk i) hε
            (hdisc₀ i)
            (hf₀ i) (K i) (hK i))
          K hK).hom.HomotopicRel (ContinuousMap.id _)
        (range (morseCellAttachmentIncl (fun i ↦ (ψ₀ i).toOpenPartialHomeomorph) k hk hε.le
          hdisc₀
          hf₀)) := by
  obtain ⟨g₀, -, hg₀, -⟩ :=
    exists_morseCellAttachment_homotopyEquiv hfs ψ₀ hψ₀ k hk hε hdisc₀ hf₀ hcompact hcrit₀
  obtain ⟨g₁, hg₁, hg₁Φ₁, hΦ₁⟩ :=
    exists_morseCellAttachment_homotopyEquiv hfs ψ₁ hψ₁ k hk hε hdisc₁ hf₁ hcompact hcrit₁
  exact exists_homotopicRel_morseCellReattachment_comp_of_homotopicRel_comp _ _ k hk hε.le _ _ hf₀
    hf₁ h _ K hK g₀ hg₀ g₁ hg₁ hg₁Φ₁ hΦ₁

/-- **Milnor's reattachment class does not depend on the homotopy of characteristic maps.** Let `f`
be smooth and let `ψ₀` be a family of normal-form charts with pairwise disjoint sources, targets
containing the closed negative-coordinate disc of radius `√ε`, and sources covering the critical
points of the compact band `f⁻¹[c - ε, c + ε]`. Let `φ₁` be any family of normal-form charts with
the same indices whose targets contain that disc. Two reattachment maps
`M_{c-ε} ∪_{α₁} ⨆ᵢ D^{k i} → M_{c-ε} ∪_{α₀} ⨆ᵢ D^{k i}`, built from self-maps `h i` and `h' i` of
the discs and homotopies of maps of pairs `K i : χ₁ i ≃ χ₀ i ∘ h i` and `K' i : χ₁ i ≃ χ₀ i ∘ h' i`
between the characteristic maps of the cells, are homotopic relative to the lower sublevel
`M_{c-ε}`. In particular the relative class of the reattachment map does not depend on the homotopy
`K` with given endpoints. Milnor's cell attachment theorem supplies the left homotopy inverse of
the comparison map of `ψ₀` that this needs; for a general cell attachment, whose comparison map
need not have one, the conclusion can fail
(`TauCeti.exists_not_homotopicRel_fiberwiseCellReattachment_fiberwiseCellReattachment`). -/
theorem homotopicRel_morseCellReattachment_morseCellReattachment [Finite ι]
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (ψ₀ : ι → PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞)
    (hψ₀ : Pairwise (Disjoint on fun i ↦ (ψ₀ i).source))
    (φ₁ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (k : ι → ℕ) (hk : ∀ i, k i ≤ n)
    (hε : 0 < ε)
    (hdisc₀ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (ψ₀ i).target)
    (hdisc₁ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ₁ i).target)
    (hf₀ : ∀ i, ∀ y ∈ (ψ₀ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ₀ i y j ^ 2)
    (hf₁ : ∀ i, ∀ y ∈ (φ₁ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ₁ i y j ^ 2)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε) (c + ε)))
    (hcrit₀ : criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ ⋃ i, (ψ₀ i).source)
    (h h' : ∀ i, TopCat.disk.{u} (k i) ⟶ TopCat.disk.{u} (k i))
    (K : ∀ i, ((φ₁ i).morseCharacteristicMap (hk i) hε.le (hdisc₁ i) (hf₁ i)).hom.Homotopy
      (h i ≫ (ψ₀ i).toOpenPartialHomeomorph.morseCharacteristicMap (hk i) hε.le (hdisc₀ i)
        (hf₀ i)).hom)
    (hK : ∀ i t (s : TopCat.diskBoundary.{u} (k i)),
      f (K i (t, TopCat.diskBoundaryInclusion (k i) s)) ≤ c - ε)
    (K' : ∀ i, ((φ₁ i).morseCharacteristicMap (hk i) hε.le (hdisc₁ i) (hf₁ i)).hom.Homotopy
      (h' i ≫ (ψ₀ i).toOpenPartialHomeomorph.morseCharacteristicMap (hk i) hε.le (hdisc₀ i)
        (hf₀ i)).hom)
    (hK' : ∀ i t (s : TopCat.diskBoundary.{u} (k i)),
      f (K' i (t, TopCat.diskBoundaryInclusion (k i) s)) ≤ c - ε) :
    (morseCellReattachment (fun i ↦ (ψ₀ i).toOpenPartialHomeomorph) φ₁ k hk hε.le hdisc₀ hdisc₁
        hf₀ hf₁ h
        (fun i ↦ mapsTo_range_diskBoundaryInclusion_of_homotopy_morseCharacteristicMap (hk i) hε
          (hdisc₀ i) (hf₀ i) (K i) (hK i))
        K hK).hom.HomotopicRel
      (morseCellReattachment (fun i ↦ (ψ₀ i).toOpenPartialHomeomorph) φ₁ k hk hε.le hdisc₀ hdisc₁
        hf₀ hf₁ h'
        (fun i ↦ mapsTo_range_diskBoundaryInclusion_of_homotopy_morseCharacteristicMap (hk i) hε
          (hdisc₀ i) (hf₀ i) (K' i) (hK' i))
        K' hK').hom
      (range (morseCellAttachmentIncl φ₁ k hk hε.le hdisc₁ hf₁)) := by
  obtain ⟨g₀, -, hg₀, -⟩ :=
    exists_morseCellAttachment_homotopyEquiv hfs ψ₀ hψ₀ k hk hε hdisc₀ hf₀ hcompact hcrit₀
  exact homotopicRel_morseCellReattachment_morseCellReattachment_of_homotopicRel_comp _ φ₁ k hk
    hε.le _ hdisc₁ hf₀ hf₁ h _ K hK h' _ K' hK' g₀ hg₀

/-- **Milnor's reattachment maps compose up to homotopy.** Let `f` be smooth and let `ψ₀` be a
family of normal-form charts with pairwise disjoint sources, targets containing the closed
negative-coordinate disc of radius `√ε`, and sources covering the critical points of the compact
band `f⁻¹[c - ε, c + ε]`. Let `φ₁` and `φ₂` be any families of normal-form charts with the same
indices whose targets contain that disc. For reattachment maps `E₀₁`, `E₁₂` and `E₀₂` between the
cell attachments of these families, each built from self-maps of the discs and homotopies of maps
of pairs between the characteristic maps of the cells, `E₀₁ ∘ E₁₂` is homotopic to `E₀₂` relative to
the lower sublevel `M_{c-ε}`. -/
theorem homotopicRel_morseCellReattachment_comp_morseCellReattachment [Finite ι]
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (ψ₀ : ι → PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞)
    (hψ₀ : Pairwise (Disjoint on fun i ↦ (ψ₀ i).source))
    (φ₁ φ₂ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (k : ι → ℕ)
    (hk : ∀ i, k i ≤ n) (hε : 0 < ε)
    (hdisc₀ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (ψ₀ i).target)
    (hdisc₁ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ₁ i).target)
    (hdisc₂ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ₂ i).target)
    (hf₀ : ∀ i, ∀ y ∈ (ψ₀ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ₀ i y j ^ 2)
    (hf₁ : ∀ i, ∀ y ∈ (φ₁ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ₁ i y j ^ 2)
    (hf₂ : ∀ i, ∀ y ∈ (φ₂ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ₂ i y j ^ 2)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε) (c + ε)))
    (hcrit₀ : criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ ⋃ i, (ψ₀ i).source)
    (h₀₁ h₁₂ h₀₂ : ∀ i, TopCat.disk.{u} (k i) ⟶ TopCat.disk.{u} (k i))
    (K₀₁ : ∀ i, ((φ₁ i).morseCharacteristicMap (hk i) hε.le (hdisc₁ i) (hf₁ i)).hom.Homotopy
      (h₀₁ i ≫ (ψ₀ i).toOpenPartialHomeomorph.morseCharacteristicMap (hk i) hε.le (hdisc₀ i)
        (hf₀ i)).hom)
    (hK₀₁ : ∀ i t (s : TopCat.diskBoundary.{u} (k i)),
      f (K₀₁ i (t, TopCat.diskBoundaryInclusion (k i) s)) ≤ c - ε)
    (K₁₂ : ∀ i, ((φ₂ i).morseCharacteristicMap (hk i) hε.le (hdisc₂ i) (hf₂ i)).hom.Homotopy
      (h₁₂ i ≫ (φ₁ i).morseCharacteristicMap (hk i) hε.le (hdisc₁ i) (hf₁ i)).hom)
    (hK₁₂ : ∀ i t (s : TopCat.diskBoundary.{u} (k i)),
      f (K₁₂ i (t, TopCat.diskBoundaryInclusion (k i) s)) ≤ c - ε)
    (K₀₂ : ∀ i, ((φ₂ i).morseCharacteristicMap (hk i) hε.le (hdisc₂ i) (hf₂ i)).hom.Homotopy
      (h₀₂ i ≫ (ψ₀ i).toOpenPartialHomeomorph.morseCharacteristicMap (hk i) hε.le (hdisc₀ i)
        (hf₀ i)).hom)
    (hK₀₂ : ∀ i t (s : TopCat.diskBoundary.{u} (k i)),
      f (K₀₂ i (t, TopCat.diskBoundaryInclusion (k i) s)) ≤ c - ε) :
    (morseCellReattachment φ₁ φ₂ k hk hε.le hdisc₁ hdisc₂ hf₁ hf₂ h₁₂
        (fun i ↦ mapsTo_range_diskBoundaryInclusion_of_homotopy_morseCharacteristicMap (hk i) hε
          (hdisc₁ i) (hf₁ i) (K₁₂ i) (hK₁₂ i))
        K₁₂ hK₁₂ ≫
      morseCellReattachment (fun i ↦ (ψ₀ i).toOpenPartialHomeomorph) φ₁ k hk hε.le hdisc₀ hdisc₁
        hf₀ hf₁ h₀₁
        (fun i ↦ mapsTo_range_diskBoundaryInclusion_of_homotopy_morseCharacteristicMap (hk i) hε
          (hdisc₀ i) (hf₀ i) (K₀₁ i) (hK₀₁ i))
        K₀₁ hK₀₁).hom.HomotopicRel
      (morseCellReattachment (fun i ↦ (ψ₀ i).toOpenPartialHomeomorph) φ₂ k hk hε.le hdisc₀ hdisc₂
        hf₀ hf₂ h₀₂
        (fun i ↦ mapsTo_range_diskBoundaryInclusion_of_homotopy_morseCharacteristicMap (hk i) hε
          (hdisc₀ i) (hf₀ i) (K₀₂ i) (hK₀₂ i))
        K₀₂ hK₀₂).hom
      (range (morseCellAttachmentIncl φ₂ k hk hε.le hdisc₂ hf₂)) := by
  obtain ⟨g₀, -, hg₀, -⟩ :=
    exists_morseCellAttachment_homotopyEquiv hfs ψ₀ hψ₀ k hk hε hdisc₀ hf₀ hcompact hcrit₀
  exact homotopicRel_morseCellReattachment_comp_morseCellReattachment_of_homotopicRel_comp _ φ₁ k
    hk hε.le _ hdisc₁ hf₀ hf₁ φ₂ hdisc₂ hf₂ h₀₁ _ K₀₁ hK₀₁ h₁₂ _ K₁₂ hK₁₂ h₀₂ _ K₀₂ hK₀₂ g₀ hg₀

end Smooth

end TauCeti
