/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.StandardTableau.Content
public import TauCeti.Combinatorics.Young.StandardTableau.Separation

/-!
# Extending tableau paths at addable cells

A standard tableau, including its partition shape, is a path in the Young graph. Adding a
last label at an addable cell gives every extension of that path exactly once. The extension
is characterized by the old label contents, after any transformation separating the addable
contents. This permits spectral branching tests to be reindexed by actual addable boxes.

## References

* A. Okounkov and A. Vershik, *A new approach to representation theory of symmetric groups*,
  Selecta Math. (N.S.) 2 (1996), 581–605, Section 5.
-/

public section

namespace TauCeti.StandardYoungTableau

open YoungTableau

variable {n : ℕ}

private theorem labelContent_cast {μ ν : YoungDiagram} (h : μ = ν)
    (T : StandardYoungTableau μ) (i : Fin μ.card) :
    labelContent (h ▸ T).toTableau (Fin.cast (congrArg YoungDiagram.card h) i) =
      labelContent T.toTableau i := by
  subst ν
  rfl

private theorem apply_cast_val {μ ν : YoungDiagram} (h : μ = ν)
    (T : StandardYoungTableau μ) (d : ↥ν.cells) :
    ((h ▸ T) d).val = (T ⟨d.val, h.symm ▸ d.property⟩).val := by
  subst ν
  rfl

private noncomputable def pack {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (h : μ.card = n) : Σ p : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition p) :=
  ⟨μ.toPartition h, (YoungDiagram.ofPartition_toPartition h).symm ▸ T⟩

private theorem pack_content {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (h : μ.card = n) (i : Fin n) :
    labelContent (pack T h).2.toTableau
        (Fin.cast (YoungDiagram.card_ofPartition (pack T h).1).symm i) =
      labelContent T.toTableau (Fin.cast h.symm i) := by
  dsimp only [pack]
  convert labelContent_cast (YoungDiagram.ofPartition_toPartition h).symm T
    (Fin.cast h.symm i) using 1
  exact congrArg _ (Fin.ext rfl)

/-- Add the new largest label at an addable cell of a partition-indexed standard tableau. -/
noncomputable def addLast
    (t : Σ p : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition p))
    (c : {c : ℕ × ℕ // YoungDiagram.IsAddable (YoungDiagram.ofPartition t.1) c}) :
    Σ p : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition p) :=
  pack (extend c.property.isCorner_addCell (c.property.erase_addCell.symm ▸ t.2))
    (c.property.card_addCell.trans (congrArg (· + 1) (YoungDiagram.card_ofPartition t.1)))

/-- The endpoint of an extended path is obtained by adding the specified cell. -/
@[simp]
theorem ofPartition_addLast
    (t : Σ p : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition p))
    (c : {c : ℕ × ℕ // YoungDiagram.IsAddable (YoungDiagram.ofPartition t.1) c}) :
    YoungDiagram.ofPartition (addLast t c).1 =
      YoungDiagram.addCell (YoungDiagram.ofPartition t.1) c :=
  YoungDiagram.ofPartition_toPartition
    (c.property.card_addCell.trans (congrArg (· + 1) (YoungDiagram.card_ofPartition t.1)))

/-- The added cell carries the new largest label. -/
@[simp]
theorem addLast_apply_self
    (t : Σ p : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition p))
    (c : {c : ℕ × ℕ // YoungDiagram.IsAddable (YoungDiagram.ofPartition t.1) c})
    (hc : c.val ∈ YoungDiagram.ofPartition (addLast t c).1) :
    Fin.cast (YoungDiagram.card_ofPartition (addLast t c).1)
        ((addLast t c).2 ⟨c.val, hc⟩) = Fin.last n := by
  apply Fin.ext
  simp only [Fin.val_cast, Fin.val_last]
  unfold addLast pack at *
  rw [apply_cast_val, extend_apply_val_of_eq c.property.isCorner_addCell _ _ rfl]
  simp [c.property.card_addCell]

/-- Extending a path preserves the label at every old cell. -/
@[simp]
theorem addLast_apply_of_mem
    (t : Σ p : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition p))
    (c : {c : ℕ × ℕ // YoungDiagram.IsAddable (YoungDiagram.ofPartition t.1) c})
    (d : ↥(YoungDiagram.ofPartition t.1).cells)
    (hd : d.val ∈ YoungDiagram.ofPartition (addLast t c).1) :
    Fin.cast (YoungDiagram.card_ofPartition (addLast t c).1)
        ((addLast t c).2 ⟨d.val, hd⟩) =
      (Fin.cast (YoungDiagram.card_ofPartition t.1) (t.2 d)).castSucc := by
  apply Fin.ext
  simp only [Fin.val_cast, Fin.val_castSucc]
  unfold addLast pack at *
  rw [apply_cast_val, extend_apply_val_of_ne]
  · exact apply_cast_val _ _ _
  · exact fun h => c.property.notMem (h ▸ d.property)

/-- Extending a path leaves the old label contents unchanged. -/
@[simp]
theorem labelContent_addLast_castSucc
    (t : Σ p : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition p))
    (c : {c : ℕ × ℕ // YoungDiagram.IsAddable (YoungDiagram.ofPartition t.1) c}) (i : Fin n) :
    labelContent (addLast t c).2.toTableau
        (Fin.cast (YoungDiagram.card_ofPartition (addLast t c).1).symm i.castSucc) =
      labelContent t.2.toTableau (Fin.cast (YoungDiagram.card_ofPartition t.1).symm i) := by
  rw [addLast, pack_content]
  have h := labelContent_extend c.property.isCorner_addCell
    (c.property.erase_addCell.symm ▸ t.2)
    (Fin.cast (congrArg YoungDiagram.card c.property.erase_addCell).symm
      (Fin.cast (YoungDiagram.card_ofPartition t.1).symm i))
  convert h.trans (labelContent_cast c.property.erase_addCell.symm t.2
    (Fin.cast (YoungDiagram.card_ofPartition t.1).symm i)) using 1
  exact congrArg _ (Fin.ext rfl)

/-- The new largest label has the content of the added box. -/
@[simp]
theorem labelContent_addLast_last
    (t : Σ p : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition p))
    (c : {c : ℕ × ℕ // YoungDiagram.IsAddable (YoungDiagram.ofPartition t.1) c}) :
    labelContent (addLast t c).2.toTableau
        (Fin.cast (YoungDiagram.card_ofPartition (addLast t c).1).symm (Fin.last n)) =
      YoungDiagram.cellContent c := by
  rw [addLast, pack_content]
  exact labelContent_extend_last _ _ _ (by
    simp only [Fin.val_cast, Fin.val_last]
    simpa only [YoungDiagram.card_ofPartition] using c.property.card_addCell.symm)

/-- Different addable boxes give different extensions of a fixed path. -/
theorem addLast_injective
    (t : Σ p : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition p)) :
    Function.Injective (addLast t) := by
  intro c d h
  apply Subtype.ext
  apply (YoungDiagram.ofPartition t.1).injOn_cellContent c.property d.property
  have hc := labelContent_addLast_last t c
  rw [h, labelContent_addLast_last] at hc
  exact hc.symm

/-- Every partition-indexed tableau with one more label extends some smaller path. -/
theorem exists_addLast_eq
    (u : Σ p : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition p)) :
    ∃ (t : Σ p : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition p))
      (c : {c : ℕ × ℕ // YoungDiagram.IsAddable (YoungDiagram.ofPartition t.1) c}),
      addLast t c = u := by
  obtain ⟨p, U⟩ := u
  have hp : 0 < (YoungDiagram.ofPartition p).card := by simp
  obtain ⟨⟨c, V⟩, rfl⟩ := (sigmaCornerEquiv hp).surjective U
  rw [sigmaCornerEquiv_apply]
  let hc := YoungDiagram.mem_corners.mp c.property
  have hv : ((YoungDiagram.ofPartition p).erase c).card = n := by
    have := hc.card_erase
    simp only [YoungDiagram.card_ofPartition] at this
    omega
  let t := pack V hv
  have ha : YoungDiagram.IsAddable (YoungDiagram.ofPartition t.1) c := by
    dsimp only [t, pack]
    rw [YoungDiagram.ofPartition_toPartition]
    exact hc.isAddable_erase
  refine ⟨t, ⟨c, ha⟩, ?_⟩
  apply sigma_comp_labelContent_injective_of_injOn_addables id
    (fun μ _ => μ.injOn_cellContent)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [id_eq, labelContent_addLast_last]
    exact (labelContent_extend_last hc V _ (by simp)).symm
  · simp only [id_eq, labelContent_addLast_castSucc]
    rw [pack_content]
    symm
    convert labelContent_extend hc V (Fin.cast hv.symm j) using 1
    exact congrArg _ (Fin.ext rfl)

/-- Agreement on the old transformed contents is exactly extension at a unique addable box,
provided the transformation separates addable contents at every smaller shape. -/
theorem existsUnique_addLast_eq_iff {A : Type*} (f : ℤ → A)
    (hf : ∀ μ : YoungDiagram, μ.card < n →
      Set.InjOn (fun c ↦ f (YoungDiagram.cellContent c)) {c | YoungDiagram.IsAddable μ c})
    (t : Σ p : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition p))
    (u : Σ p : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition p)) :
    (∃! c : {c : ℕ × ℕ // YoungDiagram.IsAddable (YoungDiagram.ofPartition t.1) c},
      addLast t c = u) ↔
      ∀ i : Fin n,
        f (labelContent t.2.toTableau (Fin.cast (YoungDiagram.card_ofPartition t.1).symm i)) =
        f (labelContent u.2.toTableau
          (Fin.cast (YoungDiagram.card_ofPartition u.1).symm i.castSucc)) := by
  constructor
  · rintro ⟨c, rfl, -⟩ i
    simp
  · intro h
    obtain ⟨v, c, rfl⟩ := exists_addLast_eq u
    have hv : v = t := sigma_comp_labelContent_injective_of_injOn_addables f hf
      (funext fun i => by simpa only [labelContent_addLast_castSucc] using (h i).symm)
    subst v
    exact ⟨c, rfl, fun d hd => addLast_injective t hd⟩

/-- The addable boxes of a path correspond to the larger paths whose old transformed
contents agree with it. -/
noncomputable def addLastEquiv {A : Type*} (f : ℤ → A)
    (hf : ∀ μ : YoungDiagram, μ.card < n →
      Set.InjOn (fun c ↦ f (YoungDiagram.cellContent c)) {c | YoungDiagram.IsAddable μ c})
    (t : Σ p : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition p)) :
    {c : ℕ × ℕ // YoungDiagram.IsAddable (YoungDiagram.ofPartition t.1) c} ≃
      {u : (Σ p : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition p)) //
        ∀ i : Fin n,
          f (labelContent t.2.toTableau (Fin.cast (YoungDiagram.card_ofPartition t.1).symm i)) =
          f (labelContent u.2.toTableau
            (Fin.cast (YoungDiagram.card_ofPartition u.1).symm i.castSucc))} :=
  Equiv.ofBijective (fun c => ⟨addLast t c, fun i => by simp⟩)
    ⟨fun _ _ h => addLast_injective t (congrArg Subtype.val h), fun u => by
      obtain ⟨c, hc, -⟩ := (existsUnique_addLast_eq_iff f hf t u.val).2 u.property
      exact ⟨c, Subtype.ext hc⟩⟩

/-- The addable-box correspondence extends the path at the selected box. -/
@[simp]
theorem addLastEquiv_apply {A : Type*} (f : ℤ → A)
    (hf : ∀ μ : YoungDiagram, μ.card < n →
      Set.InjOn (fun c ↦ f (YoungDiagram.cellContent c)) {c | YoungDiagram.IsAddable μ c})
    (t : Σ p : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition p))
    (c : {c : ℕ × ℕ // YoungDiagram.IsAddable (YoungDiagram.ofPartition t.1) c}) :
    (addLastEquiv f hf t c).val = addLast t c :=
  (rfl)

/-- Extending at the box recovered by the inverse correspondence returns the larger path. -/
@[simp]
theorem addLast_addLastEquiv_symm {A : Type*} (f : ℤ → A)
    (hf : ∀ μ : YoungDiagram, μ.card < n →
      Set.InjOn (fun c ↦ f (YoungDiagram.cellContent c)) {c | YoungDiagram.IsAddable μ c})
    (t : Σ p : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition p))
    (u : {u : (Σ p : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition p)) //
      ∀ i : Fin n,
        f (labelContent t.2.toTableau (Fin.cast (YoungDiagram.card_ofPartition t.1).symm i)) =
        f (labelContent u.2.toTableau
          (Fin.cast (YoungDiagram.card_ofPartition u.1).symm i.castSucc))}) :
    addLast t ((addLastEquiv f hf t).symm u) = u.val := by
  have h := congrArg Subtype.val ((addLastEquiv f hf t).apply_symm_apply u)
  rwa [addLastEquiv_apply] at h

end TauCeti.StandardYoungTableau
