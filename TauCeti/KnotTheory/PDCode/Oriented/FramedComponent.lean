/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.PDCode.Oriented.Component

/-!
# Framing coefficients of labelled components

This file exports the Seifert-relative framing data of a framed oriented PD-code as an integer on
every labelled component. Since crossing-free circles are stored as a multiset, a labelling is
explicit data; no ordering is imposed, and changing a labelling acts by a permutation.

## References

* George Torres, *Four Manifold Topology*, Definitions 3.32 and 3.36
-/

public section

namespace TauCeti.FramedOrientedPDCode

universe u

variable {n : ℕ}

/-- A labelling of the crossing-free circles by their orientation-framing pairs. Repeated pairs
still occupy distinct labels. -/
abbrev FramedCrossinglessLabeling (D : FramedOrientedPDCode n) :=
  {f : Fin D.crossinglessComponentCount → Bool × ℤ //
    Finset.univ.val.map f = D.crossinglessFramings}

namespace FramedCrossinglessLabeling

/-- Crossing-free circles admit framing-aware labels, including for the empty multiset and when
pairs occur repeatedly. -/
instance (D : FramedOrientedPDCode n) : Nonempty D.FramedCrossinglessLabeling := by
  have hcard : D.crossinglessFramings.card = D.crossinglessComponentCount := by
    calc
      D.crossinglessFramings.card =
          (D.crossinglessFramings.map Prod.fst).card :=
        (Multiset.card_map Prod.fst D.crossinglessFramings).symm
      _ = D.crossinglessComponents.card :=
        congrArg Multiset.card D.map_fst_crossinglessFramings
      _ = D.crossinglessComponentCount := D.card_crossinglessComponents
  obtain ⟨f, hf⟩ := D.crossinglessFramings.exists_map_univ_eq
    (X := Fin D.crossinglessComponentCount) (by simpa using hcard)
  exact ⟨⟨f, hf⟩⟩

/-- Reindex the crossing-free labels without changing their orientation-framing multiset. -/
def reindex {D : FramedOrientedPDCode n} (f : D.FramedCrossinglessLabeling)
    (e : Equiv.Perm (Fin D.crossinglessComponentCount)) : D.FramedCrossinglessLabeling :=
  ⟨f.val ∘ e, by
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
    exact f.property⟩

/-- A reindexed label is evaluated at its image under the permutation. -/
@[simp]
theorem reindex_apply {D : FramedOrientedPDCode n} (f : D.FramedCrossinglessLabeling)
    (e : Equiv.Perm (Fin D.crossinglessComponentCount))
    (i : Fin D.crossinglessComponentCount) :
    (f.reindex e).val i = f.val (e i) :=
  (rfl)

/-- Reindexing by the identity does not change a labelling. -/
@[simp]
theorem reindex_refl {D : FramedOrientedPDCode n} (f : D.FramedCrossinglessLabeling) :
    f.reindex (Equiv.refl _) = f := by
  apply Subtype.ext
  rfl

/-- Reindexing composes contravariantly because it is precomposition. -/
theorem reindex_trans {D : FramedOrientedPDCode n} (f : D.FramedCrossinglessLabeling)
    (e g : Equiv.Perm (Fin D.crossinglessComponentCount)) :
    f.reindex (e.trans g) = (f.reindex g).reindex e := by
  apply Subtype.ext
  rfl

/-- The number of labels carrying a pair is its multiplicity in the native multiset. -/
@[simp]
theorem occCount_val {D : FramedOrientedPDCode n} (f : D.FramedCrossinglessLabeling)
    (p : Bool × ℤ) :
    Function.occCount f.val p = D.crossinglessFramings.count p := by
  rw [Function.occCount_eq_count_map_univ, f.property]

/-- Any two framing-aware labellings differ by a permutation, including when values repeat. -/
theorem exists_reindex_eq {D : FramedOrientedPDCode n}
    (f g : D.FramedCrossinglessLabeling) :
    ∃ e : Equiv.Perm (Fin D.crossinglessComponentCount), g.reindex e = f := by
  obtain ⟨e, he⟩ := Function.exists_perm_of_map_univ_eq (f.property.trans g.property.symm)
  exact ⟨e, Subtype.ext he⟩

/-- Transport framing-aware labels through native relabelling. -/
def relabel {m : ℕ} {D : FramedOrientedPDCode n} (f : D.FramedCrossinglessLabeling)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    (D.relabel half cross).FramedCrossinglessLabeling :=
  let e : Fin (D.relabel half cross).crossinglessComponentCount ≃
      Fin D.crossinglessComponentCount := finCongr (by simp)
  ⟨f.val ∘ e, by
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv, f.property]
    exact (D.relabel_crossinglessFramings half cross).symm⟩

/-- Relabelling does not change a crossing-free orientation-framing pair. -/
@[simp]
theorem relabel_apply {m : ℕ} {D : FramedOrientedPDCode n}
    (f : D.FramedCrossinglessLabeling)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (i : Fin (D.relabel half cross).crossinglessComponentCount) :
    (f.relabel half cross).val i = f.val (Fin.cast (by simp) i) :=
  (rfl)

/-- Transport framing-aware labels through mirroring, negating only the coefficient. -/
def mirror {D : FramedOrientedPDCode n} (f : D.FramedCrossinglessLabeling) :
    D.mirror.FramedCrossinglessLabeling :=
  let e : Fin D.mirror.crossinglessComponentCount ≃ Fin D.crossinglessComponentCount :=
    finCongr (by simp)
  let g : Bool × ℤ → Bool × ℤ := fun p ↦ (p.1, -p.2)
  ⟨g ∘ f.val ∘ e, by
    calc
      Finset.univ.val.map (g ∘ f.val ∘ e) =
          (Finset.univ.val.map e).map (g ∘ f.val) := by
        rw [Multiset.map_map]
        rfl
      _ = Finset.univ.val.map (g ∘ f.val) := by rw [Multiset.map_univ_val_equiv]
      _ = (Finset.univ.val.map f.val).map g := by rw [Multiset.map_map]
      _ = D.mirror.crossinglessFramings := by
        rw [f.property]
        exact D.mirror_crossinglessFramings.symm⟩

/-- Mirroring preserves the orientation label and negates its coefficient. -/
@[simp]
theorem mirror_apply {D : FramedOrientedPDCode n} (f : D.FramedCrossinglessLabeling)
    (i : Fin D.mirror.crossinglessComponentCount) :
    (f.mirror.val i) =
      ((f.val (Fin.cast (by simp) i)).1, -(f.val (Fin.cast (by simp) i)).2) :=
  (rfl)

/-- Transport framing-aware labels through global orientation reversal. -/
def reverse {D : FramedOrientedPDCode n} (f : D.FramedCrossinglessLabeling) :
    D.reverse.FramedCrossinglessLabeling :=
  let e : Fin D.reverse.crossinglessComponentCount ≃ Fin D.crossinglessComponentCount :=
    finCongr (by simp)
  let g : Bool × ℤ → Bool × ℤ := fun p ↦ (!p.1, p.2)
  ⟨g ∘ f.val ∘ e, by
    calc
      Finset.univ.val.map (g ∘ f.val ∘ e) =
          (Finset.univ.val.map e).map (g ∘ f.val) := by
        rw [Multiset.map_map]
        rfl
      _ = Finset.univ.val.map (g ∘ f.val) := by rw [Multiset.map_univ_val_equiv]
      _ = (Finset.univ.val.map f.val).map g := by rw [Multiset.map_map]
      _ = D.reverse.crossinglessFramings := by
        rw [f.property]
        exact D.reverse_crossinglessFramings.symm⟩

/-- Global orientation reversal complements the orientation label and preserves its coefficient. -/
@[simp]
theorem reverse_apply {D : FramedOrientedPDCode n} (f : D.FramedCrossinglessLabeling)
    (i : Fin D.reverse.crossinglessComponentCount) :
    (f.reverse.val i) =
      (!(f.val (Fin.cast (by simp) i)).1, (f.val (Fin.cast (by simp) i)).2) :=
  (rfl)

end FramedCrossinglessLabeling

/-- Framing is unchanged by passing straight through a crossing. -/
@[simp]
theorem framing_crossingTurn (D : FramedOrientedPDCode n) (h : Fin (4 * n)) :
    D.framing (D.crossingTurn h) = D.framing h := by
  obtain ⟨x, rfl⟩ := D.halfEdge.surjective h
  obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective x
  change D.framing (D.crossingTurn (D.halfEdge (PDCode.crossingSlotEquiv n (i, s)))) =
    D.framing (D.halfEdge (PDCode.crossingSlotEquiv n (i, s)))
  rw [D.toPDCode.crossingTurn_crossing, PDCode.crossing_apply,
    D.framing_oppositeCrossingSlot]

/-- The Seifert-relative framing coefficient of every labelled component. Crossing-bearing
components use the descended half-edge framing; crossing-free components use their explicit
label's second coordinate. -/
noncomputable def componentFraming (D : FramedOrientedPDCode n)
    (f : D.FramedCrossinglessLabeling) :
    D.toOrientedPDCode.Component → ℤ
  | .inl c => D.toOrientedPDCode.liftCrossingComponent D.framing
      D.framing_crossingTurn D.framing_edgePair c
  | .inr i => (f.val i).2

/-- On every half-edge, component framing recovers the native framing function. -/
@[simp]
theorem componentFraming_inl_crossingComponentOfHalfEdge (D : FramedOrientedPDCode n)
    (f : D.FramedCrossinglessLabeling) (h : Fin (4 * n)) :
    D.componentFraming f (.inl (D.toOrientedPDCode.crossingComponentOfHalfEdge h)) =
      D.framing h :=
  D.toOrientedPDCode.liftCrossingComponent_crossingComponentOfHalfEdge _ _ _ h

/-- On a crossing-free label, component framing is the labelled integer. -/
@[simp]
theorem componentFraming_inr (D : FramedOrientedPDCode n)
    (f : D.FramedCrossinglessLabeling) (i : Fin D.crossinglessComponentCount) :
    D.componentFraming f (.inr i) = (f.val i).2 :=
  (rfl)

/-- Reindexing a labelling acts covariantly through the same permutation of crossing-free
components and leaves the crossing-bearing summand fixed. -/
theorem componentFraming_reindex (D : FramedOrientedPDCode n)
    (f : D.FramedCrossinglessLabeling)
    (e : Equiv.Perm (Fin D.crossinglessComponentCount))
    (c : D.toOrientedPDCode.Component) :
    D.componentFraming (f.reindex e) c =
      D.componentFraming f (c.map id e) := by
  rcases c with c | i
  · rfl
  · rfl

/-- The component transport induced by relabelling a framed code. -/
noncomputable def relabelComponentEquiv {m : ℕ} (D : FramedOrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    D.toOrientedPDCode.Component ≃ (D.relabel half cross).toOrientedPDCode.Component :=
  (D.toOrientedPDCode.relabelComponentEquiv half cross).trans
    (OrientedPDCode.componentEquivOfEq (D.relabel_toOrientedPDCode half cross).symm)

/-- Framed relabelling transports each crossing-bearing half-edge component along `half`. -/
@[simp]
theorem relabelComponentEquiv_inl_crossingComponentOfHalfEdge {m : ℕ}
    (D : FramedOrientedPDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) (h : Fin (4 * n)) :
    D.relabelComponentEquiv half cross
        (.inl (D.toOrientedPDCode.crossingComponentOfHalfEdge h)) =
      .inl ((D.relabel half cross).toOrientedPDCode.crossingComponentOfHalfEdge (half h)) := by
  simp [relabelComponentEquiv]

/-- Framed relabelling keeps every crossing-free numerical label. -/
@[simp]
theorem relabelComponentEquiv_inr {m : ℕ} (D : FramedOrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (i : Fin D.crossinglessComponentCount) :
    D.relabelComponentEquiv half cross (.inr i) = .inr (Fin.cast (by simp) i) := by
  simp [relabelComponentEquiv]

/-- The component transport induced by mirroring a framed code. -/
noncomputable def mirrorComponentEquiv (D : FramedOrientedPDCode n) :
    D.toOrientedPDCode.Component ≃ D.mirror.toOrientedPDCode.Component :=
  D.toOrientedPDCode.mirrorComponentEquiv.trans
    (OrientedPDCode.componentEquivOfEq D.mirror_toOrientedPDCode.symm)

/-- Framed mirroring keeps every crossing-bearing half-edge component. -/
@[simp]
theorem mirrorComponentEquiv_inl_crossingComponentOfHalfEdge (D : FramedOrientedPDCode n)
    (h : Fin (4 * n)) :
    D.mirrorComponentEquiv (.inl (D.toOrientedPDCode.crossingComponentOfHalfEdge h)) =
      .inl (D.mirror.toOrientedPDCode.crossingComponentOfHalfEdge h) := by
  simp [mirrorComponentEquiv]

/-- Framed mirroring keeps every crossing-free numerical label. -/
@[simp]
theorem mirrorComponentEquiv_inr (D : FramedOrientedPDCode n)
    (i : Fin D.crossinglessComponentCount) :
    D.mirrorComponentEquiv (.inr i) = .inr (Fin.cast (by simp) i) := by
  simp [mirrorComponentEquiv]

/-- Relabelling preserves component framing under the native component equivalence and the
naturally transported crossing-free labels. -/
theorem componentFraming_relabel {m : ℕ} (D : FramedOrientedPDCode n)
    (f : D.FramedCrossinglessLabeling)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (c : D.toOrientedPDCode.Component) :
    (D.relabel half cross).componentFraming (f.relabel half cross)
        (D.relabelComponentEquiv half cross c) =
      D.componentFraming f c := by
  rcases c with c | i
  · obtain ⟨h, rfl⟩ := Quotient.mk_surjective c
    rw [← D.toOrientedPDCode.crossingComponentOfHalfEdge_of_outgoing h h.property]
    rw [relabelComponentEquiv_inl_crossingComponentOfHalfEdge,
      componentFraming_inl_crossingComponentOfHalfEdge,
      componentFraming_inl_crossingComponentOfHalfEdge]
    simpa only [Equiv.symm_apply_apply] using D.relabel_framing half cross (half h)
  · simp

/-- Mirroring negates component framing under the native component equivalence. -/
theorem componentFraming_mirror (D : FramedOrientedPDCode n)
    (f : D.FramedCrossinglessLabeling) (c : D.toOrientedPDCode.Component) :
    D.mirror.componentFraming f.mirror (D.mirrorComponentEquiv c) =
      -D.componentFraming f c := by
  rcases c with c | i
  · obtain ⟨h, rfl⟩ := Quotient.mk_surjective c
    rw [← D.toOrientedPDCode.crossingComponentOfHalfEdge_of_outgoing h h.property]
    rw [mirrorComponentEquiv_inl_crossingComponentOfHalfEdge,
      componentFraming_inl_crossingComponentOfHalfEdge,
      componentFraming_inl_crossingComponentOfHalfEdge]
    exact congrFun D.mirror_framing h
  · simp

/-- Global orientation reversal on the full labelled component carrier. -/
noncomputable def reverseComponentEquiv (D : FramedOrientedPDCode n) :
    D.toOrientedPDCode.Component ≃ D.reverse.toOrientedPDCode.Component :=
  D.toOrientedPDCode.reverseComponentEquiv.trans
    (OrientedPDCode.componentEquivOfEq D.reverse_toOrientedPDCode.symm)

/-- Global orientation reversal fixes each crossing-free component label. -/
@[simp]
theorem reverseComponentEquiv_inr (D : FramedOrientedPDCode n)
    (i : Fin D.crossinglessComponentCount) :
    D.reverseComponentEquiv (.inr i) = .inr (Fin.cast (by simp) i) :=
  by simp [reverseComponentEquiv]

/-- Global orientation reversal transports each crossing-bearing half-edge component to the same
half-edge in the reversed diagram. -/
@[simp]
theorem reverseComponentEquiv_inl_crossingComponentOfHalfEdge
    (D : FramedOrientedPDCode n) (h : Fin (4 * n)) :
    D.reverseComponentEquiv (.inl (D.toOrientedPDCode.crossingComponentOfHalfEdge h)) =
      .inl (D.reverse.toOrientedPDCode.crossingComponentOfHalfEdge h) := by
  simp [reverseComponentEquiv]

/-- Global orientation reversal preserves component framing under the actual component
transport and the naturally reversed crossing-free labels. -/
theorem componentFraming_reverse (D : FramedOrientedPDCode n)
    (f : D.FramedCrossinglessLabeling) (c : D.toOrientedPDCode.Component) :
    D.reverse.componentFraming f.reverse (D.reverseComponentEquiv c) =
      D.componentFraming f c := by
  rcases c with c | i
  · obtain ⟨h, rfl⟩ := Quotient.mk_surjective c
    rw [← D.toOrientedPDCode.crossingComponentOfHalfEdge_of_outgoing h h.property]
    rw [reverseComponentEquiv_inl_crossingComponentOfHalfEdge,
      componentFraming_inl_crossingComponentOfHalfEdge,
      componentFraming_inl_crossingComponentOfHalfEdge]
    exact congrFun D.reverse_framing h
  · simp

end TauCeti.FramedOrientedPDCode
