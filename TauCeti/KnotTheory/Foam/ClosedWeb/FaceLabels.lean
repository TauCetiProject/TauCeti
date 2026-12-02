/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.KnotTheory.Foam.ClosedWeb.SmallFaces

/-!
# Labels and orientations along small web faces

In a web with interval labels in `{1,2}`, every vertex has two thin ends and one thick
end. Consecutive edges of a face cannot both be thick. The third end at each corner
has label four minus the sum of the two boundary labels. Face traversal reverses its
agreement with edge orientation exactly at a thin-thin corner.

These local formulas classify all digon and square boundary words, with a specified
starting end rather than up to cyclic rotation. Together with the simple-face theorem,
they distinguish the configurations to which planar web reductions apply. The external
ends are occurrences: they may belong to the same global edge or meet other vertices
of the face, and no assumption about an embedded exterior is made.

The web conventions follow Goertz–Marino–Wedrich, *Monoidal 2-categories from foam
evaluation*, arXiv:2602.11120v1, Definition 3.4. The digon and square configurations
are used in Carpentier, *From planar graphs to embedded graphs*, arXiv:math/0005128v1,
Lemma 2. No foam relation or reduction termination is asserted here.
-/

public section

namespace TauCeti.LabeledClosedWeb

variable (W : LabeledClosedWeb ℕ)
  (hl : ∀ e, W.edgeLabel e = 1 ∨ W.edgeLabel e = 2)

include hl

/-- At a face corner the two boundary labels and the external label are `1,1,2`
in some order. In particular, two consecutive boundary edges cannot both be thick. -/
theorem face_corner_labels (d : W.End) :
    (W.edgeLabel d.1 = 1 ∧ W.edgeLabel (W.toClosedWeb.facePerm d).1 = 1 ∧
      W.edgeLabel (W.toClosedWeb.faceExternalEnd d).1 = 2) ∨
    (W.edgeLabel d.1 = 1 ∧ W.edgeLabel (W.toClosedWeb.facePerm d).1 = 2 ∧
      W.edgeLabel (W.toClosedWeb.faceExternalEnd d).1 = 1) ∨
    (W.edgeLabel d.1 = 2 ∧ W.edgeLabel (W.toClosedWeb.facePerm d).1 = 1 ∧
      W.edgeLabel (W.toClosedWeb.faceExternalEnd d).1 = 1) := by
  obtain ⟨⟨v, i⟩, hi⟩ := W.ends.surjective (W.toClosedWeb.endSwap d)
  have he : d.1 = (W.ends (v, i)).1 := by
    simpa only [ClosedWeb.endSwap_apply] using (congrArg Prod.fst hi).symm
  have hneg : (-1 : Fin 3) = 2 := by decide
  obtain ⟨h0, h1, h2⟩ := W.edgeLabel_ends_of_one_or_two v (fun i ↦ hl _)
  rw [he, ClosedWeb.faceExternalEnd_def, ClosedWeb.facePerm_apply, ← hi,
    ClosedWeb.rotation_ends, ClosedWeb.rotation_ends]
  by_cases hv : W.IsSplit v <;> simp only [hv, ite_true, ite_false] <;>
    fin_cases i <;> simp [h0, h1, h2, finRotate_apply, hneg]

/-- Adjacent thick edges are excluded on every face walk, without planarity or simplicity. -/
theorem edgeLabel_facePerm_eq_one_of_eq_two (d : W.End) (hd : W.edgeLabel d.1 = 2) :
    W.edgeLabel (W.toClosedWeb.facePerm d).1 = 1 := by
  rcases W.face_corner_labels hl d with h | h | h <;> omega

/-- The external label at a corner is determined by the two boundary labels. -/
theorem edgeLabel_faceExternalEnd (d : W.End) :
    W.edgeLabel (W.toClosedWeb.faceExternalEnd d).1 =
      4 - W.edgeLabel d.1 - W.edgeLabel (W.toClosedWeb.facePerm d).1 := by
  rcases W.face_corner_labels hl d with h | h | h <;> omega

/-- Face traversal flips its Boolean direction exactly when both boundary edges are thin.
At a mixed corner it retains the direction. -/
theorem facePerm_direction (d : W.End) :
    (W.toClosedWeb.facePerm d).2 =
      if W.edgeLabel d.1 = W.edgeLabel (W.toClosedWeb.facePerm d).1 then !d.2 else d.2 := by
  obtain ⟨⟨v, i⟩, hi⟩ := W.ends.surjective (W.toClosedWeb.endSwap d)
  have he : d.1 = (W.ends (v, i)).1 := by
    simpa only [ClosedWeb.endSwap_apply] using (congrArg Prod.fst hi).symm
  have hb : d.2 = !(W.ends (v, i)).2 := by
    have h := congrArg (fun x : W.End ↦ !x.2) hi
    simpa only [ClosedWeb.endSwap_apply, Bool.not_not] using h.symm
  have hneg : (-1 : Fin 3) = 2 := by decide
  obtain ⟨h0, h1, h2⟩ := W.edgeLabel_ends_of_one_or_two v (fun i ↦ hl _)
  rw [he, hb, ClosedWeb.facePerm_apply, ← hi, ClosedWeb.rotation_ends]
  by_cases hv : W.IsSplit v <;> simp only [hv, ite_true, ite_false] <;>
    fin_cases i <;> simp [h0, h1, h2, finRotate_apply, hneg]

/-- The two external ends of a digon have the same label. This holds for every
two-step face walk, without requiring that the face boundary be simple. -/
theorem edgeLabel_faceExternalEnd_eq_of_digon (d : W.End)
    (hp : W.toClosedWeb.facePerm^[2] d = d) :
    W.edgeLabel (W.toClosedWeb.faceExternalEnd d).1 =
      W.edgeLabel (W.toClosedWeb.faceExternalEnd (W.toClosedWeb.facePerm d)).1 := by
  have hp' : W.toClosedWeb.facePerm (W.toClosedWeb.facePerm d) = d := hp
  rw [W.edgeLabel_faceExternalEnd hl, W.edgeLabel_faceExternalEnd hl, hp']
  omega

/-- At any fixed starting end a square has exactly one of seven boundary label words:
all thin, a single thick edge in one of four positions, or two opposite thick edges.
This includes every cyclic starting point; no preferred orientation is selected. -/
theorem square_labels (ds : Fin 4 → W.End)
    (hs : ∀ i, W.toClosedWeb.facePerm (ds i) = ds (finRotate 4 i)) :
    (W.edgeLabel (ds 0).1 = 1 ∧ W.edgeLabel (ds 1).1 = 1 ∧
      W.edgeLabel (ds 2).1 = 1 ∧ W.edgeLabel (ds 3).1 = 1) ∨
    (W.edgeLabel (ds 0).1 = 2 ∧ W.edgeLabel (ds 1).1 = 1 ∧
      W.edgeLabel (ds 2).1 = 1 ∧ W.edgeLabel (ds 3).1 = 1) ∨
    (W.edgeLabel (ds 0).1 = 1 ∧ W.edgeLabel (ds 1).1 = 2 ∧
      W.edgeLabel (ds 2).1 = 1 ∧ W.edgeLabel (ds 3).1 = 1) ∨
    (W.edgeLabel (ds 0).1 = 1 ∧ W.edgeLabel (ds 1).1 = 1 ∧
      W.edgeLabel (ds 2).1 = 2 ∧ W.edgeLabel (ds 3).1 = 1) ∨
    (W.edgeLabel (ds 0).1 = 1 ∧ W.edgeLabel (ds 1).1 = 1 ∧
      W.edgeLabel (ds 2).1 = 1 ∧ W.edgeLabel (ds 3).1 = 2) ∨
    (W.edgeLabel (ds 0).1 = 2 ∧ W.edgeLabel (ds 1).1 = 1 ∧
      W.edgeLabel (ds 2).1 = 2 ∧ W.edgeLabel (ds 3).1 = 1) ∨
    (W.edgeLabel (ds 0).1 = 1 ∧ W.edgeLabel (ds 1).1 = 2 ∧
      W.edgeLabel (ds 2).1 = 1 ∧ W.edgeLabel (ds 3).1 = 2) := by
  have h0 := W.face_corner_labels hl (ds 0)
  have h1 := W.face_corner_labels hl (ds 1)
  have h2 := W.face_corner_labels hl (ds 2)
  have h3 := W.face_corner_labels hl (ds 3)
  norm_num only [hs, finRotate_apply, Fin.reduceAdd] at h0 h1 h2 h3
  rcases hl (ds 0).1 with h | h <;> rcases hl (ds 1).1 with h' | h' <;>
    rcases hl (ds 2).1 with h'' | h'' <;> rcases hl (ds 3).1 with h''' | h''' <;>
    simp_all

end TauCeti.LabeledClosedWeb
