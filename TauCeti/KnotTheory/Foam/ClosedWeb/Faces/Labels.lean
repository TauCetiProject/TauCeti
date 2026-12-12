/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.KnotTheory.Foam.ClosedWeb.Faces.Basic

/-!
# Labels and orientations along small web faces

At a vertex with interval labels in `{1,2}`, there are two thin ends and one thick
end. The hypotheses below constrain only the vertices at the relevant face corners.
Consecutive edges of such a face cannot both be thick. The third end at each corner has
label four minus the sum of the two boundary labels. Face traversal reverses its agreement
with edge orientation exactly at a thin-thin corner.

These local formulas classify all square boundary words at a specified starting end
and show that the two external ends of a digon carry equal labels. Together with the
simple-face theorem, they distinguish the configurations to which planar web reductions
apply. The external ends are occurrences: they may belong to the same global edge or meet
other vertices of the face, and no assumption about an embedded exterior is made.

The web conventions follow Goertz–Marino–Wedrich, *Monoidal 2-categories from foam
evaluation*, arXiv:2602.11120v1, Definition 3.4. The digon and square configurations
are used in Carpentier, *From planar graphs to embedded graphs*, arXiv:math/0005128v1,
Lemma 2. No foam relation or reduction termination is asserted here.
-/

public section

namespace TauCeti.LabeledClosedWeb

variable (W : LabeledClosedWeb ℕ)

/-- At a face corner the two boundary labels and the external label are `1,1,2`
in some order, provided the three labels at that corner lie in `{1,2}`.
In particular, two consecutive boundary edges cannot both be thick. -/
theorem face_corner_labels_of_one_or_two (d : W.End)
    (hl : ∀ i : Fin 3,
      W.edgeLabel (W.ends (W.incident (W.toClosedWeb.endSwap d), i)).1 = 1 ∨
      W.edgeLabel (W.ends (W.incident (W.toClosedWeb.endSwap d), i)).1 = 2) :
    (W.edgeLabel d.1 = 1 ∧ W.edgeLabel (W.toClosedWeb.facePerm d).1 = 1 ∧
      W.edgeLabel (W.toClosedWeb.faceExternalEnd d).1 = 2) ∨
    (W.edgeLabel d.1 = 1 ∧ W.edgeLabel (W.toClosedWeb.facePerm d).1 = 2 ∧
      W.edgeLabel (W.toClosedWeb.faceExternalEnd d).1 = 1) ∨
    (W.edgeLabel d.1 = 2 ∧ W.edgeLabel (W.toClosedWeb.facePerm d).1 = 1 ∧
      W.edgeLabel (W.toClosedWeb.faceExternalEnd d).1 = 1) := by
  obtain ⟨v, i, hd, hp, he⟩ := W.toClosedWeb.exists_face_corner_ends d
  obtain ⟨h0, h1, h2⟩ := W.edgeLabel_ends_of_one_or_two v (by
    simpa only [hd, W.toClosedWeb.endSwap_involutive _, W.toClosedWeb.incident_ends] using hl)
  rw [hp, he, hd, ClosedWeb.endSwap_apply]
  by_cases hv : W.IsSplit v <;> fin_cases i <;> simp [hv, h0, h1, h2]

/-- Adjacent thick edges are excluded on every face walk, without planarity or simplicity. -/
theorem edgeLabel_facePerm_eq_one_of_eq_two_of_one_or_two (d : W.End)
    (hl : ∀ i : Fin 3,
      W.edgeLabel (W.ends (W.incident (W.toClosedWeb.endSwap d), i)).1 = 1 ∨
      W.edgeLabel (W.ends (W.incident (W.toClosedWeb.endSwap d), i)).1 = 2)
    (hd : W.edgeLabel d.1 = 2) :
    W.edgeLabel (W.toClosedWeb.facePerm d).1 = 1 := by
  rcases W.face_corner_labels_of_one_or_two d hl with h | h | h <;> omega

/-- The external label at a corner is determined by the two boundary labels. -/
theorem edgeLabel_faceExternalEnd_of_one_or_two (d : W.End)
    (hl : ∀ i : Fin 3,
      W.edgeLabel (W.ends (W.incident (W.toClosedWeb.endSwap d), i)).1 = 1 ∨
      W.edgeLabel (W.ends (W.incident (W.toClosedWeb.endSwap d), i)).1 = 2) :
    W.edgeLabel (W.toClosedWeb.faceExternalEnd d).1 =
      4 - W.edgeLabel d.1 - W.edgeLabel (W.toClosedWeb.facePerm d).1 := by
  rcases W.face_corner_labels_of_one_or_two d hl with h | h | h <;> omega

/-- Face traversal flips its Boolean orientation exactly when both boundary edges are thin.
At a mixed corner it retains the orientation. -/
theorem facePerm_orientation_of_one_or_two (d : W.End)
    (hl : ∀ i : Fin 3,
      W.edgeLabel (W.ends (W.incident (W.toClosedWeb.endSwap d), i)).1 = 1 ∨
      W.edgeLabel (W.ends (W.incident (W.toClosedWeb.endSwap d), i)).1 = 2) :
    (W.toClosedWeb.facePerm d).2 =
      if W.edgeLabel d.1 = W.edgeLabel (W.toClosedWeb.facePerm d).1 then !d.2 else d.2 := by
  obtain ⟨v, i, hd, hp, _⟩ := W.toClosedWeb.exists_face_corner_ends d
  obtain ⟨h0, h1, h2⟩ := W.edgeLabel_ends_of_one_or_two v (by
    simpa only [hd, W.toClosedWeb.endSwap_involutive _, W.toClosedWeb.incident_ends] using hl)
  rw [hp, hd, ClosedWeb.endSwap_apply]
  by_cases hv : W.IsSplit v <;> fin_cases i <;> simp [hv, h0, h1, h2]

/-- The two external ends of a digon have the same label. This holds for every
two-step face walk, without requiring that the face boundary be simple. -/
theorem edgeLabel_faceExternalEnd_eq_of_digon_of_one_or_two (d : W.End)
    (hl : ∀ i : Fin 3,
      W.edgeLabel (W.ends (W.incident (W.toClosedWeb.endSwap d), i)).1 = 1 ∨
      W.edgeLabel (W.ends (W.incident (W.toClosedWeb.endSwap d), i)).1 = 2)
    (hl' : ∀ i : Fin 3,
      W.edgeLabel
        (W.ends (W.incident (W.toClosedWeb.endSwap (W.toClosedWeb.facePerm d)), i)).1 = 1 ∨
      W.edgeLabel
        (W.ends (W.incident (W.toClosedWeb.endSwap (W.toClosedWeb.facePerm d)), i)).1 = 2)
    (hp : W.toClosedWeb.facePerm^[2] d = d) :
    W.edgeLabel (W.toClosedWeb.faceExternalEnd d).1 =
      W.edgeLabel (W.toClosedWeb.faceExternalEnd (W.toClosedWeb.facePerm d)).1 := by
  have hp' : W.toClosedWeb.facePerm (W.toClosedWeb.facePerm d) = d := by
    simpa [Function.iterate_succ_apply'] using hp
  rw [W.edgeLabel_faceExternalEnd_of_one_or_two d hl,
    W.edgeLabel_faceExternalEnd_of_one_or_two _ hl', hp']
  omega

/-- At any fixed starting end a square has exactly one of seven boundary label words:
all thin, a single thick edge in one of four positions, or two opposite thick edges.
This includes every cyclic starting point; no preferred orientation is selected. -/
theorem square_labels_of_one_or_two (ds : Fin 4 → W.End)
    (hl : ∀ (j : Fin 4) (i : Fin 3),
      W.edgeLabel (W.ends (W.incident (W.toClosedWeb.endSwap (ds j)), i)).1 = 1 ∨
      W.edgeLabel (W.ends (W.incident (W.toClosedWeb.endSwap (ds j)), i)).1 = 2)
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
  have hb (j : Fin 4) : W.edgeLabel (ds j).1 = 1 ∨ W.edgeLabel (ds j).1 = 2 := by
    rcases W.face_corner_labels_of_one_or_two (ds j) (hl j) with h | h | h <;> omega
  have h0 := W.face_corner_labels_of_one_or_two (ds 0) (hl 0)
  have h1 := W.face_corner_labels_of_one_or_two (ds 1) (hl 1)
  have h2 := W.face_corner_labels_of_one_or_two (ds 2) (hl 2)
  have h3 := W.face_corner_labels_of_one_or_two (ds 3) (hl 3)
  norm_num only [hs, finRotate_apply, Fin.reduceAdd] at h0 h1 h2 h3
  rcases hb 0 with h | h <;> rcases hb 1 with h' | h' <;>
    rcases hb 2 with h'' | h'' <;> rcases hb 3 with h''' | h''' <;>
    simp_all

end TauCeti.LabeledClosedWeb
