/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Bipartite
public import TauCeti.Dynamics.Ergodic.InducedMap.NextVisit
public import TauCeti.Dynamics.Ergodic.InducedMap.PeriodicPts
import TauCeti.Logic.Equiv.Prod
import TauCeti.Logic.Equiv.Set

/-!
# The opening of a labelled quadrangulation

Let `Q` be a finite combinatorial map with an integer label `ℓ x` on every dart `x`, constant
around each vertex and changing by exactly `1` along every edge. When all faces of `Q` have degree
`4`, the map *opens* to a combinatorial map `cvsOpening`: its darts are the ascending darts `x`
with `ℓ (Q.α x) = ℓ x + 1`, its edges join the two ascending darts in each face, and its rotation
is the first return of the rotation of `Q` to the descending darts, read back through `Q.α`.
Each face of the quadrangulation contributes one edge of the opening, so the opening has as many
edges as `Q` has faces. Its vertices correspond to the vertices of `Q` that are the upper end of
some edge.

This is the inverse rule of the Cori–Vauquelin–Schaeffer bijection. The labels `m x = ℓ (Q.α x)`
of the opening are constant around its vertices and change by at most `1` along its edges.

## Main definitions

* `TauCeti.CombinatorialMap.openingDarts`: the ascending darts of a labelled map.
* `TauCeti.CombinatorialMap.cvsOpening`: the opening of a labelled quadrangulation.
* `TauCeti.CombinatorialMap.cvsOpeningLabel`: the label `m x = ℓ (Q.α x)` on the opening.

## Main statements

* `TauCeti.CombinatorialMap.mem_openingDarts_iff`: membership in `openingDarts`.
* `TauCeti.CombinatorialMap.mem_image_α_openingDarts_iff`,
  `TauCeti.CombinatorialMap.α_mem_openingDarts_iff`: the descending darts are the opposite
  darts of the ascending ones, and under `hα` a dart is opposite an ascending dart iff it is not
  ascending itself. `TauCeti.CombinatorialMap.image_α_openingDarts` says this for the sets of darts.
* `TauCeti.CombinatorialMap.notMem_openingDarts_iff`: under `hα`, the label goes down by `1` along
  the darts that are not ascending.
* `TauCeti.CombinatorialMap.label_facePerm`,
  `TauCeti.CombinatorialMap.label_eq_label_facePerm_add_one`,
  `TauCeti.CombinatorialMap.nextVisit_σ_α_of_facePerm_notMem`: the label of the next dart along a
  face, and the place of this dart around its vertex if it is not ascending.
* `TauCeti.CombinatorialMap.existsUnique_facePerm_iterate_mem_openingDarts`: after an ascending
  dart, exactly one of the three other darts of its face is ascending.
* `TauCeti.CombinatorialMap.coe_cvsOpening_α_apply`,
  `TauCeti.CombinatorialMap.coe_cvsOpening_σ_apply`: the edge involution and rotation of the
  opening.
* `TauCeti.CombinatorialMap.coe_cvsOpening_α_apply_of_facePerm_iterate_mem`: the edge
  involution of the opening sends a dart to the other ascending dart of its face.
* `TauCeti.CombinatorialMap.cvsOpening_α_apply_eq_iff`: the two darts of an edge of the opening are
  the two ascending darts of a face.
* `TauCeti.CombinatorialMap.nextVisit_σ_α_eq_some_cvsOpening_σ`: the rotation of the opening in
  terms of the next descending dart.
* `TauCeti.CombinatorialMap.cvsOpening_transport`: the opening commutes with transport along a
  bijection of the darts.
* `TauCeti.CombinatorialMap.natCard_openingDarts`: each edge has exactly one ascending dart.
* `TauCeti.CombinatorialMap.edgeCount_cvsOpening`: the opening has as many edges as the
  quadrangulation has faces.
* `TauCeti.CombinatorialMap.vertexOf_cvsOpening_eq_iff`: two darts of the opening start at the
  same vertex iff their opposite darts start at the same vertex of the quadrangulation.
* `TauCeti.CombinatorialMap.cvsOpeningLabel_σ`,
  `TauCeti.CombinatorialMap.abs_cvsOpeningLabel_α_sub_le_one`: the labels of the opening are
  constant around its vertices and change by at most `1` along its edges.

## References

* R. Cori and B. Vauquelin, *Planar maps are well labeled trees*, Canad. J. Math. 33 (1981),
  1023–1042.
* P. Chassaing and G. Schaeffer, *Random planar lattices and integrated superBrownian excursion*,
  Probab. Theory Related Fields 128 (2004), 161–212, §3.
* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay Math.
  Proc. 15 (2012), 155–211, §5.4.
-/

public section

open Equiv Function Set

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} (Q : CombinatorialMap D) (ℓ : D → ℤ)

/-- The ascending darts of a map `Q` with labels `ℓ`: the darts `x` with
`ℓ (Q.α x) = ℓ x + 1`. -/
def openingDarts : Set D := {x | ℓ (Q.α x) = ℓ x + 1}

/-- A dart lies in `openingDarts` iff its label goes up by `1` along its edge. -/
@[simp]
theorem mem_openingDarts_iff (x : D) :
    x ∈ openingDarts Q ℓ ↔ ℓ (Q.α x) = ℓ x + 1 := Iff.rfl

/-- If the labels are constant around each vertex, then the next dart along a face has the label of
the opposite dart. -/
theorem label_facePerm (hσ : ∀ x, ℓ (Q.σ x) = ℓ x) (x : D) :
    ℓ (Q.facePerm x) = ℓ (Q.α x) := by
  rw [facePerm_apply]
  exact hσ (Q.α x)

private lemma mem_openingDarts_iff_step (hσ : ∀ x, ℓ (Q.σ x) = ℓ x) (x : D) :
    x ∈ openingDarts Q ℓ ↔ ℓ (Q.facePerm x) - ℓ x = 1 := by
  rw [mem_openingDarts_iff, label_facePerm Q ℓ hσ x]
  omega

private lemma openingDarts_step_pm_one (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) (x : D) :
    ℓ (Q.facePerm x) - ℓ x = 1 ∨ ℓ (Q.facePerm x) - ℓ x = -1 := by
  rw [label_facePerm Q ℓ hσ x]
  exact (abs_eq (zero_le_one' ℤ)).1 (hα x)

/-- A dart lies in the image under `α` of the ascending darts iff its label is one more than the
label of its opposite dart. -/
theorem mem_image_α_openingDarts_iff (x : D) :
    x ∈ Q.α '' openingDarts Q ℓ ↔ ℓ x = ℓ (Q.α x) + 1 := by
  rw [Set.mem_image_equiv, Q.α_symm, mem_openingDarts_iff, Q.α_α]

/-- Under `hα`, a dart is the opposite of an ascending dart iff it is not ascending itself. -/
theorem α_mem_openingDarts_iff (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) (x : D) :
    Q.α x ∈ openingDarts Q ℓ ↔ x ∉ openingDarts Q ℓ := by
  rw [mem_openingDarts_iff, mem_openingDarts_iff, Q.α_α]
  have h := (abs_eq (zero_le_one' ℤ)).1 (hα (Q.α x))
  rw [Q.α_α] at h
  omega

/-- Under `hα`, the opposite darts of the ascending darts are the darts that are not ascending. -/
theorem image_α_openingDarts (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) :
    Q.α '' openingDarts Q ℓ = (openingDarts Q ℓ)ᶜ := by
  ext x
  rw [mem_image_equiv, Q.α_symm, α_mem_openingDarts_iff Q ℓ hα, mem_compl_iff]

/-- Under `hα`, a dart is not ascending iff the label goes down by `1` along its edge. -/
theorem notMem_openingDarts_iff (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) (x : D) :
    x ∉ openingDarts Q ℓ ↔ ℓ x = ℓ (Q.α x) + 1 := by
  rw [← α_mem_openingDarts_iff Q ℓ hα, mem_openingDarts_iff, Q.α_α]

/-- If the labels are constant around each vertex, then under `hα` the label goes down by `1` from a
dart that is not ascending to the next dart of its face. -/
theorem label_eq_label_facePerm_add_one (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) {x : D} (hx : x ∉ openingDarts Q ℓ) :
    ℓ x = ℓ (Q.facePerm x) + 1 := by
  rw [label_facePerm Q ℓ hσ, (notMem_openingDarts_iff Q ℓ hα x).1 hx]

/-- If the dart after `x` in its face is not ascending, then it is the first such dart after `Q.α x`
around its vertex. -/
theorem nextVisit_σ_α_of_facePerm_notMem {x : D} (hx : Q.facePerm x ∉ openingDarts Q ℓ) :
    nextVisit Q.σ (openingDarts Q ℓ)ᶜ (Q.α x) = some (Q.facePerm x) := by
  rw [facePerm_apply] at hx ⊢
  exact nextVisit_of_apply_mem hx

private lemma mem_facePerm_iterate_iff (hσ : ∀ x, ℓ (Q.σ x) = ℓ x) (x : D) (k : ℕ) :
    Q.facePerm^[k] x ∈ openingDarts Q ℓ ↔
      ℓ (Q.facePerm^[k + 1] x) - ℓ (Q.facePerm^[k] x) = 1 := by
  rw [mem_openingDarts_iff_step Q ℓ hσ (Q.facePerm^[k] x)]
  rw [Function.iterate_succ_apply']

private lemma face_step_eq_neg_one_of_notMem (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) {x : D} (hx : x ∉ openingDarts Q ℓ) :
    ℓ (Q.facePerm x) - ℓ x = -1 := by
  have := label_eq_label_facePerm_add_one Q ℓ hσ hα hx
  omega

private lemma face_step_iterate_pm_one (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) (x : D) (k : ℕ) :
    ℓ (Q.facePerm^[k + 1] x) - ℓ (Q.facePerm^[k] x) = 1 ∨
      ℓ (Q.facePerm^[k + 1] x) - ℓ (Q.facePerm^[k] x) = -1 := by
  rw [Function.iterate_succ_apply']
  exact openingDarts_step_pm_one Q ℓ hσ hα (Q.facePerm^[k] x)

private lemma face_step_iterate_eq_neg_one_of_notMem (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) (x : D) (k : ℕ)
    (hx : Q.facePerm^[k] x ∉ openingDarts Q ℓ) :
    ℓ (Q.facePerm^[k + 1] x) - ℓ (Q.facePerm^[k] x) = -1 := by
  rw [Function.iterate_succ_apply']
  exact face_step_eq_neg_one_of_notMem Q ℓ hσ hα hx

private lemma face_step_sum (hQ : Q.IsQuadrangulation) (x : D) :
    (ℓ (Q.facePerm x) - ℓ x) + (ℓ (Q.facePerm^[2] x) - ℓ (Q.facePerm x)) +
      (ℓ (Q.facePerm^[3] x) - ℓ (Q.facePerm^[2] x)) +
      (ℓ (Q.facePerm^[4] x) - ℓ (Q.facePerm^[3] x)) = 0 := by
  rw [hQ.facePerm_iterate_four x]
  ring

/-- If `x` is an ascending dart, exactly one of the three other darts `Q.facePerm^[k] x`,
`0 < k < 4`, of its face is ascending. -/
theorem existsUnique_facePerm_iterate_mem_openingDarts (hQ : Q.IsQuadrangulation)
    (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1)
    {x : D} (hx : x ∈ openingDarts Q ℓ) :
    ∃! k, 0 < k ∧ k < 4 ∧ Q.facePerm^[k] x ∈ openingDarts Q ℓ := by
  have hs0 : ℓ (Q.facePerm x) - ℓ x = 1 := (mem_openingDarts_iff_step Q ℓ hσ x).1 hx
  have hsum := face_step_sum Q ℓ hQ x
  have h1 := face_step_iterate_pm_one Q ℓ hσ hα x 1
  have h2 := face_step_iterate_pm_one Q ℓ hσ hα x 2
  have h3 := face_step_iterate_pm_one Q ℓ hσ hα x 3
  have hmem1 := mem_facePerm_iterate_iff Q ℓ hσ x 1
  have hmem2 := mem_facePerm_iterate_iff Q ℓ hσ x 2
  have hmem3 := mem_facePerm_iterate_iff Q ℓ hσ x 3
  simp only [Nat.reduceAdd, Function.iterate_one] at h1 h2 h3 hmem1 hmem2 hmem3
  have hcases : (Q.facePerm x ∈ openingDarts Q ℓ ∧ Q.facePerm^[2] x ∉ openingDarts Q ℓ ∧
        Q.facePerm^[3] x ∉ openingDarts Q ℓ) ∨
      (Q.facePerm x ∉ openingDarts Q ℓ ∧ Q.facePerm^[2] x ∈ openingDarts Q ℓ ∧
        Q.facePerm^[3] x ∉ openingDarts Q ℓ) ∨
      (Q.facePerm x ∉ openingDarts Q ℓ ∧ Q.facePerm^[2] x ∉ openingDarts Q ℓ ∧
        Q.facePerm^[3] x ∈ openingDarts Q ℓ) := by
    rw [hmem1, hmem2, hmem3]
    omega
  rcases hcases with ⟨m1, m2, m3⟩ | ⟨m1, m2, m3⟩ | ⟨m1, m2, m3⟩
  · refine ⟨1, ⟨by decide, by decide, m1⟩, fun i ⟨hi, hi4, h⟩ ↦ ?_⟩
    interval_cases i <;> first | rfl | contradiction
  · refine ⟨2, ⟨by decide, by decide, m2⟩, fun i ⟨hi, hi4, h⟩ ↦ ?_⟩
    interval_cases i <;> first | rfl | contradiction
  · refine ⟨3, ⟨by decide, by decide, m3⟩, fun i ⟨hi, hi4, h⟩ ↦ ?_⟩
    interval_cases i <;> first | rfl | contradiction

private lemma opening_face_cases (hQ : Q.IsQuadrangulation)
    (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1)
    (x : D) (hx : x ∈ openingDarts Q ℓ) :
    (Q.facePerm x ∈ openingDarts Q ℓ ∧
      inducedMap Q.facePerm (openingDarts Q ℓ) x = Q.facePerm x ∧
      inducedMap Q.facePerm (openingDarts Q ℓ) (Q.facePerm x) = x) ∨
    (Q.facePerm x ∉ openingDarts Q ℓ ∧
      Q.facePerm^[2] x ∈ openingDarts Q ℓ ∧
      inducedMap Q.facePerm (openingDarts Q ℓ) x = Q.facePerm^[2] x ∧
      inducedMap Q.facePerm (openingDarts Q ℓ) (Q.facePerm^[2] x) = x) ∨
    (Q.facePerm x ∉ openingDarts Q ℓ ∧
      Q.facePerm^[2] x ∉ openingDarts Q ℓ ∧
      Q.facePerm^[3] x ∈ openingDarts Q ℓ ∧
      inducedMap Q.facePerm (openingDarts Q ℓ) x = Q.facePerm^[3] x ∧
      inducedMap Q.facePerm (openingDarts Q ℓ) (Q.facePerm^[3] x) = x) := by
  obtain ⟨k, ⟨hk, hk4, h⟩, hu⟩ :=
    existsUnique_facePerm_iterate_mem_openingDarts Q ℓ hQ hσ hα hx
  have hno : ∀ i, 0 < i → i < 4 → i ≠ k → Q.facePerm^[i] x ∉ openingDarts Q ℓ :=
    fun i hi hi4 hne hi' ↦ hne (hu i ⟨hi, hi4, hi'⟩)
  have hr := inducedMap_eq_iterate_and_inducedMap_iterate_eq
    (hQ.facePerm_iterate_four x) hx (by decide) h hno
  have hno1 := hno 1 (by decide) (by decide)
  have hno2 := hno 2 (by decide) (by decide)
  rw [Function.iterate_one] at hno1
  interval_cases k
  · rw [Function.iterate_one] at h hr
    exact Or.inl ⟨h, hr⟩
  · exact Or.inr (Or.inl ⟨hno1 (by decide), h, hr⟩)
  · exact Or.inr (Or.inr ⟨hno1 (by decide), hno2 (by decide), h, hr⟩)

/-! ### The edge involution of the opening -/

private noncomputable def openingAlphaFun :
    {x // x ∈ openingDarts Q ℓ} → {x // x ∈ openingDarts Q ℓ} :=
  fun x ↦ ⟨inducedMap Q.facePerm (openingDarts Q ℓ) x,
    mapsTo_inducedMap Q.facePerm (openingDarts Q ℓ) x.property⟩

private theorem coe_openingAlphaFun_apply (x : {x // x ∈ openingDarts Q ℓ}) :
    ((openingAlphaFun Q ℓ x : {x // x ∈ openingDarts Q ℓ}) : D) =
      inducedMap Q.facePerm (openingDarts Q ℓ) x := (rfl)

private lemma openingAlphaFun_involutive (hQ : Q.IsQuadrangulation)
    (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) :
    Involutive (openingAlphaFun Q ℓ) := by
  intro x
  apply Subtype.ext
  rw [coe_openingAlphaFun_apply, coe_openingAlphaFun_apply]
  rcases opening_face_cases Q ℓ hQ hσ hα x.val x.property with ⟨-, hi, hback⟩ | ⟨-, -, hi, hback⟩ |
    ⟨-, -, -, hi, hback⟩ <;> rw [hi, hback]

private lemma openingAlphaFun_ne (hQ : Q.IsQuadrangulation)
    (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1)
    (x : {x // x ∈ openingDarts Q ℓ}) :
    openingAlphaFun Q ℓ x ≠ x := by
  intro h
  have hv := congrArg Subtype.val h
  rw [coe_openingAlphaFun_apply] at hv
  rcases opening_face_cases Q ℓ hQ hσ hα x.val x.property with ⟨-, hi, -⟩ | ⟨-, -, hi, -⟩ |
    ⟨-, -, -, hi, -⟩
  · rw [hi] at hv
    exact hQ.facePerm_iterate_ne_self x.val (k := 1) (by decide) (by decide)
      (by simpa only [Function.iterate_one] using hv)
  · rw [hi] at hv
    exact hQ.facePerm_iterate_ne_self x.val (k := 2) (by decide) (by decide) hv
  · rw [hi] at hv
    exact hQ.facePerm_iterate_ne_self x.val (k := 3) (by decide) (by decide) hv

private noncomputable def openingAlpha (hQ : Q.IsQuadrangulation)
    (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) :
    Perm {x // x ∈ openingDarts Q ℓ} :=
  (openingAlphaFun_involutive Q ℓ hQ hσ hα).toPerm (openingAlphaFun Q ℓ)

private theorem coe_openingAlpha_apply (hQ : Q.IsQuadrangulation)
    (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1)
    (x : {x // x ∈ openingDarts Q ℓ}) :
    ((openingAlpha Q ℓ hQ hσ hα x : {x // x ∈ openingDarts Q ℓ}) : D) =
      inducedMap Q.facePerm (openingDarts Q ℓ) x := by
  rw [openingAlpha, Function.Involutive.coe_toPerm]
  exact coe_openingAlphaFun_apply Q ℓ x

private lemma openingAlpha_involutive (hQ : Q.IsQuadrangulation)
    (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) :
    Involutive (openingAlpha Q ℓ hQ hσ hα) :=
  (openingAlphaFun_involutive Q ℓ hQ hσ hα).toPerm_involutive

private lemma openingAlpha_free (hQ : Q.IsQuadrangulation)
    (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) :
    ∀ x, openingAlpha Q ℓ hQ hσ hα x ≠ x := by
  intro x h
  apply openingAlphaFun_ne Q ℓ hQ hσ hα x
  rw [openingAlpha, Function.Involutive.coe_toPerm] at h
  exact h

/-- The label of the opening at a dart `x`: the label `ℓ (Q.α x)` of the upper end of the edge of
`Q` corresponding to `x`. -/
def cvsOpeningLabel (Q : CombinatorialMap D) (ℓ : D → ℤ)
    (x : {x // x ∈ openingDarts Q ℓ}) : ℤ :=
  ℓ (Q.α x)

/-- The label of the opening at a dart `x` is `ℓ (Q.α x)`. -/
theorem cvsOpeningLabel_apply (x : {x // x ∈ openingDarts Q ℓ}) :
    cvsOpeningLabel Q ℓ x = ℓ (Q.α x) := (rfl)

private abbrev openingUpperDarts : Set D := Q.α '' openingDarts Q ℓ

private noncomputable def openingUpperEquiv :
    {x // x ∈ openingDarts Q ℓ} ≃ openingUpperDarts Q ℓ :=
  Q.α.image (openingDarts Q ℓ)

private theorem coe_openingUpperEquiv_apply (x : {x // x ∈ openingDarts Q ℓ}) :
    ((openingUpperEquiv Q ℓ x : openingUpperDarts Q ℓ) : D) = Q.α x :=
  Equiv.image_apply_coe Q.α (openingDarts Q ℓ) x

private theorem coe_openingUpperEquiv_symm_apply (w : openingUpperDarts Q ℓ) :
    (((openingUpperEquiv Q ℓ).symm w : {x // x ∈ openingDarts Q ℓ}) : D) = Q.α w := by
  rw [openingUpperEquiv, Equiv.image_symm_apply_coe, Q.α_symm]

/-! ### The rotation of the opening -/

/-- Each edge of `Q` has exactly one ascending dart, so the number of ascending darts equals the
number of edges of `Q`. -/
theorem natCard_openingDarts (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) :
    Nat.card {x // x ∈ openingDarts Q ℓ} = Q.edgeCount := by
  classical
  let c : D → Bool := fun x ↦ decide (x ∈ openingDarts Q ℓ)
  have hc : ∀ x, c (Q.α x) ≠ c x := by
    intro x
    simp only [c, ne_eq, decide_eq_decide, α_mem_openingDarts_iff Q ℓ hα]
    tauto
  have hcard := Nat.card_congr (Q.α_involutive.prodBoolEquiv hc)
  have hsub := Nat.card_congr (Equiv.subtypeEquivRight
    (p := fun x ↦ c x = true) (q := fun x ↦ x ∈ openingDarts Q ℓ)
    fun x ↦ by simp [c])
  have hbool : Nat.card Bool = 2 := by simp
  rw [Nat.card_prod, hbool, ← Q.two_mul_edgeCount] at hcard
  rw [hsub] at hcard
  omega

section Finite

variable [Finite D]

private noncomputable def openingUpperPerm : Perm (openingUpperDarts Q ℓ) :=
  (Equiv.Perm.bijOn_inducedMap_of_finite Q.σ (openingUpperDarts Q ℓ)).equiv
    (inducedMap Q.σ (openingUpperDarts Q ℓ))

private noncomputable def openingSigma :
    Perm {x // x ∈ openingDarts Q ℓ} :=
  (openingUpperEquiv Q ℓ).symm.permCongr (openingUpperPerm Q ℓ)

private theorem coe_openingSigma_apply (x : {x // x ∈ openingDarts Q ℓ}) :
    ((openingSigma Q ℓ x : {x // x ∈ openingDarts Q ℓ}) : D) =
      Q.α (inducedMap Q.σ (openingUpperDarts Q ℓ) (Q.α x)) := by
  rw [openingSigma, Equiv.permCongr_apply, coe_openingUpperEquiv_symm_apply]
  have h : ((openingUpperPerm Q ℓ (openingUpperEquiv Q ℓ x) :
      openingUpperDarts Q ℓ) : D) =
      inducedMap Q.σ (openingUpperDarts Q ℓ) (Q.α x) := by
    have h := Set.BijOn.equiv_apply
      (Equiv.Perm.bijOn_inducedMap_of_finite Q.σ (openingUpperDarts Q ℓ))
      (openingUpperEquiv Q ℓ x)
    rwa [coe_openingUpperEquiv_apply Q ℓ x] at h
  simp only [Equiv.symm_symm]
  rw [h]

/-- The **opening** of a finite quadrangulation `Q` labelled by `ℓ`, where `ℓ` is constant around
each vertex and changes by exactly `1` along each edge: its darts are the ascending darts `x` with
`ℓ (Q.α x) = ℓ x + 1`, its edge involution is the first return of the face permutation to the
ascending darts, and its rotation is the first return of `Q.σ` to the descending darts
`Q.α '' openingDarts Q ℓ`, read back through `Q.α`. -/
noncomputable def cvsOpening (hQ : Q.IsQuadrangulation)
    (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) :
    CombinatorialMap {x // x ∈ openingDarts Q ℓ} where
  σ := openingSigma Q ℓ
  α := openingAlpha Q ℓ hQ hσ hα
  α_involutive := openingAlpha_involutive Q ℓ hQ hσ hα
  α_free := openingAlpha_free Q ℓ hQ hσ hα

/-- The edge involution of the opening sends an ascending dart to the other ascending dart of its
face. -/
@[simp]
theorem coe_cvsOpening_α_apply (hQ : Q.IsQuadrangulation)
    (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1)
    (x : {x // x ∈ openingDarts Q ℓ}) :
    ((Q.cvsOpening ℓ hQ hσ hα).α x : D) =
      inducedMap Q.facePerm (openingDarts Q ℓ) x := by
  rw [cvsOpening, coe_openingAlpha_apply Q ℓ hQ hσ hα x]

/-- If the other ascending dart of the face of `x` in the opening is `Q.facePerm^[k] x` for
`0 < k < 4`, the edge involution of the opening sends `x` to `Q.facePerm^[k] x`. -/
theorem coe_cvsOpening_α_apply_of_facePerm_iterate_mem (hQ : Q.IsQuadrangulation)
    (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1)
    (x : {x // x ∈ openingDarts Q ℓ}) {k : ℕ} (hk : 0 < k) (hk4 : k < 4)
    (h : Q.facePerm^[k] x ∈ openingDarts Q ℓ) :
    ((Q.cvsOpening ℓ hQ hσ hα).α x : D) = Q.facePerm^[k] x := by
  rw [coe_cvsOpening_α_apply]
  have hu := existsUnique_facePerm_iterate_mem_openingDarts Q ℓ hQ hσ hα x.property
  exact (inducedMap_eq_iterate_and_inducedMap_iterate_eq (hQ.facePerm_iterate_four x.val)
    x.property (by decide) h
    fun i hi hi4 hne hi' ↦ hne (hu.unique ⟨hi, hi4, hi'⟩ ⟨hk, hk4, h⟩)).1

/-- Along the rotation of the opening, the dart `x` goes to the dart opposite the first return
of `Q.σ` to the descending darts at its upper vertex. -/
@[simp]
theorem coe_cvsOpening_σ_apply (hQ : Q.IsQuadrangulation)
    (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1)
    (x : {x // x ∈ openingDarts Q ℓ}) :
    ((Q.cvsOpening ℓ hQ hσ hα).σ x : D) =
      Q.α (inducedMap Q.σ (Q.α '' openingDarts Q ℓ) (Q.α x)) := by
  rw [cvsOpening, coe_openingSigma_apply Q ℓ x]

/-- Two darts `x` and `y` of the opening are the two darts of an edge iff they are different and lie
in the same face of the quadrangulation. -/
theorem cvsOpening_α_apply_eq_iff (hQ : Q.IsQuadrangulation) (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) {x y : {x // x ∈ openingDarts Q ℓ}} :
    (Q.cvsOpening ℓ hQ hσ hα).α x = y ↔ y ≠ x ∧ Q.faceOf y = Q.faceOf x := by
  constructor
  · rintro rfl
    refine ⟨CombinatorialMap.α_free _ x, ?_⟩
    rw [coe_cvsOpening_α_apply]
    exact apply_inducedMap_of_comp_eq Q.faceOf_facePerm _ _
  · rintro ⟨hne, hf⟩
    obtain ⟨n, -, hn⟩ :=
      (Q.faceOf_eq_faceOf_iff_exists_iterate (Q.facePerm.injective.mem_periodicPts _)).1 hf
    rw [← iterate_mod_minimalPeriod_eq, ← faceDegree_def, hQ.faceDegree_eq] at hn
    have hpos : 0 < n % 4 := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, iterate_zero_apply] at hn
      exact hne (Subtype.ext hn).symm
    apply Subtype.ext
    rw [coe_cvsOpening_α_apply_of_facePerm_iterate_mem Q ℓ hQ hσ hα x hpos
      (Nat.mod_lt _ (by decide)) (hn ▸ y.property), hn]

/-- The first descending dart after `Q.α x` around the upper end of the ascending dart `x` is
opposite to the image of `x` under the rotation of the opening. -/
theorem nextVisit_σ_α_eq_some_cvsOpening_σ (hQ : Q.IsQuadrangulation) (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) (x : {x // x ∈ openingDarts Q ℓ}) :
    nextVisit Q.σ (openingDarts Q ℓ)ᶜ (Q.α x) =
      some (Q.α ((Q.cvsOpening ℓ hQ hσ hα).σ x)) := by
  have hmem : Q.α x ∈ (openingDarts Q ℓ)ᶜ := fun h ↦
    (α_mem_openingDarts_iff Q ℓ hα x).1 h x.property
  rw [nextVisit_eq_some_inducedMap_of_mem_periodicPts (Q.σ.injective.mem_periodicPts _) hmem,
    coe_cvsOpening_σ_apply, image_α_openingDarts Q ℓ hα, Q.α_α]

/-- **The opening has as many edges as the quadrangulation has faces.** -/
@[simp]
theorem edgeCount_cvsOpening (hQ : Q.IsQuadrangulation)
    (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) :
    (Q.cvsOpening ℓ hQ hσ hα).edgeCount = Q.faceCount := by
  have h1 : 2 * (Q.cvsOpening ℓ hQ hσ hα).edgeCount =
      Nat.card {x // x ∈ openingDarts Q ℓ} :=
    (Q.cvsOpening ℓ hQ hσ hα).two_mul_edgeCount
  rw [natCard_openingDarts Q ℓ hα] at h1
  have h2 : Q.edgeCount = 2 * Q.faceCount := hQ.edgeCount_eq
  omega

/-- Two darts `x` and `y` of the opening start at the same vertex iff the darts `Q.α x` and
`Q.α y` opposite to them in `Q` start at the same vertex of `Q`. -/
@[simp]
theorem vertexOf_cvsOpening_eq_iff (hQ : Q.IsQuadrangulation)
    (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1)
    (x y : {x // x ∈ openingDarts Q ℓ}) :
    (Q.cvsOpening ℓ hQ hσ hα).vertexOf x =
        (Q.cvsOpening ℓ hQ hσ hα).vertexOf y ↔
      Q.vertexOf (Q.α x) = Q.vertexOf (Q.α y) := by
  rw [vertexOf_eq_vertexOf_iff, vertexOf_eq_vertexOf_iff]
  have hsigma : (Q.cvsOpening ℓ hQ hσ hα).σ = openingSigma Q ℓ := rfl
  have hcyc : (Q.cvsOpening ℓ hQ hσ hα).σ.SameCycle x y ↔
      (openingUpperPerm Q ℓ).SameCycle (openingUpperEquiv Q ℓ x)
        (openingUpperEquiv Q ℓ y) := by
    rw [hsigma, openingSigma, Equiv.Perm.sameCycle_permCongr_iff]
    simp
  rw [hcyc, Equiv.Perm.sameCycle_inducedMap_iff (openingUpperPerm Q ℓ)
    (fun z ↦ Set.BijOn.equiv_apply
      (Equiv.Perm.bijOn_inducedMap_of_finite Q.σ (openingUpperDarts Q ℓ)) z),
    coe_openingUpperEquiv_apply, coe_openingUpperEquiv_apply]

/-- The label of the opening is constant around its vertices. -/
@[simp]
theorem cvsOpeningLabel_σ (hQ : Q.IsQuadrangulation)
    (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1)
    (x : {x // x ∈ openingDarts Q ℓ}) :
    cvsOpeningLabel Q ℓ ((Q.cvsOpening ℓ hQ hσ hα).σ x) =
      cvsOpeningLabel Q ℓ x := by
  rw [cvsOpeningLabel_apply, cvsOpeningLabel_apply,
    coe_cvsOpening_σ_apply Q ℓ hQ hσ hα x, Q.α_α]
  exact apply_inducedMap_of_comp_eq hσ _ _

/-- The labels of the opening at the two ends of an edge differ by at most `1`. -/
theorem abs_cvsOpeningLabel_α_sub_le_one (hQ : Q.IsQuadrangulation)
    (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1)
    (x : {x // x ∈ openingDarts Q ℓ}) :
    |cvsOpeningLabel Q ℓ ((Q.cvsOpening ℓ hQ hσ hα).α x) -
      cvsOpeningLabel Q ℓ x| ≤ 1 := by
  rw [cvsOpeningLabel_apply, cvsOpeningLabel_apply, coe_cvsOpening_α_apply]
  have hxU : ℓ (Q.α x.val) = ℓ x.val + 1 := (mem_openingDarts_iff Q ℓ x.val).1 x.property
  have hxlabel : ℓ (Q.facePerm x.val) = ℓ x.val + 1 := by
    rw [label_facePerm Q ℓ hσ x.val, hxU]
  rcases opening_face_cases Q ℓ hQ hσ hα x.val x.property with ⟨h1, hi, -⟩ |
    ⟨hnot1, h2, hi, -⟩ | ⟨hnot1, hnot2, h3, hi, -⟩
  · rw [hi, abs_le]
    have h1U : ℓ (Q.α (Q.facePerm x.val)) = ℓ (Q.facePerm x.val) + 1 :=
      (mem_openingDarts_iff Q ℓ (Q.facePerm x.val)).1 h1
    omega
  · rw [hi, abs_le]
    have hstep1 : ℓ (Q.facePerm^[2] x.val) - ℓ (Q.facePerm x.val) = -1 := by
      simpa only [Function.iterate_one] using
        face_step_iterate_eq_neg_one_of_notMem Q ℓ hσ hα x.val 1
          (by simpa only [Function.iterate_one] using hnot1)
    have h2U : ℓ (Q.α (Q.facePerm^[2] x.val)) = ℓ (Q.facePerm^[2] x.val) + 1 :=
      (mem_openingDarts_iff Q ℓ (Q.facePerm^[2] x.val)).1 h2
    omega
  · rw [hi, abs_le]
    have hstep1 : ℓ (Q.facePerm^[2] x.val) - ℓ (Q.facePerm x.val) = -1 := by
      simpa only [Function.iterate_one] using
        face_step_iterate_eq_neg_one_of_notMem Q ℓ hσ hα x.val 1
          (by simpa only [Function.iterate_one] using hnot1)
    have hstep2 : ℓ (Q.facePerm^[3] x.val) - ℓ (Q.facePerm^[2] x.val) = -1 :=
      face_step_iterate_eq_neg_one_of_notMem Q ℓ hσ hα x.val 2 hnot2
    have h3U : ℓ (Q.α (Q.facePerm^[3] x.val)) = ℓ (Q.facePerm^[3] x.val) + 1 :=
      (mem_openingDarts_iff Q ℓ (Q.facePerm^[3] x.val)).1 h3
    omega

end Finite

/-! ### Transport along a bijection of the darts -/

section Transport

variable {D' : Type*} {Q ℓ} {Q' : CombinatorialMap D'} {ℓ' : D' → ℤ} {e : D ≃ D'}

/-- Let `e` carry the map `Q` with the labels `ℓ` to the map `Q'` with the labels `ℓ'`. Then a dart
`x` is ascending iff `e x` is. -/
theorem mem_openingDarts_iff_of_transport_eq (he : Q.transport e = Q') (hℓ : ∀ x, ℓ' (e x) = ℓ x)
    (x : D) : x ∈ openingDarts Q ℓ ↔ e x ∈ openingDarts Q' ℓ' := by
  rw [mem_openingDarts_iff, mem_openingDarts_iff, ← ((transport_eq_iff.1 he) x).2, hℓ, hℓ]

/-- **The opening commutes with transport along a bijection of the darts.** Let `e` carry the
quadrangulation `Q` to the map `Q'`, and the ascending darts for the labels `ℓ` to the ascending
darts for the labels `ℓ'`. This is the case if `ℓ'` read through `e` is `ℓ`, up to a constant. Then
the restriction of `e` to the ascending darts carries the opening of `Q` to the opening of `Q'`. -/
theorem cvsOpening_transport [Finite D] [Finite D'] (he : Q.transport e = Q')
    (hO : ∀ x, x ∈ openingDarts Q ℓ ↔ e x ∈ openingDarts Q' ℓ') (hQ : Q.IsQuadrangulation)
    (hσ : ∀ x, ℓ (Q.σ x) = ℓ x) (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) (hQ' : Q'.IsQuadrangulation)
    (hσ' : ∀ x, ℓ' (Q'.σ x) = ℓ' x) (hα' : ∀ x, |ℓ' (Q'.α x) - ℓ' x| = 1) :
    (Q.cvsOpening ℓ hQ hσ hα).transport (e.subtypeEquiv hO) = Q'.cvsOpening ℓ' hQ' hσ' hα' := by
  have hσe (x : D) : e (Q.σ x) = Q'.σ (e x) := ((transport_eq_iff.1 he) x).1
  have hαe (x : D) : e (Q.α x) = Q'.α (e x) := ((transport_eq_iff.1 he) x).2
  have hpre : e ⁻¹' openingDarts Q' ℓ' = openingDarts Q ℓ :=
    Set.ext fun x ↦ (hO x).symm
  refine transport_eq_iff.2 fun x ↦ ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · have h := Semiconj.semiconj_inducedMap hσe (openingDarts Q' ℓ')ᶜ (Q.α x)
    rw [preimage_compl, hpre] at h
    simp only [subtypeEquiv_apply]
    rw [coe_cvsOpening_σ_apply, coe_cvsOpening_σ_apply, image_α_openingDarts _ _ hα,
      image_α_openingDarts _ _ hα', hαe, h, hαe]
  · have h := (he ▸ Q.semiconj_facePerm_transport e).semiconj_inducedMap (openingDarts Q' ℓ') x
    rw [hpre] at h
    simp only [subtypeEquiv_apply]
    rw [coe_cvsOpening_α_apply, coe_cvsOpening_α_apply, h]

end Transport

end CombinatorialMap

end TauCeti
