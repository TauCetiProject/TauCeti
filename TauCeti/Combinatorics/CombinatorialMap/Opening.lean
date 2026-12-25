/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Bipartite
public import TauCeti.Dynamics.Ergodic.InducedMap.PeriodicPts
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
* `TauCeti.CombinatorialMap.coe_cvsOpening_α_apply`,
  `TauCeti.CombinatorialMap.coe_cvsOpening_σ_apply`: the edge involution and rotation of the
  opening.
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

private lemma face_perm_apply_label (hσ : ∀ x, ℓ (Q.σ x) = ℓ x) (x : D) :
    ℓ (Q.facePerm x) = ℓ (Q.α x) := by
  rw [facePerm_apply]
  exact hσ (Q.α x)

private lemma mem_openingDarts_iff_step (hσ : ∀ x, ℓ (Q.σ x) = ℓ x) (x : D) :
    x ∈ openingDarts Q ℓ ↔ ℓ (Q.facePerm x) - ℓ x = 1 := by
  rw [mem_openingDarts_iff, face_perm_apply_label Q ℓ hσ x]
  omega

private lemma openingDarts_step_pm_one (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) (x : D) :
    ℓ (Q.facePerm x) - ℓ x = 1 ∨ ℓ (Q.facePerm x) - ℓ x = -1 := by
  rw [face_perm_apply_label Q ℓ hσ x]
  exact (abs_eq (zero_le_one' ℤ)).1 (hα x)

private lemma mem_alpha_image_openingDarts_iff (x : D) :
    x ∈ Q.α '' openingDarts Q ℓ ↔ ℓ x = ℓ (Q.α x) + 1 := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa [openingDarts] using hu
  · intro hx
    refine ⟨Q.α x, ?_, by simp⟩
    simpa [openingDarts] using hx

private lemma four_steps_classify {s1 s2 s3 : ℤ}
    (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1) (h3 : s3 = 1 ∨ s3 = -1)
    (hsum : 1 + s1 + s2 + s3 = 0) :
    (s1 = 1 ∧ s2 = -1 ∧ s3 = -1) ∨
    (s1 = -1 ∧ s2 = 1 ∧ s3 = -1) ∨
    (s1 = -1 ∧ s2 = -1 ∧ s3 = 1) := by
  omega

private lemma face_iterate_ne_self (hQ : Q.IsQuadrangulation) (x : D) {k : ℕ}
    (hk1 : 0 < k) (hk4 : k < 4) : Q.facePerm^[k] x ≠ x := by
  have hdeg : minimalPeriod Q.facePerm x = 4 := by
    simpa [faceDegree_def] using (Q.isQuadrangulation_iff.1 hQ x)
  exact fun h ↦ Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod
    (f := (Q.facePerm : D → D)) hk1.ne' (by omega) h

private lemma face_iterate_four (hQ : Q.IsQuadrangulation) (x : D) :
    Q.facePerm^[4] x = x := by
  have hdeg : minimalPeriod Q.facePerm x = 4 := by
    simpa [faceDegree_def] using (Q.isQuadrangulation_iff.1 hQ x)
  have h := isPeriodicPt_minimalPeriod Q.facePerm x
  rw [hdeg] at h
  exact h

private lemma mem_facePerm_iterate_iff (hσ : ∀ x, ℓ (Q.σ x) = ℓ x) (x : D) (k : ℕ) :
    Q.facePerm^[k] x ∈ openingDarts Q ℓ ↔
      ℓ (Q.facePerm^[k + 1] x) - ℓ (Q.facePerm^[k] x) = 1 := by
  rw [mem_openingDarts_iff_step Q ℓ hσ (Q.facePerm^[k] x)]
  rw [Function.iterate_succ_apply']

private lemma face_step_sum (hQ : Q.IsQuadrangulation) (x : D) :
    (ℓ (Q.facePerm x) - ℓ x) + (ℓ (Q.facePerm^[2] x) - ℓ (Q.facePerm x)) +
      (ℓ (Q.facePerm^[3] x) - ℓ (Q.facePerm^[2] x)) +
      (ℓ (Q.facePerm^[4] x) - ℓ (Q.facePerm^[3] x)) = 0 := by
  have h4 := face_iterate_four Q hQ x
  have hring : (ℓ (Q.facePerm x) - ℓ x) +
      (ℓ (Q.facePerm^[2] x) - ℓ (Q.facePerm x)) +
      (ℓ (Q.facePerm^[3] x) - ℓ (Q.facePerm^[2] x)) +
      (ℓ (Q.facePerm^[4] x) - ℓ (Q.facePerm^[3] x)) =
      ℓ (Q.facePerm^[4] x) - ℓ x := by ring
  rw [hring, h4, sub_self]

private lemma opening_face_classify (hQ : Q.IsQuadrangulation)
    (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1)
    (x : D) (hx : x ∈ openingDarts Q ℓ) :
    (Q.facePerm x ∈ openingDarts Q ℓ ∧
      Q.facePerm^[2] x ∉ openingDarts Q ℓ ∧
      Q.facePerm^[3] x ∉ openingDarts Q ℓ) ∨
    (Q.facePerm x ∉ openingDarts Q ℓ ∧
      Q.facePerm^[2] x ∈ openingDarts Q ℓ ∧
      Q.facePerm^[3] x ∉ openingDarts Q ℓ) ∨
    (Q.facePerm x ∉ openingDarts Q ℓ ∧
      Q.facePerm^[2] x ∉ openingDarts Q ℓ ∧
      Q.facePerm^[3] x ∈ openingDarts Q ℓ) := by
  have hs0 : ℓ (Q.facePerm x) - ℓ x = 1 := (mem_openingDarts_iff_step Q ℓ hσ x).1 hx
  have hsum : (1 : ℤ) + (ℓ (Q.facePerm^[2] x) - ℓ (Q.facePerm x)) +
      (ℓ (Q.facePerm^[3] x) - ℓ (Q.facePerm^[2] x)) +
      (ℓ (Q.facePerm^[4] x) - ℓ (Q.facePerm^[3] x)) = 0 := by
    rw [← hs0]
    exact face_step_sum Q ℓ hQ x
  have h1 : ℓ (Q.facePerm^[2] x) - ℓ (Q.facePerm x) = 1 ∨
      ℓ (Q.facePerm^[2] x) - ℓ (Q.facePerm x) = -1 :=
    openingDarts_step_pm_one Q ℓ hσ hα (Q.facePerm x)
  have h2 : ℓ (Q.facePerm^[3] x) - ℓ (Q.facePerm^[2] x) = 1 ∨
      ℓ (Q.facePerm^[3] x) - ℓ (Q.facePerm^[2] x) = -1 :=
    openingDarts_step_pm_one Q ℓ hσ hα (Q.facePerm^[2] x)
  have h3 : ℓ (Q.facePerm^[4] x) - ℓ (Q.facePerm^[3] x) = 1 ∨
      ℓ (Q.facePerm^[4] x) - ℓ (Q.facePerm^[3] x) = -1 :=
    openingDarts_step_pm_one Q ℓ hσ hα (Q.facePerm^[3] x)
  have hmem1 : Q.facePerm x ∈ openingDarts Q ℓ ↔
      ℓ (Q.facePerm^[2] x) - ℓ (Q.facePerm x) = 1 := by
    simpa only [Function.iterate_one] using mem_facePerm_iterate_iff Q ℓ hσ x 1
  have hmem2 := mem_facePerm_iterate_iff Q ℓ hσ x 2
  have hmem3 := mem_facePerm_iterate_iff Q ℓ hσ x 3
  rcases four_steps_classify h1 h2 h3 hsum with ⟨h1', h2', h3'⟩ |
    ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
  · refine Or.inl ⟨hmem1.2 h1', ?_, ?_⟩
    · intro h; rw [hmem2, h2'] at h; omega
    · intro h; rw [hmem3, h3'] at h; omega
  · refine Or.inr (Or.inl ⟨?_, hmem2.2 h2', ?_⟩)
    · intro h; rw [hmem1, h1'] at h; omega
    · intro h; rw [hmem3, h3'] at h; omega
  · refine Or.inr (Or.inr ⟨?_, ?_, hmem3.2 h3'⟩)
    · intro h; rw [hmem1, h1'] at h; omega
    · intro h; rw [hmem2, h2'] at h; omega

private lemma inducedMap_eq_facePerm_iterate (z : D) (k : ℕ) (hk : 0 < k)
    (hkU : Q.facePerm^[k] z ∈ openingDarts Q ℓ)
    (hno : ∀ i, 0 < i → i < k → Q.facePerm^[i] z ∉ openingDarts Q ℓ) :
    inducedMap Q.facePerm (openingDarts Q ℓ) z = Q.facePerm^[k] z := by
  have h := (positiveReturnTime_eq_coe_iff (T := Q.facePerm) (A := openingDarts Q ℓ)
    (x := z) hk).2 ⟨hkU, hno⟩
  rw [inducedMap_eq_iterate_of_positiveReturnTime_eq h]

private lemma opening_face_case_one (hQ : Q.IsQuadrangulation) (x : D) (hx : x ∈ openingDarts Q ℓ)
    (h1 : Q.facePerm x ∈ openingDarts Q ℓ)
    (hnot2 : Q.facePerm^[2] x ∉ openingDarts Q ℓ)
    (hnot3 : Q.facePerm^[3] x ∉ openingDarts Q ℓ) :
    inducedMap Q.facePerm (openingDarts Q ℓ) x = Q.facePerm x ∧
      inducedMap Q.facePerm (openingDarts Q ℓ) (Q.facePerm x) = x := by
  have h4 := face_iterate_four Q hQ x
  refine ⟨inducedMap_eq_facePerm_iterate Q ℓ x 1 one_pos h1 (fun i hi hi1 ↦ by omega), ?_⟩
  have hmem : Q.facePerm^[3] (Q.facePerm x) ∈ openingDarts Q ℓ := by
    rw [← Function.iterate_succ_apply, h4]
    exact hx
  have h := inducedMap_eq_facePerm_iterate Q ℓ (Q.facePerm x) 3 (by decide) hmem (by
    intro i hi hi3
    interval_cases i
    · rw [← Function.iterate_succ_apply]
      exact fun h ↦ hnot2 h
    · rw [← Function.iterate_succ_apply]
      exact fun h ↦ hnot3 h)
  rwa [← Function.iterate_succ_apply, h4] at h

private lemma opening_face_case_two (hQ : Q.IsQuadrangulation) (x : D) (hx : x ∈ openingDarts Q ℓ)
    (hnot1 : Q.facePerm x ∉ openingDarts Q ℓ)
    (h2 : Q.facePerm^[2] x ∈ openingDarts Q ℓ)
    (hnot3 : Q.facePerm^[3] x ∉ openingDarts Q ℓ) :
    inducedMap Q.facePerm (openingDarts Q ℓ) x = Q.facePerm^[2] x ∧
      inducedMap Q.facePerm (openingDarts Q ℓ) (Q.facePerm^[2] x) = x := by
  have h4 := face_iterate_four Q hQ x
  refine ⟨inducedMap_eq_facePerm_iterate Q ℓ x 2 (by decide) h2 (by
    intro i hi hi2
    interval_cases i
    rw [Function.iterate_one]
    exact fun h ↦ hnot1 h), ?_⟩
  have hmem : Q.facePerm^[2] (Q.facePerm^[2] x) ∈ openingDarts Q ℓ := by
    rw [← Function.iterate_add_apply, h4]
    exact hx
  have h := inducedMap_eq_facePerm_iterate Q ℓ (Q.facePerm^[2] x) 2 (by decide) hmem (by
    intro i hi hi2
    interval_cases i
    rw [← Function.iterate_add_apply]
    exact fun h ↦ hnot3 h)
  rwa [← Function.iterate_add_apply, h4] at h

private lemma opening_face_case_three (hQ : Q.IsQuadrangulation) (x : D) (hx : x ∈ openingDarts Q ℓ)
    (hnot1 : Q.facePerm x ∉ openingDarts Q ℓ)
    (hnot2 : Q.facePerm^[2] x ∉ openingDarts Q ℓ)
    (h3 : Q.facePerm^[3] x ∈ openingDarts Q ℓ) :
    inducedMap Q.facePerm (openingDarts Q ℓ) x = Q.facePerm^[3] x ∧
      inducedMap Q.facePerm (openingDarts Q ℓ) (Q.facePerm^[3] x) = x := by
  have h4 := face_iterate_four Q hQ x
  refine ⟨inducedMap_eq_facePerm_iterate Q ℓ x 3 (by decide) h3 (by
    intro i hi hi3
    interval_cases i
    · rw [Function.iterate_one]
      exact fun h ↦ hnot1 h
    · exact fun h ↦ hnot2 h), ?_⟩
  have hmem : Q.facePerm^[1] (Q.facePerm^[3] x) ∈ openingDarts Q ℓ := by
    rw [← Function.iterate_add_apply, h4]
    exact hx
  have h := inducedMap_eq_facePerm_iterate Q ℓ (Q.facePerm^[3] x) 1 one_pos hmem
    (fun i hi hi1 ↦ by omega)
  rwa [← Function.iterate_add_apply, h4] at h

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
  rcases opening_face_classify Q ℓ hQ hσ hα x hx with ⟨h1, hnot2, hnot3⟩ |
    ⟨hnot1, h2, hnot3⟩ | ⟨hnot1, hnot2, h3⟩
  · rcases opening_face_case_one Q ℓ hQ x hx h1 hnot2 hnot3 with ⟨hi, hback⟩
    exact Or.inl ⟨h1, hi, hback⟩
  · rcases opening_face_case_two Q ℓ hQ x hx hnot1 h2 hnot3 with ⟨hi, hback⟩
    exact Or.inr (Or.inl ⟨hnot1, h2, hi, hback⟩)
  · rcases opening_face_case_three Q ℓ hQ x hx hnot1 hnot2 h3 with ⟨hi, hback⟩
    exact Or.inr (Or.inr ⟨hnot1, hnot2, h3, hi, hback⟩)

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
    exact face_iterate_ne_self Q hQ x.val (k := 1) (by decide) (by decide) hv
  · rw [hi] at hv
    exact face_iterate_ne_self Q hQ x.val (k := 2) (by decide) (by decide) hv
  · rw [hi] at hv
    exact face_iterate_ne_self Q hQ x.val (k := 3) (by decide) (by decide) hv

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

private lemma label_inducedMap_σ (hσ : ∀ x, ℓ (Q.σ x) = ℓ x) (A : Set D) (x : D) :
    ℓ (inducedMap Q.σ A x) = ℓ x := by
  rw [inducedMap_def]
  have h : ℓ ∘ Q.σ = ℓ := funext hσ
  simpa using congrFun (iterate_invariant h _) x

private lemma face_step_eq_neg_one_of_notMem (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) {x : D} (hx : x ∉ openingDarts Q ℓ) :
    ℓ (Q.facePerm x) - ℓ x = -1 := by
  have h := openingDarts_step_pm_one Q ℓ hσ hα x
  have hne : ℓ (Q.facePerm x) - ℓ x ≠ 1 :=
    fun h' ↦ hx ((mem_openingDarts_iff_step Q ℓ hσ x).2 h')
  omega

/-- The label of the opening at a dart `x`: the label `ℓ (Q.α x)` of the upper end of the edge of
`Q` corresponding to `x`. -/
def cvsOpeningLabel (Q : CombinatorialMap D) (ℓ : D → ℤ)
    (x : {x // x ∈ openingDarts Q ℓ}) : ℤ :=
  ℓ (Q.α x)

/-- The label of the opening at a dart `x` is `ℓ (Q.α x)`. -/
@[simp]
theorem cvsOpeningLabel_apply (x : {x // x ∈ openingDarts Q ℓ}) :
    cvsOpeningLabel Q ℓ x = ℓ (Q.α x) := (rfl)

private abbrev openingUpperDarts : Set D := Q.α '' openingDarts Q ℓ

private noncomputable def openingUpperEquiv :
    {x // x ∈ openingDarts Q ℓ} ≃ openingUpperDarts Q ℓ :=
  Equiv.Set.image Q.α (openingDarts Q ℓ) Q.α.injective

private theorem coe_openingUpperEquiv_apply (x : {x // x ∈ openingDarts Q ℓ}) :
    ((openingUpperEquiv Q ℓ x : openingUpperDarts Q ℓ) : D) = Q.α x := by
  rw [openingUpperEquiv]
  rfl

private theorem coe_openingUpperEquiv_symm_apply (w : openingUpperDarts Q ℓ) :
    (((openingUpperEquiv Q ℓ).symm w : {x // x ∈ openingDarts Q ℓ}) : D) = Q.α w := by
  obtain ⟨u, hu, hwu⟩ := w.property
  have hw : w = ⟨Q.α u, mem_image_of_mem Q.α hu⟩ := Subtype.ext hwu.symm
  rw [hw, openingUpperEquiv, Equiv.Set.image_symm_apply]
  simp [Q.α_α]

private noncomputable def openingSigmaFun :
    {x // x ∈ openingDarts Q ℓ} → {x // x ∈ openingDarts Q ℓ} :=
  fun x ↦
    let z := inducedMap Q.σ (openingUpperDarts Q ℓ) (Q.α x)
    ⟨Q.α z, by
      have hz : z ∈ openingUpperDarts Q ℓ :=
        mapsTo_inducedMap Q.σ _ (mem_image_of_mem Q.α x.property)
      have hf := (mem_alpha_image_openingDarts_iff Q ℓ z).1 hz
      simpa using hf⟩

private theorem coe_openingSigmaFun_apply (x : {x // x ∈ openingDarts Q ℓ}) :
    ((openingSigmaFun Q ℓ x : {x // x ∈ openingDarts Q ℓ}) : D) =
      Q.α (inducedMap Q.σ (openingUpperDarts Q ℓ) (Q.α x)) := (rfl)

/-! ### The rotation of the opening -/

/-- Each edge of `Q` has exactly one ascending dart, so the number of ascending darts equals the
number of edges of `Q`. -/
theorem natCard_openingDarts (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) :
    Nat.card {x // x ∈ openingDarts Q ℓ} = Q.edgeCount := by
  rw [← Q.natCard_edge]
  refine Nat.card_congr (Equiv.ofBijective
    (fun x : {x // x ∈ openingDarts Q ℓ} => Q.edgeOf (x : D)) ⟨?_, ?_⟩)
  · intro x y h
    apply Subtype.ext
    rcases Q.edgeOf_eq_edgeOf_iff.1 h with hxy | hxy
    · exact hxy.symm
    · exfalso
      have hy : ℓ (Q.α (y : D)) = ℓ (y : D) + 1 := y.property
      rw [hxy, Q.α_α, x.property] at hy
      omega
  · intro e
    obtain ⟨d, rfl⟩ := Q.edgeOf_surjective e
    by_cases hd : ℓ (Q.α d) = ℓ d + 1
    · exact ⟨⟨d, hd⟩, rfl⟩
    · have hstep := (abs_eq (zero_le_one' ℤ)).1 (hα d)
      have hαd : ℓ (Q.α (Q.α d)) = ℓ (Q.α d) + 1 := by
        rw [Q.α_α]
        omega
      refine ⟨⟨Q.α d, hαd⟩, ?_⟩
      rw [Q.edgeOf_eq_edgeOf_iff]
      exact Or.inr (Q.α_α d).symm

section Finite

variable [Finite D]

private noncomputable def openingUpperPerm : Perm (openingUpperDarts Q ℓ) :=
  (Equiv.Perm.bijOn_inducedMap_of_finite Q.σ (openingUpperDarts Q ℓ)).equiv
    (inducedMap Q.σ (openingUpperDarts Q ℓ))

private lemma openingSigmaFun_eq_conj (x : {x // x ∈ openingDarts Q ℓ}) :
    openingSigmaFun Q ℓ x =
      (openingUpperEquiv Q ℓ).symm
        (openingUpperPerm Q ℓ (openingUpperEquiv Q ℓ x)) := by
  apply Subtype.ext
  rw [coe_openingSigmaFun_apply, coe_openingUpperEquiv_symm_apply]
  have hperm : ((openingUpperPerm Q ℓ (openingUpperEquiv Q ℓ x) : openingUpperDarts Q ℓ) : D) =
      inducedMap Q.σ (openingUpperDarts Q ℓ) (Q.α x) := by
    have h := Set.BijOn.equiv_apply
      (Equiv.Perm.bijOn_inducedMap_of_finite Q.σ (openingUpperDarts Q ℓ))
      (openingUpperEquiv Q ℓ x)
    rwa [coe_openingUpperEquiv_apply Q ℓ x] at h
  rw [hperm]

private noncomputable def openingSigma :
    Perm {x // x ∈ openingDarts Q ℓ} :=
  let e := openingUpperEquiv Q ℓ
  let fW := openingUpperPerm Q ℓ
  let g : Perm {x // x ∈ openingDarts Q ℓ} := e.trans (fW.trans e.symm)
  have hbij : Bijective (openingSigmaFun Q ℓ) := by
    have hg : openingSigmaFun Q ℓ = g := funext fun x ↦ openingSigmaFun_eq_conj Q ℓ x
    rw [hg]
    exact g.bijective
  Equiv.ofBijective (openingSigmaFun Q ℓ) hbij

private theorem coe_openingSigma_apply (x : {x // x ∈ openingDarts Q ℓ}) :
    ((openingSigma Q ℓ x : {x // x ∈ openingDarts Q ℓ}) : D) =
      Q.α (inducedMap Q.σ (openingUpperDarts Q ℓ) (Q.α x)) := by
  rw [openingSigma, Equiv.coe_ofBijective]
  exact coe_openingSigmaFun_apply Q ℓ x

/-- The **opening** of a finite quadrangulation `Q` labelled by `ℓ`, where `ℓ` is constant around
each vertex and changes by exactly `1` along each edge: its darts are the ascending darts `x` with
`ℓ (Q.α x) = ℓ x + 1`, its edge involution is the first return of the face permutation to the
ascending darts, and its rotation is the first return of `Q.σ` to the descending darts
`Q.α '' U`, read back through `Q.α`. -/
noncomputable def cvsOpening (hQ : Q.IsQuadrangulation)
    (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) :
    CombinatorialMap {x // x ∈ openingDarts Q ℓ} where
  σ := openingSigma Q ℓ
  α := openingAlpha Q ℓ hQ hσ hα
  α_involutive := openingAlpha_involutive Q ℓ hQ hσ hα
  α_free := openingAlpha_free Q ℓ hQ hσ hα

private lemma openingSigma_apply (x : {x // x ∈ openingDarts Q ℓ}) :
    openingSigma Q ℓ x = openingSigmaFun Q ℓ x := by
  apply Subtype.ext
  rw [coe_openingSigma_apply, coe_openingSigmaFun_apply]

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

/-- **The opening has as many edges as the quadrangulation has faces.** -/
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
  have hσ_apply (z : {x // x ∈ openingDarts Q ℓ}) :
      (Q.cvsOpening ℓ hQ hσ hα).σ z =
        (openingUpperEquiv Q ℓ).symm
          (openingUpperPerm Q ℓ (openingUpperEquiv Q ℓ z)) := by
    rw [cvsOpening, openingSigma_apply]
    exact openingSigmaFun_eq_conj Q ℓ z
  have hconj (z : {x // x ∈ openingDarts Q ℓ}) :
      openingUpperEquiv Q ℓ ((Q.cvsOpening ℓ hQ hσ hα).σ z) =
        openingUpperPerm Q ℓ (openingUpperEquiv Q ℓ z) := by
    rw [hσ_apply z, Equiv.apply_symm_apply]
  have hback (w : openingUpperDarts Q ℓ) :
      (openingUpperEquiv Q ℓ).symm (openingUpperPerm Q ℓ w) =
        (Q.cvsOpening ℓ hQ hσ hα).σ ((openingUpperEquiv Q ℓ).symm w) := by
    obtain ⟨z, rfl⟩ := (openingUpperEquiv Q ℓ).surjective w
    rw [Equiv.symm_apply_apply]
    exact (hσ_apply z).symm
  have hcyc : (Q.cvsOpening ℓ hQ hσ hα).σ.SameCycle x y ↔
      (openingUpperPerm Q ℓ).SameCycle (openingUpperEquiv Q ℓ x)
        (openingUpperEquiv Q ℓ y) := by
    constructor
    · intro h
      exact h.map hconj
    · intro h
      have := h.map hback
      simpa only [Equiv.symm_apply_apply] using this
  have hfW_cycle : (openingUpperPerm Q ℓ).SameCycle (openingUpperEquiv Q ℓ x)
        (openingUpperEquiv Q ℓ y) ↔
      Q.σ.SameCycle (openingUpperEquiv Q ℓ x) (openingUpperEquiv Q ℓ y) :=
    Equiv.Perm.sameCycle_inducedMap_iff (openingUpperPerm Q ℓ)
      (fun z ↦ Set.BijOn.equiv_apply
        (Equiv.Perm.bijOn_inducedMap_of_finite Q.σ (openingUpperDarts Q ℓ)) z)
  calc
    (Q.cvsOpening ℓ hQ hσ hα).σ.SameCycle x y
        ↔ (openingUpperPerm Q ℓ).SameCycle (openingUpperEquiv Q ℓ x)
            (openingUpperEquiv Q ℓ y) := hcyc
    _ ↔ Q.σ.SameCycle (Q.α x) (Q.α y) := by
      rw [hfW_cycle, coe_openingUpperEquiv_apply Q ℓ x, coe_openingUpperEquiv_apply Q ℓ y]

/-- The label of the opening is constant around its vertices. -/
theorem cvsOpeningLabel_σ (hQ : Q.IsQuadrangulation)
    (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1)
    (x : {x // x ∈ openingDarts Q ℓ}) :
    cvsOpeningLabel Q ℓ ((Q.cvsOpening ℓ hQ hσ hα).σ x) =
      cvsOpeningLabel Q ℓ x := by
  rw [cvsOpeningLabel_apply, cvsOpeningLabel_apply]
  rw [coe_cvsOpening_σ_apply Q ℓ hQ hσ hα x, Q.α_α]
  exact label_inducedMap_σ Q ℓ hσ _ _

/-- The labels of the opening at the two ends of an edge differ by at most `1`. -/
theorem abs_cvsOpeningLabel_α_sub_le_one (hQ : Q.IsQuadrangulation)
    (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1)
    (x : {x // x ∈ openingDarts Q ℓ}) :
    |cvsOpeningLabel Q ℓ ((Q.cvsOpening ℓ hQ hσ hα).α x) -
      cvsOpeningLabel Q ℓ x| ≤ 1 := by
  rw [cvsOpeningLabel_apply, cvsOpeningLabel_apply, coe_cvsOpening_α_apply]
  have hxU : ℓ (Q.α x.val) = ℓ x.val + 1 := x.property
  have hxlabel : ℓ (Q.facePerm x.val) = ℓ x.val + 1 := by
    rw [face_perm_apply_label Q ℓ hσ x.val, hxU]
  rcases opening_face_cases Q ℓ hQ hσ hα x.val x.property with ⟨h1, hi, -⟩ |
    ⟨hnot1, h2, hi, -⟩ | ⟨hnot1, hnot2, h3, hi, -⟩
  · rw [hi]
    have h1U : ℓ (Q.α (Q.facePerm x.val)) = ℓ (Q.facePerm x.val) + 1 := h1
    rw [h1U, hxlabel, hxU]
    have hsub : ℓ x.val + 1 + 1 - (ℓ x.val + 1) = 1 := by ring
    rw [hsub]
    norm_num
  · rw [hi]
    have hstep1 : ℓ (Q.facePerm (Q.facePerm x.val)) - ℓ (Q.facePerm x.val) = -1 :=
      face_step_eq_neg_one_of_notMem Q ℓ hσ hα hnot1
    have hylabel : ℓ (Q.facePerm^[2] x.val) = ℓ x.val := by
      have : ℓ (Q.facePerm^[2] x.val) - ℓ (Q.facePerm x.val) = -1 := hstep1
      omega
    have h2U : ℓ (Q.α (Q.facePerm^[2] x.val)) = ℓ (Q.facePerm^[2] x.val) + 1 := h2
    rw [h2U, hylabel, hxU]
    have hsub : ℓ x.val + 1 - (ℓ x.val + 1) = 0 := by ring
    rw [hsub]
    norm_num
  · rw [hi]
    have hstep1 : ℓ (Q.facePerm (Q.facePerm x.val)) - ℓ (Q.facePerm x.val) = -1 :=
      face_step_eq_neg_one_of_notMem Q ℓ hσ hα hnot1
    have hstep2 : ℓ (Q.facePerm^[3] x.val) - ℓ (Q.facePerm^[2] x.val) = -1 :=
      face_step_eq_neg_one_of_notMem Q ℓ hσ hα hnot2
    have hylabel : ℓ (Q.facePerm^[3] x.val) = ℓ x.val - 1 := by
      have h2label : ℓ (Q.facePerm^[2] x.val) = ℓ x.val := by
        have : ℓ (Q.facePerm^[2] x.val) - ℓ (Q.facePerm x.val) = -1 := hstep1
        omega
      omega
    have h3U : ℓ (Q.α (Q.facePerm^[3] x.val)) = ℓ (Q.facePerm^[3] x.val) + 1 := h3
    rw [h3U, hylabel, hxU]
    have hsub : ℓ x.val - 1 + 1 - (ℓ x.val + 1) = -1 := by ring
    rw [hsub]
    norm_num

end Finite

end CombinatorialMap

end TauCeti
