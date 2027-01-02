/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Opening.Basic
public import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Distance
public import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Quadrangulation
import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Transport
import Mathlib.Logic.Equiv.Bool
import TauCeti.Logic.Equiv.Prod

/-!
# The successor closure and the opening are inverse to each other

The two constructions of the Cori–Vauquelin–Schaeffer bijection are

* the closure `TauCeti.CombinatorialMap.closureMap` with all corners active, which makes a
  quadrangulation from a map `T` with labels that are constant around the vertices and change by at
  most `1` along the edges;
* the opening `TauCeti.CombinatorialMap.cvsOpening`, which makes such a labelled map from a
  quadrangulation `Q` with labels that are constant around the vertices and change by exactly `1`
  along the edges.

This file proves that they are inverse to each other, on finitely many darts. No hypothesis is made
on the genus, on the connectedness, or on the number of local minima of the labels. The labels of
the closure are `TauCeti.CombinatorialMap.closureLabel`, and those of the opening are
`TauCeti.CombinatorialMap.cvsOpeningLabel`.

The closure has the darts `(d, true)` and `(d, false)` for each dart `d` of `T`. The ascending ones
are the darts `(d, false)`, so the dart `d` of `T` corresponds to the dart `(d, false)` of the
opening of the closure. Conversely, the darts of the opening of `Q` are the ascending darts `x` of
`Q`, and the darts `(x, false)` and `(x, true)` of the closure of the opening correspond to the
darts `x` and `α x` of `Q`.

## Main definitions

* `TauCeti.CombinatorialMap.cvsOpeningClosureMapEquiv`: the darts of `T` are the darts of the
  opening of its closure.
* `TauCeti.CombinatorialMap.closureMapCvsOpeningEquiv`: the darts of the closure of the opening of
  `Q` are the darts of `Q`.

## Main statements

* `TauCeti.CombinatorialMap.cvsOpening_closureMap`,
  `TauCeti.CombinatorialMap.cvsOpeningLabel_closureMap`: the opening of the closure of `T` is `T`,
  with its labels.
* `TauCeti.CombinatorialMap.exists_transport_eq_of_closureMap_transport_eq`: among the maps whose
  labels change by at most `1` along the edges, one whose labels are also constant around the
  vertices is determined by its labelled closure.
* `TauCeti.CombinatorialMap.closureMap_cvsOpening`,
  `TauCeti.CombinatorialMap.apply_closureMapCvsOpeningEquiv`: the closure of the opening of `Q` is
  `Q`, with its labels.
* `TauCeti.CombinatorialMap.exists_transport_closureMap_transport_cvsOpening_eq`: the same after
  renaming the darts of the opening and changing its labels by a constant.

## References

* P. Chassaing and G. Schaeffer, *Random planar lattices and integrated superBrownian excursion*,
  Probab. Theory Related Fields 128 (2004), 161–212, §3.4 (for planar quadrangulations and the
  mirror image of the rule used here).
* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay Math.
  Proc. 15 (2012), 155–211, Theorem 5.5; p. 33 of arXiv:1101.4856v2.
* G. Chapuy, M. Marcus and G. Schaeffer, *A bijection for rooted maps on orientable surfaces*, SIAM
  J. Discrete Math. 23 (2009), 1587–1611 (for any genus).
-/

open Equiv Function Set

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*}

/-! ### The opening of the closure -/

section OfClosure

variable {T : CombinatorialMap D} {ℓ : D → ℤ}

/-- The ascending darts of the closed map, with the labels `closureLabel ℓ`, are the arriving ends.
-/
theorem mem_openingDarts_closureMap_iff {A : Set D} (h : Bijective (T.closureRotation ℓ A))
    (p : A × Bool) : p ∈ openingDarts (T.closureMap ℓ A h) (closureLabel ℓ) ↔ p.2 = false := by
  obtain ⟨d, _ | _⟩ := p <;> simp; omega

/-- When all corners are active, a dart `d` of `T` corresponds to an ascending dart of the closed
map, its arriving end `(d, false)`. -/
def cvsOpeningClosureMapEquiv (h : Bijective (T.closureRotation ℓ univ)) :
    D ≃ {x // x ∈ openingDarts (T.closureMap ℓ univ h) (closureLabel ℓ)} where
  toFun d := ⟨(⟨d, mem_univ d⟩, false), (mem_openingDarts_closureMap_iff h _).2 rfl⟩
  invFun x := x.val.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨d, b⟩, hb⟩
    obtain rfl := (mem_openingDarts_closureMap_iff h _).1 hb
    rfl

/-- The dart `d` of `T` corresponds to the arriving end `(d, false)`. -/
@[simp]
theorem coe_cvsOpeningClosureMapEquiv_apply (h : Bijective (T.closureRotation ℓ univ)) (d : D) :
    (cvsOpeningClosureMapEquiv h d : ↥(univ : Set D) × Bool) = (⟨d, mem_univ d⟩, false) := (rfl)

/-- The ascending dart `x = (d, false)` of the closed map corresponds to the dart `d` of `T`. -/
@[simp]
theorem cvsOpeningClosureMapEquiv_symm_apply (h : Bijective (T.closureRotation ℓ univ))
    (x : {x // x ∈ openingDarts (T.closureMap ℓ univ h) (closureLabel ℓ)}) :
    (cvsOpeningClosureMapEquiv h).symm x = x.val.1 := (rfl)

variable [Finite D] (h : Bijective (T.closureRotation ℓ univ))
  (hσ : ∀ d, ℓ (T.σ d) = ℓ d) (hα : ∀ d, |ℓ (T.α d) - ℓ d| ≤ 1)

include hσ hα in
/-- If all corners are active and the labels are constant around the vertices of `T` and change by
at most `1` along its edges, then the labels of the closed map are constant around its vertices. -/
theorem closureLabel_closureMap_σ (p) :
    closureLabel ℓ ((T.closureMap ℓ univ h).σ p) = closureLabel ℓ p := by
  rw [closureMap_σ_apply]
  exact (isUnitDrop_univ_of_abs_sub_le_one hσ hα).closureLabel_closureRotation
    (fun x _ ↦ T.facePerm.injective.mem_periodicPts x) (fun d _ _ ↦ hσ d) p

/-- **The opening of the closure of `T` is `T`.** Let the labels be constant around the vertices of
`T` and change by at most `1` along its edges, and let all corners be active. Then the opening of
the closed map is `T`, with each dart `d` renamed to the arriving end `(d, false)`. -/
theorem cvsOpening_closureMap :
    (T.closureMap ℓ univ h).cvsOpening (closureLabel ℓ) (isQuadrangulation_closureMap h hσ hα)
      (closureLabel_closureMap_σ h hσ hα) (abs_closureLabel_closureMap_α_sub h) =
      T.transport (cvsOpeningClosureMapEquiv h) := by
  refine (transport_eq_iff.2 fun d ↦ ⟨?_, ?_⟩).symm
  · apply Subtype.ext
    rw [coe_cvsOpening_σ_apply]
    have himg : (T.closureMap ℓ univ h).α '' openingDarts (T.closureMap ℓ univ h) (closureLabel ℓ) =
        {p | p.2 = true} := by
      ext p
      rw [image_α_openingDarts _ _ (abs_closureLabel_closureMap_α_sub h), mem_compl_iff,
        mem_openingDarts_closureMap_iff]
      simp
    have hfun : ⇑(T.closureMap ℓ univ h).σ = T.closureRotation ℓ univ :=
      funext (closureMap_σ_apply _ _ _ h)
    -- The next departing end after `(d, true)` is `(σ d, true)`.
    have hret : inducedMap (T.closureMap ℓ univ h).σ {p | p.2 = true} (⟨d, mem_univ d⟩, true) =
        (⟨T.σ d, mem_univ _⟩, true) := by
      rw [hfun]
      exact inducedMap_eq_of_nextVisit_eq_some
        (nextVisit_closureRotation_true_of_mem (d := ⟨d, mem_univ d⟩) (mem_univ (T.σ d)))
    rw [himg]
    simp [hret]
  · refine ((cvsOpening_α_apply_eq_iff _ _ _ _ _).2 ⟨?_, ?_⟩).symm
    · exact (cvsOpeningClosureMapEquiv h).injective.ne (T.α_free d)
    · exact faceOf_closureMap_false_α h hσ hα d

omit [Finite D] in
/-- **The opening of the closure of `T` has the labels of `T`.** -/
@[simp]
theorem cvsOpeningLabel_closureMap (d : D) :
    cvsOpeningLabel (T.closureMap ℓ univ h) (closureLabel ℓ) (cvsOpeningClosureMapEquiv h d) =
      ℓ d := by
  simp [cvsOpeningLabel_apply]

omit h hσ hα in
/-- **A labelled map is determined by its labelled closure.** Let `T` and `T'` have labels that
change by at most `1` along the edges, and let those of `T` be constant around the vertices. If a
bijection `g` carries the closed map of `T`, with all corners active, to that of `T'`, together with
their labels, then it comes from a bijection `f` of the darts that carries `T` to `T'`, together
with their labels: `g (d, b) = (f d, b)`. -/
theorem exists_transport_eq_of_closureMap_transport_eq {D' : Type*}
    {T' : CombinatorialMap D'} {ℓ' : D' → ℤ} (hσ : ∀ d, ℓ (T.σ d) = ℓ d)
    (hα : ∀ d, |ℓ (T.α d) - ℓ d| ≤ 1)
    (hα' : ∀ d, |ℓ' (T'.α d) - ℓ' d| ≤ 1) {h : Bijective (T.closureRotation ℓ univ)}
    {h' : Bijective (T'.closureRotation ℓ' univ)}
    {g : ↥(univ : Set D) × Bool ≃ ↥(univ : Set D') × Bool}
    (hg : (T.closureMap ℓ univ h).transport g = T'.closureMap ℓ' univ h')
    (hℓ : ∀ p, closureLabel ℓ' (g p) = closureLabel ℓ p) :
    ∃ f : D ≃ D', T.transport f = T' ∧ (∀ d, ℓ' (f d) = ℓ d) ∧
      ∀ d b, g (⟨d, mem_univ d⟩, b) = (⟨f d, mem_univ _⟩, b) := by
  have : Finite D' := .of_injective (fun d : D' ↦ (g.symm (⟨d, mem_univ d⟩, false))) fun _ _ h ↦ by
    simpa using h
  -- The labels of `T'` are constant around its vertices, since those of its closed map are.
  have hσC (p) : closureLabel ℓ' ((T'.closureMap ℓ' univ h').σ p) = closureLabel ℓ' p := by
    obtain ⟨p, rfl⟩ := g.surjective p
    rw [← ((transport_eq_iff.1 hg) p).1, hℓ, hℓ, closureLabel_closureMap_σ h hσ hα]
  have hσ' (d : D') : ℓ' (T'.σ d) = ℓ' d := by
    have hv := (vertexOf_closureMap_true_eq_iff h' (fun _ _ ↦ mem_univ _)
      (d := ⟨T'.σ d, mem_univ _⟩) (d' := ⟨d, mem_univ d⟩)).2 (T'.vertexOf_σ d)
    simpa using ((vertexOf_eq_vertexOf_iff _).1 hv).apply_eq_of_apply_eq hσC
  -- The bijection `g` carries the opening of the first closed map to that of the second one.
  have hO := cvsOpening_transport hg (mem_openingDarts_iff_of_transport_eq hg hℓ)
    (isQuadrangulation_closureMap h hσ hα) (closureLabel_closureMap_σ h hσ hα)
    (abs_closureLabel_closureMap_α_sub h) (isQuadrangulation_closureMap h' hσ' hα')
    hσC (abs_closureLabel_closureMap_α_sub h')
  rw [cvsOpening_closureMap h hσ hα, cvsOpening_closureMap h' hσ' hα', transport_transport] at hO
  set G := g.subtypeEquiv (mem_openingDarts_iff_of_transport_eq hg hℓ)
  let f : D ≃ D' :=
    ((cvsOpeningClosureMapEquiv h).trans G).trans (cvsOpeningClosureMapEquiv h').symm
  have hfalse (d : D) : g (⟨d, mem_univ d⟩, false) = (⟨f d, mem_univ _⟩, false) := by
    have : cvsOpeningClosureMapEquiv h' (f d) = G (cvsOpeningClosureMapEquiv h d) :=
      apply_symm_apply _ _
    simpa [G] using (congrArg Subtype.val this).symm
  refine ⟨f, ?_, fun d ↦ ?_, fun d b ↦ ?_⟩
  · rw [← transport_transport, hO, transport_transport, self_trans_symm, transport_refl]
  · have := hℓ (⟨d, mem_univ d⟩, false)
    rw [hfalse, closureLabel_false, closureLabel_false] at this
    simpa using this
  · cases b
    · exact hfalse d
    · have := ((transport_eq_iff.1 hg) (⟨d, mem_univ d⟩, false)).2
      rwa [closureMap_α_apply, hfalse, closureMap_α_apply] at this

end OfClosure

/-! ### The closure of the opening -/

section OfOpening

variable {Q : CombinatorialMap D} {ℓ : D → ℤ}

open scoped Classical in
/-- The darts of the closure of the opening of `Q` correspond to the darts of `Q`: for an ascending
dart `x` of `Q`, the arriving end `(x, false)` corresponds to `x`, and the departing end `(x, true)`
to the opposite dart `Q.α x`. -/
noncomputable def closureMapCvsOpeningEquiv (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) :
    ↥(univ : Set {x // x ∈ openingDarts Q ℓ}) × Bool ≃ D :=
  (((Equiv.Set.univ _).trans (Equiv.subtypeEquivRight fun _ ↦ decide_eq_true_iff.symm)).prodCongr
    Equiv.boolNot).trans
    (Q.α_involutive.prodBoolEquiv (c := fun x ↦ decide (x ∈ openingDarts Q ℓ)) fun x ↦ by
      simp only [ne_eq, decide_eq_decide, α_mem_openingDarts_iff Q ℓ hα]
      tauto)

/-- The arriving end `(x, false)` corresponds to the ascending dart `x`. -/
@[simp]
theorem closureMapCvsOpeningEquiv_false (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1)
    (x : ↥(univ : Set {x // x ∈ openingDarts Q ℓ})) :
    closureMapCvsOpeningEquiv hα (x, false) = x :=
  Q.α_involutive.prodBoolEquiv_apply_true _ _

/-- The departing end `(x, true)` corresponds to the dart opposite to `x`. -/
@[simp]
theorem closureMapCvsOpeningEquiv_true (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1)
    (x : ↥(univ : Set {x // x ∈ openingDarts Q ℓ})) :
    closureMapCvsOpeningEquiv hα (x, true) = Q.α x :=
  Q.α_involutive.prodBoolEquiv_apply_false _ _

/-- **The closure of the opening has the labels of `Q`.** -/
theorem apply_closureMapCvsOpeningEquiv (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1)
    (p : ↥(univ : Set {x // x ∈ openingDarts Q ℓ}) × Bool) :
    ℓ (closureMapCvsOpeningEquiv hα p) = closureLabel (cvsOpeningLabel Q ℓ) p := by
  obtain ⟨x, _ | _⟩ := p
  · have := (mem_openingDarts_iff Q ℓ _).1 x.val.property
    rw [closureMapCvsOpeningEquiv_false, closureLabel_false, cvsOpeningLabel_apply]
    omega
  · rw [closureMapCvsOpeningEquiv_true, closureLabel_true, cvsOpeningLabel_apply]

variable [Finite D] (hQ : Q.IsQuadrangulation) (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
  (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1)

/-- The face of `Q` that contains an ascending dart `x`, in the three cases for the labels of the
two ends of the edge of `x` in the opening: the label goes up by `1`, stays the same, or goes down
by `1`. Each case locates in `Q` the next dart of `x` in its face of the opening. -/
private theorem facePerm_cvsOpening_cases (x : {x // x ∈ openingDarts Q ℓ}) :
    (cvsOpeningLabel Q ℓ ((Q.cvsOpening ℓ hQ hσ hα).α x) = cvsOpeningLabel Q ℓ x + 1 ∧
      ((Q.cvsOpening ℓ hQ hσ hα).α x : D) = Q.facePerm x ∧
      Q.α ((Q.cvsOpening ℓ hQ hσ hα).facePerm x) = Q.facePerm^[2] x ∧
      Q.facePerm^[2] x ∉ openingDarts Q ℓ ∧ Q.facePerm^[3] x ∉ openingDarts Q ℓ) ∨
    (cvsOpeningLabel Q ℓ ((Q.cvsOpening ℓ hQ hσ hα).α x) = cvsOpeningLabel Q ℓ x ∧
      Q.facePerm x ∉ openingDarts Q ℓ ∧
      Q.α ((Q.cvsOpening ℓ hQ hσ hα).facePerm x) = Q.facePerm^[3] x) ∨
    (cvsOpeningLabel Q ℓ ((Q.cvsOpening ℓ hQ hσ hα).α x) = cvsOpeningLabel Q ℓ x - 1 ∧
      Q.facePerm x ∉ openingDarts Q ℓ ∧ Q.facePerm^[3] x ∈ openingDarts Q ℓ ∧
      nextVisit Q.σ (openingDarts Q ℓ)ᶜ x =
        some (Q.α ((Q.cvsOpening ℓ hQ hσ hα).facePerm x))) := by
  set T := Q.cvsOpening ℓ hQ hσ hα
  have hx := (mem_openingDarts_iff Q ℓ _).1 x.property
  -- The label of the next dart along a face is that of the opposite dart.
  have hφ (d : D) : ℓ (Q.α d) = ℓ (Q.facePerm d) := (label_facePerm Q ℓ hσ d).symm
  have hdown {d : D} := label_eq_label_facePerm_add_one Q ℓ hσ hα (x := d)
  have h4 := hQ.facePerm_facePerm_iterate_three (x : D)
  have hnext := nextVisit_σ_α_eq_some_cvsOpening_σ Q ℓ hQ hσ hα (T.α x)
  have hα' (d : D) : Q.σ (Q.α d) = Q.facePerm d := (Q.facePerm_apply d).symm
  obtain ⟨k, ⟨hk, hk4, hkO⟩, huniq⟩ :=
    existsUnique_facePerm_iterate_mem_openingDarts Q ℓ hQ hσ hα x.property
  have hTα := coe_cvsOpening_α_apply_of_facePerm_iterate_mem Q ℓ hQ hσ hα x hk hk4 hkO
  have hno (i : ℕ) (hi : 0 < i) (hi4 : i < 4) (hik : i ≠ k) :
      Q.facePerm^[i] x ∉ openingDarts Q ℓ := fun h ↦ hik (huniq i ⟨hi, hi4, h⟩)
  have hT : T.facePerm x = T.σ (T.α x) := T.facePerm_apply x
  simp only [cvsOpeningLabel_apply]
  rw [hTα] at hnext ⊢
  rw [← hT] at hnext
  have h1 := hno 1 one_pos (by decide)
  have h2 := hno 2 two_pos (by decide)
  have h3 := hno 3 three_pos (by decide)
  rw [iterate_one] at h1
  interval_cases k
  · have hkO' := (mem_openingDarts_iff Q ℓ _).1 hkO
    rw [iterate_one] at hnext hkO' ⊢
    refine .inl ⟨by rw [hkO', hφ x], rfl, ?_, h2 (by decide), h3 (by decide)⟩
    have h2' : Q.facePerm (Q.facePerm x) ∉ openingDarts Q ℓ := h2 (by decide)
    rw [nextVisit_σ_α_of_facePerm_notMem Q ℓ h2'] at hnext
    exact (Option.some.inj hnext).symm
  · refine .inr (.inl ⟨?_, h1 (by decide), ?_⟩)
    · have := hdown (h1 (by decide))
      have := (mem_openingDarts_iff Q ℓ _).1 hkO
      simp only [iterate_succ_apply', iterate_zero_apply, hφ] at *
      omega
    · have h3' : Q.facePerm (Q.facePerm^[2] x) ∉ openingDarts Q ℓ := by
        rw [← iterate_succ_apply' Q.facePerm]
        exact h3 (by decide)
      rw [nextVisit_σ_α_of_facePerm_notMem Q ℓ h3', ← iterate_succ_apply' Q.facePerm] at hnext
      exact (Option.some.inj hnext).symm
  · refine .inr (.inr ⟨?_, h1 (by decide), hkO, ?_⟩)
    · rw [hφ, h4]
      omega
    · have hσx : Q.σ (Q.α (Q.facePerm^[3] x)) = x := by rw [hα', h4]
      have := nextVisit_apply_of_apply_notMem (T := Q.σ) (A := (openingDarts Q ℓ)ᶜ)
        (x := Q.α (Q.facePerm^[3] x)) (notMem_compl_iff.2 (hσx.symm ▸ x.property))
      rw [← hnext, ← this, hσx]

/-- The successor in the opening, when there is one, is read at one vertex of `Q`: if `j` is the
successor of `x` in the opening, then the first descending dart after `x` around its vertex in `Q`
is `Q.α j`. -/
private theorem nextVisit_eq_of_closureSucc_eq_some {x j : {x // x ∈ openingDarts Q ℓ}}
    (hj : (Q.cvsOpening ℓ hQ hσ hα).closureSucc (cvsOpeningLabel Q ℓ) univ x = some j) :
    nextVisit Q.σ (openingDarts Q ℓ)ᶜ x = some (Q.α j) := by
  set T := Q.cvsOpening ℓ hQ hσ hα
  set m := cvsOpeningLabel Q ℓ
  have hmσ : ∀ d, m (T.σ d) = m d := cvsOpeningLabel_σ Q ℓ hQ hσ hα
  have hdrop := isUnitDrop_univ_of_abs_sub_le_one hmσ
    (abs_cvsOpeningLabel_α_sub_le_one Q ℓ hQ hσ hα)
  have hmφ (d) : m (T.facePerm d) = m (T.α d) := by rw [facePerm_apply, hmσ]
  induction hn : T.closureSuccTime m univ x using WellFoundedLT.induction generalizing x j with
  | _ n ih =>
  subst hn
  -- If a dart `w` has the next dart `x` around its vertex, then `w` and `x` have the same
  -- first descending dart.
  have hback {w : {x // x ∈ openingDarts Q ℓ}} (hw : Q.α w = Q.facePerm^[3] x) :
      nextVisit Q.σ (openingDarts Q ℓ)ᶜ x = nextVisit Q.σ (openingDarts Q ℓ)ᶜ w := by
    have hσw : Q.σ w = x := by
      rw [← hQ.facePerm_facePerm_iterate_three x, ← hw, facePerm_apply, Q.α_α]
    rw [← hσw]
    exact nextVisit_apply_of_apply_notMem (notMem_compl_iff.2 (hσw ▸ x.property))
  obtain ⟨hup, -, hz, -, h3⟩ | ⟨heq, -, hw⟩ | ⟨hdown, -, -, hx⟩ :=
    facePerm_cvsOpening_cases hQ hσ hα x
  · -- The label goes up by `1`. The successor of `φ x` has the successor `j`.
    obtain ⟨k, hzk, hkj, hzt, hkt⟩ := hdrop.exists_closureSucc_facePerm_of_label_eq_add_one
      (mem_univ x) (mem_univ _) ((hmφ x).trans hup) hj
    have hk := ih _ hzt hzk rfl
    have hσz : Q.σ (T.facePerm x) = Q.facePerm^[3] x := by
      rw [iterate_succ_apply', ← hz, Q.facePerm_apply, Q.α_α]
    rw [nextVisit_of_apply_mem (by rw [hσz]; exact h3), hσz] at hk
    rw [hback (Option.some.inj hk).symm]
    exact ih _ hkt hkj rfl
  · -- The label does not change, so `x` and `φ x` have the same successor.
    have hmw : m (T.facePerm x) = m x := (hmφ x).trans heq
    have hlt := hdrop.closureSuccTime_iterate_lt one_pos (mem_univ x) hj
      (mod_cast Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 closureSuccTime_ne_zero)) (mem_univ _)
      (by rw [iterate_one]; omega)
    rw [hback hw]
    exact ih _ hlt ((closureSucc_iterate_facePerm (n := 1) hmw (by omega)).trans hj) rfl
  · have := closureSucc_eq_some_facePerm (M := T) (ℓ := m) (A := univ) (mem_univ _)
      ((hmφ x).trans hdown)
    rw [hx, Option.some.inj (this.symm.trans hj)]

section FacePerm

variable (h : Bijective ((Q.cvsOpening ℓ hQ hσ hα).closureRotation (cvsOpeningLabel Q ℓ) univ))

/-- The face permutation of the closure of the opening agrees with that of `Q` at the ascending
darts. -/
private theorem facePerm_closureMap_cvsOpening_false (x : {x // x ∈ openingDarts Q ℓ}) :
    closureMapCvsOpeningEquiv hα (((Q.cvsOpening ℓ hQ hσ hα).closureMap _ univ h).facePerm
      (⟨x, mem_univ x⟩, false)) = Q.facePerm x := by
  have hmσ := cvsOpeningLabel_σ Q ℓ hQ hσ hα
  have hmα := abs_cvsOpeningLabel_α_sub_le_one Q ℓ hQ hσ hα
  have hdesc (hx : Q.facePerm x ∉ openingDarts Q ℓ) :
      Q.α ((Q.cvsOpening ℓ hQ hσ hα).σ x) = Q.facePerm x :=
    Option.some.inj <| (nextVisit_σ_α_eq_some_cvsOpening_σ Q ℓ hQ hσ hα x).symm.trans <|
      nextVisit_σ_α_of_facePerm_notMem Q ℓ hx
  obtain ⟨hup, hTα, -⟩ | ⟨heq, hx, -⟩ | ⟨hdown, hx, -⟩ := facePerm_cvsOpening_cases hQ hσ hα x
  · rw [facePerm_closureMap_false_of_label_eq_add_one h hmσ hup, closureMapCvsOpeningEquiv_false,
      hTα]
  · rw [facePerm_closureMap_false_of_label_le h hmσ hmα heq.le, closureMapCvsOpeningEquiv_true,
      hdesc hx]
  · rw [facePerm_closureMap_false_of_label_le h hmσ hmα
      (hdown.trans_le (sub_le_self _ zero_le_one)), closureMapCvsOpeningEquiv_true, hdesc hx]

/-- The face permutation of the closure of the opening agrees with that of `Q` at `Q.α x`, if `x`
and the next dart `Q.σ x` around its vertex are ascending. -/
private theorem facePerm_closureMap_cvsOpening_true_of_mem {x : {x // x ∈ openingDarts Q ℓ}}
    (hx : Q.σ x ∈ openingDarts Q ℓ) :
    closureMapCvsOpeningEquiv hα (((Q.cvsOpening ℓ hQ hσ hα).closureMap _ univ h).facePerm
      (⟨x, mem_univ x⟩, true)) = Q.σ x := by
  have hmσ := cvsOpeningLabel_σ Q ℓ hQ hσ hα
  have hmα := abs_cvsOpeningLabel_α_sub_le_one Q ℓ hQ hσ hα
  have hφσ (d : D) : Q.facePerm (Q.α d) = Q.σ d := by rw [facePerm_apply, Q.α_α]
  -- The dart `α x` is the last dart of the face of `d = σ x`.
  obtain ⟨d, hd⟩ : ∃ d : {x // x ∈ openingDarts Q ℓ}, (d : D) = Q.σ x := ⟨⟨_, hx⟩, rfl⟩
  have hdx : Q.facePerm^[3] d = Q.α x :=
    Q.facePerm.injective (by rw [hQ.facePerm_facePerm_iterate_three, hφσ, hd])
  rw [← hd]
  obtain ⟨hup, -, hz, -, h3⟩ | ⟨heq, -, hz⟩ | ⟨-, -, h3, -⟩ :=
    facePerm_cvsOpening_cases hQ hσ hα d
  · obtain ⟨j, hj, -, hjd⟩ :=
      exists_facePerm_closureMap_true_of_label_eq_add_one h hmσ hmα hup
    have := nextVisit_eq_of_closureSucc_eq_some hQ hσ hα hj
    have hσz : Q.σ ((Q.cvsOpening ℓ hQ hσ hα).facePerm d) = Q.facePerm^[3] d := by
      rw [iterate_succ_apply', ← hz, hφσ]
    rw [nextVisit_of_apply_mem (by rw [hσz]; exact h3), hσz, hdx] at this
    obtain rfl : x = j := Subtype.ext (Q.α.injective (Option.some.inj this))
    rw [hjd, closureMapCvsOpeningEquiv_false]
  · obtain rfl : (Q.cvsOpening ℓ hQ hσ hα).facePerm d = x :=
      Subtype.ext (Q.α.injective (hz.trans hdx))
    rw [facePerm_closureMap_true_of_label_eq h hmσ heq, closureMapCvsOpeningEquiv_false]
  · exact absurd (hdx ▸ h3) ((α_mem_openingDarts_iff Q ℓ hα x).not_left.2 x.property)

/-- The face permutation of the closure of the opening agrees with that of `Q` at `Q.α x`, if `x` is
ascending and the next dart `Q.σ x` around its vertex is not. -/
private theorem facePerm_closureMap_cvsOpening_true_of_notMem {x : {x // x ∈ openingDarts Q ℓ}}
    (hx : Q.σ x ∉ openingDarts Q ℓ) :
    closureMapCvsOpeningEquiv hα (((Q.cvsOpening ℓ hQ hσ hα).closureMap _ univ h).facePerm
      (⟨x, mem_univ x⟩, true)) = Q.σ x := by
  have hφσ : Q.facePerm (Q.α x) = Q.σ x := by rw [facePerm_apply, Q.α_α]
  have hφ := label_facePerm Q ℓ hσ
  have hdown {d : D} := label_eq_label_facePerm_add_one Q ℓ hσ hα (x := d)
  have h₁ := hdown ((α_mem_openingDarts_iff Q ℓ hα x).not_left.2 x.property)
  have h₂ := hdown hx
  rw [hφσ] at h₁
  have hback : Q.facePerm (Q.facePerm (Q.facePerm (Q.σ x))) = Q.α x := by
    have := hQ.facePerm_iterate_four (Q.α x)
    simpa only [iterate_succ_apply, iterate_zero_apply, hφσ] using this
  have h₃ := (abs_eq (zero_le_one' ℤ)).1 (hα (Q.facePerm (Q.facePerm (Q.σ x))))
  rw [← hφ, hback] at h₃
  -- The darts `α x` and `σ x` are descending, so the next two darts `d` and `φ d` of their face are
  -- ascending.
  obtain ⟨d, hd⟩ : ∃ d : {x // x ∈ openingDarts Q ℓ}, (d : D) = Q.facePerm (Q.σ x) := by
    refine ⟨⟨_, by_contra fun hd ↦ ?_⟩, rfl⟩
    have := hdown hd
    omega
  rw [← hd] at hback h₂ h₃
  have hd' : Q.facePerm d ∈ openingDarts Q ℓ := by
    rw [mem_openingDarts_iff, ← hφ, hback, hφ d, (mem_openingDarts_iff Q ℓ _).1 d.property]
    omega
  obtain ⟨hup, -, hz, -⟩ | ⟨-, hd'', -⟩ | ⟨-, hd'', -⟩ := facePerm_cvsOpening_cases hQ hσ hα d
  · obtain rfl : (Q.cvsOpening ℓ hQ hσ hα).facePerm d = x :=
      Subtype.ext (Q.α.injective (hz.trans hback))
    obtain ⟨j, hj, hdj, -⟩ := exists_facePerm_closureMap_true_of_label_eq_add_one h
      (cvsOpeningLabel_σ Q ℓ hQ hσ hα) (abs_cvsOpeningLabel_α_sub_le_one Q ℓ hQ hσ hα) hup
    have := nextVisit_eq_of_closureSucc_eq_some hQ hσ hα hj
    rw [nextVisit_of_apply_mem hx] at this
    rw [hdj, closureMapCvsOpeningEquiv_true]
    exact (Option.some.inj this).symm
  · exact absurd hd' hd''
  · exact absurd hd' hd''

end FacePerm

/-- **The closure of the opening of `Q` is `Q`.** Let `Q` be a quadrangulation with labels that are
constant around the vertices and change by exactly `1` along the edges. Then the closure of its
opening, with all corners active, is `Q`, with the darts renamed by
`TauCeti.CombinatorialMap.closureMapCvsOpeningEquiv`. -/
theorem closureMap_cvsOpening
    (h : Bijective ((Q.cvsOpening ℓ hQ hσ hα).closureRotation (cvsOpeningLabel Q ℓ) univ)) :
    ((Q.cvsOpening ℓ hQ hσ hα).closureMap (cvsOpeningLabel Q ℓ) univ h).transport
      (closureMapCvsOpeningEquiv hα) = Q := by
  set C := (Q.cvsOpening ℓ hQ hσ hα).closureMap (cvsOpeningLabel Q ℓ) univ h
  have hφσ (d : D) : Q.facePerm (Q.α d) = Q.σ d := by rw [facePerm_apply, Q.α_α]
  have hA (p) : closureMapCvsOpeningEquiv hα (C.α p) = Q.α (closureMapCvsOpeningEquiv hα p) := by
    obtain ⟨x, _ | _⟩ := p <;> simp [C]
  -- It is enough to compare the face permutations.
  have hF (p) : closureMapCvsOpeningEquiv hα (C.facePerm p) =
      Q.facePerm (closureMapCvsOpeningEquiv hα p) := by
    obtain ⟨⟨x, _⟩, _ | _⟩ := p
    · rw [closureMapCvsOpeningEquiv_false]
      exact facePerm_closureMap_cvsOpening_false hQ hσ hα h x
    · rw [closureMapCvsOpeningEquiv_true, hφσ]
      by_cases hx : Q.σ x ∈ openingDarts Q ℓ
      · exact facePerm_closureMap_cvsOpening_true_of_mem hQ hσ hα h hx
      · exact facePerm_closureMap_cvsOpening_true_of_notMem hQ hσ hα h hx
  refine transport_eq_iff.2 fun p ↦ ⟨?_, hA p⟩
  have := hF (C.α p)
  rwa [facePerm_apply, C.α_α, hA, hφσ] at this

/-- **The closure of the opening, for other darts and labels.** Rename the darts of the opening of
`Q` by a bijection `e`, and change all its labels by the same constant. Then `Q` is the closed map
with all corners active, with the dart `(e x, false)` renamed to `x`, and `(e x, true)` renamed to
`Q.α x`. -/
theorem exists_transport_closureMap_transport_cvsOpening_eq {D' : Type*}
    (e : {x // x ∈ openingDarts Q ℓ} ≃ D') {m : D' → ℤ} {c : ℤ}
    (hm : ∀ x, m (e x) = cvsOpeningLabel Q ℓ x - c)
    (h : Bijective (((Q.cvsOpening ℓ hQ hσ hα).transport e).closureRotation m univ)) :
    ∃ g : ↥(univ : Set D') × Bool ≃ D,
      (((Q.cvsOpening ℓ hQ hσ hα).transport e).closureMap m univ h).transport g = Q ∧
        ∀ x, g (⟨e x, mem_univ _⟩, false) = x ∧ g (⟨e x, mem_univ _⟩, true) = Q.α x := by
  have : Finite D' := .of_equiv _ e
  -- Change the labels of `Q` by the constant `c`. This does not change its opening.
  let ℓ' (x : D) : ℤ := ℓ x - c
  have hσ' (x) : ℓ' (Q.σ x) = ℓ' x := by simp [ℓ', hσ]
  have hα' (x) : |ℓ' (Q.α x) - ℓ' x| = 1 := by simpa [ℓ'] using hα x
  have hO (x) : x ∈ openingDarts Q ℓ' ↔ x ∈ openingDarts Q ℓ := by
    simp only [mem_openingDarts_iff, ℓ']
    omega
  let f : {x // x ∈ openingDarts Q ℓ'} ≃ D' := ((Equiv.refl D).subtypeEquiv hO).trans e
  have hT : (Q.cvsOpening ℓ' hQ hσ' hα').transport f = (Q.cvsOpening ℓ hQ hσ hα).transport e := by
    rw [← cvsOpening_transport Q.transport_refl hO hQ hσ' hα' hQ hσ hα, transport_transport]
  -- The bijection `f` is `e`, with the darts of `Q` unchanged.
  have hfe (x) : f x = e ⟨x, (hO x).1 x.property⟩ := rfl
  have hm' (x) : m (f x) = cvsOpeningLabel Q ℓ' x := by
    rw [hfe, hm, cvsOpeningLabel_apply, cvsOpeningLabel_apply]
  have h' : Bijective ((Q.cvsOpening ℓ' hQ hσ' hα').closureRotation (cvsOpeningLabel Q ℓ') univ) :=
    bijective_closureRotation_tree _ _
  have hC := closureMap_transport (A₀ := univ) hT hm' (fun _ ↦ by simp) h' h
  set E := (f.subtypeEquiv (p := (· ∈ univ)) (q := (· ∈ univ)) fun _ ↦ by simp).prodCongr
    (Equiv.refl Bool)
  have hE (x) (b : Bool) : E.symm (⟨f x, mem_univ _⟩, b) = (⟨x, mem_univ x⟩, b) :=
    E.symm_apply_apply (⟨x, mem_univ x⟩, b)
  refine ⟨E.symm.trans (closureMapCvsOpeningEquiv hα'), ?_, fun x ↦ ?_⟩
  · rw [← hC, transport_transport, ← trans_assoc, self_trans_symm, refl_trans,
      closureMap_cvsOpening]
  · have hfx : e x = f ⟨x, (hO x).2 x.property⟩ :=
      (hfe ⟨x, (hO x).2 x.property⟩).symm
    simp only [hfx, trans_apply, hE, closureMapCvsOpeningEquiv_false,
      closureMapCvsOpeningEquiv_true, true_and]

end OfOpening

end CombinatorialMap

end TauCeti
