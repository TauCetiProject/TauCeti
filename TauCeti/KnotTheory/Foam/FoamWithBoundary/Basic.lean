/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.ClosedWeb.Tetrahedron
public import TauCeti.GroupTheory.Perm.Basic

/-!
# Unlabelled prefoams with specified boundary

An unlabelled prefoam bounding a closed web `W` is a finite combinatorial record of a
two-dimensional cell complex: oriented surfaces, the *facets*, meet three at a time along
*seams*, and the seams meet four at a time at *singular vertices*. Its boundary is `W`: each edge
of `W` lies on one facet, each vertex of `W` is the end of one seam, and each circle of `W`
bounds one facet. No labels or decorations are recorded.

`TauCeti.FoamWithBoundary W` records such a foam by occurrences, so that repeated global
incidences are allowed.

* Interval seams are oriented and have a source and a target end, each lying at a boundary vertex
  or at an interior singular vertex (`TauCeti.FoamIncidence.endpoint`). Circular seams have no
  ends.
* Each seam carries three *sheet occurrences*, numbered by `Fin 3` like the three ends at a
  vertex of a web: slot zero is the thick sheet, which runs against the orientation of the seam,
  and slots one and two are the thin sheets, which run along it
  (`TauCeti.FoamIncidence.sheetSign`). The numbering is the cyclic order of the sheets around the
  seam. Two sheet occurrences may lie on the same global facet.
* The boundary of each facet is a family of oriented cyclic words. A *letter* is a sheet occurrence
  of an interval seam, traversing it in the direction of its sign, or an edge of `W`, traversed
  along its orientation. Every letter lies on exactly one word, and the successor of a letter in
  its word is `TauCeti.FoamIncidence.next`; consecutive letters meet at a common point. The words
  are the cycles of `next`, so they are taken up to rotation but not reversal, and repeated words
  on different components remain different. A sheet occurrence of a circular seam, or a circle of
  `W`, is a boundary component on its own.
* At a boundary vertex `x` the letters are those of `W`: the seam ending at `x` has its sheets in
  the slots of the three edges of `W` at `x`, and each edge of `W` is followed and preceded in its
  word by the sheets at its endpoints.
* A facet has a genus and its boundary components; closed facets are those with no boundary.
* The neighbourhood of an interior vertex `v` is the cone on the orientation reversal of its
  *link* `TauCeti.FoamIncidence.link` (compare `TauCeti.FoamIncidence.coneLinkIso`), a closed web
  whose vertices are the four seam ends at `v` and whose edges are the six *corners* at `v`, each
  between consecutive letters of a word. The link is built with the same slot conventions as the
  boundary, and it must be tetrahedral (`TauCeti.ClosedWeb.IsTetrahedral`), a condition invariant
  under orientation reversal.

`TauCeti.FoamIncidence W` is the record without the last condition, and `TauCeti.FoamWithBoundary
W` adds it. A closed foam (`TauCeti.ClosedFoam`) bounds the empty web.

## Main definitions

* `TauCeti.FoamIncidence`, `TauCeti.FoamWithBoundary`, `TauCeti.ClosedFoam`.
* `TauCeti.FoamIncidence.link`: the link of an interior vertex.
* `TauCeti.FoamIncidence.Component`, `TauCeti.FoamIncidence.eulerChar`: the boundary components
  of the facets and the Euler characteristic `2 - 2g - b` of each facet.
* `TauCeti.FoamIncidence.cone`: the cone on a web, with one interior vertex.
* `TauCeti.FoamWithBoundary.sphere`, `TauCeti.FoamWithBoundary.disk`,
  `TauCeti.FoamWithBoundary.annulus`, `TauCeti.FoamWithBoundary.theta`,
  `TauCeti.FoamWithBoundary.cone`: examples.

## Main results

* `TauCeti.FoamWithBoundary.card_seamEnd`, `TauCeti.FoamWithBoundary.card_corner`: an interior
  vertex has four seam ends and six corners.
* `TauCeti.FoamIncidence.coneLinkIso`: the link of the cone point of the cone on `W` is the
  orientation reversal of `W`, so the cone on a tetrahedral web is a foam.
* The Euler characteristics of the sphere, disk, annulus and the facets of the theta foam and of
  the cone.

## References

The occurrence model adapts F. Goertz, L. Marino, P. Wedrich, *Monoidal 2-categories from foam
evaluation*, arXiv:2602.11120v1, Definitions 2.1 and 3.1, allowing repeated global incidences.
The local models of seams and singular vertices are those of L.-H. Robert, E. Wagner, *A closed
formula for the evaluation of foams*, Quantum Topology 11 (2020), arXiv:1702.04140v3,
Definition 2.1 and Remark 2.2. The convention that the thin sheets run along the orientation of
their seam fixes that orientation, so it is not recorded separately.
-/

public section

namespace TauCeti

universe u

open Function

/-- The direction in which the sheet in slot `k` of a seam traverses it in the boundary word of
its facet: the thick sheet in slot zero runs against the orientation of the seam (`false`), and
the thin sheets in slots one and two run along it (`true`). -/
def FoamIncidence.sheetSign (k : Fin 3) : Bool := k != 0

@[simp] theorem FoamIncidence.sheetSign_zero : sheetSign 0 = false := (rfl)

@[simp] theorem FoamIncidence.sheetSign_one : sheetSign 1 = true := (rfl)

@[simp] theorem FoamIncidence.sheetSign_two : sheetSign 2 = true := (rfl)

/-- The incidence record of an unlabelled foam with boundary the closed web `W`, without the
condition on the links of its singular vertices.

Letters are the sheet occurrences `Seam × Fin 3` of interval seams and the edges of `W`. The sheet
`(s, k)` traverses the seam `s` from its end `(s, !sheetSign k)` to its end `(s, sheetSign k)`,
and an edge of `W` runs from its source to its target. The successor `next` of a letter in the
boundary word of its facet begins where the letter ends. The seam at a boundary vertex `x` ends
there at its target exactly when `x` is a split of `W`; its sheet in slot `k` meets the edge of
`W` in slot `k` at `x`. -/
structure FoamIncidence (W : ClosedWeb.{u}) where
  /-- Interior singular vertices. -/
  Vertex : Type u
  /-- Oriented interval seams. -/
  Seam : Type u
  /-- Circular seams. -/
  SeamCircle : Type u
  /-- Facets. -/
  Facet : Type u
  /-- There are finitely many interior vertices. -/
  [finiteVertex : Finite Vertex]
  /-- There are finitely many interval seams. -/
  [finiteSeam : Finite Seam]
  /-- There are finitely many circular seams. -/
  [finiteSeamCircle : Finite SeamCircle]
  /-- There are finitely many facets. -/
  [finiteFacet : Finite Facet]
  /-- The genus of each facet. -/
  genus : Facet → ℕ
  /-- The point at each end of an interval seam; `false` is the source and `true` the target. -/
  endpoint : Seam × Bool → W.Vertex ⊕ Vertex
  /-- The seam ending at each boundary vertex. -/
  boundarySeam : W.Vertex → Seam
  /-- The seam at a boundary vertex ends there, at its target exactly at a split of `W`. -/
  endpoint_boundarySeam : ∀ x, endpoint (boundarySeam x, (W.ends (x, 0)).2) = .inl x
  /-- No other seam end lies at a boundary vertex. -/
  eq_of_endpoint_eq_inl : ∀ d x, endpoint d = .inl x → d = (boundarySeam x, (W.ends (x, 0)).2)
  /-- The successor of each letter in the boundary word of its facet. -/
  next : Equiv.Perm (Seam × Fin 3 ⊕ W.Edge)
  /-- Each letter begins where its predecessor ends. -/
  source_next : ∀ l,
    Sum.elim (fun p ↦ endpoint (p.1, !FoamIncidence.sheetSign p.2)) (fun e ↦ .inl (W.source e))
        (next l) =
      Sum.elim (fun p ↦ endpoint (p.1, FoamIncidence.sheetSign p.2)) (fun e ↦ .inl (W.target e))
        l
  /-- An edge of `W` is followed by the sheet of the seam at its target in the slot of the edge. -/
  next_inr : ∀ e, next (.inr e) = .inl (boundarySeam (W.target e), (W.ends.symm (e, true)).2)
  /-- An edge of `W` is preceded by the sheet of the seam at its source in the slot of the edge. -/
  next_symm_inr : ∀ e,
    next.symm (.inr e) = .inl (boundarySeam (W.source e), (W.ends.symm (e, false)).2)
  /-- The facet on whose boundary each letter lies. -/
  facet : Seam × Fin 3 ⊕ W.Edge → Facet
  /-- Consecutive letters lie on the same facet. -/
  facet_next : ∀ l, facet (next l) = facet l
  /-- The facet bounded by each sheet occurrence of a circular seam and each circle of `W`. -/
  circleFacet : SeamCircle × Fin 3 ⊕ W.Circle → Facet

namespace FoamIncidence

attribute [instance] finiteVertex finiteSeam finiteSeamCircle finiteFacet

variable {W : ClosedWeb.{u}} (F : FoamIncidence W)

/-- The letters of the boundary words: sheet occurrences of interval seams and edges of `W`. -/
abbrev Letter := F.Seam × Fin 3 ⊕ W.Edge

/-- The boundary components without corners: sheet occurrences of circular seams and circles of
`W`. -/
abbrev CircleLetter := F.SeamCircle × Fin 3 ⊕ W.Circle

/-- The point at which a letter begins. -/
def letterSource : F.Letter → W.Vertex ⊕ F.Vertex :=
  Sum.elim (fun p ↦ F.endpoint (p.1, !sheetSign p.2)) (fun e ↦ .inl (W.source e))

/-- The point at which a letter ends. -/
def letterTarget : F.Letter → W.Vertex ⊕ F.Vertex :=
  Sum.elim (fun p ↦ F.endpoint (p.1, sheetSign p.2)) (fun e ↦ .inl (W.target e))

@[simp] theorem letterSource_inl (p : F.Seam × Fin 3) :
    F.letterSource (.inl p) = F.endpoint (p.1, !sheetSign p.2) := (rfl)

@[simp] theorem letterSource_inr (e : W.Edge) : F.letterSource (.inr e) = .inl (W.source e) :=
  (rfl)

@[simp] theorem letterTarget_inl (p : F.Seam × Fin 3) :
    F.letterTarget (.inl p) = F.endpoint (p.1, sheetSign p.2) := (rfl)

@[simp] theorem letterTarget_inr (e : W.Edge) : F.letterTarget (.inr e) = .inl (W.target e) :=
  (rfl)

/-- Each letter begins where its predecessor ends. -/
@[simp] theorem letterSource_next (l : F.Letter) :
    F.letterSource (F.next l) = F.letterTarget l :=
  F.source_next l

/-- Each letter ends where its successor begins. -/
@[simp] theorem letterTarget_next_symm (l : F.Letter) :
    F.letterTarget (F.next.symm l) = F.letterSource l := by
  rw [← F.letterSource_next, Equiv.apply_symm_apply]

@[simp] theorem facet_next_symm (l : F.Letter) : F.facet (F.next.symm l) = F.facet l := by
  rw [← F.facet_next, Equiv.apply_symm_apply]

/-- A seam end at a boundary vertex is the end of the seam of that vertex. -/
theorem endpoint_eq_inl_iff (d : F.Seam × Bool) (x : W.Vertex) :
    F.endpoint d = .inl x ↔ d = (F.boundarySeam x, (W.ends (x, 0)).2) :=
  ⟨F.eq_of_endpoint_eq_inl d x, fun h ↦ h ▸ F.endpoint_boundarySeam x⟩

/-! ### The link of an interior vertex -/

/-- The seam-end occurrences at an interior vertex. -/
abbrev SeamEnd (v : F.Vertex) := {d : F.Seam × Bool // F.endpoint d = .inr v}

/-- The corners at an interior vertex. A corner is recorded by the letter ending at it; the
next letter of the word begins there. -/
abbrev Corner (v : F.Vertex) := {l : F.Letter // F.letterTarget l = .inr v}

/-- The end of the link in slot `k` at a seam end `d` of the seam `s`: the corner after the sheet
`(s, k)`, as its source end, when that sheet ends at `d`, and otherwise the corner before the
sheet, as its target end. -/
def linkEnd (v : F.Vertex) (x : F.SeamEnd v × Fin 3) : F.Corner v × Bool :=
  if h : sheetSign x.2 = x.1.val.2 then
    (⟨.inl (x.1.val.1, x.2), by rw [letterTarget_inl, h]; exact x.1.property⟩, false)
  else
    (⟨F.next.symm (.inl (x.1.val.1, x.2)), by
      have hd : (x.1.val.1, !sheetSign x.2) = x.1.val :=
        Prod.ext rfl (by cases hk : sheetSign x.2 <;> cases hb : x.1.val.2 <;> simp_all)
      rw [letterTarget_next_symm, letterSource_inl, hd]
      exact x.1.property⟩, true)

@[simp] theorem linkEnd_snd (v : F.Vertex) (x : F.SeamEnd v × Fin 3) :
    (F.linkEnd v x).2 = (sheetSign x.2 != x.1.val.2) := by
  unfold linkEnd
  split_ifs with h <;> simp [h]

theorem coe_linkEnd_fst_of_eq (v : F.Vertex) (x : F.SeamEnd v × Fin 3)
    (h : sheetSign x.2 = x.1.val.2) : ((F.linkEnd v x).1 : F.Letter) = .inl (x.1.val.1, x.2) := by
  simp [linkEnd, h]

theorem coe_linkEnd_fst_of_ne (v : F.Vertex) (x : F.SeamEnd v × Fin 3)
    (h : sheetSign x.2 ≠ x.1.val.2) :
    ((F.linkEnd v x).1 : F.Letter) = F.next.symm (.inl (x.1.val.1, x.2)) := by
  simp [linkEnd, h]

/-- Every corner has two ends, at the seams of the letters on either side of it. -/
theorem linkEnd_bijective (v : F.Vertex) : Bijective (F.linkEnd v) := by
  constructor
  · rintro ⟨⟨⟨s, b⟩, hs⟩, k⟩ ⟨⟨⟨s', b'⟩, hs'⟩, k'⟩ h
    have h2 := congrArg Prod.snd h
    have h1 := congrArg (fun y ↦ (y.1 : F.Letter)) h
    simp only [linkEnd_snd] at h2
    by_cases hk : sheetSign k = b
    · have hk' : sheetSign k' = b' := by
        cases b <;> cases b' <;> simp_all
      rw [coe_linkEnd_fst_of_eq _ _ _ hk, coe_linkEnd_fst_of_eq _ _ _ hk'] at h1
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      obtain rfl : b = b' := hk.symm.trans hk'
      rfl
    · have hk' : sheetSign k' ≠ b' := by
        cases b <;> cases b' <;> simp_all
      rw [coe_linkEnd_fst_of_ne _ _ _ hk, coe_linkEnd_fst_of_ne _ _ _ hk',
        F.next.symm.injective.eq_iff] at h1
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      obtain rfl : b = b' := by cases b <;> cases b' <;> simp_all
      rfl
  · rintro ⟨⟨l, hl⟩, c⟩
    cases c
    · rcases l with ⟨s, k⟩ | e
      · refine ⟨(⟨(s, sheetSign k), hl⟩, k), ?_⟩
        ext
        · rw [coe_linkEnd_fst_of_eq _ _ _ rfl]
        · simp
      · simp at hl
    · have hn : F.letterSource (F.next l) = .inr v := by rw [letterSource_next, hl]
      rcases hnl : F.next l with ⟨s, k⟩ | e
      · rw [hnl, letterSource_inl] at hn
        refine ⟨(⟨(s, !sheetSign k), hn⟩, k), ?_⟩
        have hne : sheetSign k ≠ !sheetSign k := by cases sheetSign k <;> simp
        ext
        · rw [coe_linkEnd_fst_of_ne _ _ _ hne, ← hnl, Equiv.symm_apply_apply]
        · simp
      · rw [hnl] at hn
        simp at hn

/-- The ends of the link of an interior vertex. -/
noncomputable def linkEnds (v : F.Vertex) : F.SeamEnd v × Fin 3 ≃ F.Corner v × Bool :=
  Equiv.ofBijective _ (F.linkEnd_bijective v)

@[simp] theorem linkEnds_apply (v : F.Vertex) (x : F.SeamEnd v × Fin 3) :
    F.linkEnds v x = F.linkEnd v x := (rfl)

/-- The **link** of an interior vertex `v`: the closed web whose vertices are the seam ends at
`v`, whose edges are the corners at `v`, and whose slots at a seam end are the slots of the
sheets of its seam. A corner runs from the seam of the letter ending at it to the seam of the
letter beginning at it. These are the conventions of the boundary of a foam. Since the link of the
cone point of the cone on a web is the orientation reversal of that web (`coneLinkIso`), a
neighbourhood of `v` is the cone on the orientation reversal of its link; being tetrahedral is
invariant under this reversal. -/
noncomputable abbrev link (v : F.Vertex) : ClosedWeb.{u} where
  Vertex := F.SeamEnd v
  Edge := F.Corner v
  Circle := PEmpty
  ends := F.linkEnds v
  orientation_one d := by cases h : d.val.2 <;> simp [h]
  orientation_two d := by cases h : d.val.2 <;> simp [h]

theorem link_ends_apply (v : F.Vertex) (x : F.SeamEnd v × Fin 3) :
    (F.link v).ends x = F.linkEnd v x := (rfl)

/-! ### Boundary components and Euler characteristic -/

/-- The boundary components of the facets: the cycles of `next`, which are the cyclic words, and
the sheet occurrences of circular seams and circles of `W`. -/
abbrev Component := Quotient (Equiv.Perm.SameCycle.setoid F.next) ⊕ F.CircleLetter

/-- The facet bounded by a boundary component. -/
def componentFacet : F.Component → F.Facet :=
  Sum.elim (Quotient.lift F.facet fun _ _ h ↦ h.apply_eq_of_apply_eq F.facet_next) F.circleFacet

@[simp] theorem componentFacet_inl_mk (l : F.Letter) :
    F.componentFacet (.inl (Quotient.mk _ l)) = F.facet l := (rfl)

@[simp] theorem componentFacet_inr (c : F.CircleLetter) :
    F.componentFacet (.inr c) = F.circleFacet c := (rfl)

/-- The **Euler characteristic** `2 - 2g - b` of a facet of genus `g` with `b` boundary
components. -/
noncomputable def eulerChar (f : F.Facet) : ℤ :=
  2 - 2 * F.genus f - Nat.card {c : F.Component // F.componentFacet c = f}

theorem eulerChar_def (f : F.Facet) :
    F.eulerChar f = 2 - 2 * F.genus f - Nat.card {c : F.Component // F.componentFacet c = f} :=
  (rfl)

end FoamIncidence

/-- An **unlabelled prefoam with boundary** the closed web `W`: an incidence record whose interior
vertices have tetrahedral links. -/
structure FoamWithBoundary (W : ClosedWeb.{u}) extends FoamIncidence W where
  /-- The link of each interior vertex is the tetrahedral web or its mirror image. -/
  isTetrahedral_link : ∀ v, (toFoamIncidence.link v).IsTetrahedral

/-- A **closed prefoam**: a prefoam bounding the empty web. -/
abbrev ClosedFoam := FoamWithBoundary ClosedWeb.empty.{u}

namespace FoamWithBoundary

variable {W : ClosedWeb.{u}} (F : FoamWithBoundary W)

/-- An interior vertex has four seam ends. -/
theorem card_seamEnd (v : F.Vertex) : Nat.card (F.SeamEnd v) = 4 := by
  rcases (ClosedWeb.isTetrahedral_def _).1 (F.isTetrahedral_link v) with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ <;>
    exact (Nat.card_congr f.vertex).trans (by simp)

/-- An interior vertex has six corners. -/
theorem card_corner (v : F.Vertex) : Nat.card (F.Corner v) = 6 := by
  rcases (ClosedWeb.isTetrahedral_def _).1 (F.isTetrahedral_link v) with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ <;>
    exact (Nat.card_congr f.edge).trans (by simp)

/-! ### Nilvalent prefoams -/

/-- The oriented **nilvalent** prefoam with facets `Facet` of the given genera, bounding the
circles of a web `W` without vertices: it has no seams and no singular vertices, and the circle
`c` of `W` bounds the facet `circleFacet c`. -/
abbrev nilvalent (W : ClosedWeb.{u}) [IsEmpty W.Vertex] (Facet : Type u) [Finite Facet]
    (genus : Facet → ℕ) (circleFacet : W.Circle → Facet) : FoamWithBoundary W where
  Vertex := PEmpty
  Seam := PEmpty
  SeamCircle := PEmpty
  Facet := Facet
  genus := genus
  endpoint d := isEmptyElim d.1
  boundarySeam x := isEmptyElim x
  endpoint_boundarySeam x := isEmptyElim x
  eq_of_endpoint_eq_inl d := isEmptyElim d.1
  next := Equiv.refl _
  source_next l := isEmptyElim l
  next_inr e := isEmptyElim e
  next_symm_inr e := isEmptyElim e
  facet l := isEmptyElim l
  facet_next l := isEmptyElim l
  circleFacet := Sum.elim (fun p ↦ isEmptyElim p.1) circleFacet
  isTetrahedral_link v := isEmptyElim v

section Nilvalent

variable (W : ClosedWeb.{u}) [IsEmpty W.Vertex] (Facet : Type u) [Finite Facet]
  (genus : Facet → ℕ) (circleFacet : W.Circle → Facet)

/-- A facet of a nilvalent prefoam has as boundary components the circles of `W` it bounds. -/
theorem eulerChar_nilvalent (f : Facet) :
    (nilvalent W Facet genus circleFacet).eulerChar f =
      2 - 2 * genus f - Nat.card {c : W.Circle // circleFacet c = f} := by
  rw [FoamIncidence.eulerChar_def, Nat.card_congr Equiv.subtypeSum, Nat.card_sum,
    Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  simp only [Nat.card_of_isEmpty, zero_add, FoamIncidence.componentFacet, Sum.elim_inr]

end Nilvalent

/-- The **sphere**: a closed prefoam with a single facet, of genus zero. -/
abbrev sphere : ClosedFoam.{u} := nilvalent _ PUnit (fun _ ↦ 0) isEmptyElim

/-- The **disk** bounding a single circle. -/
abbrev disk : FoamWithBoundary ClosedWeb.circle.{u} := nilvalent _ PUnit (fun _ ↦ 0) fun _ ↦ .unit

/-- The **annulus**: a single facet of genus zero bounding two circles. -/
abbrev annulus : FoamWithBoundary (ClosedWeb.circles (ULift.{u} (Fin 2))) :=
  nilvalent _ PUnit (fun _ ↦ 0) fun _ ↦ .unit

/-- The sphere has no boundary. -/
instance : IsEmpty sphere.{u}.Component := inferInstanceAs (IsEmpty (Quotient _ ⊕ _))

/-- The sphere has Euler characteristic two. -/
theorem eulerChar_sphere (f : sphere.{u}.Facet) : sphere.eulerChar f = 2 := by
  rw [eulerChar_nilvalent]
  simp

/-- The disk has one boundary circle. -/
theorem card_component_disk : Nat.card disk.{u}.Component = 1 := by
  simp

/-- The disk has Euler characteristic one. -/
theorem eulerChar_disk (f : disk.{u}.Facet) : disk.eulerChar f = 1 := by
  rw [eulerChar_nilvalent]
  simp

/-- The annulus has two boundary components, both bounding its single facet. -/
theorem card_component_annulus : Nat.card annulus.{u}.Component = 2 := by
  simp [Nat.card_sum]

/-- The annulus has Euler characteristic zero. -/
theorem eulerChar_annulus (f : annulus.{u}.Facet) : annulus.eulerChar f = 0 := by
  rw [eulerChar_nilvalent]
  simp

/-! ### The theta foam -/

/-- The **theta foam**: three disks glued along their boundary circles to a single circular seam.
The disk in slot `k` is bounded by the sheet of the seam in slot `k`. -/
abbrev theta : ClosedFoam.{u} where
  Vertex := PEmpty
  Seam := PEmpty
  SeamCircle := PUnit
  Facet := ULift (Fin 3)
  genus _ := 0
  endpoint d := isEmptyElim d.1
  boundarySeam x := isEmptyElim x
  endpoint_boundarySeam x := isEmptyElim x
  eq_of_endpoint_eq_inl d := isEmptyElim d.1
  next := Equiv.refl _
  source_next l := isEmptyElim l
  next_inr e := isEmptyElim e
  next_symm_inr e := isEmptyElim e
  facet l := isEmptyElim l
  facet_next l := isEmptyElim l
  circleFacet := Sum.elim (fun p ↦ ⟨p.2⟩) isEmptyElim
  isTetrahedral_link v := isEmptyElim v

/-- Each facet of the theta foam has a single boundary component, the sheet of the circular seam
in its slot. -/
theorem card_component_facet_theta (f : theta.{u}.Facet) :
    Nat.card {c : theta.Component // theta.componentFacet c = f} = 1 := by
  refine Nat.card_eq_one_iff_exists.2 ⟨⟨.inr (.inl (.unit, f.down)), rfl⟩, ?_⟩
  rintro ⟨c, hc⟩
  cases c with
  | inl q => exact (IsEmpty.false q).elim
  | inr c =>
    rcases c with ⟨⟨⟩, k⟩ | c
    · rw [FoamIncidence.componentFacet_inr] at hc
      simp only [Sum.elim_inl] at hc
      subst hc
      rfl
    · exact (IsEmpty.false c).elim

/-- Each facet of the theta foam is a disk, of Euler characteristic one. -/
theorem eulerChar_theta (f : theta.{u}.Facet) : theta.eulerChar f = 1 := by
  rw [FoamIncidence.eulerChar_def, card_component_facet_theta]
  simp

end FoamWithBoundary

/-! ### The cone on a web -/

namespace FoamIncidence

variable (W : ClosedWeb.{u})

/-- The slot `k` at a vertex `x` of a web has the orientation of the odd end exactly when the
sheet in slot `k` is thick. -/
theorem ends_snd_eq_sheetSign_xor (x : W.Vertex) (k : Fin 3) :
    (W.ends (x, k)).2 = (sheetSign k ^^ (W.ends (x, 0)).2) := by
  fin_cases k <;> simp

/-- The ends of the seams of the cone on `W`: the seam over a vertex `x` of `W` ends at `x` in the
direction prescribed at a boundary vertex, and at the cone point in the other direction. -/
def coneEndpoint (d : W.Vertex × Bool) : W.Vertex ⊕ PUnit.{u + 1} :=
  if d.2 = (W.ends (d.1, 0)).2 then .inl d.1 else .inr .unit

/-- The seam over a vertex `x` ends at `x` in the direction prescribed at a boundary vertex, and
no other seam end lies at `x`. -/
theorem coneEndpoint_eq_inl_iff (d : W.Vertex × Bool) (x : W.Vertex) :
    coneEndpoint W d = .inl x ↔ d = (x, (W.ends (x, 0)).2) := by
  rcases d with ⟨y, b⟩
  unfold coneEndpoint
  split_ifs with hb
  · simp only [Sum.inl.injEq, Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨h, h ▸ hb⟩, fun h ↦ h.1⟩
  · simp only [false_iff, Prod.mk.injEq, not_and]
    rintro rfl
    exact hb

/-- The other end of the seam over a vertex `x` is the cone point. -/
theorem coneEndpoint_eq_inr_iff (d : W.Vertex × Bool) :
    coneEndpoint W d = .inr .unit ↔ d.2 = !(W.ends (d.1, 0)).2 := by
  rcases d with ⟨y, b⟩
  unfold coneEndpoint
  dsimp only
  split_ifs with hb
  · subst hb
    simp only [false_iff]
    cases (W.ends (y, 0)).2 <;> decide
  · simp only [true_iff]
    cases b <;> cases h : (W.ends (y, 0)).2 <;> simp_all

/-- The sheet in slot `k` of the seam over `x` ends at the cone point exactly when the edge in
slot `k` at `x` ends at `x`. -/
theorem coneEndpoint_sheetSign (x : W.Vertex) (k : Fin 3) :
    coneEndpoint W (x, sheetSign k) = bif (W.ends (x, k)).2 then .inr .unit else .inl x := by
  rw [coneEndpoint, ends_snd_eq_sheetSign_xor W x k]
  cases sheetSign k <;> cases (W.ends (x, 0)).2 <;> rfl

theorem coneEndpoint_not_sheetSign (x : W.Vertex) (k : Fin 3) :
    coneEndpoint W (x, !sheetSign k) = bif (W.ends (x, k)).2 then .inl x else .inr .unit := by
  rw [coneEndpoint, ends_snd_eq_sheetSign_xor W x k]
  cases sheetSign k <;> cases (W.ends (x, 0)).2 <;> rfl

/-- The boundary words of the cone on `W`: around the facet over an edge `e`, the edge `e` is
followed by the sheet of the seam over its target, and then by the sheet of the seam over its
source. -/
def coneNext : Equiv.Perm (W.Vertex × Fin 3 ⊕ W.Edge) where
  toFun := Sum.elim
    (fun p ↦ bif (W.ends p).2 then .inl (W.ends.symm ((W.ends p).1, false)) else .inr (W.ends p).1)
    (fun e ↦ .inl (W.ends.symm (e, true)))
  invFun := Sum.elim
    (fun p ↦ bif (W.ends p).2 then .inr (W.ends p).1 else .inl (W.ends.symm ((W.ends p).1, true)))
    (fun e ↦ .inl (W.ends.symm (e, false)))
  left_inv := by
    rintro (p | e)
    · obtain ⟨⟨e, b⟩, rfl⟩ := W.ends.symm.surjective p
      cases b <;> simp
    · simp
  right_inv := by
    rintro (p | e)
    · obtain ⟨⟨e, b⟩, rfl⟩ := W.ends.symm.surjective p
      cases b <;> simp
    · simp

@[simp] theorem coneNext_inl (p : W.Vertex × Fin 3) :
    coneNext W (.inl p) =
      bif (W.ends p).2 then .inl (W.ends.symm ((W.ends p).1, false)) else .inr (W.ends p).1 :=
  (rfl)

@[simp] theorem coneNext_inr (e : W.Edge) : coneNext W (.inr e) = .inl (W.ends.symm (e, true)) :=
  (rfl)

@[simp] theorem coneNext_symm_inl (p : W.Vertex × Fin 3) :
    (coneNext W).symm (.inl p) =
      bif (W.ends p).2 then .inr (W.ends p).1 else .inl (W.ends.symm ((W.ends p).1, true)) :=
  (rfl)

@[simp] theorem coneNext_symm_inr (e : W.Edge) :
    (coneNext W).symm (.inr e) = .inl (W.ends.symm (e, false)) :=
  (rfl)

/-- The **cone** on a closed web `W`: one interior vertex, the cone point, joined by a seam to each
vertex of `W`, with one triangular disk facet over each edge of `W` and one disk bounding each
circle of `W`. The link of the cone point is the orientation reversal of `W`
(`TauCeti.FoamIncidence.coneLinkIso`). -/
abbrev cone : FoamIncidence W where
  Vertex := PUnit
  Seam := W.Vertex
  SeamCircle := PEmpty
  Facet := W.Edge ⊕ W.Circle
  genus _ := 0
  endpoint := coneEndpoint W
  boundarySeam := id
  endpoint_boundarySeam x := (coneEndpoint_eq_inl_iff W _ x).2 rfl
  eq_of_endpoint_eq_inl d x := (coneEndpoint_eq_inl_iff W d x).1
  next := coneNext W
  source_next := by
    rintro (⟨x, k⟩ | e)
    · cases hb : (W.ends (x, k)).2
      · simp only [Sum.elim_inl, coneNext_inl, hb, Bool.cond_false, Sum.elim_inr,
          coneEndpoint_sheetSign]
        rw [ClosedWeb.source_def, ClosedWeb.incident_def, ← hb, Prod.mk.eta,
          Equiv.symm_apply_apply]
      · simp only [Sum.elim_inl, coneNext_inl, hb, Bool.cond_true, coneEndpoint_sheetSign,
          coneEndpoint_not_sheetSign, Prod.mk.eta, Equiv.apply_symm_apply, Bool.cond_false]
    · simp only [Sum.elim_inr, coneNext_inr, Sum.elim_inl, coneEndpoint_not_sheetSign,
        Prod.mk.eta, Equiv.apply_symm_apply, Bool.cond_true, ClosedWeb.target_def,
        ClosedWeb.incident_def]
  next_inr e := by
    rw [coneNext_inr, ClosedWeb.target_def, ClosedWeb.incident_def]
    rfl
  next_symm_inr e := by
    rw [coneNext_symm_inr, ClosedWeb.source_def, ClosedWeb.incident_def]
    rfl
  facet := Sum.elim (fun p ↦ .inl (W.ends p).1) .inl
  facet_next := by
    rintro (p | e)
    · obtain ⟨⟨e, b⟩, rfl⟩ := W.ends.symm.surjective p
      cases b <;> simp
    · simp
  circleFacet := Sum.elim (fun p ↦ isEmptyElim p.1) .inr

theorem cone_endpoint : (cone W).endpoint = coneEndpoint W := (rfl)

/-- The facet over an edge of `W` is a triangle bounded by a single word. -/
theorem card_component_facet_cone_inl (e : W.Edge) :
    Nat.card {c : (cone W).Component // (cone W).componentFacet c = .inl e} = 1 := by
  refine Nat.card_eq_one_iff_exists.2 ⟨⟨.inl (Quotient.mk _ (.inr e)), rfl⟩, ?_⟩
  rintro ⟨c, hc⟩
  cases c with
  | inl q =>
    induction q using Quotient.inductionOn with | h l => ?_
    refine Subtype.ext (congrArg Sum.inl (Quotient.sound ?_))
    rcases l with p | e'
    · obtain ⟨⟨e', b⟩, rfl⟩ := W.ends.symm.surjective p
      rw [componentFacet_inl_mk] at hc
      obtain rfl : e' = e := by simpa using hc
      cases b
      · have hn : coneNext W (.inl (W.ends.symm (e', false))) = .inr e' := by simp
        exact hn ▸ Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
      · exact Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl (coneNext W) (.inr e'))
    · rw [componentFacet_inl_mk] at hc
      obtain rfl : e' = e := by simpa using hc
      exact Equiv.Perm.SameCycle.refl _ _
  | inr c =>
    rcases c with ⟨p, _⟩ | c
    · exact isEmptyElim p
    · rw [componentFacet_inr] at hc
      simp at hc

/-- The disk bounding a circle of `W` has that circle as its only boundary component. -/
theorem card_component_facet_cone_inr (c : W.Circle) :
    Nat.card {c' : (cone W).Component // (cone W).componentFacet c' = .inr c} = 1 := by
  refine Nat.card_eq_one_iff_exists.2 ⟨⟨.inr (.inr c), rfl⟩, ?_⟩
  rintro ⟨c', hc⟩
  cases c' with
  | inl q =>
    induction q using Quotient.inductionOn with | h l => ?_
    rw [componentFacet_inl_mk] at hc
    rcases l with p | e <;> simp at hc
  | inr c' =>
    rcases c' with ⟨p, _⟩ | c'
    · exact isEmptyElim p
    · rw [componentFacet_inr] at hc
      obtain rfl : c' = c := by simpa using hc
      rfl

/-- Every facet of the cone is a disk. -/
theorem eulerChar_cone (f : (cone W).Facet) : (cone W).eulerChar f = 1 := by
  rcases f with e | c
  · rw [eulerChar_def, card_component_facet_cone_inl]
    simp
  · rw [eulerChar_def, card_component_facet_cone_inr]
    simp

/-- The **link of the cone point** of the cone on a web without circles is the orientation
reversal of the web. The seam end over a vertex `x` corresponds to `x`, and the corner of the
facet over an edge `e` to `e`: it runs from the seam over the target of `e` to the seam over its
source. -/
noncomputable def coneLinkIso [IsEmpty W.Circle] : ((cone W).link .unit).Iso W.reverse where
  vertex :=
    { toFun := fun d ↦ d.val.1
      invFun := fun x ↦ ⟨(x, !(W.ends (x, 0)).2), (coneEndpoint_eq_inr_iff W _).2 rfl⟩
      left_inv := by
        rintro ⟨⟨x, b⟩, h⟩
        obtain rfl : b = !(W.ends (x, 0)).2 := (coneEndpoint_eq_inr_iff W _).1 h
        rfl
      right_inv _ := rfl }
  edge :=
    { toFun := fun l ↦ Sum.elim (fun p ↦ (W.ends p).1) id l.val
      invFun := fun e ↦ ⟨.inl (W.ends.symm (e, true)), by
        rw [letterTarget_inl, cone_endpoint, coneEndpoint_sheetSign]
        simp⟩
      left_inv := by
        rintro ⟨p | e, h⟩
        · have hp : (W.ends p).2 = true := by
            rw [letterTarget_inl, cone_endpoint, coneEndpoint_sheetSign] at h
            cases hb : (W.ends p).2
            · simp [hb] at h
            · rfl
          apply Subtype.ext
          simp only [Sum.elim_inl, Sum.inl.injEq]
          rw [← hp, Prod.mk.eta, Equiv.symm_apply_apply]
        · rw [letterTarget_inr] at h
          simp at h
      right_inv _ := by simp }
  circle := Equiv.equivOfIsEmpty _ _
  map_ends := by
    rintro ⟨⟨⟨x, b⟩, h⟩, k⟩
    obtain rfl : b = !(W.ends (x, 0)).2 := (coneEndpoint_eq_inr_iff W _).1 h
    have hk := ends_snd_eq_sheetSign_xor W x k
    rw [ClosedWeb.reverse_ends_apply, link_ends_apply]
    by_cases hs : sheetSign k = !(W.ends (x, 0)).2
    · rw [hs] at hk
      refine Prod.ext ?_ ?_
      · simp only [Equiv.coe_fn_mk]
        rw [coe_linkEnd_fst_of_eq _ _ _ hs]
        rfl
      · simp [hs, hk]
    · have hs' : sheetSign k = (W.ends (x, 0)).2 := by
        cases h1 : sheetSign k <;> cases h2 : (W.ends (x, 0)).2 <;> simp_all
      rw [hs'] at hk
      refine Prod.ext ?_ ?_
      · simp only [Equiv.coe_fn_mk]
        rw [coe_linkEnd_fst_of_ne _ _ _ hs]
        simp [hk]
      · simp [hs', hk]

/-- The seam end over a vertex `x` of `W` corresponds to `x`. -/
@[simp] theorem coneLinkIso_vertex_apply [IsEmpty W.Circle] (d : (cone W).SeamEnd .unit) :
    (coneLinkIso W).vertex d = d.val.1 :=
  (rfl)

@[simp] theorem coe_coneLinkIso_vertex_symm_apply [IsEmpty W.Circle] (x : W.Vertex) :
    ((coneLinkIso W).vertex.symm x : W.Vertex × Bool) = (x, !(W.ends (x, 0)).2) :=
  (rfl)

/-- The corner of the facet over an edge `e` of `W` corresponds to `e`. -/
@[simp] theorem coneLinkIso_edge_apply [IsEmpty W.Circle] (l : (cone W).Corner .unit) :
    (coneLinkIso W).edge l = Sum.elim (fun p ↦ (W.ends p).1) id l.val :=
  (rfl)

@[simp] theorem coe_coneLinkIso_edge_symm_apply [IsEmpty W.Circle] (e : W.Edge) :
    ((coneLinkIso W).edge.symm e : (cone W).Letter) = .inl (W.ends.symm (e, true)) :=
  (rfl)

end FoamIncidence

namespace FoamWithBoundary

/-- The **cone** on a tetrahedral web: the local model of a singular vertex. For instance
`cone _ ClosedWeb.isTetrahedral_tetrahedron` is a foam bounding the tetrahedral web with one
singular vertex. -/
abbrev cone (W : ClosedWeb.{u}) (h : W.IsTetrahedral) : FoamWithBoundary W where
  toFoamIncidence := FoamIncidence.cone W
  isTetrahedral_link _ :=
    have := h.isEmpty_circle
    (FoamIncidence.coneLinkIso W).isTetrahedral_iff.2 h.reverse

end FoamWithBoundary

end TauCeti
