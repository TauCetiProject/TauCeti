/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.FoamWithBoundary.Iso
public import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Disjoint union of prefoams with boundary

The disjoint union of a prefoam bounding a closed web `W` and a prefoam bounding a closed web `V`
is a prefoam bounding the disjoint union `W.sum V` of the webs. Its interior vertices, interval
seams, circular seams and facets are the disjoint unions of those of the two prefoams, and every
incidence takes place inside one of the two summands: the boundary words of the union are those of
the summands, so no facet of one summand meets a facet of the other. Placing two foams side by side
in this way is the monoidal product of foams.

The letters, circular boundary components and boundary components of the disjoint union are
identified with those of the two summands (`TauCeti.FoamIncidence.letterSum`,
`TauCeti.FoamIncidence.circleLetterSum`, `TauCeti.FoamIncidence.componentSum`), and the link of an
interior vertex of a summand is unchanged in the disjoint union
(`TauCeti.FoamIncidence.linkSumInl`, `TauCeti.FoamIncidence.linkSumInr`). Hence facets keep their
Euler characteristic, and the disjoint union of two prefoams is again a prefoam.

## Main definitions

* `TauCeti.FoamIncidence.sum`, `TauCeti.FoamWithBoundary.sum`: disjoint union of incidence records
  and of prefoams.
* `TauCeti.FoamIncidence.letterSum`, `TauCeti.FoamIncidence.circleLetterSum`,
  `TauCeti.FoamIncidence.componentSum`: the letters, circular boundary components and boundary
  components of a disjoint union.
* `TauCeti.FoamIncidence.linkSumInl`, `TauCeti.FoamIncidence.linkSumInr`: the link of an interior
  vertex of a summand is isomorphic to its link in the disjoint union.
* `TauCeti.FoamIncidence.Iso.sum`: disjoint union of isomorphisms.

## Main results

* `TauCeti.FoamIncidence.eulerChar_sum_inl`, `TauCeti.FoamIncidence.eulerChar_sum_inr`: a facet of
  a summand keeps its Euler characteristic.
* `TauCeti.FoamIncidence.forall_isTetrahedral_link_sum_iff`: a disjoint union of incidence records
  has tetrahedral links exactly when both summands do.
* `TauCeti.FoamIncidence.Iso.refl_sum`, `TauCeti.FoamIncidence.Iso.trans_sum`,
  `TauCeti.FoamIncidence.Iso.symm_sum`: disjoint union is functorial on isomorphisms.
* `TauCeti.FoamWithBoundary.eulerChar_disk_sum_disk`: the disjoint union of two disks bounds two
  circles with two facets, each of Euler characteristic one; the facets are not joined.

## References

This is the disjoint union of foams of F. Goertz, L. Marino, P. Wedrich, *Monoidal 2-categories
from foam evaluation*, arXiv:2602.11120v1, Definition 3.9 and Proposition 3.10, for the occurrence
model of `TauCeti.FoamWithBoundary`.
-/

public section

namespace TauCeti

universe u v

namespace FoamIncidence

variable {W : ClosedWeb.{u}} {V : ClosedWeb.{v}} (F : FoamIncidence W) (G : FoamIncidence V)

/-! ### Letters and seam ends of the disjoint union -/

/-- The letters of the disjoint union of two incidence records are the letters of the two
summands: sheet occurrences of the seams of either summand and edges of either web. -/
def letterSum : F.Letter ⊕ G.Letter ≃ (F.Seam ⊕ G.Seam) × Fin 3 ⊕ (W.Edge ⊕ V.Edge) :=
  (Equiv.sumSumSumComm _ _ _ _).trans
    (Equiv.sumCongr (Equiv.sumProdDistrib _ _ _).symm (Equiv.refl _))

/-- The circular boundary components of the disjoint union of two incidence records are those of
the two summands. -/
def circleLetterSum :
    F.CircleLetter ⊕ G.CircleLetter ≃
      (F.SeamCircle ⊕ G.SeamCircle) × Fin 3 ⊕ (W.Circle ⊕ V.Circle) :=
  (Equiv.sumSumSumComm _ _ _ _).trans
    (Equiv.sumCongr (Equiv.sumProdDistrib _ _ _).symm (Equiv.refl _))

@[simp] theorem letterSum_inl_inl (p : F.Seam × Fin 3) :
    letterSum F G (.inl (.inl p)) = .inl (.inl p.1, p.2) := (rfl)

@[simp] theorem letterSum_inl_inr (e : W.Edge) : letterSum F G (.inl (.inr e)) = .inr (.inl e) :=
  (rfl)

@[simp] theorem letterSum_inr_inl (p : G.Seam × Fin 3) :
    letterSum F G (.inr (.inl p)) = .inl (.inr p.1, p.2) := (rfl)

@[simp] theorem letterSum_inr_inr (e : V.Edge) : letterSum F G (.inr (.inr e)) = .inr (.inr e) :=
  (rfl)

@[simp] theorem circleLetterSum_inl_inl (p : F.SeamCircle × Fin 3) :
    circleLetterSum F G (.inl (.inl p)) = .inl (.inl p.1, p.2) := (rfl)

@[simp] theorem circleLetterSum_inl_inr (c : W.Circle) :
    circleLetterSum F G (.inl (.inr c)) = .inr (.inl c) := (rfl)

@[simp] theorem circleLetterSum_inr_inl (p : G.SeamCircle × Fin 3) :
    circleLetterSum F G (.inr (.inl p)) = .inl (.inr p.1, p.2) := (rfl)

@[simp] theorem circleLetterSum_inr_inr (c : V.Circle) :
    circleLetterSum F G (.inr (.inr c)) = .inr (.inr c) := (rfl)

/-- The ends of the seams of a disjoint union: each seam ends where it ends in its summand. -/
def sumEndpoint (d : (F.Seam ⊕ G.Seam) × Bool) :
    (W.Vertex ⊕ V.Vertex) ⊕ (F.Vertex ⊕ G.Vertex) :=
  Sum.elim (fun s ↦ Sum.map Sum.inl Sum.inl (F.endpoint (s, d.2)))
    (fun s ↦ Sum.map Sum.inr Sum.inr (G.endpoint (s, d.2))) d.1

@[simp] theorem sumEndpoint_inl (s : F.Seam) (b : Bool) :
    sumEndpoint F G (.inl s, b) = Sum.map Sum.inl Sum.inl (F.endpoint (s, b)) := (rfl)

@[simp] theorem sumEndpoint_inr (s : G.Seam) (b : Bool) :
    sumEndpoint F G (.inr s, b) = Sum.map Sum.inr Sum.inr (G.endpoint (s, b)) := (rfl)

/-! ### The disjoint union of incidence records -/

/-- The **disjoint union** of an incidence record bounding `W` and one bounding `V`: an incidence
record bounding `W.sum V`. Its vertices, seams and facets are those of the two summands, and every
incidence and every boundary word lies inside one summand. -/
abbrev sum : FoamIncidence (W.sum V) where
  Vertex := F.Vertex ⊕ G.Vertex
  Seam := F.Seam ⊕ G.Seam
  SeamCircle := F.SeamCircle ⊕ G.SeamCircle
  Facet := F.Facet ⊕ G.Facet
  genus := Sum.elim F.genus G.genus
  endpoint := sumEndpoint F G
  boundarySeam := Sum.map F.boundarySeam G.boundarySeam
  endpoint_boundarySeam x := by
    rcases x with x | x
    · simp [F.endpoint_boundarySeam]
    · simp [G.endpoint_boundarySeam]
  eq_of_endpoint_eq_inl d x h := by
    rcases d with ⟨s | s, b⟩ <;> rcases x with x | x
    · have h' : F.endpoint (s, b) = .inl x :=
        Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩ h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (F.eq_of_endpoint_eq_inl _ _ h')
      rfl
    · rcases hd : F.endpoint (s, b) with y | y <;> simp [hd] at h
    · rcases hd : G.endpoint (s, b) with y | y <;> simp [hd] at h
    · have h' : G.endpoint (s, b) = .inl x :=
        Sum.map_injective.2 ⟨Sum.inr_injective, Sum.inr_injective⟩ h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (G.eq_of_endpoint_eq_inl _ _ h')
      rfl
  next := (letterSum F G).permCongr (Equiv.sumCongr F.next G.next)
  source_next l := by
    obtain ⟨(l | l), rfl⟩ := (letterSum F G).surjective l
    · have hs : ∀ l : F.Letter, Sum.elim (fun p ↦ sumEndpoint F G (p.1, !sheetSign p.2))
          (fun e ↦ .inl ((W.sum V).source e)) (letterSum F G (.inl l)) =
            Sum.map Sum.inl Sum.inl (F.letterSource l) := by
        rintro (⟨s, k⟩ | e) <;> simp
      have ht : ∀ l : F.Letter, Sum.elim (fun p ↦ sumEndpoint F G (p.1, sheetSign p.2))
          (fun e ↦ .inl ((W.sum V).target e)) (letterSum F G (.inl l)) =
            Sum.map Sum.inl Sum.inl (F.letterTarget l) := by
        rintro (⟨s, k⟩ | e) <;> simp
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]
      exact (hs _).trans ((congrArg _ (F.letterSource_next l)).trans (ht l).symm)
    · have hs : ∀ l : G.Letter, Sum.elim (fun p ↦ sumEndpoint F G (p.1, !sheetSign p.2))
          (fun e ↦ .inl ((W.sum V).source e)) (letterSum F G (.inr l)) =
            Sum.map Sum.inr Sum.inr (G.letterSource l) := by
        rintro (⟨s, k⟩ | e) <;> simp
      have ht : ∀ l : G.Letter, Sum.elim (fun p ↦ sumEndpoint F G (p.1, sheetSign p.2))
          (fun e ↦ .inl ((W.sum V).target e)) (letterSum F G (.inr l)) =
            Sum.map Sum.inr Sum.inr (G.letterTarget l) := by
        rintro (⟨s, k⟩ | e) <;> simp
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]
      exact (hs _).trans ((congrArg _ (G.letterSource_next l)).trans (ht l).symm)
  next_inr e := by
    rcases e with e | e
    · rw [Equiv.permCongr_apply, ← letterSum_inl_inr, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
        Sum.map_inl, F.next_inr, letterSum_inl_inl]
      simp [ClosedWeb.target_def, ClosedWeb.incident_def]
    · rw [Equiv.permCongr_apply, ← letterSum_inr_inr, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
        Sum.map_inr, G.next_inr, letterSum_inr_inl]
      simp [ClosedWeb.target_def, ClosedWeb.incident_def]
  next_symm_inr e := by
    rcases e with e | e
    · rw [← letterSum_inl_inr, Equiv.permCongr_def, Equiv.symm_trans_apply, Equiv.symm_trans_apply,
        Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
        Sum.map_inl, F.next_symm_inr, letterSum_inl_inl]
      simp [ClosedWeb.source_def, ClosedWeb.incident_def]
    · rw [← letterSum_inr_inr, Equiv.permCongr_def, Equiv.symm_trans_apply, Equiv.symm_trans_apply,
        Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
        Sum.map_inr, G.next_symm_inr, letterSum_inr_inl]
      simp [ClosedWeb.source_def, ClosedWeb.incident_def]
  facet l := Sum.map F.facet G.facet ((letterSum F G).symm l)
  facet_next l := by
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rcases (letterSum F G).symm l with l | l <;> simp [facet_next]
  circleFacet c := Sum.map F.circleFacet G.circleFacet ((circleLetterSum F G).symm c)

@[simp] theorem genus_sum_inl (f : F.Facet) : (F.sum G).genus (.inl f) = F.genus f := (rfl)

@[simp] theorem genus_sum_inr (f : G.Facet) : (F.sum G).genus (.inr f) = G.genus f := (rfl)

theorem endpoint_sum_inl (s : F.Seam) (b : Bool) :
    (F.sum G).endpoint (.inl s, b) = Sum.map Sum.inl Sum.inl (F.endpoint (s, b)) := (rfl)

theorem endpoint_sum_inr (s : G.Seam) (b : Bool) :
    (F.sum G).endpoint (.inr s, b) = Sum.map Sum.inr Sum.inr (G.endpoint (s, b)) := (rfl)

@[simp] theorem boundarySeam_sum_inl (x : W.Vertex) :
    (F.sum G).boundarySeam (.inl x) = .inl (F.boundarySeam x) := (rfl)

@[simp] theorem boundarySeam_sum_inr (x : V.Vertex) :
    (F.sum G).boundarySeam (.inr x) = .inr (G.boundarySeam x) := (rfl)

/-- The boundary words of a disjoint union are those of the summands. -/
theorem next_sum_letterSum (l : F.Letter ⊕ G.Letter) :
    (F.sum G).next (letterSum F G l) = letterSum F G (Sum.map F.next G.next l) := by
  simp [sum, Equiv.permCongr_apply]

theorem next_symm_sum_letterSum (l : F.Letter ⊕ G.Letter) :
    (F.sum G).next.symm (letterSum F G l) =
      letterSum F G (Sum.map F.next.symm G.next.symm l) := by
  rw [Equiv.symm_apply_eq, next_sum_letterSum, Sum.map_map]
  rcases l with l | l <;> simp

theorem facet_sum_letterSum (l : F.Letter ⊕ G.Letter) :
    (F.sum G).facet (letterSum F G l) = Sum.map F.facet G.facet l := by
  simp [sum]

theorem circleFacet_sum_circleLetterSum (c : F.CircleLetter ⊕ G.CircleLetter) :
    (F.sum G).circleFacet (circleLetterSum F G c) = Sum.map F.circleFacet G.circleFacet c := by
  simp [sum]

/-- A letter of the left summand begins where it begins in that summand. -/
@[simp] theorem letterSource_sum_letterSum_inl (l : F.Letter) :
    (F.sum G).letterSource (letterSum F G (.inl l)) =
      Sum.map Sum.inl Sum.inl (F.letterSource l) := by
  rcases l with ⟨s, k⟩ | e
  · rw [letterSum_inl_inl, letterSource_inl, letterSource_inl]
    rfl
  · rw [letterSum_inl_inr, letterSource_inr, letterSource_inr]
    simp

@[simp] theorem letterSource_sum_letterSum_inr (l : G.Letter) :
    (F.sum G).letterSource (letterSum F G (.inr l)) =
      Sum.map Sum.inr Sum.inr (G.letterSource l) := by
  rcases l with ⟨s, k⟩ | e
  · rw [letterSum_inr_inl, letterSource_inl, letterSource_inl]
    rfl
  · rw [letterSum_inr_inr, letterSource_inr, letterSource_inr]
    simp

/-- A letter of the left summand ends where it ends in that summand. -/
@[simp] theorem letterTarget_sum_letterSum_inl (l : F.Letter) :
    (F.sum G).letterTarget (letterSum F G (.inl l)) =
      Sum.map Sum.inl Sum.inl (F.letterTarget l) := by
  rcases l with ⟨s, k⟩ | e
  · rw [letterSum_inl_inl, letterTarget_inl, letterTarget_inl]
    rfl
  · rw [letterSum_inl_inr, letterTarget_inr, letterTarget_inr]
    simp

@[simp] theorem letterTarget_sum_letterSum_inr (l : G.Letter) :
    (F.sum G).letterTarget (letterSum F G (.inr l)) =
      Sum.map Sum.inr Sum.inr (G.letterTarget l) := by
  rcases l with ⟨s, k⟩ | e
  · rw [letterSum_inr_inl, letterTarget_inl, letterTarget_inl]
    rfl
  · rw [letterSum_inr_inr, letterTarget_inr, letterTarget_inr]
    simp

/-! ### Boundary components and Euler characteristic -/

/-- The boundary components of a disjoint union are those of the two summands: a cyclic word of
the union is a cyclic word of one summand. -/
def componentSum : F.Component ⊕ G.Component ≃ (F.sum G).Component :=
  (Equiv.sumSumSumComm _ _ _ _).trans <| Equiv.sumCongr
    ((Equiv.Perm.sameCycleQuotientSumCongrEquiv F.next G.next).symm.trans
      (Equiv.sameCycleQuotientCongr (letterSum F G) (rfl)))
    (circleLetterSum F G)

@[simp] theorem componentSum_inl_inl_mk (l : F.Letter) :
    componentSum F G (.inl (.inl (Quotient.mk _ l))) =
      .inl (Quotient.mk _ (letterSum F G (.inl l))) := by
  simp [componentSum, Equiv.sumSumSumComm]

@[simp] theorem componentSum_inr_inl_mk (l : G.Letter) :
    componentSum F G (.inr (.inl (Quotient.mk _ l))) =
      .inl (Quotient.mk _ (letterSum F G (.inr l))) := by
  simp [componentSum, Equiv.sumSumSumComm]

@[simp] theorem componentSum_inl_inr (c : F.CircleLetter) :
    componentSum F G (.inl (.inr c)) = .inr (circleLetterSum F G (.inl c)) := (rfl)

@[simp] theorem componentSum_inr_inr (c : G.CircleLetter) :
    componentSum F G (.inr (.inr c)) = .inr (circleLetterSum F G (.inr c)) := (rfl)

/-- Each boundary component of a summand bounds the same facet in the disjoint union. -/
@[simp] theorem componentFacet_componentSum (c : F.Component ⊕ G.Component) :
    (F.sum G).componentFacet (componentSum F G c) =
      Sum.map F.componentFacet G.componentFacet c := by
  rcases c with (q | c) | (q | c)
  · induction q using Quotient.inductionOn with
    | h l => rw [componentSum_inl_inl_mk, componentFacet_inl_mk, facet_sum_letterSum, Sum.map_inl,
      Sum.map_inl, componentFacet_inl_mk]
  · rw [componentSum_inl_inr, componentFacet_inr, circleFacet_sum_circleLetterSum, Sum.map_inl,
      Sum.map_inl, componentFacet_inr]
  · induction q using Quotient.inductionOn with
    | h l => rw [componentSum_inr_inl_mk, componentFacet_inl_mk, facet_sum_letterSum, Sum.map_inr,
      Sum.map_inr, componentFacet_inl_mk]
  · rw [componentSum_inr_inr, componentFacet_inr, circleFacet_sum_circleLetterSum, Sum.map_inr,
      Sum.map_inr, componentFacet_inr]

/-- The boundary components of a facet of the left summand are those it has in that summand. -/
theorem card_component_facet_sum_inl (f : F.Facet) :
    Nat.card {c : (F.sum G).Component // (F.sum G).componentFacet c = .inl f} =
      Nat.card {c : F.Component // F.componentFacet c = f} := by
  rw [← Nat.card_congr ((componentSum F G).subtypeEquiv fun c ↦ by
    rw [componentFacet_componentSum]), Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  simp

/-- The boundary components of a facet of the right summand are those it has in that summand. -/
theorem card_component_facet_sum_inr (f : G.Facet) :
    Nat.card {c : (F.sum G).Component // (F.sum G).componentFacet c = .inr f} =
      Nat.card {c : G.Component // G.componentFacet c = f} := by
  rw [← Nat.card_congr ((componentSum F G).subtypeEquiv fun c ↦ by
    rw [componentFacet_componentSum]), Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  simp

/-- A facet of the left summand keeps its Euler characteristic in the disjoint union. -/
@[simp] theorem eulerChar_sum_inl (f : F.Facet) :
    (F.sum G).eulerChar (.inl f) = F.eulerChar f := by
  rw [eulerChar_def, eulerChar_def, card_component_facet_sum_inl, genus_sum_inl]

/-- A facet of the right summand keeps its Euler characteristic in the disjoint union. -/
@[simp] theorem eulerChar_sum_inr (f : G.Facet) :
    (F.sum G).eulerChar (.inr f) = G.eulerChar f := by
  rw [eulerChar_def, eulerChar_def, card_component_facet_sum_inr, genus_sum_inr]

/-! ### Links of interior vertices -/

/-- The seam ends at an interior vertex of the left summand are its seam ends in the disjoint
union. -/
noncomputable def seamEndSumInl (v : F.Vertex) : F.SeamEnd v ≃ (F.sum G).SeamEnd (.inl v) :=
  Equiv.ofBijective (fun d ↦ ⟨(.inl d.val.1, d.val.2), by simp [d.property]⟩) <| by
    refine ⟨fun d d' h ↦ ?_, ?_⟩
    · simp only [Subtype.mk.injEq, Prod.mk.injEq, Sum.inl.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2)
    · rintro ⟨⟨s | s, b⟩, h⟩
      · exact ⟨⟨(s, b), Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩ h⟩, rfl⟩
      · rcases hd : G.endpoint (s, b) with y | y <;> simp [hd] at h

/-- The seam ends at an interior vertex of the right summand are its seam ends in the disjoint
union. -/
noncomputable def seamEndSumInr (v : G.Vertex) : G.SeamEnd v ≃ (F.sum G).SeamEnd (.inr v) :=
  Equiv.ofBijective (fun d ↦ ⟨(.inr d.val.1, d.val.2), by simp [d.property]⟩) <| by
    refine ⟨fun d d' h ↦ ?_, ?_⟩
    · simp only [Subtype.mk.injEq, Prod.mk.injEq, Sum.inr.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2)
    · rintro ⟨⟨s | s, b⟩, h⟩
      · rcases hd : F.endpoint (s, b) with y | y <;> simp [hd] at h
      · exact ⟨⟨(s, b), Sum.map_injective.2 ⟨Sum.inr_injective, Sum.inr_injective⟩ h⟩, rfl⟩

/-- The corners at an interior vertex of the left summand are its corners in the disjoint
union. -/
noncomputable def cornerSumInl (v : F.Vertex) : F.Corner v ≃ (F.sum G).Corner (.inl v) :=
  Equiv.ofBijective (fun l ↦ ⟨letterSum F G (.inl l.val), by simp [l.property]⟩) <| by
    refine ⟨fun l l' h ↦ Subtype.ext ?_, ?_⟩
    · simpa using congrArg Subtype.val h
    · rintro ⟨l, h⟩
      obtain ⟨l | l, rfl⟩ := (letterSum F G).surjective l
      · rw [letterTarget_sum_letterSum_inl] at h
        exact ⟨⟨l, Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩ h⟩, rfl⟩
      · rw [letterTarget_sum_letterSum_inr] at h
        rcases hd : G.letterTarget l with y | y <;> simp [hd] at h

/-- The corners at an interior vertex of the right summand are its corners in the disjoint
union. -/
noncomputable def cornerSumInr (v : G.Vertex) : G.Corner v ≃ (F.sum G).Corner (.inr v) :=
  Equiv.ofBijective (fun l ↦ ⟨letterSum F G (.inr l.val), by simp [l.property]⟩) <| by
    refine ⟨fun l l' h ↦ Subtype.ext ?_, ?_⟩
    · simpa using congrArg Subtype.val h
    · rintro ⟨l, h⟩
      obtain ⟨l | l, rfl⟩ := (letterSum F G).surjective l
      · rw [letterTarget_sum_letterSum_inl] at h
        rcases hd : F.letterTarget l with y | y <;> simp [hd] at h
      · rw [letterTarget_sum_letterSum_inr] at h
        exact ⟨⟨l, Sum.map_injective.2 ⟨Sum.inr_injective, Sum.inr_injective⟩ h⟩, rfl⟩

@[simp] theorem coe_seamEndSumInl (v : F.Vertex) (d : F.SeamEnd v) :
    (seamEndSumInl F G v d : (F.Seam ⊕ G.Seam) × Bool) = (.inl d.val.1, d.val.2) := (rfl)

@[simp] theorem coe_seamEndSumInr (v : G.Vertex) (d : G.SeamEnd v) :
    (seamEndSumInr F G v d : (F.Seam ⊕ G.Seam) × Bool) = (.inr d.val.1, d.val.2) := (rfl)

@[simp] theorem coe_cornerSumInl (v : F.Vertex) (l : F.Corner v) :
    (cornerSumInl F G v l : (F.sum G).Letter) = letterSum F G (.inl l.val) := (rfl)

@[simp] theorem coe_cornerSumInr (v : G.Vertex) (l : G.Corner v) :
    (cornerSumInr F G v l : (F.sum G).Letter) = letterSum F G (.inr l.val) := (rfl)

/-- The link of an interior vertex of the left summand is its link in the disjoint union. -/
noncomputable def linkSumInl (v : F.Vertex) : (F.link v).Iso ((F.sum G).link (.inl v)) where
  vertex := seamEndSumInl F G v
  edge := cornerSumInl F G v
  circle := Equiv.equivOfIsEmpty _ _
  map_ends := by
    rintro ⟨d, k⟩
    rw [link_ends_apply, link_ends_apply]
    refine Prod.ext (Subtype.ext ?_) (by simp)
    dsimp only
    rw [coe_cornerSumInl]
    by_cases h : sheetSign k = d.val.2
    · rw [coe_linkEnd_fst_of_eq F _ _ h,
        coe_linkEnd_fst_of_eq (F.sum G) _ (seamEndSumInl F G v d, k) h, coe_seamEndSumInl]
      rfl
    · rw [coe_linkEnd_fst_of_ne F _ _ h,
        coe_linkEnd_fst_of_ne (F.sum G) _ (seamEndSumInl F G v d, k) h, coe_seamEndSumInl]
      dsimp only
      rw [← letterSum_inl_inl F G (d.val.1, k), next_symm_sum_letterSum, Sum.map_inl]

/-- The link of an interior vertex of the right summand is its link in the disjoint union. -/
noncomputable def linkSumInr (v : G.Vertex) : (G.link v).Iso ((F.sum G).link (.inr v)) where
  vertex := seamEndSumInr F G v
  edge := cornerSumInr F G v
  circle := Equiv.equivOfIsEmpty _ _
  map_ends := by
    rintro ⟨d, k⟩
    rw [link_ends_apply, link_ends_apply]
    refine Prod.ext (Subtype.ext ?_) (by simp)
    dsimp only
    rw [coe_cornerSumInr]
    by_cases h : sheetSign k = d.val.2
    · rw [coe_linkEnd_fst_of_eq G _ _ h,
        coe_linkEnd_fst_of_eq (F.sum G) _ (seamEndSumInr F G v d, k) h, coe_seamEndSumInr]
      rfl
    · rw [coe_linkEnd_fst_of_ne G _ _ h,
        coe_linkEnd_fst_of_ne (F.sum G) _ (seamEndSumInr F G v d, k) h, coe_seamEndSumInr]
      dsimp only
      rw [← letterSum_inr_inl F G (d.val.1, k), next_symm_sum_letterSum, Sum.map_inr]

/-- A disjoint union has tetrahedral links at all interior vertices exactly when both summands
do. -/
theorem forall_isTetrahedral_link_sum_iff :
    (∀ v, ((F.sum G).link v).IsTetrahedral) ↔
      (∀ v, (F.link v).IsTetrahedral) ∧ ∀ v, (G.link v).IsTetrahedral := by
  rw [Sum.forall]
  exact and_congr (forall_congr' fun v ↦ (linkSumInl F G v).isTetrahedral_iff.symm)
    (forall_congr' fun v ↦ (linkSumInr F G v).isTetrahedral_iff.symm)

/-! ### Disjoint union of isomorphisms -/

namespace Iso

variable {F G} {F' F'' : FoamIncidence W} {G' G'' : FoamIncidence V}

private theorem map_letterSum (φ : F.Iso F') (ψ : G.Iso G') (l : F.Letter ⊕ G.Letter) :
    Sum.map (Prod.map (φ.seam.sumCongr ψ.seam) id) id (letterSum F G l) =
      letterSum F' G' (Sum.map φ.letter ψ.letter l) := by
  rcases l with (⟨s, k⟩ | e) | (⟨s, k⟩ | e) <;> simp

private theorem map_circleLetterSum (φ : F.Iso F') (ψ : G.Iso G')
    (c : F.CircleLetter ⊕ G.CircleLetter) :
    Sum.map (Prod.map (φ.seamCircle.sumCongr ψ.seamCircle) id) id (circleLetterSum F G c) =
      circleLetterSum F' G' (Sum.map φ.circleLetter ψ.circleLetter c) := by
  rcases c with (⟨s, k⟩ | c) | (⟨s, k⟩ | c) <;> simp

/-- The **disjoint union** of two isomorphisms of incidence records. -/
def sum (φ : F.Iso F') (ψ : G.Iso G') : (F.sum G).Iso (F'.sum G') where
  vertex := φ.vertex.sumCongr ψ.vertex
  seam := φ.seam.sumCongr ψ.seam
  seamCircle := φ.seamCircle.sumCongr ψ.seamCircle
  facet := φ.facet.sumCongr ψ.facet
  genus_facet := by rintro (f | f) <;> simp
  map_endpoint := by
    rintro (s | s) b
    · rcases hd : F.endpoint (s, b) with x | x <;> simp [φ.map_endpoint, hd]
    · rcases hd : G.endpoint (s, b) with x | x <;> simp [ψ.map_endpoint, hd]
  map_next l := by
    obtain ⟨l, rfl⟩ := (letterSum F G).surjective l
    rw [map_letterSum, next_sum_letterSum, next_sum_letterSum, map_letterSum]
    rcases l with l | l <;> simp
  map_facet l := by
    obtain ⟨l, rfl⟩ := (letterSum F G).surjective l
    rw [map_letterSum, facet_sum_letterSum, facet_sum_letterSum]
    rcases l with l | l <;> simp
  map_circleFacet c := by
    obtain ⟨c, rfl⟩ := (circleLetterSum F G).surjective c
    rw [map_circleLetterSum, circleFacet_sum_circleLetterSum, circleFacet_sum_circleLetterSum]
    rcases c with c | c <;> simp

@[simp] theorem sum_vertex (φ : F.Iso F') (ψ : G.Iso G') :
    (φ.sum ψ).vertex = φ.vertex.sumCongr ψ.vertex := (rfl)

@[simp] theorem sum_seam (φ : F.Iso F') (ψ : G.Iso G') :
    (φ.sum ψ).seam = φ.seam.sumCongr ψ.seam := (rfl)

@[simp] theorem sum_seamCircle (φ : F.Iso F') (ψ : G.Iso G') :
    (φ.sum ψ).seamCircle = φ.seamCircle.sumCongr ψ.seamCircle := (rfl)

@[simp] theorem sum_facet (φ : F.Iso F') (ψ : G.Iso G') :
    (φ.sum ψ).facet = φ.facet.sumCongr ψ.facet := (rfl)

/-- Disjoint union preserves identities. -/
@[simp] theorem refl_sum : (refl F).sum (refl G) = refl (F.sum G) := by
  ext <;> simp

/-- Disjoint union preserves inverses. -/
@[simp] theorem symm_sum (φ : F.Iso F') (ψ : G.Iso G') : (φ.sum ψ).symm = φ.symm.sum ψ.symm := by
  ext <;> simp

/-- Disjoint union preserves composition. -/
theorem trans_sum (φ : F.Iso F') (φ' : F'.Iso F'') (ψ : G.Iso G') (ψ' : G'.Iso G'') :
    (φ.trans φ').sum (ψ.trans ψ') = (φ.sum ψ).trans (φ'.sum ψ') := by
  ext <;> simp

end Iso

end FoamIncidence

/-! ### Disjoint union of prefoams -/

namespace FoamWithBoundary

variable {W : ClosedWeb.{u}} {V : ClosedWeb.{v}}

/-- The **disjoint union** of a prefoam bounding `W` and a prefoam bounding `V`: a prefoam bounding
`W.sum V`. -/
abbrev sum (F : FoamWithBoundary W) (G : FoamWithBoundary V) : FoamWithBoundary (W.sum V) where
  toFoamIncidence := F.toFoamIncidence.sum G.toFoamIncidence
  isTetrahedral_link :=
    (FoamIncidence.forall_isTetrahedral_link_sum_iff _ _).2
      ⟨F.isTetrahedral_link, G.isTetrahedral_link⟩

/-- The disjoint union of two disks has two facets. -/
theorem card_facet_disk_sum_disk : Nat.card (disk.{u}.sum disk.{v}).Facet = 2 := by
  simp

/-- The disjoint union of two disks, bounding two circles, has two facets of Euler characteristic
one; unlike the annulus, it does not join the two circles by a single facet. -/
theorem eulerChar_disk_sum_disk (f : (disk.{u}.sum disk.{v}).Facet) :
    (disk.sum disk).eulerChar f = 1 := by
  rcases f with f | f
  · exact (FoamIncidence.eulerChar_sum_inl _ _ f).trans (eulerChar_disk f)
  · exact (FoamIncidence.eulerChar_sum_inr _ _ f).trans (eulerChar_disk f)

end FoamWithBoundary

end TauCeti
