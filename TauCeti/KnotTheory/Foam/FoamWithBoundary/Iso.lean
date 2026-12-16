/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.FoamWithBoundary.Basic

/-!
# Isomorphisms of prefoams with boundary

An isomorphism between two unlabelled prefoams bounding the same closed web `W` is a bijection of
their interior vertices, interval seams, circular seams and facets which preserves all incidence,
orientation and genus data and fixes the boundary `W`: it commutes with the ends of the seams,
with the boundary words of the facets, with the facet of each letter and with the facets bounded
by circular seams and circles of `W`. Every edge, vertex and circle of `W` is sent to itself.

Sheet occurrences keep their slot, so an isomorphism preserves the cyclic order of the sheets
around each seam and the orientation roles of thick and thin sheets.

A prefoam is an incidence record in which every interior vertex has a tetrahedral link. This
property is invariant under isomorphism
(`TauCeti.FoamIncidence.Iso.forall_isTetrahedral_link_iff`), because an isomorphism induces
isomorphisms of the links of corresponding vertices (`TauCeti.FoamIncidence.Iso.linkIso`). So an
isomorphism of prefoams `F G : TauCeti.FoamWithBoundary W` is an isomorphism
`F.Iso G.toFoamIncidence` of their incidence records, and an incidence record isomorphic to a
prefoam is again a prefoam.

## Main definitions

* `TauCeti.FoamIncidence.Iso`: boundary-fixing isomorphisms of prefoam incidence records, with
  identities `TauCeti.FoamIncidence.Iso.refl`, inverses `TauCeti.FoamIncidence.Iso.symm` and
  composition `TauCeti.FoamIncidence.Iso.trans`.
* `TauCeti.FoamIncidence.Iso.letter`, `TauCeti.FoamIncidence.Iso.circleLetter`: the induced
  bijections of letters and of circular boundary components.
* `TauCeti.FoamIncidence.Iso.component`: the induced bijection of boundary components.
* `TauCeti.FoamIncidence.Iso.linkIso`: the induced isomorphism of the links of corresponding
  interior vertices.

## Main results

* `TauCeti.FoamIncidence.Iso.seam_boundarySeam`: an isomorphism sends the seam at each boundary
  vertex to the seam at that vertex.
* `TauCeti.FoamIncidence.Iso.next_eq_permCongr`: an isomorphism conjugates the successor
  permutations of the boundary words.
* `TauCeti.FoamIncidence.Iso.eulerChar_facet`: isomorphisms preserve the Euler characteristic of
  each facet.
* `TauCeti.FoamIncidence.Iso.isTetrahedral_link_iff`,
  `TauCeti.FoamIncidence.Iso.forall_isTetrahedral_link_iff`: isomorphisms preserve tetrahedral
  links, so a record isomorphic to a prefoam is a prefoam.

## References

This follows the isomorphisms of foams of F. Goertz, L. Marino, P. Wedrich, *Monoidal
2-categories from foam evaluation*, arXiv:2602.11120v1, Definitions 2.1 and 3.1, for the
occurrence model of `TauCeti.FoamWithBoundary`.
-/

public section

namespace TauCeti

universe u

namespace FoamIncidence

variable {W : ClosedWeb.{u}} (F G : FoamIncidence W)

/-- An **isomorphism** of incidence records of prefoams bounding the closed web `W`: bijections
of interior vertices, interval seams, circular seams and facets that preserve genus, the ends of
the seams, the boundary words, the facet of each letter and the facets bounded by circular seams
and circles of `W`. Sheet occurrences keep their slots, and the boundary `W` is fixed. -/
@[ext]
structure Iso where
  /-- Transport of interior vertices. -/
  vertex : F.Vertex ≃ G.Vertex
  /-- Transport of interval seams. -/
  seam : F.Seam ≃ G.Seam
  /-- Transport of circular seams. -/
  seamCircle : F.SeamCircle ≃ G.SeamCircle
  /-- Transport of facets. -/
  facet : F.Facet ≃ G.Facet
  /-- Transport preserves the genus of each facet. -/
  genus_facet : ∀ f, G.genus (facet f) = F.genus f
  /-- Transport preserves the ends of the interval seams and fixes the boundary vertices. -/
  map_endpoint : ∀ s b, G.endpoint (seam s, b) = Sum.map id vertex (F.endpoint (s, b))
  /-- Transport preserves the boundary words and fixes the edges of `W`. -/
  map_next : ∀ l : F.Letter,
    G.next (Sum.map (Prod.map seam id) id l) = Sum.map (Prod.map seam id) id (F.next l)
  /-- Transport preserves the facet of each letter. -/
  map_facet : ∀ l : F.Letter, G.facet (Sum.map (Prod.map seam id) id l) = facet (F.facet l)
  /-- Transport preserves the facets bounded by circular seams and fixes the circles of `W`. -/
  map_circleFacet : ∀ c : F.CircleLetter,
    G.circleFacet (Sum.map (Prod.map seamCircle id) id c) = facet (F.circleFacet c)

namespace Iso

attribute [simp] genus_facet

variable {F G} {H : FoamIncidence W}

/-! ### Letters and circular boundary components -/

/-- The bijection of letters induced by an isomorphism: a sheet occurrence keeps its slot, and an
edge of `W` is fixed. -/
def letter (φ : F.Iso G) : F.Letter ≃ G.Letter :=
  Equiv.sumCongr (φ.seam.prodCongr (Equiv.refl _)) (Equiv.refl _)

/-- The bijection of circular boundary components induced by an isomorphism: a sheet occurrence of
a circular seam keeps its slot, and a circle of `W` is fixed. -/
def circleLetter (φ : F.Iso G) : F.CircleLetter ≃ G.CircleLetter :=
  Equiv.sumCongr (φ.seamCircle.prodCongr (Equiv.refl _)) (Equiv.refl _)

@[simp] theorem letter_inl (φ : F.Iso G) (p : F.Seam × Fin 3) :
    φ.letter (.inl p) = .inl (φ.seam p.1, p.2) := (rfl)

@[simp] theorem letter_inr (φ : F.Iso G) (e : W.Edge) : φ.letter (.inr e) = .inr e := (rfl)

@[simp] theorem circleLetter_inl (φ : F.Iso G) (p : F.SeamCircle × Fin 3) :
    φ.circleLetter (.inl p) = .inl (φ.seamCircle p.1, p.2) := (rfl)

@[simp] theorem circleLetter_inr (φ : F.Iso G) (c : W.Circle) :
    φ.circleLetter (.inr c) = .inr c := (rfl)

@[simp] theorem letter_symm_inl (φ : F.Iso G) (p : G.Seam × Fin 3) :
    φ.letter.symm (.inl p) = .inl (φ.seam.symm p.1, p.2) := (rfl)

@[simp] theorem letter_symm_inr (φ : F.Iso G) (e : W.Edge) : φ.letter.symm (.inr e) = .inr e :=
  (rfl)

@[simp] theorem circleLetter_symm_inl (φ : F.Iso G) (p : G.SeamCircle × Fin 3) :
    φ.circleLetter.symm (.inl p) = .inl (φ.seamCircle.symm p.1, p.2) := (rfl)

@[simp] theorem circleLetter_symm_inr (φ : F.Iso G) (c : W.Circle) :
    φ.circleLetter.symm (.inr c) = .inr c := (rfl)

theorem letter_apply (φ : F.Iso G) (l : F.Letter) :
    φ.letter l = Sum.map (Prod.map φ.seam id) id l := by
  rcases l with p | e <;> rfl

theorem circleLetter_apply (φ : F.Iso G) (c : F.CircleLetter) :
    φ.circleLetter c = Sum.map (Prod.map φ.seamCircle id) id c := by
  rcases c with p | c <;> rfl

/-- An isomorphism commutes with the successor of letters in the boundary words. -/
@[simp] theorem next_letter (φ : F.Iso G) (l : F.Letter) :
    G.next (φ.letter l) = φ.letter (F.next l) := by
  rw [letter_apply, letter_apply, φ.map_next]

/-- An isomorphism commutes with the predecessor of letters in the boundary words. -/
@[simp] theorem next_symm_letter (φ : F.Iso G) (l : F.Letter) :
    G.next.symm (φ.letter l) = φ.letter (F.next.symm l) := by
  rw [Equiv.symm_apply_eq, next_letter, Equiv.apply_symm_apply]

/-- An isomorphism conjugates the successor permutations of the boundary words. -/
theorem next_eq_permCongr (φ : F.Iso G) : G.next = φ.letter.permCongr F.next := by
  ext l
  rw [Equiv.permCongr_apply, ← next_letter, Equiv.apply_symm_apply]

/-- An isomorphism preserves the facet of each letter. -/
@[simp] theorem facet_letter (φ : F.Iso G) (l : F.Letter) :
    G.facet (φ.letter l) = φ.facet (F.facet l) := by
  rw [letter_apply, φ.map_facet]

/-- An isomorphism preserves the facet bounded by each circular boundary component. -/
@[simp] theorem circleFacet_circleLetter (φ : F.Iso G) (c : F.CircleLetter) :
    G.circleFacet (φ.circleLetter c) = φ.facet (F.circleFacet c) := by
  rw [circleLetter_apply, φ.map_circleFacet]

/-- An isomorphism fixes the boundary vertices and transports the interior vertices at the ends of
the interval seams. -/
@[simp] theorem endpoint_seam (φ : F.Iso G) (d : F.Seam × Bool) :
    G.endpoint (φ.seam d.1, d.2) = Sum.map id φ.vertex (F.endpoint d) :=
  φ.map_endpoint d.1 d.2

/-- An isomorphism sends the seam at each boundary vertex to the seam at that vertex. -/
@[simp] theorem seam_boundarySeam (φ : F.Iso G) (x : W.Vertex) :
    φ.seam (F.boundarySeam x) = G.boundarySeam x := by
  have h := G.eq_of_endpoint_eq_inl (φ.seam (F.boundarySeam x), (W.ends (x, 0)).2) x (by
    rw [φ.map_endpoint, F.endpoint_boundarySeam, Sum.map_inl, id])
  exact (Prod.ext_iff.1 h).1

/-- An isomorphism transports the point at which each letter begins. -/
@[simp] theorem letterSource_letter (φ : F.Iso G) (l : F.Letter) :
    G.letterSource (φ.letter l) = Sum.map id φ.vertex (F.letterSource l) := by
  rcases l with ⟨s, k⟩ | e
  · rw [letter_inl, letterSource_inl, letterSource_inl, φ.map_endpoint]
  · simp

/-- An isomorphism transports the point at which each letter ends. -/
@[simp] theorem letterTarget_letter (φ : F.Iso G) (l : F.Letter) :
    G.letterTarget (φ.letter l) = Sum.map id φ.vertex (F.letterTarget l) := by
  rcases l with ⟨s, k⟩ | e
  · rw [letter_inl, letterTarget_inl, letterTarget_inl, φ.map_endpoint]
  · simp

/-! ### The groupoid of isomorphisms -/

/-- The identity isomorphism. -/
def refl (F : FoamIncidence W) : F.Iso F where
  vertex := Equiv.refl _
  seam := Equiv.refl _
  seamCircle := Equiv.refl _
  facet := Equiv.refl _
  genus_facet _ := rfl
  map_endpoint _ _ := by simp
  map_next _ := by simp
  map_facet _ := by simp
  map_circleFacet _ := by simp

/-- The inverse isomorphism. -/
def symm (φ : F.Iso G) : G.Iso F where
  vertex := φ.vertex.symm
  seam := φ.seam.symm
  seamCircle := φ.seamCircle.symm
  facet := φ.facet.symm
  genus_facet f := by rw [← φ.genus_facet, Equiv.apply_symm_apply]
  map_endpoint s b := by
    have h := φ.map_endpoint (φ.seam.symm s) b
    rw [Equiv.apply_symm_apply] at h
    rw [h, Sum.map_map, Equiv.symm_comp_self, Function.id_comp, Sum.map_id_id, id]
  map_next l := by
    have hl : ∀ l, Sum.map (Prod.map φ.seam.symm id) id l = φ.letter.symm l := by
      rintro (⟨s, k⟩ | e) <;> simp
    rw [hl, hl, Equiv.eq_symm_apply, ← next_letter, Equiv.apply_symm_apply]
  map_facet l := by
    have hl : Sum.map (Prod.map φ.seam.symm id) id l = φ.letter.symm l := by
      rcases l with ⟨s, k⟩ | e <;> simp
    rw [hl, Equiv.eq_symm_apply, ← facet_letter, Equiv.apply_symm_apply]
  map_circleFacet c := by
    have hc : Sum.map (Prod.map φ.seamCircle.symm id) id c = φ.circleLetter.symm c := by
      rcases c with ⟨s, k⟩ | c <;> simp
    rw [hc, Equiv.eq_symm_apply, ← circleFacet_circleLetter, Equiv.apply_symm_apply]

/-- Composition of isomorphisms. -/
def trans (φ : F.Iso G) (ψ : G.Iso H) : F.Iso H where
  vertex := φ.vertex.trans ψ.vertex
  seam := φ.seam.trans ψ.seam
  seamCircle := φ.seamCircle.trans ψ.seamCircle
  facet := φ.facet.trans ψ.facet
  genus_facet f := by rw [Equiv.trans_apply, ψ.genus_facet, φ.genus_facet]
  map_endpoint s b := by
    rw [Equiv.trans_apply, ψ.map_endpoint, φ.map_endpoint, Sum.map_map, Equiv.coe_trans,
      Function.id_comp]
  map_next l := by
    have hl : ∀ l, Sum.map (Prod.map (φ.seam.trans ψ.seam) id) id l = ψ.letter (φ.letter l) :=
      by rintro (⟨s, k⟩ | e) <;> simp
    rw [hl, hl, next_letter, next_letter]
  map_facet l := by
    have hl : Sum.map (Prod.map (φ.seam.trans ψ.seam) id) id l = ψ.letter (φ.letter l) := by
      rcases l with ⟨s, k⟩ | e <;> simp
    rw [hl, facet_letter, facet_letter, Equiv.trans_apply]
  map_circleFacet c := by
    have hc : Sum.map (Prod.map (φ.seamCircle.trans ψ.seamCircle) id) id c =
        ψ.circleLetter (φ.circleLetter c) := by
      rcases c with ⟨s, k⟩ | c <;> simp
    rw [hc, circleFacet_circleLetter, circleFacet_circleLetter, Equiv.trans_apply]

@[simp] theorem refl_vertex (F : FoamIncidence W) : (refl F).vertex = Equiv.refl _ := (rfl)
@[simp] theorem refl_seam (F : FoamIncidence W) : (refl F).seam = Equiv.refl _ := (rfl)
@[simp] theorem refl_seamCircle (F : FoamIncidence W) :
    (refl F).seamCircle = Equiv.refl _ := (rfl)
@[simp] theorem refl_facet (F : FoamIncidence W) : (refl F).facet = Equiv.refl _ := (rfl)

@[simp] theorem symm_vertex (φ : F.Iso G) : φ.symm.vertex = φ.vertex.symm := (rfl)
@[simp] theorem symm_seam (φ : F.Iso G) : φ.symm.seam = φ.seam.symm := (rfl)
@[simp] theorem symm_seamCircle (φ : F.Iso G) : φ.symm.seamCircle = φ.seamCircle.symm := (rfl)
@[simp] theorem symm_facet (φ : F.Iso G) : φ.symm.facet = φ.facet.symm := (rfl)

@[simp] theorem trans_vertex (φ : F.Iso G) (ψ : G.Iso H) :
    (φ.trans ψ).vertex = φ.vertex.trans ψ.vertex := (rfl)
@[simp] theorem trans_seam (φ : F.Iso G) (ψ : G.Iso H) :
    (φ.trans ψ).seam = φ.seam.trans ψ.seam := (rfl)
@[simp] theorem trans_seamCircle (φ : F.Iso G) (ψ : G.Iso H) :
    (φ.trans ψ).seamCircle = φ.seamCircle.trans ψ.seamCircle := (rfl)
@[simp] theorem trans_facet (φ : F.Iso G) (ψ : G.Iso H) :
    (φ.trans ψ).facet = φ.facet.trans ψ.facet := (rfl)

@[simp] theorem refl_letter (F : FoamIncidence W) : (refl F).letter = Equiv.refl _ := by
  ext l
  rcases l with ⟨s, k⟩ | e <;> simp

@[simp] theorem symm_letter (φ : F.Iso G) : φ.symm.letter = φ.letter.symm := by
  ext l
  rcases l with ⟨s, k⟩ | e <;> simp

@[simp] theorem trans_letter (φ : F.Iso G) (ψ : G.Iso H) :
    (φ.trans ψ).letter = φ.letter.trans ψ.letter := by
  ext l
  rcases l with ⟨s, k⟩ | e <;> simp

@[simp] theorem refl_circleLetter (F : FoamIncidence W) :
    (refl F).circleLetter = Equiv.refl _ := by
  ext c
  rcases c with ⟨s, k⟩ | c <;> simp

@[simp] theorem symm_circleLetter (φ : F.Iso G) : φ.symm.circleLetter = φ.circleLetter.symm := by
  ext c
  rcases c with ⟨s, k⟩ | c <;> simp

@[simp] theorem trans_circleLetter (φ : F.Iso G) (ψ : G.Iso H) :
    (φ.trans ψ).circleLetter = φ.circleLetter.trans ψ.circleLetter := by
  ext c
  rcases c with ⟨s, k⟩ | c <;> simp

@[simp] theorem symm_symm (φ : F.Iso G) : φ.symm.symm = φ := by
  ext <;> rfl

@[simp] theorem refl_symm (F : FoamIncidence W) : (refl F).symm = refl F := by
  ext <;> rfl

/-- Inversion reverses the order of composition. -/
@[simp] theorem symm_trans (φ : F.Iso G) (ψ : G.Iso H) :
    (φ.trans ψ).symm = ψ.symm.trans φ.symm := by
  ext <;> rfl

@[simp] theorem refl_trans (φ : F.Iso G) : (refl F).trans φ = φ := by
  ext <;> rfl

@[simp] theorem trans_refl (φ : F.Iso G) : φ.trans (refl G) = φ := by
  ext <;> rfl

@[simp] theorem symm_trans_self (φ : F.Iso G) : φ.symm.trans φ = refl G := by
  ext <;> simp

@[simp] theorem self_trans_symm (φ : F.Iso G) : φ.trans φ.symm = refl F := by
  ext <;> simp

/-- Composition of isomorphisms is associative. -/
theorem trans_assoc {K : FoamIncidence W} (φ : F.Iso G) (ψ : G.Iso H) (χ : H.Iso K) :
    (φ.trans ψ).trans χ = φ.trans (ψ.trans χ) := by
  ext <;> rfl

/-! ### Boundary components and Euler characteristic -/

/-- An isomorphism carries the cycles of the boundary words to cycles of the boundary words. -/
@[simp] theorem sameCycle_next_letter_iff (φ : F.Iso G) {l l' : F.Letter} :
    G.next.SameCycle (φ.letter l) (φ.letter l') ↔ F.next.SameCycle l l' := by
  rw [φ.next_eq_permCongr, Equiv.Perm.sameCycle_permCongr]

/-- The bijection of boundary components induced by an isomorphism: cyclic words go to the cyclic
words of the transported letters, and circular components to the transported circular
components. -/
def component (φ : F.Iso G) : F.Component ≃ G.Component :=
  Equiv.sumCongr (Equiv.sameCycleQuotientCongr φ.letter φ.next_eq_permCongr) φ.circleLetter

@[simp] theorem component_inl_mk (φ : F.Iso G) (l : F.Letter) :
    φ.component (.inl (Quotient.mk _ l)) = .inl (Quotient.mk _ (φ.letter l)) :=
  congrArg Sum.inl (Equiv.sameCycleQuotientCongr_mk _ _ _)

@[simp] theorem component_inr (φ : F.Iso G) (c : F.CircleLetter) :
    φ.component (.inr c) = .inr (φ.circleLetter c) := (rfl)

@[simp] theorem refl_component (F : FoamIncidence W) : (refl F).component = Equiv.refl _ := by
  ext (q | c)
  · induction q using Quotient.inductionOn with
    | h l => simp
  · simp

@[simp] theorem symm_component (φ : F.Iso G) : φ.symm.component = φ.component.symm := by
  rw [Equiv.eq_symm_iff_trans_eq_refl]
  ext (q | c)
  · induction q using Quotient.inductionOn with
    | h l => simp
  · simp

@[simp] theorem trans_component (φ : F.Iso G) (ψ : G.Iso H) :
    (φ.trans ψ).component = φ.component.trans ψ.component := by
  ext (q | c)
  · induction q using Quotient.inductionOn with
    | h l => simp
  · simp

/-- An isomorphism preserves the facet bounded by each boundary component. -/
@[simp] theorem componentFacet_component (φ : F.Iso G) (c : F.Component) :
    G.componentFacet (φ.component c) = φ.facet (F.componentFacet c) := by
  rcases c with q | c
  · induction q using Quotient.inductionOn with
    | h l => simp
  · simp

/-- An isomorphism preserves the number of boundary components of each facet. -/
@[simp] theorem card_component_facet (φ : F.Iso G) (f : F.Facet) :
    Nat.card {c : G.Component // G.componentFacet c = φ.facet f} =
      Nat.card {c : F.Component // F.componentFacet c = f} :=
  (Nat.card_congr <| φ.component.subtypeEquiv fun c ↦ by
    rw [componentFacet_component, φ.facet.injective.eq_iff]).symm

/-- An isomorphism preserves the Euler characteristic of each facet. -/
@[simp] theorem eulerChar_facet (φ : F.Iso G) (f : F.Facet) :
    G.eulerChar (φ.facet f) = F.eulerChar f := by
  rw [eulerChar_def, eulerChar_def, φ.genus_facet, φ.card_component_facet]

/-! ### Links of interior vertices -/

/-- The bijection of seam ends at corresponding interior vertices induced by an isomorphism. -/
def seamEnd (φ : F.Iso G) (v : F.Vertex) : F.SeamEnd v ≃ G.SeamEnd (φ.vertex v) :=
  (φ.seam.prodCongr (Equiv.refl Bool)).subtypeEquiv fun ⟨s, b⟩ ↦ by
    simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id, φ.map_endpoint]
    cases F.endpoint (s, b) <;> simp

/-- The bijection of corners at corresponding interior vertices induced by an isomorphism. -/
def corner (φ : F.Iso G) (v : F.Vertex) : F.Corner v ≃ G.Corner (φ.vertex v) :=
  φ.letter.subtypeEquiv fun l ↦ by
    rw [letterTarget_letter]
    cases F.letterTarget l <;> simp

@[simp] theorem coe_seamEnd (φ : F.Iso G) (v : F.Vertex) (d : F.SeamEnd v) :
    (φ.seamEnd v d : G.Seam × Bool) = (φ.seam d.val.1, d.val.2) := (rfl)

@[simp] theorem coe_corner (φ : F.Iso G) (v : F.Vertex) (c : F.Corner v) :
    (φ.corner v c : G.Letter) = φ.letter c := (rfl)

/-- An isomorphism transports the ends of the link of an interior vertex. -/
theorem linkEnd_seamEnd (φ : F.Iso G) (v : F.Vertex) (x : F.SeamEnd v × Fin 3) :
    G.linkEnd (φ.vertex v) (φ.seamEnd v x.1, x.2) =
      (φ.corner v (F.linkEnd v x).1, (F.linkEnd v x).2) := by
  refine Prod.ext (Subtype.ext ?_) (by simp)
  dsimp only
  rw [coe_corner]
  by_cases h : sheetSign x.2 = x.1.val.2
  · rw [coe_linkEnd_fst_of_eq _ _ _ h, coe_linkEnd_fst_of_eq G _ (φ.seamEnd v x.1, x.2) h,
      letter_inl, coe_seamEnd]
  · rw [coe_linkEnd_fst_of_ne _ _ _ h, coe_linkEnd_fst_of_ne G _ (φ.seamEnd v x.1, x.2) h,
      ← next_symm_letter, letter_inl, coe_seamEnd]

/-- The isomorphism of the links of corresponding interior vertices induced by an isomorphism of
prefoam incidence records. -/
noncomputable def linkIso (φ : F.Iso G) (v : F.Vertex) :
    (F.link v).Iso (G.link (φ.vertex v)) where
  vertex := φ.seamEnd v
  edge := φ.corner v
  circle := Equiv.refl _
  map_ends x := by
    rw [link_ends_apply, link_ends_apply]
    exact φ.linkEnd_seamEnd v x

@[simp] theorem linkIso_vertex (φ : F.Iso G) (v : F.Vertex) :
    (φ.linkIso v).vertex = φ.seamEnd v := (rfl)

@[simp] theorem linkIso_edge (φ : F.Iso G) (v : F.Vertex) :
    (φ.linkIso v).edge = φ.corner v := (rfl)

/-- An isomorphism preserves tetrahedral links of interior vertices. -/
@[simp] theorem isTetrahedral_link_iff (φ : F.Iso G) (v : F.Vertex) :
    (G.link (φ.vertex v)).IsTetrahedral ↔ (F.link v).IsTetrahedral :=
  (φ.linkIso v).isTetrahedral_iff.symm

/-- Being a prefoam is invariant under isomorphism of incidence records: all interior vertices of
`F` have tetrahedral links exactly when all interior vertices of `G` do. -/
theorem forall_isTetrahedral_link_iff (φ : F.Iso G) :
    (∀ v, (F.link v).IsTetrahedral) ↔ ∀ v, (G.link v).IsTetrahedral := by
  rw [← φ.vertex.forall_congr_right]
  simp only [φ.isTetrahedral_link_iff]

end Iso

end FoamIncidence

end TauCeti
