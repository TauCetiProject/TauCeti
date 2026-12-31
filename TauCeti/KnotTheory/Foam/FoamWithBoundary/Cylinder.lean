/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.FoamWithBoundary.Iso

/-!
# Cylinders on closed webs

The cylinder from a web `W` to itself bounds `W.sum W.reverse`. Each vertex sweeps out one
interval seam. Each interval edge sweeps out a disk whose boundary alternates between the
two copies of the edge and the sheets at its two ends. Even for a loop these sheets have
different slots. Each vertex-free circle sweeps out an annulus.

`TauCeti.FoamWithBoundary.cylinderComponentEquiv` indexes the boundary components.
`TauCeti.FoamWithBoundary.nonempty_cylinder_iso_iff` recognizes a cylinder up to a unique
boundary-fixing isomorphism without comparing the cyclic words separately.

This constructs the identity representative for gluing unlabelled prefoams, following
F. Goertz, L. Marino, P. Wedrich, *Monoidal 2-categories from foam evaluation*,
arXiv:2602.11120v1, Definition 3.9 and Proposition 3.10, in the occurrence model of
`TauCeti.FoamWithBoundary`. The seam endpoints and boundary successor adapt
`TauCeti.FoamIncidence.coneEndpoint` and `TauCeti.FoamIncidence.coneNext` from
`TauCeti.FoamIncidence.cone`, replacing the cone point with the incoming copy of the web.
-/

public section

namespace TauCeti

universe u

namespace FoamIncidence

variable (W : ClosedWeb.{u})

/-- The end of the seam over a vertex of `W` lies on the outgoing copy at its prescribed
orientation, and on the incoming copy at the opposite orientation. -/
def cylinderEndpoint (d : W.Vertex × Bool) : (W.Vertex ⊕ W.Vertex) ⊕ PEmpty.{u + 1} :=
  .inl (if d.2 = (W.ends (d.1, 0)).2 then .inl d.1 else .inr d.1)

theorem cylinderEndpoint_def (d : W.Vertex × Bool) :
    cylinderEndpoint W d =
      .inl (if d.2 = (W.ends (d.1, 0)).2 then .inl d.1 else .inr d.1) := (rfl)

/-- The sheet in slot `k` ends on the incoming copy of `x` exactly when the edge in that
slot ends at `x`. -/
theorem cylinderEndpoint_sheetSign (x : W.Vertex) (k : Fin 3) :
    cylinderEndpoint W (x, sheetSign k) =
      .inl (bif (W.ends (x, k)).2 then .inr x else .inl x) := by
  rw [cylinderEndpoint, ends_snd_eq_sheetSign_xor W x k]
  cases sheetSign k <;> cases (W.ends (x, 0)).2 <;> rfl

/-- The sheet in slot `k` starts on the outgoing copy of `x` exactly when the edge in that
slot ends at `x`. -/
theorem cylinderEndpoint_not_sheetSign (x : W.Vertex) (k : Fin 3) :
    cylinderEndpoint W (x, !sheetSign k) =
      .inl (bif (W.ends (x, k)).2 then .inl x else .inr x) := by
  rw [cylinderEndpoint, ends_snd_eq_sheetSign_xor W x k]
  cases sheetSign k <;> cases (W.ends (x, 0)).2 <;> rfl

/-- The boundary successor on the cylinder takes an outgoing edge to the sheet at its
target, then to the incoming edge, then to the sheet at the source and back. -/
def cylinderNext : Equiv.Perm (W.Vertex × Fin 3 ⊕ (W.Edge ⊕ W.Edge)) :=
  let e := W.ends.trans ((Equiv.prodComm _ _).trans (Equiv.boolProdEquivSum _))
  (Equiv.sumCongr e ((Equiv.sumComm _ _).trans e.symm)).trans (Equiv.sumComm _ _)

@[simp] theorem cylinderNext_inl (p : W.Vertex × Fin 3) :
    cylinderNext W (.inl p) =
      .inr (if (W.ends p).2 then .inr (W.ends p).1 else .inl (W.ends p).1) := (rfl)

@[simp] theorem cylinderNext_inr_inl (e : W.Edge) :
    cylinderNext W (.inr (.inl e)) = .inl (W.ends.symm (e, true)) := (rfl)

@[simp] theorem cylinderNext_inr_inr (e : W.Edge) :
    cylinderNext W (.inr (.inr e)) = .inl (W.ends.symm (e, false)) := (rfl)

@[simp] theorem cylinderNext_symm_inl (p : W.Vertex × Fin 3) :
    (cylinderNext W).symm (.inl p) =
      .inr (if (W.ends p).2 then .inl (W.ends p).1 else .inr (W.ends p).1) := by
  rw [Equiv.symm_apply_eq]
  split <;> rename_i h
  · rw [cylinderNext_inr_inl, ← h, Prod.mk.eta, Equiv.symm_apply_apply]
  · simp only [Bool.not_eq_true] at h
    rw [cylinderNext_inr_inr, ← h, Prod.mk.eta, Equiv.symm_apply_apply]

@[simp] theorem cylinderNext_symm_inr_inl (e : W.Edge) :
    (cylinderNext W).symm (.inr (.inl e)) = .inl (W.ends.symm (e, false)) := (rfl)

@[simp] theorem cylinderNext_symm_inr_inr (e : W.Edge) :
    (cylinderNext W).symm (.inr (.inr e)) = .inl (W.ends.symm (e, true)) := (rfl)

private theorem cylinder_source_next (l : W.Vertex × Fin 3 ⊕ (W.Edge ⊕ W.Edge)) :
    Sum.elim (fun p ↦ cylinderEndpoint W (p.1, !sheetSign p.2))
      (fun e ↦ .inl ((W.sum W.reverse).source e)) (cylinderNext W l) =
    Sum.elim (fun p ↦ cylinderEndpoint W (p.1, sheetSign p.2))
      (fun e ↦ .inl ((W.sum W.reverse).target e)) l := by
  rcases l with ⟨x, k⟩ | (e | e)
  · rw [cylinderNext_inl, Sum.elim_inr, Sum.elim_inl, cylinderEndpoint_sheetSign]
    cases h : (W.ends (x, k)).2 <;> simp <;>
      simp [ClosedWeb.source_def, ClosedWeb.target_def, ClosedWeb.incident_def, ← h]
  · simp [cylinderEndpoint_not_sheetSign, ClosedWeb.target_def, ClosedWeb.incident_def]
  · simp [cylinderEndpoint_not_sheetSign, ClosedWeb.source_def, ClosedWeb.incident_def]

end FoamIncidence

namespace FoamWithBoundary

open FoamIncidence

variable (W : ClosedWeb.{u})

/-- The cylinder on `W`, with one seam per vertex, one disk per edge and one annulus per
circle. Its outgoing boundary is the left summand, its incoming boundary the right. -/
abbrev cylinder : FoamWithBoundary (W.sum W.reverse) where
  Vertex := PEmpty
  Seam := W.Vertex
  SeamCircle := PEmpty
  Facet := W.Edge ⊕ W.Circle
  genus _ := 0
  endpoint := cylinderEndpoint W
  boundarySeam := Sum.elim id id
  endpoint_boundarySeam := by
    rintro (x | x) <;> simp [cylinderEndpoint]
  eq_of_endpoint_eq_inl := by
    rintro ⟨x, b⟩ y h
    simp only [cylinderEndpoint, Sum.inl.injEq] at h
    subst y
    split
    · simp [*]
    · rename_i h
      simp [Bool.eq_not_of_ne h]
  next := cylinderNext W
  source_next := by exact FoamIncidence.cylinder_source_next W
  next_inr := by
    rintro (e | e) <;> simp [ClosedWeb.target_def, ClosedWeb.incident_def]
  next_symm_inr := by
    rintro (e | e) <;> simp [ClosedWeb.source_def, ClosedWeb.incident_def]
  facet := Sum.elim (fun p ↦ .inl (W.ends p).1) (Sum.elim .inl .inl)
  facet_next := by
    rintro (p | (e | e))
    · simp only [cylinderNext_inl, Sum.elim_inr, Sum.elim_inl]
      split <;> rfl
    · simp
    · simp
  circleFacet := Sum.elim (fun p ↦ isEmptyElim p.1) (Sum.elim .inr .inr)
  isTetrahedral_link v := isEmptyElim v

@[simp] theorem genus_cylinder (f : W.Edge ⊕ W.Circle) : (cylinder W).genus f = 0 := (rfl)

@[simp] theorem endpoint_cylinder (d : W.Vertex × Bool) :
    (cylinder W).endpoint d = cylinderEndpoint W d := (rfl)

@[simp] theorem boundarySeam_cylinder_inl (x : W.Vertex) :
    (cylinder W).boundarySeam (.inl x) = x := (rfl)

@[simp] theorem boundarySeam_cylinder_inr (x : W.Vertex) :
    (cylinder W).boundarySeam (.inr x) = x := (rfl)

@[simp] theorem next_cylinder : (cylinder W).next = cylinderNext W := (rfl)

@[simp] theorem facet_cylinder_inl (p : W.Vertex × Fin 3) :
    (cylinder W).facet (.inl p) = .inl (W.ends p).1 := (rfl)

@[simp] theorem facet_cylinder_inr_inl (e : W.Edge) :
    (cylinder W).facet (.inr (.inl e)) = .inl e := (rfl)

@[simp] theorem facet_cylinder_inr_inr (e : W.Edge) :
    (cylinder W).facet (.inr (.inr e)) = .inl e := (rfl)

@[simp] theorem circleFacet_cylinder_inr_inl (c : W.Circle) :
    (cylinder W).circleFacet (.inr (.inl c)) = .inr c := (rfl)

@[simp] theorem circleFacet_cylinder_inr_inr (c : W.Circle) :
    (cylinder W).circleFacet (.inr (.inr c)) = .inr c := (rfl)

/-! ### Boundary words and Euler characteristics -/

private theorem cylinderWord_bijective :
    Function.Bijective (fun e : W.Edge ↦
      Quotient.mk (Equiv.Perm.SameCycle.setoid (cylinderNext W)) (.inr (.inl e))) := by
  constructor
  · intro e e' h
    have h' := congrArg (fun q ↦ (cylinder W).componentFacet (.inl q)) h
    rw [componentFacet_inl_mk, componentFacet_inl_mk, facet_cylinder_inr_inl,
      facet_cylinder_inr_inl] at h'
    exact Sum.inl.inj h'
  · intro q
    induction q using Quotient.inductionOn with | h l => ?_
    rcases l with p | (e | e)
    · obtain ⟨⟨e, b⟩, rfl⟩ := W.ends.symm.surjective p
      refine ⟨e, Quotient.sound ?_⟩
      cases b
      · exact (Equiv.Perm.SameCycle.refl (cylinderNext W) (.inr (.inl e))).symm_apply_right
      · exact (Equiv.Perm.SameCycle.refl (cylinderNext W) (.inr (.inl e))).apply_right
    · exact ⟨e, rfl⟩
    · refine ⟨e, Quotient.sound ?_⟩
      have h := (Equiv.Perm.SameCycle.refl (cylinderNext W) (.inr (.inl e))).apply_right.apply_right
      rw [cylinderNext_inr_inl, cylinderNext_inl, Equiv.apply_symm_apply, ite_eq_left rfl] at h
      exact h

/-- The boundary components of the cylinder are one quadrilateral per edge, indexed by its
outgoing copy, and the outgoing and incoming copies of each circle. -/
noncomputable def cylinderComponentEquiv :
    W.Edge ⊕ (W.Circle ⊕ W.Circle) ≃ (cylinder W).Component :=
  Equiv.sumCongr (Equiv.ofBijective _ (cylinderWord_bijective W)) (Equiv.emptySum _ _).symm

@[simp] theorem cylinderComponentEquiv_inl (e : W.Edge) :
    cylinderComponentEquiv W (.inl e) = .inl (Quotient.mk _ (.inr (.inl e))) := (rfl)

@[simp] theorem cylinderComponentEquiv_inr (c : W.Circle ⊕ W.Circle) :
    cylinderComponentEquiv W (.inr c) = .inr (.inr c) := (rfl)

-- Use pre-simplification for derived operations before projections expand the incidence record.
/-- A sheet determines its incident edge, and either copy of an edge determines that edge. -/
@[simp↓] theorem cylinderComponentEquiv_symm_inl_mk (l : (cylinder W).Letter) :
    (cylinderComponentEquiv W).symm (.inl (Quotient.mk _ l)) =
      .inl (Sum.elim (fun p ↦ (W.ends p).1) (Sum.elim id id) l) := by
  obtain ⟨e, he⟩ := (cylinderWord_bijective W).2 (Quotient.mk _ l)
  have h : (cylinderNext W).SameCycle (.inr (.inl e)) l := Quotient.exact he
  have hf := h.apply_eq_of_apply_eq (cylinder W).facet_next
  rw [Equiv.symm_apply_eq, cylinderComponentEquiv_inl, ← he]
  rcases l with p | (e' | e') <;> simp_all

@[simp↓] theorem cylinderComponentEquiv_symm_inr_inr (c : W.Circle ⊕ W.Circle) :
    (cylinderComponentEquiv W).symm (.inr (.inr c)) = .inr c := by
  rw [Equiv.symm_apply_eq, cylinderComponentEquiv_inr]

/-- Each interval word bounds its own disk and both copies of a circle bound its annulus. -/
@[simp↓] theorem componentFacet_cylinderComponentEquiv (c : W.Edge ⊕ (W.Circle ⊕ W.Circle)) :
    (cylinder W).componentFacet (cylinderComponentEquiv W c) =
      Sum.map id (Sum.elim id id) c := by
  rcases c with e | c
  · rw [cylinderComponentEquiv_inl, componentFacet_inl_mk, facet_cylinder_inr_inl]
    rfl
  · rw [cylinderComponentEquiv_inr, componentFacet_inr]
    cases c <;> rfl

/-- An interval facet of a cylinder has one boundary component, even for a loop edge. -/
@[simp↓] theorem card_component_facet_cylinder_inl (e : W.Edge) :
    Nat.card {c : (cylinder W).Component // (cylinder W).componentFacet c = .inl e} = 1 := by
  rw [← Nat.card_congr ((cylinderComponentEquiv W).subtypeEquiv fun c ↦ by
    rw [componentFacet_cylinderComponentEquiv]), Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  simp

/-- The two copies of a circle give distinct components of the boundary of its facet. -/
@[simp↓] theorem card_component_facet_cylinder_inr (c : W.Circle) :
    Nat.card {b : (cylinder W).Component // (cylinder W).componentFacet b = .inr c} = 2 := by
  rw [← Nat.card_congr ((cylinderComponentEquiv W).subtypeEquiv fun b ↦ by
    rw [componentFacet_cylinderComponentEquiv]), Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  simp only [Sum.map_inl, reduceCtorEq, Nat.card_of_isEmpty, zero_add]
  rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  simp

/-- The disk swept out by an interval edge has Euler characteristic one. -/
@[simp↓] theorem eulerChar_cylinder_inl (e : W.Edge) :
    (cylinder W).eulerChar (.inl e) = 1 := by
  rw [eulerChar_def, card_component_facet_cylinder_inl, genus_cylinder]
  decide

/-- The annulus swept out by a vertex-free circle has Euler characteristic zero. -/
@[simp↓] theorem eulerChar_cylinder_inr (c : W.Circle) :
    (cylinder W).eulerChar (.inr c) = 0 := by
  rw [eulerChar_def, card_component_facet_cylinder_inr, genus_cylinder]
  decide

/-! ### Recognition up to boundary-fixing isomorphism -/

variable {W} {F : FoamIncidence (W.sum W.reverse)}

private theorem endpoint_of_matching_seams
    (hs : ∀ x : W.Vertex, F.boundarySeam (.inr x) = F.boundarySeam (.inl x))
    (x : W.Vertex) (b : Bool) :
    F.endpoint (F.boundarySeam (.inl x), b) =
      .inl (if b = (W.ends (x, 0)).2 then .inl x else .inr x) := by
  split
  · subst b
    exact F.endpoint_boundarySeam (.inl x)
  · rename_i h
    rw [Bool.eq_not_of_ne h, ← hs]
    exact F.endpoint_boundarySeam (.inr x)

private theorem bijective_of_matching_seams [IsEmpty F.Vertex]
    (hs : ∀ x : W.Vertex, F.boundarySeam (.inr x) = F.boundarySeam (.inl x)) :
    Function.Bijective (fun x : W.Vertex ↦ F.boundarySeam (.inl x)) := by
  constructor
  · intro x y h
    dsimp only at h
    have he := F.endpoint_boundarySeam (.inl x)
    rw [h, endpoint_of_matching_seams hs] at he
    split at he <;> simp_all
  · intro s
    rcases he : F.endpoint (s, false) with (x | x) | v
    · exact ⟨x, (congrArg Prod.fst (F.eq_of_endpoint_eq_inl _ _ he)).symm⟩
    · refine ⟨x, ?_⟩
      dsimp only
      rw [← hs]
      exact (congrArg Prod.fst (F.eq_of_endpoint_eq_inl _ _ he)).symm
    · exact isEmptyElim v

private theorem next_of_matching_seams
    (hs : ∀ x : W.Vertex, F.boundarySeam (.inr x) = F.boundarySeam (.inl x))
    (l : (cylinder W).Letter) :
    let m := Sum.map (Prod.map (fun x : W.Vertex ↦ F.boundarySeam (.inl x)) id)
      (id : (W.Edge ⊕ W.Edge) → _)
    F.next (m l) = m (cylinderNext W l) := by
  dsimp only
  rcases l with p | (e | e)
  · obtain ⟨⟨e, b⟩, rfl⟩ := W.ends.symm.surjective p
    rw [← Equiv.eq_symm_apply]
    cases b <;>
      simp [Prod.map_apply', F.next_symm_inr, ClosedWeb.source_def, ClosedWeb.incident_def, hs]
  · simp [Prod.map_apply', F.next_inr, ClosedWeb.target_def, ClosedWeb.incident_def]
  · simp [Prod.map_apply', F.next_inr, ClosedWeb.target_def, ClosedWeb.incident_def, hs]

private theorem map_facet_of_matching_seams
    (hs : ∀ x : W.Vertex, F.boundarySeam (.inr x) = F.boundarySeam (.inl x))
    (l : (cylinder W).Letter) :
    let m := Sum.map (Prod.map (fun x : W.Vertex ↦ F.boundarySeam (.inl x)) id)
      (id : (W.Edge ⊕ W.Edge) → _)
    F.facet (m l) =
      Sum.elim (fun e ↦ F.facet (.inr (.inl e))) (fun c ↦ F.circleFacet (.inr (.inl c)))
        ((cylinder W).facet l) := by
  intro m
  obtain ⟨e, he⟩ := (cylinderWord_bijective W).2 (Quotient.mk _ l)
  have h : (cylinderNext W).SameCycle (.inr (.inl e)) l := Quotient.exact he
  have hf := h.apply_eq_of_apply_eq (f := F.facet ∘ m) (by
    intro z
    simp only [Function.comp_apply, m, ← next_of_matching_seams hs, F.facet_next])
  rw [← h.apply_eq_of_apply_eq (cylinder W).facet_next, facet_cylinder_inr_inl]
  exact hf.symm

/-- The boundary fixes where an isomorphism sends every seam of the cylinder. -/
@[simp↓] theorem iso_cylinder_seam (φ : (cylinder W).Iso F) (x : W.Vertex) :
    φ.seam x = F.boundarySeam (.inl x) := by
  rw [← φ.seam_boundarySeam, boundarySeam_cylinder_inl]

/-- The outgoing copy of an edge determines the image of its disk. -/
@[simp↓] theorem iso_cylinder_facet_inl (φ : (cylinder W).Iso F) (e : W.Edge) :
    φ.facet (.inl e) = F.facet (.inr (.inl e)) :=
  (φ.map_facet (.inr (.inl e))).symm

/-- The outgoing copy of a circle determines the image of its annulus. -/
@[simp↓] theorem iso_cylinder_facet_inr (φ : (cylinder W).Iso F) (c : W.Circle) :
    φ.facet (.inr c) = F.circleFacet (.inr (.inl c)) :=
  (φ.map_circleFacet (.inr (.inl c))).symm

/-- A boundary-fixing isomorphism out of a cylinder is unique. -/
instance : Subsingleton ((cylinder W).Iso F) where
  allEq φ ψ := by
    apply FoamIncidence.Iso.ext
    · exact Equiv.ext fun v ↦ isEmptyElim v
    · exact Equiv.ext fun x ↦ (iso_cylinder_seam φ x).trans (iso_cylinder_seam ψ x).symm
    · exact Equiv.ext fun s ↦ isEmptyElim s
    · apply Equiv.ext
      rintro (e | c)
      · rw [iso_cylinder_facet_inl, iso_cylinder_facet_inl]
      · rw [iso_cylinder_facet_inr, iso_cylinder_facet_inr]

/-- A cylinder is determined by matching the two copies of each vertex along one seam and
each pair of circles on one facet, provided there are no interior vertices or circular seams
and all facets have genus zero and are indexed bijectively by the outgoing edges and circles.
These conditions force both the pairing of interval edges and the boundary words. -/
theorem nonempty_cylinder_iso_iff :
    Nonempty ((cylinder W).Iso F) ↔
      IsEmpty F.Vertex ∧ IsEmpty F.SeamCircle ∧ (∀ f, F.genus f = 0) ∧
      (∀ x : W.Vertex, F.boundarySeam (.inr x) = F.boundarySeam (.inl x)) ∧
      (∀ c : W.Circle, F.circleFacet (.inr (.inr c)) = F.circleFacet (.inr (.inl c))) ∧
      Function.Bijective (Sum.elim (fun e : W.Edge ↦ F.facet (.inr (.inl e)))
        (fun c : W.Circle ↦ F.circleFacet (.inr (.inl c)))) := by
  constructor
  · rintro ⟨φ⟩
    refine ⟨φ.vertex.symm.isEmpty, φ.seamCircle.symm.isEmpty, ?_, ?_, ?_, ?_⟩
    · intro f
      obtain ⟨g, rfl⟩ := φ.facet.surjective f
      rw [φ.genus_facet, genus_cylinder]
    · intro x
      rw [← φ.seam_boundarySeam, ← φ.seam_boundarySeam, boundarySeam_cylinder_inl,
        boundarySeam_cylinder_inr]
    · intro c
      exact (φ.map_circleFacet (.inr (.inr c))).trans (φ.map_circleFacet (.inr (.inl c))).symm
    · suffices Sum.elim (fun e : W.Edge ↦ F.facet (.inr (.inl e)))
          (fun c : W.Circle ↦ F.circleFacet (.inr (.inl c))) = φ.facet by
        rw [this]
        exact φ.facet.bijective
      funext f
      rcases f with e | c
      · exact (iso_cylinder_facet_inl φ e).symm
      · exact (iso_cylinder_facet_inr φ c).symm
  · rintro ⟨hv, hc, hg, hs, ha, hf⟩
    refine ⟨{
      vertex := Equiv.equivOfIsEmpty _ _
      seam := Equiv.ofBijective _ (bijective_of_matching_seams hs)
      seamCircle := Equiv.equivOfIsEmpty _ _
      facet := Equiv.ofBijective _ hf
      genus_facet := fun _ ↦ hg _
      map_endpoint := fun x b ↦ endpoint_of_matching_seams hs x b
      map_next := next_of_matching_seams hs
      map_facet := map_facet_of_matching_seams hs
      map_circleFacet := ?_ }⟩
    rintro (⟨s, _⟩ | (c | c))
    · exact isEmptyElim s
    · rfl
    · exact ha c

/-- On a vertex-free web the cylinder is the nilvalent prefoam of annuli, one for each
circle, with the two boundary inclusions landing on the same annulus. This also gives
the empty prefoam for the empty web. -/
theorem nonempty_cylinder_iso_nilvalent (W : ClosedWeb.{u}) [IsEmpty W.Vertex] :
    Nonempty ((cylinder W).Iso
      (nilvalent (W.sum W.reverse) W.Circle (fun _ ↦ 0) (Sum.elim id id)).toFoamIncidence) := by
  refine nonempty_cylinder_iso_iff.mpr
    ⟨inferInstance, inferInstance, fun _ ↦ rfl, fun x ↦ isEmptyElim x, fun _ ↦ rfl, ?_⟩
  convert (Equiv.emptySum W.Edge W.Circle).bijective using 1
  funext f
  rcases f with e | c
  · exact isEmptyElim e
  · rfl

end FoamWithBoundary

end TauCeti
