/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Combinatorics.OrientedGraphWithLegs.Defs
import Mathlib.Data.Set.Finite.Lattice

/-!
# Compactly supported cohomology of oriented graphs with legs

For an `OrientedGraphWithLegs`, `compactlySupportedCoboundary` takes the difference of endpoint
values, with a missing endpoint contributing zero. Finiteness of the non-loop edges incident
to each vertex suffices for this map to preserve finite support. Its kernel is `H0c` and its
cokernel is `H1c`.

See Colmez, Dospinescu and Nizioł, *Cohomologie des courbes analytiques p-adiques*, §1.2.
-/

public section

namespace TauCeti.OrientedGraphWithLegs

open Classical in
/-- The origin of an edge, or `none` for a leg with only an end. -/
noncomputable def src? (G : OrientedGraphWithLegs) (e : G.Edge) : Option G.Vertex :=
  if h : e ∈ G.compactEdges then some (G.src ⟨e, h⟩)
  else (G.legEndpoint ⟨e, h⟩).elim some (fun _ ↦ none)

open Classical in
/-- The end of an edge, or `none` for a leg with only an origin. -/
noncomputable def tgt? (G : OrientedGraphWithLegs) (e : G.Edge) : Option G.Vertex :=
  if h : e ∈ G.compactEdges then some (G.tgt ⟨e, h⟩)
  else (G.legEndpoint ⟨e, h⟩).elim (fun _ ↦ none) some

variable (G : OrientedGraphWithLegs)

/-- On a relatively compact edge, `src?` gives the origin. -/
@[simp]
theorem src?_compact (e : G.compactEdges) : G.src? e = some (G.src e) := by
  rw [src?, dite_eq_left e.property]

/-- On a relatively compact edge, `tgt?` gives the end. -/
@[simp]
theorem tgt?_compact (e : G.compactEdges) : G.tgt? e = some (G.tgt e) := by
  rw [tgt?, dite_eq_left e.property]

/-- On a leg, `src?` gives the marked vertex only if it is an origin. -/
@[simp]
theorem src?_leg (e : (↑G.compactEdgesᶜ : Type _)) :
    G.src? e = (G.legEndpoint e).elim some (fun _ ↦ none) := by
  rw [src?, dite_eq_right e.property]

/-- On a leg, `tgt?` gives the marked vertex only if it is an end. -/
@[simp]
theorem tgt?_leg (e : (↑G.compactEdgesᶜ : Type _)) :
    G.tgt? e = (G.legEndpoint e).elim (fun _ ↦ none) some := by
  rw [tgt?, dite_eq_right e.property]

section
variable (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M]

/-- The compactly supported coboundary sends a finitely supported vertex cochain to the end value
minus the origin value on each edge. Missing endpoints contribute zero. Only non-loop edges
incident to a vertex must be finite in number. -/
noncomputable def compactlySupportedCoboundary
    (h : ∀ v, {e | G.src? e ≠ G.tgt? e ∧ (G.src? e = some v ∨ G.tgt? e = some v)}.Finite) :
    (G.Vertex →₀ M) →ₗ[R] (G.Edge →₀ M) where
  toFun c := Finsupp.ofSupportFinite (fun e ↦ (G.tgt? e).elim 0 c - (G.src? e).elim 0 c) (by
    have incidence : (⋃ v ∈ Function.support c,
        {e | G.src? e ≠ G.tgt? e ∧ (G.src? e = some v ∨ G.tgt? e = some v)}).Finite :=
      c.hasFiniteSupport.biUnion fun v _ ↦ h v
    refine incidence.subset ?_
    intro e he
    have hne : (G.tgt? e).elim 0 c ≠ (G.src? e).elim 0 c := sub_ne_zero.mp he
    have hends : G.src? e ≠ G.tgt? e := fun heq ↦ hne (congrArg (fun o ↦ o.elim 0 c) heq.symm)
    have endpoint (o : Option G.Vertex) (ho : o.elim 0 c ≠ 0) :
        ∃ v ∈ Function.support c, o = some v := by
      cases o with
      | none => exact (ho rfl).elim
      | some v => exact ⟨v, ho, rfl⟩
    by_cases hs : (G.src? e).elim 0 c = 0
    · have ht : (G.tgt? e).elim 0 c ≠ 0 := fun hz ↦ hne (hz.trans hs.symm)
      obtain ⟨v, hv, ht⟩ := endpoint (G.tgt? e) ht
      exact Set.mem_iUnion₂.mpr ⟨v, hv, hends, Or.inr ht⟩
    · obtain ⟨v, hv, hs'⟩ := endpoint (G.src? e) hs
      exact Set.mem_iUnion₂.mpr ⟨v, hv, hends, Or.inl hs'⟩)
  map_add' c d := by
    apply Finsupp.ext
    intro e
    have eval_add (o : Option G.Vertex) : o.elim 0 (c + d) = o.elim 0 c + o.elim 0 d := by
      cases o <;> simp only [Option.elim_none, Option.elim_some, Finsupp.add_apply, zero_add]
    simp only [Finsupp.add_apply, Finsupp.ofSupportFinite_coe, eval_add, add_sub_add_comm]
  map_smul' r c := by
    apply Finsupp.ext
    intro e
    simp only [RingHom.id_apply, Finsupp.smul_apply, Finsupp.ofSupportFinite_coe, smul_sub]
    cases G.src? e <;> cases G.tgt? e <;>
      simp only [Option.elim_none, Option.elim_some, Finsupp.smul_apply, smul_zero]

variable (h : ∀ v, {e | G.src? e ≠ G.tgt? e ∧ (G.src? e = some v ∨ G.tgt? e = some v)}.Finite)

/-- On every edge, the compactly supported coboundary is the end value minus the origin value,
where a missing endpoint has value zero. -/
@[simp]
theorem compactlySupportedCoboundary_apply (c : G.Vertex →₀ M) (e : G.Edge) :
    G.compactlySupportedCoboundary R M h c e =
      (G.tgt? e).elim 0 c - (G.src? e).elim 0 c := by
  rw [compactlySupportedCoboundary, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.ofSupportFinite_coe]

/-- Degree-zero compactly supported cohomology `H0c` is the kernel of the coboundary. -/
noncomputable abbrev H0c := (G.compactlySupportedCoboundary R M h).ker

/-- A finitely supported vertex cochain belongs to `H0c` exactly when it agrees at the endpoints
of every relatively compact edge and vanishes at the marked endpoint of each leg. -/
@[simp high]
theorem mem_H0c_iff {c : G.Vertex →₀ M} :
    c ∈ G.H0c R M h ↔
      (∀ e : G.compactEdges, c (G.tgt e) = c (G.src e)) ∧
        ∀ e : (↑G.compactEdgesᶜ : Type _), (G.legEndpoint e).elim c c = 0 := by
  have ker : c ∈ G.H0c R M h ↔
      ∀ e : G.Edge, (G.tgt? e).elim 0 c = (G.src? e).elim 0 c := by
    simp only [LinearMap.mem_ker, DFunLike.ext_iff, compactlySupportedCoboundary_apply,
      Finsupp.zero_apply, sub_eq_zero]
  have leg (e : (↑G.compactEdgesᶜ : Type _)) :
      (G.tgt? e).elim 0 c = (G.src? e).elim 0 c ↔ (G.legEndpoint e).elim c c = 0 := by
    rw [tgt?_leg, src?_leg]
    cases G.legEndpoint e with
    | inl v => exact eq_comm
    | inr v => rfl
  rw [ker]
  constructor
  · intro hc
    exact ⟨fun e ↦ by simpa only [tgt?_compact, src?_compact, Option.elim_some] using hc e,
      fun e ↦ (leg e).mp (hc e)⟩
  · rintro ⟨hc, hl⟩ e
    by_cases he : e ∈ G.compactEdges
    · simpa only [tgt?_compact G ⟨e, he⟩, src?_compact G ⟨e, he⟩, Option.elim_some] using
        hc ⟨e, he⟩
    · exact (leg ⟨e, he⟩).mpr (hl ⟨e, he⟩)

end

section

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]
variable (h : ∀ v, {e | G.src? e ≠ G.tgt? e ∧ (G.src? e = some v ∨ G.tgt? e = some v)}.Finite)

/-- Degree-one compactly supported cohomology `H1c` is the quotient of finitely supported edge
cochains by the range of the coboundary. -/
noncomputable abbrev H1c : Type _ :=
  (G.Edge →₀ M) ⧸ (G.compactlySupportedCoboundary R M h).range

/-- A finitely supported edge cochain represents zero in `H1c` exactly when it is the endpoint
difference of a finitely supported vertex cochain, with missing endpoints contributing zero. -/
theorem mk_eq_zero_iff_H1c {c : G.Edge →₀ M} :
    Submodule.Quotient.mk c = (0 : G.H1c R M h) ↔
      ∃ φ : G.Vertex →₀ M, ∀ e : G.Edge,
        (G.tgt? e).elim 0 φ - (G.src? e).elim 0 φ = c e := by
  simp only [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, DFunLike.ext_iff,
    compactlySupportedCoboundary_apply]

end

end TauCeti.OrientedGraphWithLegs
