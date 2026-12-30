/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.OrientedGraphWithLegs.Monodromy
public import TauCeti.LinearAlgebra.Finsupp.TendstoCofinite
import TauCeti.LinearAlgebra.ExtendByZero
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Bipartite subdivision of oriented graphs with legs

In the bipartite graph of a curve pattern the old vertices represent components and the new
vertices represent nodes. Each branch at a node gives a separate incidence, even when both
branches belong to the same component. The two incidences point towards the node, so one
recovers an edge cochain on the original graph by *subtracting* their values. This identifies
the ordinary and compactly supported cohomology groups before and after subdivision.
The dual identification transports divergence-free cochains and intertwines monodromy
for every additive splitting of the lengths.

The vertex and edge types of `subdivision` reduce to sums so that cochains can be built
with `Sum.elim` and `Finsupp.sumElim`. We use `LinearMap.quotientComapEquivOfSupEqTop` for
both degree-one comparisons and `H1cDualEquivLinearMap` for the dual comparison.

See P. Colmez, G. Dospinescu and W. Nizioł, *Cohomologie des courbes analytiques p-adiques*,
§§1.2.3–1.2.4 and Remarque 1.4. We distinguish the two branches of a loop by their roles as
origin and end.
-/

public section

namespace TauCeti.OrientedGraphWithLegs

variable (G : OrientedGraphWithLegs)

/-- Insert one vertex on each relatively compact edge. The two incidences of `e` are
`Sum.inl e.val` and `Sum.inr e`, directed from the original endpoints to `Sum.inr e`.
A leg remains a leg with its original orientation in the left summand. -/
@[expose, implicit_reducible] def subdivision : OrientedGraphWithLegs where
  Vertex := G.Vertex ⊕ G.compactEdges
  Edge := G.Edge ⊕ G.compactEdges
  compactEdges := {a | a.elim (· ∈ G.compactEdges) (fun _ ↦ True)}
  src
    | ⟨.inl e, h⟩ => .inl (G.src ⟨e, h⟩)
    | ⟨.inr e, _⟩ => .inl (G.tgt e)
  tgt
    | ⟨.inl e, h⟩ => .inr ⟨e, h⟩
    | ⟨.inr e, _⟩ => .inr e
  legEndpoint
    | ⟨.inl e, h⟩ => (G.legEndpoint ⟨e, h⟩).map Sum.inl Sum.inl
    | ⟨.inr _, h⟩ => False.elim (h trivial)

@[simp]
theorem inl_mem_subdivision_compactEdges {e : G.Edge} :
    Sum.inl e ∈ G.subdivision.compactEdges ↔ e ∈ G.compactEdges := Iff.rfl

@[simp]
theorem inr_mem_subdivision_compactEdges (e : G.compactEdges) :
    Sum.inr e ∈ G.subdivision.compactEdges := trivial

/-- The incidence at the original source of a relatively compact edge. -/
def srcIncidence (e : G.compactEdges) : G.subdivision.compactEdges :=
  ⟨.inl e.val, e.property⟩

/-- The incidence at the original target of a relatively compact edge. -/
def tgtIncidence (e : G.compactEdges) : G.subdivision.compactEdges :=
  ⟨.inr e, trivial⟩

@[simp]
theorem coe_srcIncidence (e : G.compactEdges) :
    (G.srcIncidence e).val = .inl e.val := (rfl)

@[simp]
theorem coe_tgtIncidence (e : G.compactEdges) :
    (G.tgtIncidence e).val = .inr e := (rfl)

@[simp]
theorem src_srcIncidence (e : G.compactEdges) :
    G.subdivision.src (G.srcIncidence e) = .inl (G.src e) := (rfl)

@[simp]
theorem src_tgtIncidence (e : G.compactEdges) :
    G.subdivision.src (G.tgtIncidence e) = .inl (G.tgt e) := (rfl)

@[simp]
theorem tgt_srcIncidence (e : G.compactEdges) :
    G.subdivision.tgt (G.srcIncidence e) = .inr e := (rfl)

@[simp]
theorem tgt_tgtIncidence (e : G.compactEdges) :
    G.subdivision.tgt (G.tgtIncidence e) = .inr e := (rfl)

@[simp]
theorem subdivision_legEndpoint (e : (↑G.compactEdgesᶜ : Type _)) :
    G.subdivision.legEndpoint ⟨.inl e.val, e.property⟩ =
      (G.legEndpoint e).map Sum.inl Sum.inl := (rfl)

/-- The two copies of each relatively compact edge label its source and target incidences.
To assign independent values on the two sides, compose `Sum.elim` with the inverse. -/
def subdivisionCompactEdgesEquiv :
    G.compactEdges ⊕ G.compactEdges ≃ G.subdivision.compactEdges :=
  ((Equiv.subtypeSum (p := fun a : G.subdivision.Edge ↦ a ∈ G.subdivision.compactEdges)).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeUnivEquiv fun _ ↦ trivial))).symm

@[simp]
theorem subdivisionCompactEdgesEquiv_inl (e : G.compactEdges) :
    G.subdivisionCompactEdgesEquiv (.inl e) = G.srcIncidence e := (rfl)

@[simp]
theorem subdivisionCompactEdgesEquiv_inr (e : G.compactEdges) :
    G.subdivisionCompactEdgesEquiv (.inr e) = G.tgtIncidence e := (rfl)

@[simp]
theorem subdivisionCompactEdgesEquiv_symm_srcIncidence (e : G.compactEdges) :
    G.subdivisionCompactEdgesEquiv.symm (G.srcIncidence e) = .inl e := (rfl)

@[simp]
theorem subdivisionCompactEdgesEquiv_symm_tgtIncidence (e : G.compactEdges) :
    G.subdivisionCompactEdgesEquiv.symm (G.tgtIncidence e) = .inr e := (rfl)

theorem srcIncidence_injective : Function.Injective G.srcIncidence :=
  G.subdivisionCompactEdgesEquiv.injective.comp Sum.inl_injective

/-- A compact incidence is determined by its original edge and its side. -/
@[elab_as_elim]
theorem subdivision_induction_on {motive : G.subdivision.compactEdges → Prop}
    (a : G.subdivision.compactEdges) (hs : ∀ e, motive (G.srcIncidence e))
    (ht : ∀ e, motive (G.tgtIncidence e)) : motive a := by
  rcases a with ⟨e | e, h⟩
  · exact hs ⟨e, h⟩
  · exact ht e

@[simp]
theorem subdivision_src?_inl (e : G.Edge) :
    G.subdivision.src? (.inl e) = (G.src? e).map Sum.inl := by
  by_cases he : e ∈ G.compactEdges
  · rw [G.subdivision.src?_of_mem (G.inl_mem_subdivision_compactEdges.mpr he),
      G.src?_of_mem he]
    rfl
  · rw [G.subdivision.src?_of_notMem (mt G.inl_mem_subdivision_compactEdges.mp he),
      G.src?_of_notMem he, G.subdivision_legEndpoint ⟨e, he⟩]
    cases G.legEndpoint ⟨e, he⟩ <;> rfl

@[simp]
theorem subdivision_tgt?_inl (e : G.compactEdges) :
    G.subdivision.tgt? (.inl e.val) = some (.inr e) :=
  G.subdivision.tgt?_of_mem (G.inl_mem_subdivision_compactEdges.mpr e.property)

@[simp]
theorem subdivision_tgt?_inl_leg (e : (↑G.compactEdgesᶜ : Type _)) :
    G.subdivision.tgt? (.inl e.val) = (G.tgt? e).map Sum.inl := by
  rw [G.subdivision.tgt?_of_notMem (mt G.inl_mem_subdivision_compactEdges.mp e.property),
    G.tgt?_leg, G.subdivision_legEndpoint e]
  cases G.legEndpoint e <;> rfl

@[simp]
theorem subdivision_src?_inr (e : G.compactEdges) :
    G.subdivision.src? (.inr e) = some (.inl (G.tgt e)) :=
  G.subdivision.src?_of_mem (G.inr_mem_subdivision_compactEdges e)

@[simp]
theorem subdivision_tgt?_inr (e : G.compactEdges) :
    G.subdivision.tgt? (.inr e) = some (.inr e) :=
  G.subdivision.tgt?_of_mem (G.inr_mem_subdivision_compactEdges e)

/-- Subdivision turns loops into pairs of non-loop edges. Thus local finiteness away from
loops on the subdivision requires local finiteness including loops on the original graph. -/
@[simp]
theorem subdivision_locallyFiniteNonLoop_iff :
    G.subdivision.LocallyFiniteNonLoop ↔ G.LocallyFinite := by
  rw [locallyFiniteNonLoop_iff, locallyFinite_iff]
  let sides (v : G.Vertex ⊕ G.compactEdges) : Set (G.Edge ⊕ G.compactEdges) :=
    {e | G.subdivision.src? e ≠ G.subdivision.tgt? e ∧
      (G.subdivision.src? e = some v ∨ G.subdivision.tgt? e = some v)}
  have left (e : G.compactEdges) (v) :
      Sum.inl e.val ∈ sides v ↔ Sum.inl (G.src e) = v ∨ Sum.inr e = v := by
    simp [sides]
  have right (e : G.compactEdges) (v) :
      Sum.inr e ∈ sides v ↔ Sum.inl (G.tgt e) = v ∨ Sum.inr e = v := by
    simp [sides]
  have leg (e : (↑G.compactEdgesᶜ : Type _)) (v) :
      Sum.inl e.val ∈ sides v ↔ Sum.inl ((G.legEndpoint e).elim id id) = v := by
    simp only [sides, Set.mem_ofPred_eq, subdivision_src?_inl, subdivision_tgt?_inl_leg,
      src?_leg, tgt?_leg]
    cases G.legEndpoint e <;> simp
  constructor
  · intro h v
    have hf : (sides (.inl v)).Finite := h (.inl v)
    obtain ⟨hl, hr⟩ := Set.finite_preimage_inl_and_inr.mpr hf
    refine (hl.union (hr.image Subtype.val)).subset fun e he ↦ ?_
    by_cases hc : e ∈ G.compactEdges
    · rcases he with hs | ht
      · exact Or.inl ((left ⟨e, hc⟩ _).mpr (Or.inl (by simpa [G.src?_of_mem hc] using hs)))
      · exact Or.inr ⟨⟨e, hc⟩, (right _ _).mpr (Or.inl (by simpa [G.tgt?_of_mem hc] using ht)), rfl⟩
    · refine Or.inl ((leg ⟨e, hc⟩ _).mpr ?_)
      exact congrArg Sum.inl ((G.leg_incident_iff ⟨e, hc⟩ v).mp he)
  · intro h v
    suffices (sides v).Finite from this
    apply Set.finite_preimage_inl_and_inr.mp
    cases v with
    | inl v =>
      constructor
      · refine (h v).subset fun e he ↦ ?_
        by_cases hc : e ∈ G.compactEdges
        · exact Or.inl (by simpa [G.src?_of_mem hc] using (left ⟨e, hc⟩ _).mp he)
        · exact (G.leg_incident_iff ⟨e, hc⟩ v).mpr (Sum.inl.inj ((leg ⟨e, hc⟩ _).mp he))
      · refine ((h v).preimage Subtype.val_injective.injOn).subset fun e he ↦ ?_
        exact Or.inr (by simpa [G.tgt?_of_mem e.property] using (right e _).mp he)
    | inr a =>
      constructor
      · refine (Set.finite_singleton a.val).subset fun e he ↦ ?_
        by_cases hc : e ∈ G.compactEdges
        · have eq : (⟨e, hc⟩ : G.compactEdges) = a := by simpa using (left ⟨e, hc⟩ _).mp he
          exact congrArg Subtype.val eq
        · exact absurd ((leg ⟨e, hc⟩ _).mp he) (by simp)
      · exact (Set.finite_singleton a).subset fun e he ↦ by simpa using (right e _).mp he

/-- Subdivision preserves and reflects local finiteness, so it can be iterated. -/
@[simp]
theorem subdivision_locallyFinite_iff :
    G.subdivision.LocallyFinite ↔ G.LocallyFinite := by
  refine ⟨fun h ↦ G.subdivision_locallyFiniteNonLoop_iff.mp h.locallyFiniteNonLoop, fun h ↦ ?_⟩
  have hf := G.subdivision.locallyFiniteNonLoop_iff.mp
    (G.subdivision_locallyFiniteNonLoop_iff.mpr h)
  refine G.subdivision.locallyFinite_iff.mpr fun v ↦ (hf v).subset fun a ha ↦ ⟨?_, ha⟩
  rcases a with e | e
  · by_cases he : e ∈ G.compactEdges
    · simp [G.subdivision_tgt?_inl ⟨e, he⟩, G.src?_of_mem he]
    · rw [G.subdivision_tgt?_inl_leg ⟨e, he⟩, subdivision_src?_inl,
        G.src?_of_notMem he, G.tgt?_of_notMem he]
      cases G.legEndpoint ⟨e, he⟩ <;> simp
  · simp

section Ordinary

variable (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M]

/-- A vertex cochain lies in `H0` exactly when its restriction lies in `H0` and each
inserted vertex takes the common value of the original endpoints. -/
theorem mem_subdivision_H0_iff (x : G.subdivision.Vertex → M) :
    x ∈ G.subdivision.H0 R M ↔
      (fun v ↦ x (.inl v)) ∈ G.H0 R M ∧ ∀ e, x (.inr e) = x (.inl (G.tgt e)) := by
  rw [mem_H0_iff, mem_H0_iff]
  constructor
  · intro h
    have hs (e) : x (.inr e) = x (.inl (G.src e)) := h (G.srcIncidence e)
    have ht (e) : x (.inr e) = x (.inl (G.tgt e)) := h (G.tgtIncidence e)
    exact ⟨fun e ↦ (ht e).symm.trans (hs e), ht⟩
  · rintro ⟨h, ht⟩ a
    exact G.subdivision_induction_on a (fun e ↦ (ht e).trans (h e)) ht

/-- A vertex cochain constant on each component restricts to the old vertices.
Its inverse extends the common endpoint value to each inserted vertex. -/
def subdivisionH0Equiv : G.subdivision.H0 R M ≃ₗ[R] G.H0 R M where
  toFun x := ⟨_, ((G.mem_subdivision_H0_iff R M x).mp x.property).1⟩
  invFun x := ⟨Sum.elim x.val (x.val ∘ G.tgt),
    (G.mem_subdivision_H0_iff R M _).mpr ⟨x.property, fun _ ↦ rfl⟩⟩
  left_inv x := by
    refine Subtype.ext (funext ?_)
    rintro (v | e)
    · rfl
    · exact (((G.mem_subdivision_H0_iff R M x).mp x.property).2 e).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem subdivisionH0Equiv_apply (x : G.subdivision.H0 R M) (v : G.Vertex) :
    (G.subdivisionH0Equiv R M x).val v = x.val (.inl v) := (rfl)

@[simp]
theorem subdivisionH0Equiv_symm_apply (x : G.H0 R M) (v : G.subdivision.Vertex) :
    ((G.subdivisionH0Equiv R M).symm x).val v = Sum.elim x.val (x.val ∘ G.tgt) v := (rfl)

/-- Integrate a cochain along each subdivided compact edge, traversing the target incidence
backwards. -/
def subdivisionRestrict : (G.subdivision.compactEdges → M) →ₗ[R] G.compactEdges → M :=
  LinearMap.funLeft R M G.srcIncidence - LinearMap.funLeft R M G.tgtIncidence

@[simp]
theorem subdivisionRestrict_apply (c : G.subdivision.compactEdges → M) (e : G.compactEdges) :
    G.subdivisionRestrict R M c e = c (G.srcIncidence e) - c (G.tgtIncidence e) := (rfl)

/-- Restriction of an exact cochain uses the potential at the old vertices. -/
@[simp]
theorem subdivisionRestrict_coboundary (x : G.subdivision.Vertex → M) :
    G.subdivisionRestrict R M (G.subdivision.coboundary R M x) =
      G.coboundary R M (fun v ↦ x (.inl v)) := by
  ext e
  simp

section

variable (N : Type*) [AddCommMonoid N] [Module R N]

/-- Extend a cochain by placing each jump on the source incidence alone. -/
noncomputable def subdivisionExtend :
    (G.compactEdges → N) →ₗ[R] G.subdivision.compactEdges → N :=
  Function.ExtendByZero.linearMap R N G.srcIncidence

@[simp]
theorem subdivisionExtend_srcIncidence (c : G.compactEdges → N) (e : G.compactEdges) :
    G.subdivisionExtend R N c (G.srcIncidence e) = c e :=
  Function.ExtendByZero.linearMap_apply_of_injective R G.srcIncidence_injective c e

@[simp]
theorem subdivisionExtend_tgtIncidence (c : G.compactEdges → N) (e : G.compactEdges) :
    G.subdivisionExtend R N c (G.tgtIncidence e) = 0 := by
  apply Function.ExtendByZero.linearMap_apply_of_notMem_range
  rintro ⟨a, ha⟩
  simpa using congrArg G.subdivisionCompactEdgesEquiv.symm ha

end

@[simp]
theorem subdivisionRestrict_subdivisionExtend (c : G.compactEdges → M) :
    G.subdivisionRestrict R M (G.subdivisionExtend R M c) = c := by
  ext e
  simp

/-- A cochain on the subdivision is exact precisely when its restriction is exact. -/
theorem range_subdivision_coboundary :
    (G.subdivision.coboundary R M).range =
      (G.coboundary R M).range.comap (G.subdivisionRestrict R M) := by
  ext c
  rw [Submodule.mem_comap]
  constructor
  · rintro ⟨x, rfl⟩
    rw [subdivisionRestrict_coboundary]
    exact LinearMap.mem_range_self _ _
  · intro hc
    obtain ⟨x, hx⟩ := (G.mem_range_coboundary_iff R M).mp hc
    -- The target incidence fixes the required value at each new vertex.
    refine (G.subdivision.mem_range_coboundary_iff R M).mpr
      ⟨Sum.elim x (fun e ↦ c (G.tgtIncidence e) + x (G.tgt e)), ?_⟩
    intro a
    induction a using G.subdivision_induction_on with
    | hs e =>
      rw [src_srcIncidence, tgt_srcIncidence, Sum.elim_inr, Sum.elim_inl,
        add_sub_assoc, hx, subdivisionRestrict_apply, add_sub_cancel]
    | ht e => simp

end Ordinary

section OrdinaryQuotient

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]

/-- Integration along subdivided edges identifies ordinary first cohomology. -/
noncomputable def subdivisionH1Equiv : G.subdivision.H1 R M ≃ₗ[R] G.H1 R M :=
  (Submodule.quotEquivOfEq _ _ (G.range_subdivision_coboundary R M)).trans
    ((G.subdivisionRestrict R M).quotientComapEquivOfSupEqTop _ (by
      rw [LinearMap.range_eq_top.mpr
        (Function.RightInverse.surjective (G.subdivisionRestrict_subdivisionExtend R M)),
        top_sup_eq]))

@[simp]
theorem subdivisionH1Equiv_mk (c : G.subdivision.compactEdges → M) :
    G.subdivisionH1Equiv R M (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (G.subdivisionRestrict R M c) := by
  simp [subdivisionH1Equiv]

@[simp]
theorem subdivisionH1Equiv_symm_mk (c : G.compactEdges → M) :
    (G.subdivisionH1Equiv R M).symm (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (G.subdivisionExtend R M c) := by
  apply (G.subdivisionH1Equiv R M).injective
  simp

end OrdinaryQuotient

section CompactSupport

variable (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M]

/-- Integration along subdivided edges on compactly supported cochains. Each leg keeps
its original value. -/
noncomputable def subdivisionRestrictCompactlySupported :
    (G.subdivision.Edge →₀ M) →ₗ[R] G.Edge →₀ M :=
  Finsupp.lcomapDomain Sum.inl Sum.inl_injective -
    Finsupp.lmapDomain M R (Subtype.val : G.compactEdges → G.Edge) ∘ₗ
      Finsupp.lcomapDomain Sum.inr Sum.inr_injective

@[simp]
theorem subdivisionRestrictCompactlySupported_apply (c : G.subdivision.Edge →₀ M)
    (e : G.compactEdges) :
    G.subdivisionRestrictCompactlySupported R M c e = c (.inl e.val) - c (.inr e) := by
  unfold subdivisionRestrictCompactlySupported
  rw [LinearMap.sub_apply, LinearMap.comp_apply, sub_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
  rfl

@[simp]
theorem subdivisionRestrictCompactlySupported_leg (c : G.subdivision.Edge →₀ M)
    (e : (↑G.compactEdgesᶜ : Type _)) :
    G.subdivisionRestrictCompactlySupported R M c e = c (.inl e.val) := by
  unfold subdivisionRestrictCompactlySupported
  rw [LinearMap.sub_apply, LinearMap.comp_apply, sub_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_of_notMem_range _ _
      (by rw [Subtype.range_coe]; exact e.property), sub_zero]
  rfl

@[simp]
theorem subdivisionRestrictCompactlySupported_sumElim (c : G.Edge →₀ M) :
    G.subdivisionRestrictCompactlySupported R M (Finsupp.sumElim c 0) = c := by
  simp [subdivisionRestrictCompactlySupported, Finsupp.lcomapDomain_apply]

variable (h : G.LocallyFinite)

/-- Integration of a compactly supported coboundary gives the coboundary of the
restriction to the old vertices, including at the legs. -/
@[simp]
theorem subdivisionRestrictCompactlySupported_compactlySupportedCoboundary
    (x : G.subdivision.Vertex →₀ M) :
    G.subdivisionRestrictCompactlySupported R M
      (G.subdivision.compactlySupportedCoboundary R M
        (G.subdivision_locallyFiniteNonLoop_iff.mpr h) x) =
      G.compactlySupportedCoboundary R M h.locallyFiniteNonLoop
        (x.comapDomain Sum.inl Sum.inl_injective.injOn) := by
  ext e
  by_cases he : e ∈ G.compactEdges
  · rw [G.subdivisionRestrictCompactlySupported_apply R M _ ⟨e, he⟩,
      compactlySupportedCoboundary_apply, compactlySupportedCoboundary_apply,
      compactlySupportedCoboundary_apply, G.subdivision_tgt?_inl ⟨e, he⟩]
    simp [G.src?_of_mem he, G.tgt?_of_mem he]
  · rw [G.subdivisionRestrictCompactlySupported_leg R M _ ⟨e, he⟩,
      compactlySupportedCoboundary_apply, compactlySupportedCoboundary_apply,
      G.subdivision_tgt?_inl_leg ⟨e, he⟩, subdivision_src?_inl]
    cases G.src? e <;> cases G.tgt? e <;> simp

/-- The restriction and the values at target incidences determine the whole cochain. -/
theorem subdivisionRestrictCompactlySupported_ext {c d : G.subdivision.Edge →₀ M}
    (hr : G.subdivisionRestrictCompactlySupported R M c =
      G.subdivisionRestrictCompactlySupported R M d)
    (ht : ∀ e, c (.inr e) = d (.inr e)) : c = d := by
  have ht' : c.comapDomain Sum.inr Sum.inr_injective.injOn =
      d.comapDomain Sum.inr Sum.inr_injective.injOn := Finsupp.ext ht
  simp only [subdivisionRestrictCompactlySupported, LinearMap.sub_apply, LinearMap.comp_apply,
    Finsupp.lcomapDomain_apply, ht', sub_left_inj] at hr
  exact Finsupp.sumFinsuppEquivProdFinsupp.injective (Prod.ext hr ht')

/-- The value at an inserted vertex is prescribed by the potential at the old target
and the jump on the target incidence. Local finiteness ensures finite support. -/
private theorem exists_subdivision_potential (c : G.subdivision.Edge →₀ M)
    (x : G.Vertex →₀ M)
    (hx : G.compactlySupportedCoboundary R M h.locallyFiniteNonLoop x =
      G.subdivisionRestrictCompactlySupported R M c) :
    ∃ y : G.subdivision.Vertex →₀ M,
      G.subdivision.compactlySupportedCoboundary R M
        (G.subdivision_locallyFiniteNonLoop_iff.mpr h) y = c ∧
      (∀ v, y (.inl v) = x v) ∧ ∀ e, y (.inr e) = c (.inr e) + x (G.tgt e) := by
  let := h.tendstoCofinite_tgt
  let z := c.comapDomain Sum.inr Sum.inr_injective.injOn +
    Filter.TendstoCofinite.lcomapDomain R M G.tgt x
  refine ⟨Finsupp.sumElim x z, ?_, fun _ ↦ rfl, ?_⟩
  · apply G.subdivisionRestrictCompactlySupported_ext R M
    · rw [G.subdivisionRestrictCompactlySupported_compactlySupportedCoboundary R M h,
        Finsupp.comapDomain_inl_sumElim, hx]
    · intro e
      rw [compactlySupportedCoboundary_apply]
      rw [subdivision_tgt?_inr, subdivision_src?_inr, Option.elim_some, Option.elim_some,
        Finsupp.sumElim_inr, Finsupp.sumElim_inl]
      simp [z]
  · intro e
    rw [Finsupp.sumElim_inr]
    simp [z]

/-- Restriction to the original vertices identifies compactly supported degree-zero
cohomology. -/
noncomputable def subdivisionH0cEquiv :
    G.subdivision.H0c R M (G.subdivision_locallyFiniteNonLoop_iff.mpr h) ≃ₗ[R]
      G.H0c R M h.locallyFiniteNonLoop := by
  letI := h.tendstoCofinite_tgt
  refine
    { toFun := fun y ↦ ⟨y.val.comapDomain Sum.inl Sum.inl_injective.injOn, ?_⟩
      invFun := fun x ↦ ⟨Finsupp.sumElim x.val
        (Filter.TendstoCofinite.lcomapDomain R M G.tgt x.val), ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := fun x y ↦
        Subtype.ext (Finsupp.comapDomain_add_of_injective Sum.inl_injective x.val y.val)
      map_smul' := fun r x ↦
        Subtype.ext (Finsupp.comapDomain_smul_of_injective Sum.inl_injective r x.val) }
  · rw [LinearMap.mem_ker,
      ← G.subdivisionRestrictCompactlySupported_compactlySupportedCoboundary R M h,
      LinearMap.mem_ker.mp y.property, map_zero]
  · obtain ⟨y, hy, hl, hr⟩ := G.exists_subdivision_potential R M h 0 x.val
      ((LinearMap.mem_ker.mp x.property).trans (map_zero _).symm)
    rw [LinearMap.mem_ker, ← hy]
    congr 1
    ext (v | e)
    · exact (hl v).symm
    · simp [hr]
  · intro y
    refine Subtype.ext (Finsupp.ext ?_)
    rintro (v | e)
    · rfl
    · rw [Finsupp.sumElim_inr, Filter.TendstoCofinite.lcomapDomain_apply,
        Finsupp.comapDomain_apply]
      exact (((G.subdivision.mem_H0c_iff R M _).mp y.property).1 (G.tgtIncidence e)).symm
  · intro x
    exact Subtype.ext (Finsupp.comapDomain_inl_sumElim _ _)

@[simp]
theorem subdivisionH0cEquiv_apply
    (y : G.subdivision.H0c R M (G.subdivision_locallyFiniteNonLoop_iff.mpr h)) (v : G.Vertex) :
    (G.subdivisionH0cEquiv R M h y).val v = y.val (.inl v) := (rfl)

@[simp]
theorem subdivisionH0cEquiv_symm_apply_inl (x : G.H0c R M h.locallyFiniteNonLoop) (v : G.Vertex) :
    ((G.subdivisionH0cEquiv R M h).symm x).val (.inl v) = x.val v := (rfl)

@[simp]
theorem subdivisionH0cEquiv_symm_apply_inr (x : G.H0c R M h.locallyFiniteNonLoop)
    (e : G.compactEdges) :
    ((G.subdivisionH0cEquiv R M h).symm x).val (.inr e) = x.val (G.tgt e) := by
  simp only [subdivisionH0cEquiv, LinearEquiv.coe_symm_mk]
  rw [Finsupp.sumElim_inr, Filter.TendstoCofinite.lcomapDomain_apply]

/-- A compactly supported cochain on the subdivision has a finitely supported potential
exactly when its restriction does. -/
theorem range_subdivision_compactlySupportedCoboundary :
    (G.subdivision.compactlySupportedCoboundary R M
      (G.subdivision_locallyFiniteNonLoop_iff.mpr h)).range =
      (G.compactlySupportedCoboundary R M h.locallyFiniteNonLoop).range.comap
        (G.subdivisionRestrictCompactlySupported R M) := by
  ext c
  rw [Submodule.mem_comap]
  constructor
  · rintro ⟨y, rfl⟩
    rw [G.subdivisionRestrictCompactlySupported_compactlySupportedCoboundary R M h]
    exact LinearMap.mem_range_self _ _
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, _⟩ := G.exists_subdivision_potential R M h c x hx
    exact ⟨y, hy⟩

end CompactSupport

section CompactQuotient

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] (h : G.LocallyFinite)

/-- Integration along subdivided edges identifies compactly supported first cohomology. -/
noncomputable def subdivisionH1cEquiv :
    G.subdivision.H1c R M (G.subdivision_locallyFiniteNonLoop_iff.mpr h) ≃ₗ[R]
      G.H1c R M h.locallyFiniteNonLoop :=
  (Submodule.quotEquivOfEq _ _ (G.range_subdivision_compactlySupportedCoboundary R M h)).trans
    ((G.subdivisionRestrictCompactlySupported R M).quotientComapEquivOfSupEqTop _ (by
      rw [LinearMap.range_eq_top.mpr (Function.RightInverse.surjective
        (g := fun c ↦ Finsupp.sumElim c 0) (G.subdivisionRestrictCompactlySupported_sumElim R M)),
        top_sup_eq]))

@[simp]
theorem subdivisionH1cEquiv_mk (c : G.subdivision.Edge →₀ M) :
    G.subdivisionH1cEquiv R M h (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (G.subdivisionRestrictCompactlySupported R M c) := by
  simp [subdivisionH1cEquiv]

@[simp]
theorem subdivisionH1cEquiv_symm_mk (c : G.Edge →₀ M) :
    (G.subdivisionH1cEquiv R M h).symm (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (Finsupp.sumElim c 0) := by
  apply (G.subdivisionH1cEquiv R M h).injective
  rw [LinearEquiv.apply_symm_apply, subdivisionH1cEquiv_mk,
    subdivisionRestrictCompactlySupported_sumElim]

end CompactQuotient

section Duality

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (h : G.LocallyFinite)

-- Transpose integration over a commutative ring. Taking R = ℤ below detects zero
-- divergence for any choice of scalars on M.
private noncomputable def subdivisionDual :
    G.H1cDual R M h.locallyFiniteNonLoop ≃ₗ[R]
      G.subdivision.H1cDual R M (G.subdivision_locallyFiniteNonLoop_iff.mpr h) :=
  (G.H1cDualEquivLinearMap R M h.locallyFiniteNonLoop).trans
    (((G.subdivisionH1cEquiv R R h).symm.arrowCongr (LinearEquiv.refl R M)).trans
      (G.subdivision.H1cDualEquivLinearMap R M _).symm)

private theorem subdivisionDual_apply (φ : G.H1cDual R M h.locallyFiniteNonLoop) :
    (G.subdivisionDual R M h φ).val = Sum.elim φ.val (fun e ↦ -φ.val e.val) := by
  funext a
  simp only [subdivisionDual, LinearEquiv.trans_apply, H1cDualEquivLinearMap_symm_apply_coe,
    LinearEquiv.arrowCongr_apply, LinearEquiv.symm_symm, LinearEquiv.refl_apply,
    subdivisionH1cEquiv_mk, H1cDualEquivLinearMap_apply_mk]
  rcases a with e | e
  · have hs : G.subdivisionRestrictCompactlySupported R R (Finsupp.single (.inl e) 1) =
        Finsupp.single e 1 := by
      simpa using G.subdivisionRestrictCompactlySupported_sumElim R R (Finsupp.single e 1)
    simp [hs]
  · rw [← Finsupp.sumElim_zero_single, subdivisionRestrictCompactlySupported,
      LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lmapDomain_apply]
    simp [Finsupp.lcomapDomain]

end Duality

section Dual

variable (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M] (h : G.LocallyFinite)

/-- A flow on the subdivision is divergence-free exactly when its restriction to the
left summand is divergence-free and the two incidences of each compact edge cancel. -/
theorem mem_subdivision_H1cDual_iff (ψ : G.subdivision.Edge → M) :
    ψ ∈ G.subdivision.H1cDual R M (G.subdivision_locallyFiniteNonLoop_iff.mpr h) ↔
      ψ ∘ Sum.inl ∈ G.H1cDual R M h.locallyFiniteNonLoop ∧
        ∀ e : G.compactEdges, ψ (.inr e) = -ψ (.inl e.val) := by
  rw [LinearMap.mem_ker, dualCoboundary_eq_int, LinearMap.mem_ker, G.dualCoboundary_eq_int]
  constructor
  · intro hψ
    obtain ⟨φ, hφ⟩ := (G.subdivisionDual ℤ M h).surjective ⟨ψ, hψ⟩
    have he : (G.subdivisionDual ℤ M h φ).val = ψ := congrArg Subtype.val hφ
    rw [subdivisionDual_apply] at he
    rw [← he]
    exact ⟨φ.property, fun _ ↦ rfl⟩
  · rintro ⟨hψ, hneg⟩
    let φ : G.H1cDual ℤ M h.locallyFiniteNonLoop := ⟨ψ ∘ Sum.inl, hψ⟩
    have he : (G.subdivisionDual ℤ M h φ).val = ψ := by
      rw [subdivisionDual_apply]
      funext a
      rcases a with e | e
      · rfl
      · exact (hneg e).symm
    rw [← he]
    exact (G.subdivisionDual ℤ M h φ).property

/-- Extend a divergence-free cochain by taking opposite values on the two branches at
each inserted vertex and preserving the values on legs. -/
def subdivisionH1cDualEquiv :
    G.H1cDual R M h.locallyFiniteNonLoop ≃ₗ[R]
      G.subdivision.H1cDual R M (G.subdivision_locallyFiniteNonLoop_iff.mpr h) where
  toFun φ := ⟨Sum.elim φ.val (fun e ↦ -φ.val e.val),
    (G.mem_subdivision_H1cDual_iff R M h _).mpr ⟨φ.property, fun _ ↦ rfl⟩⟩
  invFun ψ := ⟨ψ.val ∘ Sum.inl, ((G.mem_subdivision_H1cDual_iff R M h _).mp ψ.property).1⟩
  left_inv _ := rfl
  right_inv ψ := by
    refine Subtype.ext (funext ?_)
    rintro (e | e)
    · rfl
    · exact (((G.mem_subdivision_H1cDual_iff R M h _).mp ψ.property).2 e).symm
  map_add' φ ψ := by
    refine Subtype.ext (funext ?_)
    rintro (e | e) <;> simp [add_comm]
  map_smul' r φ := by
    refine Subtype.ext (funext ?_)
    rintro (e | e) <;> simp

@[simp]
theorem subdivisionH1cDualEquiv_apply_inl (φ : G.H1cDual R M h.locallyFiniteNonLoop)
    (e : G.Edge) :
    (G.subdivisionH1cDualEquiv R M h φ).val (.inl e) = φ.val e := (rfl)

@[simp]
theorem subdivisionH1cDualEquiv_apply_inr (φ : G.H1cDual R M h.locallyFiniteNonLoop)
    (e : G.compactEdges) :
    (G.subdivisionH1cDualEquiv R M h φ).val (.inr e) = -φ.val e := (rfl)

@[simp]
theorem subdivisionH1cDualEquiv_symm_apply
    (ψ : G.subdivision.H1cDual R M (G.subdivision_locallyFiniteNonLoop_iff.mpr h))
    (e : G.Edge) : ((G.subdivisionH1cDualEquiv R M h).symm ψ).val e = ψ.val (.inl e) := (rfl)

end Dual

section Monodromy

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (h : G.LocallyFinite)

/-- The dual equivalence is adjoint to integration along the subdivided edges. -/
@[simp]
theorem H1cDualEquivLinearMap_subdivisionH1cDualEquiv (φ : G.H1cDual R M h.locallyFiniteNonLoop)
    (x : G.subdivision.H1c R R (G.subdivision_locallyFiniteNonLoop_iff.mpr h)) :
    G.subdivision.H1cDualEquivLinearMap R M _ (G.subdivisionH1cDualEquiv R M h φ) x =
      G.H1cDualEquivLinearMap R M h.locallyFiniteNonLoop φ (G.subdivisionH1cEquiv R R h x) := by
  have he : G.subdivisionH1cDualEquiv R M h φ = G.subdivisionDual R M h φ :=
    Subtype.ext (G.subdivisionDual_apply R M h φ).symm
  simp [he, subdivisionDual]

/-- Monodromy is unchanged by bipartite subdivision provided the two incidence lengths
sum to the original length on each relatively compact edge. -/
theorem subdivisionH1Equiv_monodromy (μ : G.compactEdges → R)
    (ν : G.subdivision.compactEdges → R)
    (hμ : ∀ e, ν (G.srcIncidence e) + ν (G.tgtIncidence e) = μ e)
    (φ : G.H1cDual R M h.locallyFiniteNonLoop) :
    G.subdivisionH1Equiv R M (G.subdivision.monodromy R M _
      ν (G.subdivisionH1cDualEquiv R M h φ)) = G.monodromy R M h.locallyFiniteNonLoop μ φ := by
  rw [monodromy_apply, monodromy_apply, subdivisionH1Equiv_mk]
  refine congrArg Submodule.Quotient.mk (funext fun e ↦ ?_)
  simp [← add_smul, hμ]

end Monodromy

end TauCeti.OrientedGraphWithLegs
