/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
public import TauCeti.Combinatorics.SimpleGraph.Enumeration
public import TauCeti.Order.Partition.Setoid
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Decomposition
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Setoid
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.RingTheory.PowerSeries.Log.Basic

/-!
# The exponential formula for labelled graphs

A graph on a finite set is a set partition of its vertices together with a connected graph on each
block. If a class of labelled graphs is closed under isomorphism and is determined by connected
components, the exponential formula therefore counts its members from its connected members: with
`D` the exponential generating function of the connected members, the members with `k` components
have exponential generating function `D ^ k / k!`, and all members have `exp D`.

Such a class is a `TauCeti.ComponentClosedGraphClass`. For the class of all graphs, the formula says
that the exponential generating function of the connected labelled graphs is the logarithm of
`∑ 2 ^ (n choose 2) Xⁿ / n!`.

## Main declarations

* `TauCeti.ComponentClosedGraphClass`: a property of graphs on the vertex sets `Fin n` that is
  invariant under isomorphism and holds for a graph exactly when it holds for each component.
* `TauCeti.ComponentClosedGraphClass.IsMember`: membership for a graph on any vertex type.
* `TauCeti.ComponentClosedGraphClass.ofPred`: the class of a property of graphs on arbitrary finite
  vertex types.
* `TauCeti.ComponentClosedGraphClass.natCard_isMember_blocks_eq`: the members whose components have
  the blocks of a set partition as vertex sets are counted by a product over the blocks.
* `TauCeti.ComponentClosedGraphClass.factorial_mul_natCard_mem_card_connectedComponent_eq` and
  `TauCeti.ComponentClosedGraphClass.egf_natCard_mem`: the exponential formula, for the members with
  `k` components and for all members.
* `TauCeti.egf_connectedGraphCount`: the exponential generating function of the connected labelled
  graphs.

## References

* H. S. Wilf, *generatingfunctionology*, second edition, Academic Press, 1994, Theorem 3.4.1 (for
  the exponential families of graphs of §3.3, Example 1) and §3.10.
* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem II.1 and Example II.15, (57).
-/

public section

namespace TauCeti

open Finset PowerSeries SimpleGraph
open scoped Nat

/-- A **class of labelled graphs closed under components**: a property of the graphs on `Fin n`, for
every `n`, that is invariant under isomorphism and holds for a graph exactly when every connected
component, as an induced subgraph, is isomorphic to a graph with the property. In particular the
graph on `Fin 0`, which has no components, is a member. -/
structure ComponentClosedGraphClass where
  /-- Membership of a graph on `Fin n`. -/
  Mem : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop
  /-- Membership is invariant under graph isomorphism. -/
  mem_iff_of_iso : ∀ {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)},
    Nonempty (G ≃g H) → (Mem G ↔ Mem H)
  /-- A graph is a member exactly when each of its connected components is. -/
  mem_iff_forall_component : ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
    Mem G ↔ ∀ C : G.ConnectedComponent,
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)), Nonempty (G.induce C.supp ≃g H) ∧ Mem H

namespace ComponentClosedGraphClass

/-- Two classes with the same members are equal. -/
@[ext]
theorem ext {𝒢 ℋ : ComponentClosedGraphClass}
    (h : ∀ {n : ℕ} (G : SimpleGraph (Fin n)), 𝒢.Mem G ↔ ℋ.Mem G) : 𝒢 = ℋ := by
  cases 𝒢
  cases ℋ
  congr
  funext n G
  exact propext (h G)

variable (𝒢 : ComponentClosedGraphClass) {V W : Type*}

/-- A graph on any vertex type is a **member** of the class when it is isomorphic to a member on
some `Fin n`. In particular its vertex type is finite. -/
def IsMember (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (H : SimpleGraph (Fin n)), Nonempty (G ≃g H) ∧ 𝒢.Mem H

/-- Unfolding `IsMember`. -/
theorem isMember_def (G : SimpleGraph V) :
    𝒢.IsMember G ↔ ∃ (n : ℕ) (H : SimpleGraph (Fin n)), Nonempty (G ≃g H) ∧ 𝒢.Mem H :=
  Iff.rfl

/-- Being a member is invariant under isomorphism. -/
theorem isMember_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    𝒢.IsMember G ↔ 𝒢.IsMember H :=
  ⟨fun ⟨n, K, ⟨f⟩, hK⟩ ↦ ⟨n, K, ⟨e.symm.trans f⟩, hK⟩,
    fun ⟨n, K, ⟨f⟩, hK⟩ ↦ ⟨n, K, ⟨e.trans f⟩, hK⟩⟩

/-- A graph on `Fin n` is a member in the sense of `IsMember` exactly when it is in the class. -/
@[simp]
theorem isMember_iff_mem {n : ℕ} {G : SimpleGraph (Fin n)} : 𝒢.IsMember G ↔ 𝒢.Mem G :=
  ⟨fun ⟨_, _, e, hH⟩ ↦ (𝒢.mem_iff_of_iso e).2 hH, fun h ↦ ⟨n, G, ⟨.refl⟩, h⟩⟩

variable {𝒢} in
/-- A member has finitely many vertices. -/
theorem IsMember.finite {G : SimpleGraph V} (h : 𝒢.IsMember G) : Finite V := by
  obtain ⟨n, _, ⟨e⟩, _⟩ := h
  exact .of_equiv _ e.toEquiv.symm

/-- A graph on a finite vertex type is a member exactly when the graph induced on each of its
connected components is. -/
theorem isMember_iff_forall_component [Finite V] (G : SimpleGraph V) :
    𝒢.IsMember G ↔ ∀ C : G.ConnectedComponent, 𝒢.IsMember (G.induce C.supp) := by
  let e : G.comap (Finite.equivFin V).symm ≃g G := Iso.comap (Finite.equivFin V).symm G
  rw [← 𝒢.isMember_iff_of_iso e, isMember_iff_mem, mem_iff_forall_component,
    ← e.connectedComponentEquiv.forall_congr_right]
  refine forall_congr' fun C ↦ ?_
  rw [← isMember_def]
  exact 𝒢.isMember_iff_of_iso (Iso.induce e (Iso.bijOn_supp e C))

/-- If the sets `s i` cover the vertices and each is the vertex set of a connected component of `G`,
then `G` is a member exactly when the graph induced on each `s i` is. -/
theorem isMember_iff_forall_induce [Finite V] {G : SimpleGraph V} {ι : Type*} {s : ι → Set V}
    (hcover : ⋃ i, s i = Set.univ) (hs : ∀ i, ∃ C : G.ConnectedComponent, C.supp = s i) :
    𝒢.IsMember G ↔ ∀ i, 𝒢.IsMember (G.induce (s i)) := by
  rw [isMember_iff_forall_component]
  refine ⟨fun h i ↦ ?_, fun h C ↦ ?_⟩
  · obtain ⟨C, hC⟩ := hs i
    exact hC ▸ h C
  · obtain ⟨v, hv⟩ := C.nonempty_supp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ v)
    obtain ⟨D, hD⟩ := hs i
    obtain rfl : D = C := ConnectedComponent.eq_of_common_vertex (hD ▸ hi) hv
    exact hD ▸ h i

/-- The class of the graphs on the sets `Fin n` with a property `p` of graphs on arbitrary types,
where `p` is invariant under isomorphism and holds for a graph on `Fin n` exactly when it holds for
the graph induced on each connected component. -/
def ofPred (p : ∀ V : Type, SimpleGraph V → Prop)
    (hiso : ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}, G ≃g H → p V G → p W H)
    (hcomp : ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
      p _ G ↔ ∀ C : G.ConnectedComponent, p _ (G.induce C.supp)) : ComponentClosedGraphClass where
  Mem G := p _ G
  mem_iff_of_iso := fun ⟨e⟩ ↦ ⟨hiso e, hiso e.symm⟩
  mem_iff_forall_component G := (hcomp G).trans <| forall_congr' fun C ↦
    ⟨fun h ↦
      let e := (Iso.comap (Finite.equivFin C.supp).symm (G.induce C.supp)).symm
      ⟨_, _, ⟨e⟩, hiso e h⟩,
      fun ⟨_, _, ⟨e⟩, h⟩ ↦ hiso e.symm h⟩

/-- The members of `ofPred p` on `Fin n` are the graphs with the property `p`. -/
@[simp]
theorem mem_ofPred {p : ∀ V : Type, SimpleGraph V → Prop}
    {hiso : ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}, G ≃g H → p V G → p W H}
    {hcomp : ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
      p _ G ↔ ∀ C : G.ConnectedComponent, p _ (G.induce C.supp)}
    {n : ℕ} {G : SimpleGraph (Fin n)} : (ofPred p @hiso @hcomp).Mem G ↔ p _ G :=
  Iff.rfl

/-- On any finite vertex type, the members of `ofPred p` are the graphs with the property `p`. -/
@[simp]
theorem isMember_ofPred {p : ∀ V : Type, SimpleGraph V → Prop}
    {hiso : ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}, G ≃g H → p V G → p W H}
    {hcomp : ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
      p _ G ↔ ∀ C : G.ConnectedComponent, p _ (G.induce C.supp)}
    {V : Type} [Finite V] {G : SimpleGraph V} : (ofPred p @hiso @hcomp).IsMember G ↔ p V G := by
  let e : G.comap (Finite.equivFin V).symm ≃g G := Iso.comap (Finite.equivFin V).symm G
  rw [← isMember_iff_of_iso _ e, isMember_iff_mem, mem_ofPred]
  exact ⟨hiso e, hiso e.symm⟩

/-- The class of all labelled graphs. -/
def all : ComponentClosedGraphClass :=
  ofPred (fun _ _ ↦ True) (fun _ h ↦ h) fun _ ↦ by simp

/-- Every labelled graph is in the class of all graphs. -/
@[simp]
theorem mem_all {n : ℕ} (G : SimpleGraph (Fin n)) : all.Mem G := by
  simp [all]

/-- A graph on any vertex type is in the class of all graphs exactly when it has finitely many
vertices. -/
@[simp]
theorem isMember_all {G : SimpleGraph V} : all.IsMember G ↔ Finite V :=
  ⟨IsMember.finite, fun _ ↦
    ⟨_, _, ⟨(Iso.comap (Finite.equivFin V).symm G).symm⟩, mem_all _⟩⟩

/-! ### Counting members -/

/-- There is no connected member on the empty vertex set. -/
@[simp]
theorem natCard_connected_mem_zero :
    Nat.card {G : SimpleGraph (Fin 0) // G.Connected ∧ 𝒢.Mem G} = 0 := by
  have : IsEmpty {G : SimpleGraph (Fin 0) // G.Connected ∧ 𝒢.Mem G} :=
    ⟨fun G ↦ not_isEmpty_iff.2 G.property.1.nonempty inferInstance⟩
  exact Nat.card_of_isEmpty

/-- The number of connected members on a vertex type depends only on its number of elements. On an
infinite vertex type both sides are `0`. -/
theorem natCard_connected_isMember (V : Type*) :
    Nat.card {G : SimpleGraph V // G.Connected ∧ 𝒢.IsMember G} =
      Nat.card {G : SimpleGraph (Fin (Nat.card V)) // G.Connected ∧ 𝒢.Mem G} := by
  rcases finite_or_infinite V with hV | hV
  · refine Nat.card_congr ((Finite.equivFin V).simpleGraph.subtypeEquiv fun G ↦ ?_)
    rw [← isMember_iff_mem, Equiv.simpleGraph_apply]
    let e := Iso.comap (Finite.equivFin V).symm G
    exact and_congr e.connected_iff.symm (𝒢.isMember_iff_of_iso e).symm
  · have : IsEmpty {G : SimpleGraph V // G.Connected ∧ 𝒢.IsMember G} :=
      ⟨fun G ↦ not_finite_iff_infinite.2 hV G.property.2.finite⟩
    rw [Nat.card_of_isEmpty, Nat.card_eq_zero_of_infinite (α := V), natCard_connected_mem_zero]

section Finite

variable [Fintype V] [DecidableEq V]

/-- The number of members whose connected components have the parts of `P` as vertex sets is the
product, over the parts `B`, of the number of connected members on `#B` vertices. -/
theorem natCard_isMember_blocks_eq (P : Finpartition (univ : Finset V)) :
    Nat.card {G : SimpleGraph V // 𝒢.IsMember G ∧ G.reachableSetoid.blocks = P} =
      ∏ B ∈ P.parts, Nat.card {G : SimpleGraph (Fin #B) // G.Connected ∧ 𝒢.Mem G} := by
  let s (B : P.parts) : Set V := (B : Finset V)
  have hdisj : Pairwise fun B D ↦ Disjoint (s B) (s D) := fun B D hBD ↦
    disjoint_coe.2
      (P.pairwiseDisjoint_subtype_val Set.univ (Set.mem_univ B) (Set.mem_univ D) hBD)
  have hcover : ⋃ B, s B = Set.univ := Set.eq_univ_of_forall fun v ↦
    Set.mem_iUnion.2 ⟨P.partOf (mem_univ v), P.mem_partOf (mem_univ v)⟩
  -- Restrict the splitting along components to the members, then count the families.
  let e : {G : SimpleGraph V // 𝒢.IsMember G ∧ G.reachableSetoid.blocks = P} ≃
      ∀ B, {H : SimpleGraph (s B) // H.Connected ∧ 𝒢.IsMember H} :=
    calc
      _ ≃ {G : SimpleGraph V // (∀ B, ∃ C : G.ConnectedComponent, C.supp = s B) ∧ 𝒢.IsMember G} :=
        Equiv.subtypeEquivRight fun G ↦ by rw [and_comm, blocks_reachableSetoid_eq_iff]
      _ ≃ {G : {G : SimpleGraph V // ∀ B, ∃ C : G.ConnectedComponent, C.supp = s B} //
            𝒢.IsMember G.val} := (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm
      _ ≃ {H : ∀ B, {H : SimpleGraph (s B) // H.Connected} // ∀ B, 𝒢.IsMember (H B).val} :=
        (connectedComponentSuppPiEquiv hdisj hcover).subtypeEquiv fun G ↦ by
          simpa using 𝒢.isMember_iff_forall_induce hcover G.property
      _ ≃ ∀ B, {H : {H : SimpleGraph (s B) // H.Connected} // 𝒢.IsMember H.val} :=
        Equiv.subtypePiEquivPi (p := fun B (H : {H : SimpleGraph (s B) // H.Connected}) ↦
          𝒢.IsMember H.val)
      _ ≃ _ := Equiv.piCongrRight fun B ↦ Equiv.subtypeSubtypeEquivSubtypeInter _ _
  rw [Nat.card_congr e, Nat.card_pi, ← prod_coe_sort P.parts fun B ↦
    Nat.card {G : SimpleGraph (Fin #B) // G.Connected ∧ 𝒢.Mem G}]
  refine prod_congr rfl fun B _ ↦ ?_
  rw [natCard_connected_isMember, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- The number of members whose partition into connected components satisfies `q` is the sum, over
the partitions `P` satisfying `q`, of the products over the parts `B` of `P` of the numbers of
connected members on `#B` vertices. -/
theorem natCard_isMember_and_blocks (q : Finpartition (univ : Finset V) → Prop) [DecidablePred q] :
    Nat.card {G : SimpleGraph V // 𝒢.IsMember G ∧ q G.reachableSetoid.blocks} =
      ∑ P with q P, ∏ B ∈ P.parts,
        Nat.card {G : SimpleGraph (Fin #B) // G.Connected ∧ 𝒢.Mem G} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_filter_apply_eq_sum_card_filter (f := fun G ↦ G.reachableSetoid.blocks) (t := {P | q P})
      (fun P G ↦ 𝒢.IsMember G ∧ q P) fun _ _ h ↦ by simpa using h.2]
  refine sum_congr rfl fun P hP ↦ ?_
  rw [← natCard_isMember_blocks_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [(mem_filter.1 hP).2, and_comm]

end Finite

/-- The number of members on a finite vertex type is the block-product sum of the numbers of
connected members. -/
theorem natCard_isMember (V : Type*) [Finite V] :
    Nat.card {G : SimpleGraph V // 𝒢.IsMember G} =
      blockProductSum (fun m ↦ Nat.card {G : SimpleGraph (Fin m) // G.Connected ∧ 𝒢.Mem G})
        (Nat.card V) := by
  classical
  have := Fintype.ofFinite V
  have h := 𝒢.natCard_isMember_and_blocks (V := V) fun _ ↦ True
  simp only [and_true, filter_true] at h
  rw [h, sum_finpartition_prod_eq_blockProductSum univ
    fun m ↦ Nat.card {G : SimpleGraph (Fin m) // G.Connected ∧ 𝒢.Mem G}, card_univ,
    Nat.card_eq_fintype_card]

/-- **The exponential formula for graphs with `k` components** (Wilf, Theorem 3.4.1). Let `D` be the
exponential generating function of the numbers of connected members. Then `k!` times the number of
members on `Fin n` with exactly `k` connected components is `n! [Xⁿ] D ^ k`. -/
theorem factorial_mul_natCard_mem_card_connectedComponent_eq (R : Type*) [CommSemiring R]
    [Algebra ℚ R] (n k : ℕ) :
    (k ! : R) * Nat.card {G : SimpleGraph (Fin n) // 𝒢.Mem G ∧ Nat.card G.ConnectedComponent = k} =
      n ! * coeff n (egf (fun m ↦
        (Nat.card {G : SimpleGraph (Fin m) // G.Connected ∧ 𝒢.Mem G} : R)) ^ k) := by
  have h := 𝒢.natCard_isMember_and_blocks (V := Fin n) fun P ↦ #P.parts = k
  simp only [isMember_iff_mem, card_parts_blocks_reachableSetoid] at h
  rw [h, factorial_mul_coeff_egf_pow _ (by simp)]
  simp only [Nat.cast_sum, Nat.cast_prod]

/-- **The exponential formula for labelled graphs** (Wilf, Theorem 3.4.1; Flajolet–Sedgewick,
Example II.15). The exponential generating function of the numbers of members is `exp D`, where `D`
is that of the numbers of connected members. -/
theorem egf_natCard_mem (R : Type*) [CommRing R] [Algebra ℚ R] :
    egf (fun n ↦ (Nat.card {G : SimpleGraph (Fin n) // 𝒢.Mem G} : R)) =
      (exp R).subst (egf fun m ↦
        (Nat.card {G : SimpleGraph (Fin m) // G.Connected ∧ 𝒢.Mem G} : R)) := by
  rw [← egf_blockProductSum _ (by simp)]
  congr 1
  funext n
  have h := 𝒢.natCard_isMember (Fin n)
  simp only [isMember_iff_mem, Nat.card_fin] at h
  rw [h]
  exact map_blockProductSum (Nat.castRingHom R) _ n

end ComponentClosedGraphClass

/-- **Connected labelled graphs** (Flajolet–Sedgewick, Example II.15, (57); Wilf, §3.10). The
exponential generating function of the numbers of connected graphs on `n` labelled vertices is the
logarithm of `∑ 2 ^ (n choose 2) Xⁿ / n!`. -/
theorem egf_connectedGraphCount (R : Type*) [CommRing R] [Algebra ℚ R] :
    egf (fun n ↦ (connectedGraphCount n : R)) = logOf (egf fun n ↦ (2 : R) ^ n.choose 2) := by
  have h := ComponentClosedGraphClass.all.egf_natCard_mem R
  simp only [ComponentClosedGraphClass.mem_all, and_true, Nat.card_subtype_true, card_simpleGraph,
    Nat.card_fin, ← connectedGraphCount_def, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [h, logOf_subst_exp (by simp)]

end TauCeti
