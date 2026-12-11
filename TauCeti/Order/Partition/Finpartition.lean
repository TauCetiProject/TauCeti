/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Setoid.Partition
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Regularity.Equitabilise
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Range

/-!
# Finite partition helpers

This file contains general-purpose constructions and facts about finite partitions: the partition
of the top element into an element and its complement, the decidability of the refinement order,
the single part of the coarsest partition of a non-bottom element, the fact that a partition having
the whole element as a part is the coarsest, the characterization of the coarsest partition as the
one with exactly one part, the partition of a type into the
fibres of a map to a finite type, the associated indexed partition, the sizes of the traces of a
subset on the parts, cardinality bounds for common refinements, the common refinement of finitely
many elements of a generalized Boolean algebra by a partition of their supremum whose parts lie
below or are disjoint from each of them (`Finpartition.exists_forall_le_or_disjoint`), each element
then being the supremum of the parts below it (`Finpartition.sup_filter_le_eq`), a bound on the sum
of the squared part sizes, the existence of a partition into at most `k` parts of size at most
`#s / k + 1`, the refinement relations of `Finpartition.bind` and of a refining partition's parts,
the monotonicity of `Finpartition.bind`, products over its parts, the regrouping of a product
over the points by parts (`Finpartition.prod_prod_parts`) and of the multiset of values of a
function (`Finpartition.map_val_eq_sum_parts`), its parts through each point, also as elements
of the parts (`Finpartition.partOf`),
and the fact that it is inverse to restricting a refinement to the parts of the coarser partition,
the fact that restriction undoes `Finpartition.extend` and deletes a singleton part,
the behavior of intersections of parts under refinement, the symmetry of lying in a common part,
the complementarity of two different parts through points that cover the whole set,
the determination of a partition by its parts through each point, the factor of the part through
a point in a product over the parts, the parts of a restriction, the
monotonicity of `Finpartition.part` under refinement and the characterization of refinement by
the parts through each point, the constancy of the coarse part and of membership in a union of
parts on each part of a partition, the fact that a refinement with no more parts than the coarser
partition is equal to it, the parts through a point of the finest and the coarsest partitions
and of a common refinement,
the characterization of the finest partition as the one whose parts all have one element,
the count of the parts by points singled out in each part (in a linear order, the first or the last
point of each part), the part of a point in a linear order as its part before the last point of that
part with the last point adjoined, the criterion for that part to be a pair, the coarse parent
`Finpartition.refinementParent` of a part of a finer partition, together with decomposition and
summation formulas for the fine parts below a coarse part and for sums over points of functions of
the fine and coarse parts through them, the fact that a set with at most two elements has no finite
partitions other than the finest and the coarsest, the partition
`Finpartition.pairPartition` with one pair part and singletons elsewhere, the partition
`Finpartition.splitPartition` into a subset and its complement, the position of the parts of
`Finpartition.atomise`, and of its common refinements with other partitions, relative to the sets
it cuts along, together with the bound `Finpartition.card_parts_inf_atomise_le` on the number of
parts of such a common refinement, and the pullback `Finpartition.comap`
of a finite partition of the image `f '' s` to a finite partition of `s`, which is an order
embedding whose image consists of the partitions coarser than the partition of `s` into the fibres
of `f`, each of which is the pullback of its pushforward `Finpartition.pushforward`, a left inverse
of the pullback; pulling a partition of `univ` back along an equivalence moves its parts along the
inverse equivalence; and the partition of `α × β` into the fibres of the first coordinate
(`Finpartition.ofSetoid_ker_fst_parts`). A partition into parts of `m` elements has `#s / m` parts
(`Finpartition.card_parts_eq_card_div`), and a finite type has one whenever `m` divides its
cardinality (`Finpartition.exists_forall_card_eq_of_dvd`). For a finite partition of a set `u`, the
parts are nonempty and cover `u` (`Finpartition.sUnion_parts`), every point of `u` lies in exactly
one part (`Finpartition.existsUnique_mem_set`), and under refinement each coarse part is the union
of the fine parts inside it (`Finpartition.eq_sUnion_of_le`). A subset meeting every part in at most
half of its elements maps injectively into its complement within the parts
(`Finpartition.exists_injOn_mem_notMem`), and parts of even size admit a subset meeting each of them
in exactly half (`Finpartition.exists_two_mul_card_inter_eq`).
-/

public section

namespace Finpartition

open Finset

/-- The finite partition of the top element into an element and its complement, omitting either
part when it is bottom. -/
noncomputable def bipartition {α : Type*} [BooleanAlgebra α] [DecidableEq α] (s : α) :
    Finpartition (⊤ : α) :=
  Finpartition.ofErase {s, sᶜ} (Set.PairwiseDisjoint.supIndep (by
    simp [Set.pairwiseDisjoint_insert, disjoint_compl_right])) (by simp)

@[simp]
theorem parts_bipartition {α : Type*} [BooleanAlgebra α] [DecidableEq α] (s : α) :
    (bipartition s).parts = ({s, sᶜ} : Finset α).erase ⊥ :=
  by simp [bipartition]

/-- A bipartition has at most two parts. -/
theorem card_parts_bipartition_le {α : Type*} [BooleanAlgebra α] [DecidableEq α] (s : α) :
    (bipartition s).parts.card ≤ 2 := by
  rw [parts_bipartition]
  exact Finset.card_erase_le.trans (Finset.card_insert_le _ _ |>.trans_eq (by simp))

/-- A non-bottom element is a part of its bipartition. -/
theorem mem_bipartition_of_ne_bot {α : Type*} [BooleanAlgebra α] [DecidableEq α] {s : α}
    (hs : s ≠ ⊥) :
    s ∈ (bipartition s).parts := by
  simp [parts_bipartition, hs]

/-- Unfolding of the refinement order: `P ≤ Q` when each part of `P` lies below a part of `Q`. -/
theorem le_def {α : Type*} [Lattice α] [OrderBot α] {a : α} {P Q : Finpartition a} :
    P ≤ Q ↔ ∀ b ∈ P.parts, ∃ c ∈ Q.parts, b ≤ c :=
  Iff.rfl

/-- Refinement of finite partitions is decidable when the order on parts is. -/
instance instDecidableLE {α : Type*} [Lattice α] [OrderBot α] [DecidableLE α] {a : α} :
    DecidableLE (Finpartition a) :=
  fun _ _ => decidable_of_iff _ le_def.symm

/-- The coarsest finite partition of a non-bottom element `a` has the single part `a`. -/
@[simp]
theorem parts_top {α : Type*} [Lattice α] [OrderBot α] {a : α} [Decidable (a = ⊥)]
    (ha : a ≠ ⊥) : (⊤ : Finpartition a).parts = {a} := by
  refine (parts_top_subset a).antisymm ?_
  obtain ⟨b, hb⟩ := parts_nonempty ⊤ ha
  obtain rfl := Finset.mem_singleton.1 (parts_top_subset a hb)
  exact Finset.singleton_subset_iff.2 hb

/-- A finite partition of `a` that has `a` itself as a part is the partition into one part. -/
theorem eq_top_of_mem_parts {α : Type*} [Lattice α] [OrderBot α] {a : α} [Decidable (a = ⊥)]
    {P : Finpartition a} (h : a ∈ P.parts) : P = ⊤ :=
  top_le_iff.1 fun _ hb => ⟨a, h, (Finset.mem_singleton.1 (parts_top_subset a hb)).le⟩

/-- A finite partition of a non-bottom element `a` has exactly one part if and only if it is the
coarsest partition. -/
theorem card_parts_eq_one_iff {α : Type*} [Lattice α] [OrderBot α] {a : α} [Decidable (a = ⊥)]
    {P : Finpartition a} (ha : a ≠ ⊥) : P.parts.card = 1 ↔ P = ⊤ := by
  refine ⟨fun h => ?_, fun h => by rw [h, parts_top ha, Finset.card_singleton]⟩
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h
  obtain rfl : b = a := by simpa [hb] using P.sup_parts
  exact eq_top_of_mem_parts (by simp [hb])

/-- The number of parts in a common refinement is at most the product of the two part counts. -/
theorem card_parts_inf_le_mul {α : Type*} [DistribLattice α] [OrderBot α] [DecidableEq α]
    {a : α} (P Q : Finpartition a) :
    (P ⊓ Q).parts.card ≤ P.parts.card * Q.parts.card := by
  rw [Finpartition.parts_inf]
  exact Finset.card_erase_le.trans
    (Finset.card_image_le.trans_eq (Finset.card_product _ _))

/-- If every part of a finite partition of `a` lies below `b` or is disjoint from it, and `b ≤ a`,
then `b` is the supremum of the parts below it. -/
theorem sup_filter_le_eq {α : Type*} [DistribLattice α] [OrderBot α] {a b : α}
    (P : Finpartition a) [DecidablePred (· ≤ b)] (hb : b ≤ a)
    (hP : ∀ p ∈ P.parts, p ≤ b ∨ Disjoint p b) : {p ∈ P.parts | p ≤ b}.sup id = b := by
  refine le_antisymm (Finset.sup_le fun p hp => (Finset.mem_filter.1 hp).2) ?_
  -- `b = b ⊓ a` distributes over the parts; the parts disjoint from `b` contribute `⊥`.
  calc b = P.parts.sup fun p => b ⊓ id p := by
        rw [← Finset.sup_inf_distrib_left, P.sup_parts, inf_eq_left.2 hb]
    _ ≤ {p ∈ P.parts | p ≤ b}.sup id := Finset.sup_le fun p hp => by
        rcases hP p hp with h | h
        · exact inf_le_right.trans (Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hp, h⟩))
        · simp [h.symm.eq_bot]

/-- **Common refinement of a finite family.** In a generalized Boolean algebra, the supremum of
finitely many elements `K i` has a finite partition each of whose parts lies below `K i` or is
disjoint from it, for every `i`. By `Finpartition.sup_filter_le_eq`, each `K i` is then the
supremum of the parts below it. Two finite families are refined simultaneously by applying this to
the family indexed by their disjoint union. -/
theorem exists_forall_le_or_disjoint {α ι : Type*} [GeneralizedBooleanAlgebra α]
    (s : Finset ι) (K : ι → α) :
    ∃ P : Finpartition (s.sup K), ∀ i ∈ s, ∀ p ∈ P.parts, p ≤ K i ∨ Disjoint p (K i) := by
  classical
  -- Cut `s.sup K` along each `K i`, then take the common refinement of all these cuts.
  let Q : ι → Finpartition (s.sup K) := fun i =>
    ofErase {K i ⊓ s.sup K, s.sup K \ K i}
      (Set.PairwiseDisjoint.supIndep (by
        simp [Set.pairwiseDisjoint_insert, disjoint_sdiff_self_right.mono_left inf_le_left]))
      (by simp [inf_comm (K i), sup_inf_sdiff])
  refine ⟨s.inf Q, fun i hi p hp => ?_⟩
  obtain ⟨q, hq, hpq⟩ := le_def.1 (Finset.inf_le (f := Q) hi) p hp
  simp only [Q, ofErase_parts, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq.2 with rfl | rfl
  · exact .inl (hpq.trans inf_le_left)
  · exact .inr (disjoint_sdiff_self_left.mono_left hpq)

/-- The traces of a subset of `s` on the parts of a finite partition of `s` partition it, so their
sizes sum to its size. -/
theorem sum_card_inter_parts {ι : Type*} [DecidableEq ι] {s X : Finset ι} (P : Finpartition s)
    (hX : X ⊆ s) : ∑ C ∈ P.parts, (X ∩ C).card = X.card := by
  have h := P.sum_restrict hX (fun C ↦ C.card) (by simp)
  rw [Finpartition.sum_card_parts] at h
  simp_rw [h, Finset.inter_comm]

/-- Juxtaposing finite partitions of the parts of `P` refines `P`. -/
theorem bind_le {α : Type*} [Lattice α] [OrderBot α] [IsModularLattice α] [DecidableEq α]
    {a : α} (P : Finpartition a) (Q : ∀ i ∈ P.parts, Finpartition i) : P.bind Q ≤ P := by
  intro b hb
  obtain ⟨A, hA, hb⟩ := mem_bind.1 hb
  exact ⟨A, hA, (Q A hA).le hb⟩

/-- Juxtaposition is monotone in the finite partitions of the parts. -/
theorem bind_mono {α : Type*} [Lattice α] [OrderBot α] [IsModularLattice α] [DecidableEq α]
    {a : α} {P : Finpartition a} {Q Q' : ∀ i ∈ P.parts, Finpartition i}
    (h : ∀ i hi, Q i hi ≤ Q' i hi) : P.bind Q ≤ P.bind Q' := by
  intro b hb
  obtain ⟨A, hA, hb⟩ := mem_bind.1 hb
  obtain ⟨c, hc, hbc⟩ := h A hA hb
  exact ⟨c, mem_bind.2 ⟨A, hA, hc⟩, hbc⟩

/-- A sum over the parts of the juxtaposition `P.bind Q` is the sum, over the parts `A` of `P`,
of the sums over the parts of `Q A`. -/
theorem sum_parts_bind {α M : Type*} [Lattice α] [OrderBot α] [IsModularLattice α]
    [DecidableEq α] [AddCommMonoid M] {a : α} (P : Finpartition a)
    (Q : ∀ i ∈ P.parts, Finpartition i) (g : α → M) :
    ∑ b ∈ (P.bind Q).parts, g b = ∑ A ∈ P.parts.attach, ∑ b ∈ (Q A.val A.property).parts, g b := by
  rw [bind_parts, ← combine_parts (fun A : P.parts => Q A.val A.property) P.supIndep.attach,
      sum_combine]

/-- A product over the parts of the juxtaposition `P.bind Q` is the product, over the parts `A`
of `P`, of the products over the parts of `Q A`. -/
@[to_additive existing]
theorem prod_parts_bind {α M : Type*} [Lattice α] [OrderBot α] [IsModularLattice α]
    [DecidableEq α] [CommMonoid M] {a : α} (P : Finpartition a)
    (Q : ∀ i ∈ P.parts, Finpartition i) (g : α → M) :
    ∏ b ∈ (P.bind Q).parts, g b = ∏ A ∈ P.parts.attach, ∏ b ∈ (Q A.val A.property).parts, g b :=
  -- Mathlib only provides the additive `Finpartition.sum_combine`, so we transfer `sum_parts_bind`
  -- through `Additive M`, whose finite sums are by definition the finite products in `M`.
  sum_parts_bind (M := Additive M) P Q (Additive.ofMul ∘ g)

/-- Restricting `P.extend`, the partition `P` of `a` with the extra part `b`, back to `a` recovers
`P`. -/
@[simp]
theorem restrict_extend {α : Type*} [DistribLattice α] [OrderBot α] [DecidableEq α] {a b c : α}
    (P : Finpartition a) (hb : b ≠ ⊥) (hab : Disjoint a b) (hc : a ⊔ b = c) (hac : a ≤ c) :
    (P.extend hb hab hc).restrict hac = P := by
  ext x
  rw [parts_restrict, extend_parts, Finset.image_insert, inf_comm, hab.eq_bot,
    Finset.image_congr (f := (· ⊓ a)) (g := id) fun y hy => inf_eq_left.2 (P.le hy),
    Finset.image_id, Finset.erase_insert P.bot_notMem]

/-- If `Q` refines `P`, then each part of `P` is the union of the parts of `Q` it contains. -/
theorem biUnion_filter_subset_eq_of_le {ι : Type*} [DecidableEq ι] {s B : Finset ι}
    {P Q : Finpartition s} (hQP : Q ≤ P) (hB : B ∈ P.parts) :
    {C ∈ Q.parts | C ⊆ B}.biUnion id = B := by
  refine Finset.Subset.antisymm
    (Finset.biUnion_subset.2 fun C hC ↦ (Finset.mem_filter.1 hC).2) fun x hx ↦ ?_
  obtain ⟨C, hC, hxC⟩ := Q.exists_mem (P.le hB hx)
  obtain ⟨B', hB', hCB'⟩ := hQP hC
  obtain rfl := P.eq_of_mem_parts hB' hB (hCB' hxC) hx
  exact Finset.mem_biUnion.2 ⟨C, Finset.mem_filter.2 ⟨hC, hCB'⟩, hxC⟩

/-- If all parts of `P` have size at most `m`, then `∑ A ∈ P.parts, A.card ^ 2 ≤ m * s.card`. -/
theorem sum_sq_card_parts_le {ι : Type*} [DecidableEq ι] {s : Finset ι} (P : Finpartition s)
    {m : ℕ} (hm : ∀ A ∈ P.parts, A.card ≤ m) :
    ∑ A ∈ P.parts, A.card ^ 2 ≤ m * s.card := by
  rw [← P.sum_card_parts, Finset.mul_sum]
  exact Finset.sum_le_sum fun A hA ↦ by rw [sq]; exact Nat.mul_le_mul_right _ (hm A hA)

/-- A finite set has a partition into at most `k` parts, each with at most `#s / k + 1` elements:
an equipartition into `k` parts when `k ≤ #s`, and the partition into singletons otherwise. -/
theorem exists_card_parts_le_card_le {ι : Type*} [DecidableEq ι] (s : Finset ι) {k : ℕ}
    (hk : k ≠ 0) :
    ∃ E : Finpartition s, E.parts.card ≤ k ∧ ∀ A ∈ E.parts, A.card ≤ s.card / k + 1 := by
  obtain hks | hsk := le_or_gt k s.card
  · obtain ⟨E, hE, hcard⟩ := exists_equipartition_card_eq s hk hks
    exact ⟨E, hcard.le, fun A hA ↦ hcard ▸ hE.card_part_le_average_add_one hA⟩
  · refine ⟨⊥, ((card_bot s).trans_lt hsk).le, fun A hA ↦ ?_⟩
    obtain ⟨a, -, rfl⟩ := mem_bot_iff.1 hA
    simp

variable {Ω : Type*} {u : Set Ω}

section Fibers

variable {κ : Type*} [Finite κ] {g : Ω → κ} {s : Set Ω}

open Classical in
/-- The finite partition of `Set.univ` into the nonempty fibres of a map to a finite type. -/
noncomputable def ofFibers (g : Ω → κ) : Finpartition (Set.univ : Set Ω) :=
  ofErase (Set.finite_range fun i : κ => g ⁻¹' {i}).toFinset
    (Finset.supIndep_iff_pairwiseDisjoint.mpr fun s hs t ht hst => by
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hs ht
      obtain ⟨i, rfl⟩ := hs
      obtain ⟨j, rfl⟩ := ht
      exact (Set.disjoint_singleton.2 fun hij =>
        hst (congrArg (fun k => g ⁻¹' {k}) hij)).preimage g)
    (by
      rw [Finset.sup_id_set_eq_sUnion, Set.Finite.coe_toFinset, Set.sUnion_range]
      exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨g x, rfl⟩)

/-- The parts of `Finpartition.ofFibers g` are the fibres of `g` through the points of `Ω`. -/
@[simp]
theorem mem_ofFibers_parts : s ∈ (ofFibers g).parts ↔ ∃ x, g ⁻¹' {g x} = s := by
  classical
  rw [ofFibers, ofErase_parts, Finset.mem_erase, Set.Finite.mem_toFinset, Set.bot_eq_empty,
    Set.ne_empty_iff_nonempty]
  constructor
  · rintro ⟨⟨x, hx⟩, i, rfl⟩
    exact ⟨x, by rw [Set.mem_preimage, Set.mem_singleton_iff] at hx; rw [hx]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x, rfl⟩, g x, rfl⟩

/-- The map `g` is constant on every part of `Finpartition.ofFibers g`. -/
theorem apply_eq_of_mem_ofFibers_parts (hs : s ∈ (ofFibers g).parts) {x x' : Ω} (hx : x ∈ s)
    (hx' : x' ∈ s) : g x = g x' := by
  obtain ⟨y, rfl⟩ := mem_ofFibers_parts.1 hs
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hx hx'
  rw [hx, hx']

end Fibers

/-- The indexed partition associated to a finite partition of `Set.univ`, indexed by its actual
parts.  Its `index` sends each point to the unique part containing it. -/
noncomputable def indexedPartition (P : Finpartition (Set.univ : Set Ω)) :
    IndexedPartition (fun p : P.parts => (p : Set Ω)) :=
  IndexedPartition.mk' _
    (fun p q hne => P.disjoint p.property q.property fun h => hne (Subtype.ext h))
    (fun p => Set.ne_empty_iff_nonempty.mp (P.ne_bot p.property))
    (fun x => by
      obtain ⟨p, ⟨hp, hxp⟩, _⟩ := P.isPartition_parts.2 x
      exact ⟨⟨p, hp⟩, hxp⟩)

/-- Under refinement, a part of the finer partition is either contained in a given part of the
coarser one or disjoint from it. -/
theorem inter_part_eq_self_or_eq_empty_of_le {P Q : Finpartition u} (href : Q ≤ P)
    {r : Set Ω} (hr : r ∈ Q.parts) {p : Set Ω} (hp : p ∈ P.parts) :
    r ∩ p = r ∨ r ∩ p = ∅ := by
  obtain ⟨p', hp', hrp'⟩ := href hr
  by_cases h : p' = p
  · exact Or.inl (Set.inter_eq_self_of_subset_left (h ▸ hrp'))
  · refine Or.inr (Set.eq_empty_of_subset_empty fun x hx => ?_)
    exact absurd hx.2 (Set.disjoint_left.mp (P.disjoint hp' hp h) (hrp' hx.1))

section SetPartition

variable (P : Finpartition u)

/-- The parts of a finite partition of a set `u` cover `u`. -/
@[simp]
theorem sUnion_parts : ⋃₀ (P.parts : Set (Set Ω)) = u := by
  rw [← Finset.sup_id_set_eq_sUnion, P.sup_parts]

/-- A part of a finite partition of a set is nonempty. -/
theorem nonempty_of_mem_parts_set {s : Set Ω} (hs : s ∈ P.parts) : s.Nonempty :=
  Set.ne_empty_iff_nonempty.1 (P.ne_bot hs)

/-- Every point of a set lies in some part of a finite partition of it. -/
theorem exists_mem_set {x : Ω} (hx : x ∈ u) : ∃ s ∈ P.parts, x ∈ s := by
  rw [← P.sUnion_parts] at hx
  exact Set.mem_sUnion.1 hx

/-- Two parts of a finite partition of a set that contain a common point are equal. -/
theorem eq_of_mem_parts_set {s t : Set Ω} (hs : s ∈ P.parts) (ht : t ∈ P.parts) {x : Ω}
    (hxs : x ∈ s) (hxt : x ∈ t) : s = t :=
  P.disjoint.elim_set hs ht x hxs hxt

/-- Every point of a set lies in exactly one part of a finite partition of it. -/
theorem existsUnique_mem_set {x : Ω} (hx : x ∈ u) : ∃! s, s ∈ P.parts ∧ x ∈ s := by
  obtain ⟨s, hs, hxs⟩ := P.exists_mem_set hx
  exact ⟨s, ⟨hs, hxs⟩, fun t ⟨ht, hxt⟩ ↦ P.eq_of_mem_parts_set ht hs hxt hxs⟩

variable {P} {Q : Finpartition u}

/-- If `P` refines `Q`, each part of `Q` is the union of the parts of `P` inside it. -/
theorem eq_sUnion_of_le (hPQ : P ≤ Q) {t : Set Ω} (ht : t ∈ Q.parts) :
    t = ⋃₀ {s ∈ (P.parts : Set (Set Ω)) | s ⊆ t} := by
  refine Set.Subset.antisymm (fun x hxt ↦ ?_) (Set.sUnion_subset fun s hs ↦ hs.2)
  obtain ⟨s, hs, hxs⟩ := P.exists_mem_set (Q.le ht hxt)
  obtain ⟨t', ht', hst'⟩ := hPQ hs
  obtain rfl := Q.eq_of_mem_parts_set ht ht' hxt (hst' hxs)
  exact ⟨s, ⟨hs, hst'⟩, hxs⟩

end SetPartition

section Refinement

variable {α : Type*} [Lattice α] [OrderBot α] {a : α} {P Q : Finpartition a}

/-- Distinct parts of a finite partition, viewed as elements of the subtype of parts, are
disjoint. -/
theorem pairwiseDisjoint_subtype_val (P : Finpartition a) (t : Set P.parts) :
    t.PairwiseDisjoint Subtype.val :=
  fun B _ D _ hBD => P.disjoint B.property D.property (Subtype.coe_injective.ne hBD)

/-- The part of a coarser partition `P` containing a part `B` of a finer partition `Q ≤ P`. It is
uniquely determined, since parts are nonzero and pairwise disjoint; see
`Finpartition.refinementParent_eq_iff`. -/
noncomputable def refinementParent (h : Q ≤ P) (B : Q.parts) : P.parts :=
  ⟨(h B.property).choose, (h B.property).choose_spec.1⟩

/-- A part of a finer partition lies below its coarse parent. -/
theorem le_refinementParent (h : Q ≤ P) (B : Q.parts) : B.val ≤ (refinementParent h B).val :=
  (h B.property).choose_spec.2

/-- The coarse parent of `B` is the unique coarse part lying above `B`. -/
@[simp]
theorem refinementParent_eq_iff (h : Q ≤ P) {B : Q.parts} {A : P.parts} :
    refinementParent h B = A ↔ B.val ≤ A.val := by
  refine ⟨fun hA => hA ▸ le_refinementParent h B, fun hBA => ?_⟩
  by_contra hne
  exact Q.ne_bot B.property <| disjoint_self.1 <|
    (P.disjoint (refinementParent h B).property A.property (Subtype.coe_injective.ne hne)).mono
      (le_refinementParent h B) hBA

/-- A double sum over the fine parts can be grouped by the coarse parents of both parts. -/
theorem sum_sum_eq_sum_sum_fiber [DecidableEq α] {M : Type*} [AddCommMonoid M] (h : Q ≤ P)
    (F : Q.parts → Q.parts → M) :
    ∑ B : Q.parts, ∑ D : Q.parts, F B D = ∑ A : P.parts, ∑ C : P.parts,
      ∑ B with refinementParent h B = A, ∑ D with refinementParent h D = C, F B D := by
  rw [← Finset.sum_fiberwise Finset.univ (refinementParent h) fun B => ∑ D, F B D]
  refine Finset.sum_congr rfl fun A _ => ?_
  conv_rhs => rw [sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  exact (Finset.sum_fiberwise Finset.univ (refinementParent h) (F B)).symm

end Refinement

section DistribLattice

variable {α : Type*} [DistribLattice α] [OrderBot α] [DecidableEq α] {a : α} {P : Finpartition a}

/-- Restricting a finite partition to one of its parts gives the partition of that part into one
part. -/
@[simp]
theorem restrict_of_mem_parts {b : α} (hb : b ∈ P.parts) : P.restrict (P.le hb) = ⊤ :=
  eq_top_iff.2 fun _ hc => ⟨b, mem_erase.2 ⟨P.ne_bot hb, mem_image.2 ⟨b, hb, inf_idem b⟩⟩,
    (mem_singleton.1 (parts_top_subset b hc)).le⟩

end DistribLattice

section FinsetRefinement

open scoped Finset

variable {α : Type*} [DecidableEq α] {s : Finset α} {P Q : Finpartition s}

/-- The sizes of the parts of a finite partition add up to the size of its support. -/
theorem sum_card_subtype {R : Type*} [AddCommMonoidWithOne R] (P : Finpartition s) :
    ∑ A : P.parts, (#A.val : R) = #s := by
  rw [Finset.sum_coe_sort P.parts fun A => (#A : R)]
  rw [← Nat.cast_sum, P.sum_card_parts]

/-- The weights `|A||B| / |s|²` of the ordered pairs of parts sum to at most one.
No compatibility between the preorder and arithmetic is needed beyond `0 ≤ 1`. -/
theorem sum_sum_weight_le_one {K : Type*} [DivisionSemiring K] [Preorder K] [ZeroLEOneClass K]
    (P : Finpartition s) :
    ∑ A : P.parts, ∑ C : P.parts, (#A.val * #C.val / (#s : K) ^ 2) ≤ 1 := by
  simp_rw [← Finset.sum_div, ← Finset.sum_mul_sum, sum_card_subtype, ← sq]
  exact div_self_le_one _

/-- **A product over the points regroups by parts**: the product over `s` is the product over the
parts of `P` of the products over their points. -/
@[to_additive /-- **A sum over the points regroups by parts**: the sum over `s` is the sum over the
parts of `P` of the sums over their points. -/]
theorem prod_prod_parts {M : Type*} [CommMonoid M] (P : Finpartition s) (f : α → M) :
    ∏ B ∈ P.parts, ∏ x ∈ B, f x = ∏ x ∈ s, f x :=
  calc ∏ B ∈ P.parts, ∏ x ∈ B, f x = ∏ x ∈ P.parts.biUnion id, f x :=
        (Finset.prod_biUnion P.supIndep.pairwiseDisjoint).symm
    _ = ∏ x ∈ s, f x := by rw [P.biUnion_parts]

/-- **The multiset of values on `s` regroups by parts**: it is the sum over the parts of `P` of the
multisets of values on the parts. -/
theorem map_val_eq_sum_parts {β : Type*} (P : Finpartition s) (f : α → β) :
    s.val.map f = ∑ B ∈ P.parts, B.val.map f := by
  have key (t : Finset α) : t.val.map f = ∑ x ∈ t, ({f x} : Multiset β) := by
    have h := (Multiset.sum_map_singleton (t.val.map f)).symm
    rw [Multiset.map_map] at h
    exact h
  rw [key, ← P.sum_sum_parts]
  exact Finset.sum_congr rfl fun B _ => (key B).symm

/-- Summing a function of the part containing each point of a subset `t ⊆ s` groups the points by
part: each part `A` is counted with the multiplicity `#(t ∩ A)`. -/
theorem sum_apply_part_of_subset {M : Type*} [AddCommMonoid M] (P : Finpartition s)
    {t : Finset α} (ht : t ⊆ s) (f : Finset α → M) :
    ∑ x ∈ t, f (P.part x) = ∑ A ∈ P.parts, #(t ∩ A) • f A := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := P.part) (t := P.parts)
    fun x hx => P.part_mem.2 (ht hx)]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const]
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_inter, and_congr_right_iff]
  exact fun _ => P.part_eq_iff_mem hA

/-- Summing a function of the part containing each point groups the points by part. -/
theorem sum_apply_part {M : Type*} [AddCommMonoid M] (P : Finpartition s) (f : Finset α → M) :
    ∑ x ∈ s, f (P.part x) = ∑ A ∈ P.parts, #A • f A := by
  rw [P.sum_apply_part_of_subset subset_rfl]
  exact Finset.sum_congr rfl fun A hA => by rw [Finset.inter_eq_right.2 (P.le hA)]

/-- The part of `P` through a point `x` of `s`, as an element of `P.parts`. -/
def partOf (P : Finpartition s) {x : α} (hx : x ∈ s) : P.parts :=
  ⟨P.part x, P.part_mem.2 hx⟩

@[simp]
theorem coe_partOf (P : Finpartition s) {x : α} (hx : x ∈ s) :
    (P.partOf hx : Finset α) = P.part x :=
  (rfl)

/-- A point of `s` lies in its part. -/
theorem mem_partOf (P : Finpartition s) {x : α} (hx : x ∈ s) : x ∈ (P.partOf hx : Finset α) :=
  P.coe_partOf hx ▸ P.mem_part hx

/-- The part of `P` through `x` is `B` exactly when `x` lies in `B`. -/
theorem partOf_eq_iff {x : α} (hx : x ∈ s) {B : P.parts} : P.partOf hx = B ↔ x ∈ B.val := by
  rw [Subtype.ext_iff, coe_partOf, P.part_eq_iff_mem B.property]

/-- For a partition `P` of `univ`, summing a function on `P.parts` evaluated at the part containing
each point of `t` groups the points by part: each part `A` is counted with multiplicity
`#(t ∩ A.1)`. -/
theorem sum_apply_part_subtype [Fintype α] {M : Type*} [AddCommMonoid M]
    (P : Finpartition (univ : Finset α)) (t : Finset α) (g : P.parts → M) :
    ∑ x ∈ t, g ⟨P.part x, P.part_mem.2 (mem_univ x)⟩ =
      ∑ A : P.parts, #(t ∩ A.val) • g A := by
  let f : Finset α → M := fun A => if h : A ∈ P.parts then g ⟨A, h⟩ else 0
  have h1 := P.sum_apply_part_of_subset (subset_univ t) f
  simp only [f, P.part_mem.2 (mem_univ _), ↓reduceDIte] at h1
  rw [h1, ← Finset.sum_coe_sort P.parts]
  exact Finset.sum_congr rfl fun A _ => by simp [A.property]

/-- Refining a partition shrinks the part containing each point. -/
@[gcongr]
theorem part_mono (h : P ≤ Q) (a : α) : P.part a ⊆ Q.part a := by
  by_cases ha : a ∈ s
  · obtain ⟨C, hC, hPC⟩ := h (P.part_mem.2 ha)
    rw [Q.part_eq_of_mem hC (hPC (P.mem_part_self.2 ha))]
    exact hPC
  · simp [P.part_eq_empty.2 ha]

/-- If a point of `s` has the same part as `b`, then `b` lies in that part. -/
theorem mem_part_of_part_eq_part {a b : α} (ha : a ∈ s) (hab : P.part a = P.part b) :
    b ∈ P.part a := by
  have hb : b ∈ s := by rw [← P.part_nonempty, ← hab, P.part_nonempty]; exact ha
  rw [hab]
  exact P.mem_part hb

/-- Points lying in a common part of a refinement lie in a common part of the coarser
partition. -/
theorem part_eq_part_of_le (h : P ≤ Q) {a b : α} (hab : P.part a = P.part b) :
    Q.part a = Q.part b := by
  by_cases ha : a ∈ s
  · have hb : b ∈ P.part a := P.mem_part_of_part_eq_part ha hab
    exact (Q.part_eq_of_mem (Q.part_mem.2 ha) (part_mono h a hb)).symm
  · have hb : b ∉ s := P.part_eq_empty.1 (hab ▸ P.part_eq_empty.2 ha)
    rw [Q.part_eq_empty.2 ha, Q.part_eq_empty.2 hb]

/-- A point lies in the union of the parts through two points of `s` exactly when its part is one
of the two. -/
theorem mem_part_union_part_iff {i j x : α} (hi : i ∈ s) (hj : j ∈ s) :
    x ∈ P.part i ∪ P.part j ↔ P.part x = P.part i ∨ P.part x = P.part j := by
  rw [mem_union, ← P.part_eq_iff_mem (P.part_mem.2 hi), ← P.part_eq_iff_mem (P.part_mem.2 hj)]

/-- Membership in a union of parts is constant on each part. -/
theorem mem_iff_mem_of_part_eq_part {X : Finset α} (hX : ∀ C ∈ P.parts, C ⊆ X ∨ Disjoint C X)
    {a b : α} (ha : a ∈ s) (hab : P.part a = P.part b) : a ∈ X ↔ b ∈ X := by
  have ha' := P.mem_part ha
  have hb : b ∈ P.part a := P.mem_part_of_part_eq_part ha hab
  rcases hX _ (P.part_mem.2 ha) with hs | hd
  · exact iff_of_true (hs ha') (hs hb)
  · exact iff_of_false (disjoint_left.1 hd ha') (disjoint_left.1 hd hb)

/-- In the partition of `s` into one part, the part through each point of `s` is `s`. -/
@[simp]
theorem part_top {a : α} (ha : a ∈ s) : (⊤ : Finpartition s).part a = s :=
  part_eq_of_mem _ (by simp [parts_top (Finset.ne_empty_of_mem ha)]) ha

/-- Lying in the same part of a finite partition is symmetric. -/
theorem mem_part_comm {a b : α} : b ∈ P.part a ↔ a ∈ P.part b := by
  simp only [mem_part_iff_exists, and_comm]

/-- If the parts through two points are different and cover `s`, they are complementary. -/
theorem part_eq_sdiff_part {a b : α} (hab : P.part a ∪ P.part b = s)
    (hne : P.part a ≠ P.part b) : P.part a = s \ P.part b := by
  by_cases hb : b ∈ s
  · by_cases ha : a ∈ s
    · ext w
      refine ⟨fun hw => mem_sdiff.2 ⟨P.part_subset a hw, fun hw₂ => hne ?_⟩, fun hw => ?_⟩
      · rw [← (P.mem_part_iff_part_eq_part (P.part_subset a hw) ha).1 hw,
          (P.mem_part_iff_part_eq_part (P.part_subset a hw) hb).1 hw₂]
      · exact (mem_union.1 (hab.symm ▸ (mem_sdiff.1 hw).1)).resolve_right (mem_sdiff.1 hw).2
    · rw [P.part_eq_empty.2 ha, empty_union] at hab
      rw [P.part_eq_empty.2 ha, hab]
      simp
  · rw [P.part_eq_empty.2 hb, union_empty] at hab
    rw [P.part_eq_empty.2 hb, hab]
    simp

/-- A finite partition of a finset is determined by the part containing each point. -/
theorem part_injective : Function.Injective (part : Finpartition s → α → Finset α) := by
  have key {P Q : Finpartition s} (h : P.part = Q.part) {B : Finset α} (hB : B ∈ P.parts) :
      B ∈ Q.parts := by
    obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hB
    rw [← P.part_eq_of_mem hB ha, h]
    exact Q.part_mem.2 (P.le hB ha)
  exact fun P Q h => Finpartition.ext <| Finset.ext fun B => ⟨key h, key h.symm⟩

/-- Two finite partitions of `s` coincide when they have the same part through each point of
`s`. -/
theorem ext_of_part (h : ∀ a ∈ s, P.part a = Q.part a) : P = Q :=
  part_injective <| funext fun a => by
    by_cases ha : a ∈ s
    · exact h a ha
    · rw [P.part_eq_empty.2 ha, Q.part_eq_empty.2 ha]

/-- A product over the parts of a finite partition of `s` splits off the factor of the part
through a point `a` of `s`. -/
theorem prod_parts_eq_mul_prod_filter_notMem {M : Type*} [CommMonoid M] (P : Finpartition s)
    {a : α} (ha : a ∈ s) (f : Finset α → M) :
    ∏ B ∈ P.parts, f B = f (P.part a) * ∏ B ∈ P.parts with a ∉ B, f B := by
  have hpart : {B ∈ P.parts | a ∈ B} = {P.part a} := Finset.ext fun B => by
    rw [mem_filter, mem_singleton]
    exact ⟨fun h => (P.part_eq_of_mem h.1 h.2).symm,
      by rintro rfl; exact ⟨P.part_mem.2 ha, P.mem_part_self.2 ha⟩⟩
  rw [← prod_filter_mul_prod_filter_not P.parts (a ∈ ·), hpart, prod_singleton]

/-- A finite partition refines another exactly when the part through each point lies in the part
of the other through that point. -/
theorem le_iff_forall_part_subset : P ≤ Q ↔ ∀ a, P.part a ⊆ Q.part a := by
  refine ⟨part_mono, fun h B hB => ?_⟩
  obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hB
  exact ⟨Q.part a, Q.part_mem.2 (P.le hB ha), P.part_eq_of_mem hB ha ▸ h a⟩

/-- In the common refinement of two finite partitions, the part through a point is the
intersection of the parts through it. -/
@[simp]
theorem part_inf (P Q : Finpartition s) (a : α) : (P ⊓ Q).part a = P.part a ∩ Q.part a := by
  by_cases ha : a ∈ s
  · refine part_eq_of_mem _ ?_ (mem_inter.2 ⟨P.mem_part ha, Q.mem_part ha⟩)
    rw [parts_inf, mem_erase]
    exact ⟨ne_empty_of_mem (mem_inter.2 ⟨P.mem_part ha, Q.mem_part ha⟩),
      mem_image.2 ⟨(P.part a, Q.part a), mem_product.2 ⟨P.part_mem.2 ha, Q.part_mem.2 ha⟩, rfl⟩⟩
  · simp [(P ⊓ Q).part_eq_empty.2 ha, P.part_eq_empty.2 ha]

/-- In the partition into singletons, the part through a point is that point alone. -/
@[simp]
theorem part_bot {a : α} (ha : a ∈ s) : (⊥ : Finpartition s).part a = {a} :=
  part_eq_of_mem _ (mem_bot_iff.2 ⟨a, ha, rfl⟩) (mem_singleton_self a)

/-- A finite partition of `s` is the partition into singletons exactly when each of its parts has
one element. -/
theorem eq_bot_iff_forall_card_eq_one : P = ⊥ ↔ ∀ B ∈ P.parts, #B = 1 := by
  refine ⟨?_, fun h => le_bot_iff.1 fun B hB => ?_⟩
  · rintro rfl B hB
    obtain ⟨i, -, rfl⟩ := mem_bot_iff.1 hB
    exact card_singleton i
  · obtain ⟨i, rfl⟩ := card_eq_one.1 (h B hB)
    exact ⟨{i}, mem_bot_iff.2 ⟨i, P.le hB (mem_singleton_self i), rfl⟩, le_rfl⟩

/-- If each part of a finite partition of `s` contains exactly one point satisfying `p`, then
there are as many parts as points of `s` satisfying `p`. -/
theorem card_filter_eq_card_parts {p : α → Prop} [DecidablePred p]
    (h : ∀ B ∈ P.parts, ∃! x, x ∈ B ∧ p x) : #{x ∈ s | p x} = #P.parts := by
  refine card_bij (fun x _ => P.part x) (fun x hx => P.part_mem.2 (mem_filter.1 hx).1) ?_ ?_
  · intro x hx y hy hxy
    obtain ⟨hxs, hpx⟩ := mem_filter.1 hx
    obtain ⟨hys, hpy⟩ := mem_filter.1 hy
    exact (h _ (P.part_mem.2 hxs)).unique ⟨P.mem_part_self.2 hxs, hpx⟩
      ⟨hxy ▸ P.mem_part_self.2 hys, hpy⟩
  · intro B hB
    obtain ⟨x, ⟨hxB, hpx⟩, -⟩ := h B hB
    exact ⟨x, mem_filter.2 ⟨P.le hB hxB, hpx⟩, P.part_eq_of_mem hB hxB⟩

/-- Restricting a partition to a subset `t` cuts the part through each point of `t` down to `t`. -/
@[simp]
theorem part_restrict {t : Finset α} (P : Finpartition s) (hts : t ≤ s) {a : α} (ha : a ∈ t) :
    (P.restrict hts).part a = P.part a ∩ t := by
  have hat : a ∈ P.part a ∩ t := mem_inter.2 ⟨P.mem_part_self.2 (hts ha), ha⟩
  refine part_eq_of_mem _ ?_ hat
  rw [parts_restrict, mem_erase]
  exact ⟨ne_empty_of_mem hat, mem_image_of_mem _ (P.part_mem.2 (hts ha))⟩

/-- A coarse part is the disjoint union of the fine parts whose coarse parent it is. -/
theorem biUnion_filter_refinementParent_eq (h : Q ≤ P) (A : P.parts) :
    ({B | refinementParent h B = A} : Finset Q.parts).biUnion Subtype.val = A.val := by
  classical
  calc
    _ = {B ∈ Q.parts | B ⊆ A.val}.biUnion id := by
      ext x
      simp [Subtype.exists, and_assoc, and_left_comm]
    _ = _ := biUnion_filter_subset_eq_of_le h A.property

/-- The traces on `X` of the fine parts with a given coarse parent add up to the trace of `X` on
that parent. -/
theorem sum_card_inter_filter_refinementParent_eq (h : Q ≤ P) (A : P.parts) (X : Finset α) :
    ∑ B with refinementParent h B = A, #(X ∩ B.val) = #(X ∩ A.val) := by
  conv_rhs => rw [← biUnion_filter_refinementParent_eq h A, Finset.inter_biUnion]
  rw [Finset.card_biUnion fun B _ D _ hBD ↦
    (Q.pairwiseDisjoint_subtype_val _ (Set.mem_univ B) (Set.mem_univ D) hBD).mono
      Finset.inter_subset_right Finset.inter_subset_right]

/-- The sizes of the fine parts with a given coarse parent add up to the size of that parent. -/
theorem sum_card_filter_refinementParent_eq (h : Q ≤ P) (A : P.parts) :
    ∑ B with refinementParent h B = A, #B.val = #A.val := by
  calc ∑ B with refinementParent h B = A, #B.val
      = ∑ B with refinementParent h B = A, #(s ∩ B.val) :=
        Finset.sum_congr rfl fun B _ ↦ by rw [Finset.inter_eq_right.2 (Q.le B.property)]
    _ = #A.val := by
        rw [sum_card_inter_filter_refinementParent_eq, Finset.inter_eq_right.2 (P.le A.property)]

/-- Under a refinement `Q ≤ P`, the coarse part through a point of a fine part `B` is the coarse
parent of `B`. -/
theorem part_eq_refinementParent (h : Q ≤ P) (B : Q.parts) {a : α} (ha : a ∈ B.val) :
    P.part a = (refinementParent h B).val :=
  P.part_eq_of_mem (refinementParent h B).property (le_refinementParent h B ha)

/-- Under a refinement `Q ≤ P`, a sum of a function of the fine and coarse parts through each
point groups the points by fine part, each fine part paired with its coarse parent. -/
theorem sum_apply_part_part (h : Q ≤ P) {M : Type*} [AddCommMonoid M]
    (f : Finset α → Finset α → M) :
    ∑ a ∈ s, f (Q.part a) (P.part a) = ∑ B : Q.parts, #B.val • f B.val (refinementParent h B).val
        := by
  rw [← Q.sum_sum_parts, ← Finset.sum_coe_sort Q.parts]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← Finset.sum_const]
  exact Finset.sum_congr rfl fun a ha => by
    rw [Q.part_eq_of_mem B.property ha, part_eq_refinementParent h B ha]

/-- A refinement `Q ≤ P` with at most as many parts as `P` is `P` itself. -/
theorem eq_of_le_of_card_parts_le (h : Q ≤ P) (hc : #Q.parts ≤ #P.parts) : Q = P := by
  classical
  have hsurj : Function.Surjective (refinementParent h) := fun A => by
    obtain ⟨B, hB, hBA⟩ := exists_le_of_le h A.property
    exact ⟨⟨B, hB⟩, (refinementParent_eq_iff h).2 hBA⟩
  have hinj : Function.Injective (refinementParent h) :=
    ((Fintype.bijective_iff_surjective_and_card _).2
      ⟨hsurj, by simpa using hc.antisymm (card_mono h)⟩).1
  -- Each fine part is the only fine part below its coarse parent, so it equals that parent.
  have key (B : Q.parts) : B.val = (refinementParent h B).val := by
    rw [← biUnion_filter_refinementParent_eq h (refinementParent h B)]
    have hB : ({B' | refinementParent h B' = refinementParent h B} : Finset Q.parts) = {B} :=
      Finset.ext fun B' => by simp [hinj.eq_iff]
    rw [hB, singleton_biUnion]
  ext C
  refine ⟨fun hC => ?_, fun hC => ?_⟩
  · have hC' : C = (refinementParent h ⟨C, hC⟩).val := key ⟨C, hC⟩
    exact hC' ▸ (refinementParent h _).property
  · obtain ⟨B, hB⟩ := hsurj ⟨C, hC⟩
    have hBC : B.val = C := by rw [key B, hB]
    exact hBC ▸ B.property

/-- A finite partition of a set with at most two elements is either the partition into singletons
or the partition into one part. -/
theorem eq_bot_or_eq_top_of_pair {i j : α} (P : Finpartition ({i, j} : Finset α)) :
    P = ⊥ ∨ P = ⊤ := by
  have hi : i ∈ ({i, j} : Finset α) := mem_insert_self i {j}
  have hj : j ∈ ({i, j} : Finset α) := mem_insert_of_mem (mem_singleton_self j)
  by_cases hji : j ∈ P.part i
  · refine Or.inr (top_le_iff.1 fun t ht => ⟨P.part i, P.part_mem.2 hi, ?_⟩)
    rw [mem_singleton.1 (parts_top_subset _ ht)]
    exact insert_subset_iff.2 ⟨P.mem_part hi, singleton_subset_iff.2 hji⟩
  · refine Or.inl (le_bot_iff.1 fun t ht => ?_)
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts ht
    refine ⟨{x}, mem_bot_iff.2 ⟨x, P.le ht hx, rfl⟩, fun y hy => ?_⟩
    rw [← P.part_eq_of_mem ht hx] at hy
    have hxs := P.le ht hx
    rw [mem_singleton]
    rcases mem_insert.1 hxs with rfl | hx'
    · rcases mem_insert.1 (P.part_subset x hy) with rfl | hy'
      · rfl
      · exact absurd (mem_singleton.1 hy' ▸ hy) hji
    · rw [mem_singleton.1 hx'] at hy ⊢
      rcases mem_insert.1 (P.part_subset j hy) with rfl | hy'
      · rw [P.mem_part_iff_part_eq_part hi hj] at hy
        exact absurd (hy ▸ P.mem_part hj) hji
      · exact mem_singleton.1 hy'

/-- In the juxtaposition `P.bind Q`, the part through a point of a part `B` of `P` is its part in
`Q B`. -/
theorem part_bind {Q : ∀ i ∈ P.parts, Finpartition i} {B : Finset α} (hB : B ∈ P.parts) {a : α}
    (ha : a ∈ B) : (P.bind Q).part a = (Q B hB).part a :=
  part_eq_of_mem _ (mem_bind.2 ⟨B, hB, (Q B hB).part_mem.2 ha⟩) ((Q B hB).mem_part_self.2 ha)

/-- Restricting the juxtaposition `P.bind Q` to a part `B` of `P` recovers `Q B`. -/
@[simp]
theorem restrict_bind {Q : ∀ i ∈ P.parts, Finpartition i} {B : Finset α} (hB : B ∈ P.parts) :
    (P.bind Q).restrict (P.le hB) = Q B hB :=
  ext_of_part fun a ha => by
    rw [part_restrict _ _ ha, part_bind hB ha, inter_eq_left.2 ((Q B hB).part_subset a)]

/-- Juxtaposing the restrictions of a refinement `Q ≤ P` to the parts of `P` recovers `Q`. -/
@[simp]
theorem bind_restrict (h : Q ≤ P) : (P.bind fun _ hB => Q.restrict (P.le hB)) = Q :=
  ext_of_part fun a ha => by
    rw [part_bind (P.part_mem.2 ha) (P.mem_part_self.2 ha),
      part_restrict _ _ (P.mem_part_self.2 ha), inter_eq_left.2 (part_mono h a)]

/-- Restricting the partition into singletons gives the partition into singletons. -/
@[simp]
theorem restrict_bot {t : Finset α} (hts : t ≤ s) : (⊥ : Finpartition s).restrict hts = ⊥ :=
  ext_of_part fun a ha => by
    rw [part_restrict _ _ ha, part_bot (hts ha), part_bot ha, singleton_inter_of_mem ha]

/-- Restricting a finite partition with the singleton part `{i}` to `s.erase i` deletes that
part. -/
theorem parts_restrict_erase_of_singleton_mem {i : α} (hi : {i} ∈ P.parts) :
    (P.restrict (s.erase_subset i)).parts = P.parts.erase {i} := by
  have hBi {B : Finset α} (hB : B ∈ P.parts) (hBi : B ≠ {i}) : B ∩ s.erase i = B :=
    inter_eq_left.2 fun x hx => mem_erase.2
      ⟨fun hxi => hBi (P.eq_of_mem_parts hB hi hx (hxi ▸ mem_singleton_self i)), P.le hB hx⟩
  ext B
  simp only [parts_restrict, mem_erase, mem_image]
  constructor
  · rintro ⟨hB, C, hC, rfl⟩
    obtain rfl | hCi := eq_or_ne C {i}
    · exact absurd (by simp) hB
    · rw [hBi hC hCi]
      exact ⟨hCi, hC⟩
  · rintro ⟨hBi', hB⟩
    exact ⟨P.ne_bot hB, B, hB, hBi hB hBi'⟩

/-- If every part of `P` meets `X ⊆ s` in at most half of its elements, some map sends `X`
injectively into its complement and keeps every element of `X` in its part. -/
theorem exists_injOn_mem_notMem {X : Finset α} (hXs : X ⊆ s)
    (hX : ∀ A ∈ P.parts, 2 * #(A ∩ X) ≤ #A) :
    ∃ σ : α → α, Set.InjOn σ X ∧ (∀ v ∈ X, σ v ∉ X) ∧
      ∀ A ∈ P.parts, ∀ v ∈ A, v ∈ X → σ v ∈ A := by
  -- In each part, `A ∩ X` embeds into `A \ X`.
  have hcell (A : Finset α) : ∃ g : α → α, A ∈ P.parts →
      Set.InjOn g ↑(A ∩ X) ∧ Set.MapsTo g ↑(A ∩ X) ↑(A \ X) := by
    by_cases hA : A ∈ P.parts
    · have : Nonempty α := ⟨(P.nonempty_of_mem_parts hA).choose⟩
      have hle : (↑(A ∩ X) : Set α).encard ≤ (↑(A \ X) : Set α).encard := by
        have := card_inter_add_card_sdiff A X
        have := hX A hA
        rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard]
        exact_mod_cast (by omega : #(A ∩ X) ≤ #(A \ X))
      obtain ⟨g, hmaps, hinj⟩ := (finite_toSet _).exists_injOn_of_encard_le hle
      exact ⟨g, fun _ ↦ ⟨hinj, hmaps⟩⟩
    · exact ⟨id, fun h ↦ (hA h).elim⟩
  choose g hg using hcell
  have hmaps {v : α} (hv : v ∈ X) : g (P.part v) v ∈ P.part v \ X :=
    (hg _ (P.part_mem.2 (hXs hv))).2 (mem_coe.2 (mem_inter.2 ⟨P.mem_part (hXs hv), hv⟩))
  refine ⟨fun v ↦ g (P.part v) v, fun u hu v hv huv ↦ ?_, fun v hv ↦ (mem_sdiff.1 (hmaps hv)).2,
    fun A hA v hvA hvX ↦ ?_⟩
  · -- Equal images lie in a common part, so `u` and `v` share a part.
    have hpart : P.part u = P.part v := calc
      P.part u = P.part (g (P.part u) u) :=
        (P.part_eq_of_mem (P.part_mem.2 (hXs hu)) (mem_sdiff.1 (hmaps hu)).1).symm
      _ = P.part (g (P.part v) v) := congrArg P.part huv
      _ = P.part v := P.part_eq_of_mem (P.part_mem.2 (hXs hv)) (mem_sdiff.1 (hmaps hv)).1
    simp only [hpart] at huv
    exact (hg _ (P.part_mem.2 (hXs hv))).1
      (mem_coe.2 (mem_inter.2 ⟨hpart ▸ P.mem_part (hXs hu), hu⟩))
      (mem_coe.2 (mem_inter.2 ⟨P.mem_part (hXs hv), hv⟩)) huv
  · simpa only [P.part_eq_of_mem hA hvA] using (mem_sdiff.1 (hmaps hvX)).1

/-- If every part of `P` has an even number of elements, some subset of `s` meets every part in
exactly half of its elements. -/
theorem exists_two_mul_card_inter_eq (h : ∀ A ∈ P.parts, Even #A) :
    ∃ X ⊆ s, ∀ A ∈ P.parts, 2 * #(A ∩ X) = #A := by
  have hhalf (A : Finset α) : ∃ B ⊆ A, A ∈ P.parts → 2 * #B = #A := by
    by_cases hA : A ∈ P.parts
    · obtain ⟨B, hBA, hB⟩ := exists_subset_card_eq (Nat.div_le_self #A 2)
      exact ⟨B, hBA, fun _ ↦ by rw [hB]; exact Nat.two_mul_div_two_of_even (h A hA)⟩
    · exact ⟨∅, empty_subset _, fun h ↦ (hA h).elim⟩
  choose B hBA hB using hhalf
  refine ⟨P.parts.biUnion B, biUnion_subset.2 fun A hA ↦ (hBA A).trans (P.le hA),
    fun A hA ↦ ?_⟩
  -- An element of `A` lies in the half `B A'` of its own part only.
  have : A ∩ P.parts.biUnion B = B A := by
    ext v
    simp only [mem_inter, mem_biUnion]
    refine ⟨fun ⟨hvA, A', hA', hv⟩ ↦ ?_, fun hv ↦ ⟨hBA A hv, A, hA, hv⟩⟩
    rwa [P.eq_of_mem_parts hA hA' hvA (hBA A' hv)]
  rw [this, hB A hA]

end FinsetRefinement

section LinearOrder

open scoped Finset

variable {α : Type*} [LinearOrder α] {s : Finset α} (P : Finpartition s)

/-- A finite partition of a finite set in a linear order has as many parts as there are points
that are the greatest point of their part. -/
theorem card_filter_forall_mem_part_le : #{x ∈ s | ∀ y ∈ P.part x, y ≤ x} = #P.parts := by
  refine P.card_filter_eq_card_parts fun B hB => ?_
  have hne := P.nonempty_of_mem_parts hB
  refine ⟨B.max' hne, ⟨B.max'_mem hne, fun y hy => ?_⟩, fun x ⟨hxB, hx⟩ => ?_⟩
  · exact B.le_max' y (P.part_eq_of_mem hB (B.max'_mem hne) ▸ hy)
  · exact le_antisymm (B.le_max' x hxB) (hx _ (P.part_eq_of_mem hB hxB ▸ B.max'_mem hne))

/-- A finite partition of a finite set in a linear order has as many parts as there are points
that are the least point of their part. -/
theorem card_filter_forall_mem_part_ge : #{x ∈ s | ∀ y ∈ P.part x, x ≤ y} = #P.parts := by
  refine P.card_filter_eq_card_parts fun B hB => ?_
  have hne := P.nonempty_of_mem_parts hB
  refine ⟨B.min' hne, ⟨B.min'_mem hne, fun y hy => ?_⟩, fun x ⟨hxB, hx⟩ => ?_⟩
  · exact B.min'_le y (P.part_eq_of_mem hB (B.min'_mem hne) ▸ hy)
  · exact le_antisymm (hx _ (P.part_eq_of_mem hB hxB ▸ B.min'_mem hne)) (B.min'_le x hxB)

/-- If `m` is the first and `x` the last point of the part of `m`, then the part of `m` is its part
in the restriction to the points before `x`, with `x` adjoined. -/
theorem part_eq_insert_part_restrict {m x : α} (hm : ∀ y ∈ P.part m, m ≤ y) (hxm : x ∈ P.part m)
    (hmax : ∀ y ∈ P.part m, y ≤ x) :
    P.part m = insert x ((P.restrict (filter_subset (· < x) s)).part m) := by
  ext y
  rw [mem_insert]
  by_cases hmx : m < x
  · have hmt : m ∈ {y ∈ s | y < x} := mem_filter.2 ⟨P.part_nonempty.1 ⟨x, hxm⟩, hmx⟩
    rw [part_restrict _ _ hmt, mem_inter, mem_filter]
    refine ⟨fun hy => (hmax y hy).eq_or_lt.imp id fun hyx => ⟨hy, P.part_subset m hy, hyx⟩, ?_⟩
    rintro (rfl | ⟨hy, -⟩)
    exacts [hxm, hy]
  · have hmt : m ∉ {y ∈ s | y < x} := fun h => hmx (mem_filter.1 h).2
    rw [(P.restrict _).part_eq_empty.2 hmt, or_iff_left (notMem_empty y)]
    refine ⟨fun hy => le_antisymm (hmax y hy) ?_, by rintro rfl; exact hxm⟩
    exact (not_lt.1 hmx).trans (hm y hy)

/-- If `x > m` is the last point of the part of `m`, the part of `m` is the pair `{m, x}` exactly
when `m` is its only point before `x`. -/
theorem part_eq_pair_iff_inter_filter_lt_eq_singleton {m x : α}
    (hxm : x ∈ P.part m) (hmax : ∀ y ∈ P.part m, y ≤ x) (hmx : m < x) :
    P.part m = {m, x} ↔ P.part m ∩ {y ∈ s | y < x} = {m} := by
  have hms : m ∈ s := P.part_nonempty.1 ⟨x, hxm⟩
  refine ⟨fun h => ?_, fun h => Subset.antisymm (fun y hy => ?_) ?_⟩
  · rw [h]
    ext y
    simp only [mem_inter, mem_insert, mem_singleton, mem_filter]
    constructor
    · rintro ⟨rfl | rfl, -, hy⟩
      exacts [rfl, absurd hy (lt_irrefl _)]
    · rintro rfl
      exact ⟨Or.inl rfl, hms, hmx⟩
  · rcases (hmax y hy).lt_or_eq with hyx | rfl
    · exact mem_insert.2 <| Or.inl <| mem_singleton.1 <|
        h ▸ mem_inter.2 ⟨hy, mem_filter.2 ⟨P.part_subset m hy, hyx⟩⟩
    · exact mem_insert.2 <| Or.inr <| mem_singleton_self _
  · exact insert_subset (P.mem_part_self.2 hms) (singleton_subset_iff.2 hxm)

end LinearOrder

section PairSplit

/-! ### The partition with one pair part, and the partition into a subset and its complement -/

variable {α : Type*} [DecidableEq α] {s C : Finset α} {i j : α}

/-- The partition of `s` with the part `{i, j}`, all other points forming singletons. -/
noncomputable def pairPartition (s : Finset α) (i j : α) (hij : {i, j} ⊆ s) : Finpartition s :=
  (⊥ : Finpartition (s \ {i, j})).extend (insert_nonempty i {j}).ne_empty sdiff_disjoint
    (sdiff_union_of_subset hij)

/-- The parts of `pairPartition s i j` are `{i, j}` and the singletons of the other points. -/
theorem mem_parts_pairPartition {hij : {i, j} ⊆ s} {B : Finset α} :
    B ∈ (pairPartition s i j hij).parts ↔ B = {i, j} ∨ ∃ k ∈ s \ {i, j}, {k} = B := by
  rw [pairPartition, extend_parts, mem_insert, mem_bot_iff]

/-- A part of `pairPartition s i j` with two different points is `{i, j}`. -/
theorem eq_pair_of_mem_parts_pairPartition {hij : {i, j} ⊆ s} {B : Finset α}
    (hB : B ∈ (pairPartition s i j hij).parts) {a c : α} (ha : a ∈ B) (hc : c ∈ B)
    (hac : a ≠ c) : B = {i, j} := by
  obtain h | ⟨k, -, rfl⟩ := mem_parts_pairPartition.1 hB
  · exact h
  · rw [mem_singleton] at ha hc
    exact absurd (ha.trans hc.symm) hac

/-- The part of `pairPartition s i j` through `i` is `{i, j}`. -/
@[simp]
theorem part_pairPartition (hij : {i, j} ⊆ s) : (pairPartition s i j hij).part i = {i, j} :=
  part_eq_of_mem _ (mem_parts_pairPartition.2 (Or.inl rfl)) (mem_insert_self i _)

/-- A partition in which `i` and `j` share a part is coarser than `pairPartition s i j`. -/
theorem pairPartition_le {hij : {i, j} ⊆ s} {R : Finpartition s} (hR : j ∈ R.part i) :
    pairPartition s i j hij ≤ R := by
  have hi : i ∈ s := hij (mem_insert_self i _)
  refine fun B hB => ?_
  obtain rfl | ⟨k, hk, rfl⟩ := mem_parts_pairPartition.1 hB
  · refine ⟨R.part i, R.part_mem.2 hi, fun z hz => ?_⟩
    rcases mem_insert.1 hz with rfl | hz
    exacts [R.mem_part_self.2 hi, mem_singleton.1 hz ▸ hR]
  · exact ⟨R.part k, R.part_mem.2 (sdiff_subset hk),
      singleton_subset_iff.2 (R.mem_part_self.2 (sdiff_subset hk))⟩

/-- For `i ≠ j`, `pairPartition s i j` is not the partition into singletons. -/
theorem pairPartition_ne_bot {hij : {i, j} ⊆ s} (hne : i ≠ j) :
    pairPartition s i j hij ≠ ⊥ := fun h => by
  have h' : {i, j} ∈ (pairPartition s i j hij).parts := mem_parts_pairPartition.2 (Or.inl rfl)
  rw [h, mem_bot_iff] at h'
  obtain ⟨k, -, hk⟩ := h'
  exact hne ((mem_singleton.1 (hk ▸ mem_insert_self i _)).trans
    (mem_singleton.1 (hk ▸ mem_insert_of_mem (mem_singleton_self j))).symm)

/-- The partition of `s` into a nonempty part `C ⊆ s` and the rest `s \ C`. -/
noncomputable def splitPartition (s C : Finset α) (hC : C.Nonempty) (hCs : C ⊆ s) :
    Finpartition s :=
  (⊤ : Finpartition (s \ C)).extend hC.ne_empty sdiff_disjoint (sdiff_union_of_subset hCs)

variable {hC : C.Nonempty} {hCs : C ⊆ s}

/-- When `s \ C` is nonempty, the parts of `splitPartition s C` are `C` and `s \ C`. -/
theorem parts_splitPartition (hsC : (s \ C).Nonempty) :
    (splitPartition s C hC hCs).parts = {C, s \ C} := by
  rw [splitPartition, extend_parts, parts_top hsC.ne_empty]

/-- The part of `splitPartition s C` through a point of `C` is `C`. -/
@[simp]
theorem part_splitPartition_of_mem {z : α} (hz : z ∈ C) :
    (splitPartition s C hC hCs).part z = C :=
  part_eq_of_mem _ (by simp [splitPartition]) hz

/-- The part of `splitPartition s C` through a point of `s` outside `C` is `s \ C`. -/
@[simp]
theorem part_splitPartition_of_notMem {z : α} (hz : z ∈ s) (hzC : z ∉ C) :
    (splitPartition s C hC hCs).part z = s \ C := by
  have hzsC : z ∈ s \ C := mem_sdiff.2 ⟨hz, hzC⟩
  exact part_eq_of_mem _
    (by rw [parts_splitPartition ⟨z, hzsC⟩]; exact mem_insert_of_mem (mem_singleton_self _)) hzsC

end PairSplit

section Atomise

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- Each part of `atomise s F` lies inside or outside each member of `F`. -/
theorem subset_or_disjoint_of_mem_atomise {F : Finset (Finset α)} {t u : Finset α}
    (ht : t ∈ (atomise s F).parts) (hu : u ∈ F) : t ⊆ u ∨ Disjoint t u := by
  obtain ⟨-, R, -, rfl⟩ := mem_atomise.1 ht
  by_cases huR : u ∈ R
  · exact Or.inl fun i hi ↦ ((Finset.mem_filter.1 hi).2 u hu).1 huR
  · exact Or.inr <| Finset.disjoint_left.2 fun i hi hiu ↦
      huR (((Finset.mem_filter.1 hi).2 u hu).2 hiu)

/-- Each part of a common refinement `P ⊓ atomise s F` lies inside or outside each member of
`F`. -/
theorem subset_or_disjoint_of_mem_inf_atomise {P : Finpartition s} {F : Finset (Finset α)}
    {t u : Finset α} (ht : t ∈ (P ⊓ atomise s F).parts) (hu : u ∈ F) : t ⊆ u ∨ Disjoint t u := by
  obtain ⟨T, hT, htT⟩ := (inf_le_right : P ⊓ atomise s F ≤ atomise s F) ht
  exact (subset_or_disjoint_of_mem_atomise hT hu).imp htT.trans (Disjoint.mono_left htT)

/-- Cutting a partition along `F` and refining by the atoms gives at most `#P.parts * 2 ^ #F`
parts. -/
theorem card_parts_inf_atomise_le (P : Finpartition s) (F : Finset (Finset α)) :
    #(P ⊓ atomise s F).parts ≤ #P.parts * 2 ^ #F :=
  (card_parts_inf_le_mul P _).trans (Nat.mul_le_mul_left _ card_atomise_le)

end Atomise

section Comap

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Finset α} {f : α → β}
  {P Q : Finpartition (s.image f)}

omit [DecidableEq α] in
/-- The image under `f` of the preimage in `s` of a part `C` of a finite partition of `f '' s` is
`C`. -/
theorem image_filter_mem_of_mem_parts {C : Finset β} (hC : C ∈ P.parts) :
    {x ∈ s | f x ∈ C}.image f = C :=
  filter_image.symm.trans <| filter_mem_eq_inter.trans <| inter_eq_right.2 (P.le hC)

omit [DecidableEq α] in
/-- Taking preimages in `s` along `f` is injective on the parts of a finite partition of
`f '' s`. -/
private theorem filter_mem_injOn_parts (P : Finpartition (s.image f)) :
    Set.InjOn (fun C => {x ∈ s | f x ∈ C}) (P.parts : Set (Finset β)) :=
  fun _ hC _ hD hCD => by
    dsimp only at hCD
    rw [← image_filter_mem_of_mem_parts hC, hCD, image_filter_mem_of_mem_parts hD]

variable (f) in
/-- The pullback along `f` of a finite partition `P` of the image `f '' s`: the partition of `s`
whose parts are the preimages in `s` of the parts of `P`, so that two points of `s` lie in a common
part exactly when their images do. -/
def comap (P : Finpartition (s.image f)) : Finpartition s where
  parts := P.parts.image fun C => {x ∈ s | f x ∈ C}
  supIndep := by
    rw [supIndep_iff_pairwiseDisjoint]
    rintro _ hX _ hY hXY
    obtain ⟨C, hC, rfl⟩ := mem_image.1 (mem_coe.1 hX)
    obtain ⟨D, hD, rfl⟩ := mem_image.1 (mem_coe.1 hY)
    refine disjoint_left.2 fun x hxC hxD => hXY ?_
    rw [P.eq_of_mem_parts hC hD (mem_filter.1 hxC).2 (mem_filter.1 hxD).2]
  sup_parts := by
    ext x
    simp only [sup_image, Function.id_comp, mem_sup, mem_filter]
    refine ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ?_⟩
    obtain ⟨C, hC, hxC⟩ := P.exists_mem (mem_image_of_mem f hx)
    exact ⟨C, hC, hx, hxC⟩
  bot_notMem h := by
    obtain ⟨C, hC, hCe⟩ := mem_image.1 h
    exact P.ne_empty hC (by rw [← image_filter_mem_of_mem_parts hC, hCe, bot_eq_empty, image_empty])

variable (f) in
/-- The parts of the pullback `P.comap f` are the preimages in `s` of the parts of `P`. -/
theorem parts_comap (P : Finpartition (s.image f)) :
    (P.comap f).parts = P.parts.image fun C => {x ∈ s | f x ∈ C} :=
  (rfl)

/-- Pulling back a finite partition of `f '' s` along `f` preserves the number of parts. -/
@[simp]
theorem card_parts_comap (P : Finpartition (s.image f)) :
    #(P.comap f).parts = #P.parts := by
  rw [parts_comap, card_image_of_injOn P.filter_mem_injOn_parts]

/-- The part of the pullback `P.comap f` through a point `x` of `s` consists of the points of `s`
whose images lie in the part of `P` through `f x`. -/
theorem part_comap {x : α} (hx : x ∈ s) :
    (P.comap f).part x = {y ∈ s | f y ∈ P.part (f x)} :=
  part_eq_of_mem _ (mem_image_of_mem _ (P.part_mem.2 (mem_image_of_mem f hx)))
    (mem_filter.2 ⟨hx, P.mem_part_self.2 (mem_image_of_mem f hx)⟩)

/-- Two points of `s` lie in a common part of the pullback `P.comap f` exactly when their images
lie in a common part of `P`. -/
theorem mem_part_comap {x y : α} (hx : x ∈ s) :
    y ∈ (P.comap f).part x ↔ y ∈ s ∧ f y ∈ P.part (f x) := by
  rw [part_comap hx, mem_filter]

/-- A product over the parts of the pullback `P.comap f` is the product over the parts `C` of `P`
of their preimages `{x ∈ s | f x ∈ C}`. -/
theorem prod_parts_comap {M : Type*} [CommMonoid M] (P : Finpartition (s.image f))
    (g : Finset α → M) :
    ∏ X ∈ (P.comap f).parts, g X = ∏ C ∈ P.parts, g {x ∈ s | f x ∈ C} := by
  rw [parts_comap, prod_image fun _ hC _ hD hCD => P.filter_mem_injOn_parts hC hD hCD]

/-- Pulling back a finite partition `P` of `univ` along an equivalence `g`, after identifying
`univ` with its image under `g`, moves each part of `P` along `g.symm`. -/
theorem parts_comap_copy_equiv [Fintype α] [Fintype β] (P : Finpartition (univ : Finset β))
    (g : α ≃ β) :
    ((P.copy (image_univ_equiv g).symm).comap g).parts =
      P.parts.image fun B => B.map g.symm.toEmbedding := by
  rw [parts_comap, copy_parts]
  refine image_congr fun B _ => ?_
  ext x
  simp [mem_map_equiv]

/-- Pulling back a finite partition `P` of `univ` along an equivalence `g`, after identifying
`univ` with its image under `g`, sends the part through `x` to the image under `g.symm` of the
part of `P` through `g x`. -/
@[simp]
theorem part_comap_copy_equiv [Fintype α] [Fintype β] (P : Finpartition (univ : Finset β))
    (g : α ≃ β) (x : α) :
    ((P.copy (image_univ_equiv g).symm).comap g).part x =
      (P.part (g x)).map g.symm.toEmbedding := by
  have hcopy : (P.copy (image_univ_equiv g).symm).part (g x) = P.part (g x) :=
    part_eq_of_mem _ (by simp) (P.mem_part (mem_univ (g x)))
  ext y
  rw [part_comap (mem_univ _), mem_filter, hcopy, mem_map_equiv]
  simp

/-- Pulling back along `f` reflects and preserves refinement. -/
@[simp]
theorem comap_le_comap_iff : P.comap f ≤ Q.comap f ↔ P ≤ Q := by
  refine ⟨fun h C hC => ?_, fun h X hX => ?_⟩
  · obtain ⟨D', hD', hCD⟩ := h (mem_image_of_mem (fun C => {x ∈ s | f x ∈ C}) hC)
    obtain ⟨D, hD, rfl⟩ := mem_image.1 hD'
    refine ⟨D, hD, ?_⟩
    rw [← image_filter_mem_of_mem_parts hC, ← image_filter_mem_of_mem_parts hD]
    exact image_subset_image hCD
  · obtain ⟨C, hC, rfl⟩ := mem_image.1 hX
    obtain ⟨D, hD, hCD⟩ := h hC
    exact ⟨_, mem_image_of_mem _ hD, fun x hx =>
      mem_filter.2 ⟨(mem_filter.1 hx).1, hCD (mem_filter.1 hx).2⟩⟩

/-- Pulling back along `f` is monotone. -/
@[gcongr]
theorem comap_mono (h : P ≤ Q) : P.comap f ≤ Q.comap f :=
  comap_le_comap_iff.2 h

/-- Pulling back along `f` is injective. -/
theorem comap_injective :
    Function.Injective (comap f : Finpartition (s.image f) → Finpartition s) :=
  fun _ _ h => le_antisymm (comap_le_comap_iff.1 h.le) (comap_le_comap_iff.1 h.ge)

@[simp]
theorem comap_inj : P.comap f = Q.comap f ↔ P = Q :=
  comap_injective.eq_iff

/-- The pullback of the coarsest partition of `f '' s` is the coarsest partition of `s`. -/
@[simp]
theorem comap_top : (⊤ : Finpartition (s.image f)).comap f = ⊤ := by
  refine top_le_iff.1 fun X hX => ?_
  have hXs := mem_singleton.1 (parts_top_subset s hX)
  have hs : s.image f ≠ ∅ :=
    (image_nonempty.2 (nonempty_of_ne_empty (hXs ▸ (⊤ : Finpartition s).ne_empty hX))).ne_empty
  rw [hXs]
  refine ⟨_, mem_image_of_mem _ (by rw [parts_top hs]; exact mem_singleton_self _), fun x hx =>
    mem_filter.2 ⟨hx, mem_image_of_mem f hx⟩⟩

/-- The parts of the pullback of the finest partition of `f '' s` are the fibres of `f` in `s`. -/
theorem part_comap_bot {x : α} (hx : x ∈ s) :
    ((⊥ : Finpartition (s.image f)).comap f).part x = {y ∈ s | f y = f x} := by
  rw [part_comap hx, part_eq_of_mem _ (mem_bot_iff.2 ⟨f x, mem_image_of_mem f hx, rfl⟩)
    (mem_singleton_self (f x))]
  simp only [mem_singleton]

/-- Pulling back the finest partition of `f '' s` along a map injective on `s` gives the finest
partition of `s`. -/
theorem comap_bot_of_injOn (hf : Set.InjOn f s) : (⊥ : Finpartition (s.image f)).comap f = ⊥ :=
  ext_of_part fun x hx => by
    rw [part_comap_bot hx, part_bot hx]
    ext y
    simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hy, hxy⟩ => hf hy hx hxy, by rintro rfl; exact ⟨hx, rfl⟩⟩

/-- If a finite partition `Q` of `s` is coarser than the partition into the fibres of `f`, then a
point of `s` with the same image as a point of a part `B` of `Q` lies in `B`. -/
private theorem mem_of_comap_bot_le {Q : Finpartition s}
    (h : (⊥ : Finpartition (s.image f)).comap f ≤ Q) {B : Finset α} (hB : B ∈ Q.parts) {x y : α}
    (hx : x ∈ B) (hy : y ∈ s) (hxy : f y = f x) : y ∈ B := by
  rw [← Q.part_eq_of_mem hB hx]
  refine part_mono h x ?_
  rw [part_comap_bot (Q.le hB hx)]
  exact mem_filter.2 ⟨hy, hxy⟩

variable (f) in
/-- The pushforward along `f` of a finite partition `Q` of `s` that is coarser than the partition
of `s` into the fibres of `f`: the partition of `f '' s` into the images of the parts of `Q`. -/
def pushforward (Q : Finpartition s) (h : (⊥ : Finpartition (s.image f)).comap f ≤ Q) :
    Finpartition (s.image f) where
  parts := Q.parts.image (image f)
  supIndep := by
    rw [supIndep_iff_pairwiseDisjoint]
    rintro _ hX _ hY hXY
    obtain ⟨B, hB, rfl⟩ := mem_image.1 (mem_coe.1 hX)
    obtain ⟨C, hC, rfl⟩ := mem_image.1 (mem_coe.1 hY)
    refine disjoint_left.2 fun z hzB hzC => hXY ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hzB
    obtain ⟨y, hy, hyx⟩ := mem_image.1 hzC
    rw [Q.eq_of_mem_parts hB hC hx (mem_of_comap_bot_le h hC hy (Q.le hB hx) hyx.symm)]
  sup_parts := by
    rw [sup_image, Function.id_comp, sup_eq_biUnion]
    exact biUnion_image.symm.trans (congrArg (image f) Q.biUnion_parts)
  bot_notMem hB := by
    obtain ⟨B, hB, hBe⟩ := mem_image.1 hB
    exact Q.ne_empty hB (image_eq_empty.1 hBe)

variable (f) in
/-- The parts of the pushforward `Q.pushforward f h` are the images of the parts of `Q`. -/
theorem parts_pushforward (Q : Finpartition s) (h : (⊥ : Finpartition (s.image f)).comap f ≤ Q) :
    (Q.pushforward f h).parts = Q.parts.image (image f) :=
  (rfl)

/-- Pulling back the pushforward of a finite partition `Q` of `s` that is coarser than the
partition into the fibres of `f` recovers `Q`. -/
@[simp]
theorem comap_pushforward {Q : Finpartition s} (h : (⊥ : Finpartition (s.image f)).comap f ≤ Q) :
    (Q.pushforward f h).comap f = Q := by
  refine Finpartition.ext ?_
  rw [parts_comap, parts_pushforward, image_image]
  refine (image_congr fun B hB => ?_).trans image_id
  ext x
  simp only [Function.comp_apply, mem_filter, mem_image, id]
  exact ⟨fun ⟨hx, y, hy, hyx⟩ => mem_of_comap_bot_le h hB hy hx hyx.symm,
    fun hx => ⟨Q.le hB hx, x, hx, rfl⟩⟩

/-- Pushing forward the pullback of a finite partition `P` of `f '' s` recovers `P`. -/
@[simp]
theorem pushforward_comap (P : Finpartition (s.image f))
    (h : (⊥ : Finpartition (s.image f)).comap f ≤ P.comap f) :
    (P.comap f).pushforward f h = P := by
  refine Finpartition.ext ?_
  rw [parts_pushforward, parts_comap, image_image]
  exact (image_congr fun C hC => image_filter_mem_of_mem_parts hC).trans image_id

/-- A finite partition `Q` of `s` is a pullback along `f` exactly when it is coarser than the
partition of `s` into the fibres of `f`; it is then the pullback of its pushforward
`Q.pushforward f h`. -/
theorem exists_comap_eq_iff {Q : Finpartition s} :
    (∃ P : Finpartition (s.image f), P.comap f = Q) ↔
      (⊥ : Finpartition (s.image f)).comap f ≤ Q :=
  ⟨fun ⟨_, hP⟩ => hP ▸ comap_mono bot_le, fun h => ⟨_, comap_pushforward h⟩⟩

end Comap

end Finpartition

namespace Finpartition

open Finset

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty β]
  [DecidableRel (Setoid.ker (Prod.fst : α × β → α))]

/-- The partition of `α × β` into the fibers of the first coordinate has the cells
`{A} ×ˢ univ`, one for each `A : α`. -/
theorem ofSetoid_ker_fst_parts :
    (ofSetoid (Setoid.ker (Prod.fst : α × β → α))).parts =
      univ.image (fun A : α ↦ {A} ×ˢ (univ : Finset β)) := by
  have hfilter (x : α × β) :
      {y ∈ (univ : Finset (α × β)) | x.1 = y.1} = {x.1} ×ˢ univ := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true, eq_comm]
  simp only [ofSetoid, ofSetSetoid_parts, Setoid.ker_def, hfilter]
  ext B
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, hx⟩, fun ⟨A, hA⟩ ↦ ⟨(A, Classical.arbitrary β), hA⟩⟩

/-- Every cell of the partition of `α × β` into the fibers of the first coordinate has
`Fintype.card β` elements. -/
theorem card_of_mem_ofSetoid_ker_fst_parts {B : Finset (α × β)}
    (hB : B ∈ (ofSetoid (Setoid.ker (Prod.fst : α × β → α))).parts) :
    #B = Fintype.card β := by
  obtain ⟨A, -, rfl⟩ := mem_image.1 (ofSetoid_ker_fst_parts (α := α) (β := β) ▸ hB)
  simp

/-- The partition of `α × β` into the fibers of the first coordinate has `Fintype.card α` cells. -/
@[simp]
theorem card_ofSetoid_ker_fst_parts :
    #(ofSetoid (Setoid.ker (Prod.fst : α × β → α))).parts = Fintype.card α := by
  rw [ofSetoid_ker_fst_parts, card_image_of_injective, card_univ]
  intro A B h
  have hmem : (A, Classical.arbitrary β) ∈ {A} ×ˢ (univ : Finset β) := by simp
  simp only at h
  rw [h] at hmem
  simpa only [mem_product, mem_singleton, mem_univ, and_true] using hmem

end Finpartition

namespace Finpartition

open Finset

/-! ### Partitions into parts of equal size -/

variable {α : Type*} [DecidableEq α] {m : ℕ}

/-- **The number of parts** of a partition of `s` into parts of `m` elements is `#s / m`. For
`m = 0` there are no parts. -/
theorem card_parts_eq_card_div {s : Finset α} {P : Finpartition s} (hP : ∀ B ∈ P.parts, #B = m) :
    #P.parts = #s / m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.div_zero, card_eq_zero, eq_empty_iff_forall_notMem]
    exact fun B hB => P.ne_empty hB (card_eq_zero.1 (hP B hB))
  · refine Nat.eq_div_of_mul_eq_left hm.ne' ?_
    rw [← P.sum_card_parts, sum_const_nat hP]

/-- **A finite type has a partition into parts of `m` elements** whenever `m` divides its
cardinality. -/
theorem exists_forall_card_eq_of_dvd [Fintype α] (h : m ∣ Fintype.card α) :
    ∃ P : Finpartition (univ : Finset α), ∀ B ∈ P.parts, #B = m := by
  obtain ⟨n, hn⟩ := h
  rcases eq_or_ne m 0 with rfl | hm
  · -- `α` is empty, so no partition of it has a part.
    rw [Nat.zero_mul, Fintype.card_eq_zero_iff] at hn
    exact ⟨⊥, fun B hB => absurd (Finpartition.nonempty_of_mem_parts _ hB)
      (by rw [eq_empty_of_isEmpty B]; exact not_nonempty_empty)⟩
  · -- Pull back the partition of `Fin n × Fin m` into the fibres of the first coordinate.
    classical
    have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    let e : α ≃ Fin n × Fin m := Fintype.equivOfCardEq <| by
      rw [hn, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
    refine ⟨((ofSetoid (Setoid.ker (Prod.fst : Fin n × Fin m → Fin n))).copy
      (image_univ_equiv e).symm).comap e, fun B hB => ?_⟩
    rw [parts_comap_copy_equiv, mem_image] at hB
    obtain ⟨A, hA, rfl⟩ := hB
    rw [card_map, card_of_mem_ofSetoid_ker_fst_parts hA, Fintype.card_fin]

end Finpartition
