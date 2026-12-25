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
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Range

/-!
# Finite partition helpers

This file contains general-purpose constructions and facts about finite partitions, organized along
the order hierarchy:

* **Lattices and refinement:** unfolding and decidability of the refinement order, the coarsest
  partition (`Finpartition.parts_top`, `Finpartition.eq_top_of_mem_parts`,
  `Finpartition.card_parts_eq_one_iff`), the dichotomy `Finpartition.le_or_disjoint_of_le` for parts
  of a refinement, the parts below a supremum of parts (`Finpartition.filter_le_sup_id_eq`), the
  fact that a coarse part is determined by the fine parts below it
  (`Finpartition.injOn_filter_le`), and the coarse parent `Finpartition.refinementParent` with its
  double-sum grouping formula.
* **Modular lattices:** refinement relations, monotonicity, and sums/products for
  `Finpartition.bind`; the reconstruction of each coarse part as the supremum of the fine parts
  below it (`Finpartition.sup_filter_le_eq_of_le`, `Finpartition.sup_filter_refinementParent_eq`);
  and the fact that a refinement with no more parts than the coarser partition equals it
  (`Finpartition.eq_of_le_of_card_parts_le`), so that a strictly coarser partition has strictly
  fewer parts (`Finpartition.card_parts_strictAnti`).
* **Distributive lattices and generalized Boolean algebras:** cardinality bounds for common
  refinements, `Finpartition.sup_filter_le_eq`, interaction of `Finpartition.restrict` with parts,
  `Finpartition.extend`, `Finpartition.bind`, and complementary or union-of-parts cuts
  (`Finpartition.parts_restrict_of_forall_le_or_disjoint`,
  `Finpartition.parts_restrict_of_disjoint_sup`), products and sums over the partitions with a
  given part (`Finpartition.prod_filter_mem_parts_erase`), the two-piece cut
  `Finpartition.splitPartition` with its refinement criterion `Finpartition.le_splitPartition_iff`,
  and the common refinement of finitely many cuts relative to any ambient element
  (`Finpartition.exists_forall_le_or_disjoint`).
* **Set partitions:** the partition `Finpartition.ofFibers` into fibres of a map to a finite type,
  the associated `Finpartition.indexedPartition`, covering and uniqueness of parts
  (`Finpartition.sUnion_parts`, `Finpartition.existsUnique_mem_set`), and refinement relations
  (`Finpartition.inter_part_eq_self_or_eq_empty_of_le`, `Finpartition.eq_sUnion_of_le`).
* **Finset partitions:** regrouping products and multisets by parts (`Finpartition.prod_prod_parts`,
  `Finpartition.map_val_eq_sum_parts`), counting parts of equal size
  (`Finpartition.card_parts_eq_card_div`), the part through a point as an element of the parts
  (`Finpartition.partOf`), and `Finpartition.part` lemmas (monotonicity,
  extensionality, comparison with `Finpartition.ofSetoid`, interaction with `copy`, `⊤`, `⊥`, `⊓`,
  `restrict`, and `bind`), cardinality bounds (`Finpartition.sum_sq_card_parts_le`), the fact that a
  set with at most two elements has only the finest and coarsest partitions
  (`Finpartition.eq_bot_or_eq_top_of_card_le_two`), injective maps into complements
  (`Finpartition.exists_injOn_mem_notMem`), and exact half-traces for even-sized parts
  (`Finpartition.exists_two_mul_card_inter_eq`).
* **Partial and linear orders:** in a partial order, describing a part via restriction below its
  greatest element when the required extrema exist (using its least element as the base point in
  the insertion formula); in a linear order, counting parts by their least or greatest elements.
* **Special finset partitions:** `Finpartition.pairPartition`, pointwise parts of
  `Finpartition.splitPartition`, `Finpartition.atomise` refinements, pullback `Finpartition.comap`
  and pushforward `Finpartition.pushforward`, and the partition of `α × β` into fibres of
  `Prod.fst` (`Finpartition.ofSetoid_ker_fst_parts`). Pullback along an injective map preserves
  part sizes (`Finpartition.map_card_parts_comap`), so a sum or product over the partitions of a
  finset of a function of the part sizes depends only on its size
  (`Finset.sum_finpartition_eq_of_card_eq`, `Finset.prod_finpartition_eq_of_card_eq`). Such a sum
  or product can be grouped by the number of parts
  (`Finset.sum_finpartition_eq_sum_range_card_parts`,
  `Finset.prod_finpartition_eq_prod_range_card_parts`).

`Finpartition.ofSetoid_eq_iff` generalizes `permCyclePartition_eq_iff` of
`EnumerativeCombinatorics/ExponentialFormula/PermutationFormula.lean` in
<https://github.com/AxiomMath/EnumerativeCombinatorics> (Apache-2.0, C. Defant), commit
`21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, from the cycles of a permutation to any setoid.
-/

public section

namespace Finpartition

open Finset

section Lattice

variable {α : Type*} [Lattice α] [OrderBot α] {a : α} {P Q : Finpartition a}

/-- Unfolding of the refinement order: `P ≤ Q` when each part of `P` lies below a part of `Q`. -/
theorem le_def : P ≤ Q ↔ ∀ b ∈ P.parts, ∃ c ∈ Q.parts, b ≤ c :=
  Iff.rfl

/-- Refinement of finite partitions is decidable when the order on parts is. -/
instance instDecidableLE [DecidableLE α] : DecidableLE (Finpartition a) :=
  fun _ _ => decidable_of_iff _ le_def.symm

/-- The coarsest finite partition of a non-bottom element `a` has the single part `a`. -/
@[simp]
theorem parts_top [Decidable (a = ⊥)] (ha : a ≠ ⊥) : (⊤ : Finpartition a).parts = {a} := by
  refine (parts_top_subset a).antisymm ?_
  obtain ⟨b, hb⟩ := parts_nonempty ⊤ ha
  obtain rfl := Finset.mem_singleton.1 (parts_top_subset a hb)
  exact Finset.singleton_subset_iff.2 hb

/-- A finite partition of `a` that has `a` itself as a part is the partition into one part. -/
theorem eq_top_of_mem_parts [Decidable (a = ⊥)] (h : a ∈ P.parts) : P = ⊤ :=
  top_le_iff.1 (le_def.2 fun _ hb => ⟨a, h, (Finset.mem_singleton.1 (parts_top_subset a hb)).le⟩)

/-- Copying the coarsest partition along an equality gives the coarsest partition. -/
@[simp]
theorem copy_top {b : α} [da : Decidable (a = ⊥)] [db : Decidable (b = ⊥)] (h : a = b) :
    (⊤ : Finpartition a).copy h = ⊤ := by
  subst h
  obtain rfl := Subsingleton.elim da db
  exact Finpartition.ext (copy_parts _ rfl)

/-- A finite partition of a non-bottom element `a` has exactly one part if and only if it is the
coarsest partition. -/
theorem card_parts_eq_one_iff [Decidable (a = ⊥)] (ha : a ≠ ⊥) : P.parts.card = 1 ↔ P = ⊤ := by
  refine ⟨fun h => ?_, fun h => by rw [h, parts_top ha, Finset.card_singleton]⟩
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h
  obtain rfl : b = a := by simpa [hb] using P.sup_parts
  exact eq_top_of_mem_parts (by simp [hb])

/-- Two parts of a finite partition with a common non-bottom lower bound are equal. -/
theorem eq_of_le_of_le_of_ne_bot {b c x : α} (hb : b ∈ P.parts) (hc : c ∈ P.parts)
    (hxb : x ≤ b) (hxc : x ≤ c) (hx : x ≠ ⊥) : b = c :=
  P.disjoint.elim' hb hc (ne_bot_of_le_ne_bot hx (le_inf hxb hxc))

/-- Under refinement, a part of the finer partition either lies below a given part of the coarser
one or is disjoint from it. -/
theorem le_or_disjoint_of_le (h : Q ≤ P) {q p : α} (hq : q ∈ Q.parts) (hp : p ∈ P.parts) :
    q ≤ p ∨ Disjoint q p := by
  obtain ⟨p', hp', hqp'⟩ := le_def.1 h q hq
  by_cases hp'p : p' = p
  · exact Or.inl (hp'p ▸ hqp')
  · exact Or.inr ((P.disjoint hp' hp hp'p).mono_left hqp')

/-- Under refinement, a part of the finer partition lies below a part of the coarser one as soon as
the two have a common non-bottom lower bound. -/
theorem le_of_le_of_le_of_ne_bot (h : Q ≤ P) {q p x : α} (hq : q ∈ Q.parts) (hp : p ∈ P.parts)
    (hxq : x ≤ q) (hxp : x ≤ p) (hx : x ≠ ⊥) : q ≤ p :=
  (le_or_disjoint_of_le h hq hp).resolve_right fun hqp => hx (le_bot_iff.1 (hqp hxq hxp))

/-- In a finite partition, the only parts below a supremum of parts are those parts themselves. -/
theorem filter_le_sup_id_eq (P : Finpartition a) {t : Finset α}
    [DecidablePred (· ≤ t.sup id)] (ht : t ⊆ P.parts) :
    {c ∈ P.parts | c ≤ t.sup id} = t := by
  ext c
  refine mem_filter.trans ⟨fun ⟨hc, hct⟩ => ?_, fun hc => ⟨ht hc, le_sup (f := id) hc⟩⟩
  by_contra hc'
  exact P.ne_bot hc (disjoint_self.1 ((P.supIndep ht hc hc').mono_right hct))

/-- If `P` refines `Q`, then a part of `Q` is determined by the set of parts of `P` below it. -/
theorem injOn_filter_le [DecidableLE α] (h : P ≤ Q) :
    Set.InjOn (fun d => {c ∈ P.parts | c ≤ d}) (Q.parts : Set α) := by
  intro d hd d' hd' hdd'
  obtain ⟨c, hc, hcd⟩ := exists_le_of_le h hd
  have hcd' : c ≤ d' := (mem_filter.1 ((Finset.ext_iff.1 hdd' c).1 (mem_filter.2 ⟨hc, hcd⟩))).2
  exact eq_of_le_of_le_of_ne_bot hd hd' hcd hcd' (P.ne_bot hc)

/-- Distinct parts of a finite partition, viewed as elements of the subtype of parts, are
disjoint. -/
theorem pairwiseDisjoint_subtype_val (P : Finpartition a) (t : Set P.parts) :
    t.PairwiseDisjoint Subtype.val :=
  fun B _ D _ hBD => P.disjoint B.property D.property (Subtype.coe_injective.ne hBD)

/-- The part of a coarser partition `P` containing a part `B` of a finer partition `Q ≤ P`. It is
uniquely determined, since parts are nonzero and pairwise disjoint; see
`Finpartition.refinementParent_eq_iff`. -/
noncomputable def refinementParent (h : Q ≤ P) (B : Q.parts) : P.parts :=
  ⟨(le_def.1 h B.val B.property).choose, (le_def.1 h B.val B.property).choose_spec.1⟩

/-- A part of a finer partition lies below its coarse parent. -/
theorem le_refinementParent (h : Q ≤ P) (B : Q.parts) : B.val ≤ (refinementParent h B).val :=
  (le_def.1 h B.val B.property).choose_spec.2

/-- The coarse parent of `B` is the unique coarse part lying above `B`. -/
@[simp]
theorem refinementParent_eq_iff (h : Q ≤ P) {B : Q.parts} {A : P.parts} :
    refinementParent h B = A ↔ B.val ≤ A.val := by
  refine ⟨fun hA => hA ▸ le_refinementParent h B, fun hBA => ?_⟩
  exact Subtype.ext (eq_of_le_of_le_of_ne_bot (refinementParent h B).property A.property
    (le_refinementParent h B) hBA (Q.ne_bot B.property))

/-- Every part of a finite partition `P` is the coarse parent of a part of each refinement
`Q ≤ P`. -/
theorem refinementParent_surjective (h : Q ≤ P) : Function.Surjective (refinementParent h) :=
  fun A => by
    obtain ⟨B, hB, hBA⟩ := exists_le_of_le h A.property
    exact ⟨⟨B, hB⟩, (refinementParent_eq_iff h).2 hBA⟩

/-- A double sum over the fine parts can be grouped by the coarse parents of both parts. -/
theorem sum_sum_eq_sum_sum_fiber [DecidableEq P.parts] {M : Type*} [AddCommMonoid M] (h : Q ≤ P)
    (F : Q.parts → Q.parts → M) :
    ∑ B : Q.parts, ∑ D : Q.parts, F B D = ∑ A : P.parts, ∑ C : P.parts,
      ∑ B with refinementParent h B = A, ∑ D with refinementParent h D = C, F B D := by
  rw [← Finset.sum_fiberwise Finset.univ (refinementParent h) fun B => ∑ D, F B D]
  refine Finset.sum_congr rfl fun A _ => ?_
  conv_rhs => rw [sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  exact (Finset.sum_fiberwise Finset.univ (refinementParent h) (F B)).symm

end Lattice

section IsModularLattice

variable {α : Type*} [Lattice α] [OrderBot α] [IsModularLattice α] {a : α}

/-- If `Q` refines `P` in a modular lattice, then each part of `P` is the supremum of the parts of
`Q` below it. -/
theorem sup_filter_le_eq_of_le {P Q : Finpartition a} {b : α} [DecidablePred (· ≤ b)]
    (h : Q ≤ P) (hb : b ∈ P.parts) : {c ∈ Q.parts | c ≤ b}.sup id = b := by
  -- Extends the erased-parts disjointness argument of Mathlib's `Finpartition.exists_le_of_le`:
  -- using `Q ≤ P` and `Q.sup_parts`, modularity turns that disjointness into a supremum equality.
  classical
  have hT : {c ∈ Q.parts | ¬c ≤ b}.sup id ≤ (P.parts.erase b).sup id := by
    refine Finset.sup_le fun c hc => ?_
    obtain ⟨hcQ, hcb⟩ := Finset.mem_filter.1 hc
    obtain ⟨d, hd, hcd⟩ := le_def.1 h c hcQ
    exact hcd.trans (Finset.le_sup (f := id) (Finset.mem_erase.2 ⟨fun h' => hcb (h' ▸ hcd), hd⟩))
  have hdisj : Disjoint b ({c ∈ Q.parts | ¬c ≤ b}.sup id) :=
    (Finset.supIndep_iff_disjoint_erase.mp P.supIndep b hb).mono_right hT
  have hle : b ≤ {c ∈ Q.parts | c ≤ b}.sup id ⊔ {c ∈ Q.parts | ¬c ≤ b}.sup id := by
    rw [← Finset.sup_union, Finset.filter_union_filter_not_eq, Q.sup_parts]
    exact P.le hb
  exact eq_of_le_of_inf_le_of_le_sup (Finset.sup_le fun _ hc => (Finset.mem_filter.1 hc).2)
    (hdisj.eq_bot.trans_le bot_le) hle

/-- In a modular lattice, a coarse part is the supremum of the fine parts whose coarse parent it
is. -/
theorem sup_filter_refinementParent_eq {P Q : Finpartition a} [DecidableEq P.parts] (h : Q ≤ P)
    (A : P.parts) :
    ({B | refinementParent h B = A} : Finset Q.parts).sup Subtype.val = A.val := by
  classical
  rw [← Function.id_comp Subtype.val, ← Finset.sup_image]
  simp_rw [refinementParent_eq_iff, Finset.univ_eq_attach]
  rw [← Finset.filter_image (p := (· ≤ A.val)), Finset.attach_image_val]
  exact sup_filter_le_eq_of_le h A.property

/-- A refinement `Q ≤ P` in a modular lattice with at most as many parts as `P` is `P` itself. -/
theorem eq_of_le_of_card_parts_le {P Q : Finpartition a} (h : Q ≤ P)
    (hc : Q.parts.card ≤ P.parts.card) : Q = P := by
  classical
  have hsurj := refinementParent_surjective h
  have hinj : Function.Injective (refinementParent h) :=
    ((Fintype.bijective_iff_surjective_and_card _).2
      ⟨hsurj, by simpa using hc.antisymm (card_mono h)⟩).1
  -- Each fine part is the only fine part below its coarse parent, so it equals that parent.
  have key (B : Q.parts) : B.val = (refinementParent h B).val := by
    rw [← sup_filter_refinementParent_eq h (refinementParent h B)]
    have hB : ({B' | refinementParent h B' = refinementParent h B} : Finset Q.parts) = {B} :=
      Finset.ext fun B' => by simp [hinj.eq_iff]
    rw [hB, Finset.sup_singleton]
  refine le_antisymm h (le_def.2 fun A hA => ?_)
  obtain ⟨B, hB⟩ := hsurj ⟨A, hA⟩
  exact ⟨B.val, B.property, by rw [key B, hB]⟩

/-- A strictly coarser finite partition has strictly fewer parts. -/
theorem card_parts_strictAnti : StrictAnti fun P : Finpartition a => #P.parts :=
  fun _ _ h => lt_of_not_ge fun hc => h.ne (eq_of_le_of_card_parts_le h.le hc)

/-- If `P` strictly refines `Q`, some part of `Q` lies above two distinct parts of `P`. -/
theorem exists_ne_le_of_lt {P Q : Finpartition a} (h : P < Q) :
    ∃ b ∈ P.parts, ∃ c ∈ P.parts, b ≠ c ∧ ∃ d ∈ Q.parts, b ≤ d ∧ c ≤ d := by
  obtain ⟨b, c, hne, hbc⟩ := Fintype.exists_ne_map_eq_of_card_lt (refinementParent h.le)
    (by simpa using card_parts_strictAnti h)
  exact ⟨b, b.property, c, c.property, Subtype.coe_ne_coe.2 hne, _,
    (refinementParent h.le b).property, le_refinementParent _ _, hbc ▸ le_refinementParent _ _⟩

/-- Juxtaposing finite partitions of the parts of `P` refines `P`. -/
theorem bind_le [DecidableEq α] (P : Finpartition a) (Q : ∀ i ∈ P.parts, Finpartition i) :
    P.bind Q ≤ P := le_def.2 fun b hb => by
  obtain ⟨A, hA, hb⟩ := mem_bind.1 hb
  exact ⟨A, hA, (Q A hA).le hb⟩

/-- Juxtaposition is monotone in the finite partitions of the parts. -/
theorem bind_mono [DecidableEq α] {P : Finpartition a} {Q Q' : ∀ i ∈ P.parts, Finpartition i}
    (h : ∀ i hi, Q i hi ≤ Q' i hi) : P.bind Q ≤ P.bind Q' := le_def.2 fun b hb => by
  obtain ⟨A, hA, hb⟩ := mem_bind.1 hb
  obtain ⟨c, hc, hbc⟩ := le_def.1 (h A hA) b hb
  exact ⟨c, mem_bind.2 ⟨A, hA, hc⟩, hbc⟩

/-- A sum over the parts of the juxtaposition `P.bind Q` is the sum, over the parts `A` of `P`,
of the sums over the parts of `Q A`. -/
theorem sum_parts_bind [DecidableEq α] {M : Type*} [AddCommMonoid M] (P : Finpartition a)
    (Q : ∀ i ∈ P.parts, Finpartition i) (g : α → M) :
    ∑ b ∈ (P.bind Q).parts, g b = ∑ A ∈ P.parts.attach, ∑ b ∈ (Q A.val A.property).parts, g b := by
  rw [bind_parts, ← combine_parts (fun A : P.parts => Q A.val A.property) P.supIndep.attach,
      sum_combine]

/-- A product over the parts of the juxtaposition `P.bind Q` is the product, over the parts `A`
of `P`, of the products over the parts of `Q A`. -/
@[to_additive existing]
theorem prod_parts_bind [DecidableEq α] {M : Type*} [CommMonoid M] (P : Finpartition a)
    (Q : ∀ i ∈ P.parts, Finpartition i) (g : α → M) :
    ∏ b ∈ (P.bind Q).parts, g b = ∏ A ∈ P.parts.attach, ∏ b ∈ (Q A.val A.property).parts, g b :=
  -- Mathlib only provides the additive `Finpartition.sum_combine`, so we transfer `sum_parts_bind`
  -- through `Additive M`, whose finite sums are by definition the finite products in `M`.
  sum_parts_bind (M := Additive M) P Q (Additive.ofMul ∘ g)

end IsModularLattice

section DistribLattice

variable {α : Type*} [DistribLattice α] [OrderBot α] {a : α}

/-- The number of parts in a common refinement is at most the product of the two part counts. -/
theorem card_parts_inf_le_mul [DecidableEq α] (P Q : Finpartition a) :
    (P ⊓ Q).parts.card ≤ P.parts.card * Q.parts.card := by
  rw [Finpartition.parts_inf]
  exact Finset.card_erase_le.trans
    (Finset.card_image_le.trans_eq (Finset.card_product _ _))

/-- If every part of `P` lies below `c` or is disjoint from `c`, then restricting `P` to `c` keeps
exactly the parts below `c`. -/
theorem parts_restrict_of_forall_le_or_disjoint [DecidableEq α] {P : Finpartition a} {c : α}
    [DecidablePred (· ≤ c)] (hc : c ≤ a) (hP : ∀ d ∈ P.parts, d ≤ c ∨ Disjoint d c) :
    (P.restrict hc).parts = {d ∈ P.parts | d ≤ c} := by
  ext x
  simp only [parts_restrict, mem_erase, mem_image, mem_filter]
  constructor
  · rintro ⟨hx, d, hd, rfl⟩
    rcases hP d hd with hdc | hdc
    · rw [inf_eq_left.2 hdc]
      exact ⟨hd, hdc⟩
    · exact absurd hdc.eq_bot hx
  · rintro ⟨hx, hxc⟩
    exact ⟨P.ne_bot hx, x, hx, inf_eq_left.2 hxc⟩

/-- If every part of a finite partition of `a` lies below `b` or is disjoint from it, and `b ≤ a`,
then `b` is the supremum of the parts below it. -/
theorem sup_filter_le_eq {b : α} (P : Finpartition a) [DecidablePred (· ≤ b)] (hb : b ≤ a)
    (hP : ∀ p ∈ P.parts, p ≤ b ∨ Disjoint p b) : {p ∈ P.parts | p ≤ b}.sup id = b := by
  classical
  rw [← parts_restrict_of_forall_le_or_disjoint hb hP, sup_parts]

variable [DecidableEq α]

/-- Restricting a finite partition to one of its parts gives the partition of that part into one
part. -/
@[simp]
theorem restrict_of_mem_parts {P : Finpartition a} {b : α} (hb : b ∈ P.parts) :
    P.restrict (P.le hb) = ⊤ := by
  classical
  refine eq_top_of_mem_parts ?_
  rw [parts_restrict_of_forall_le_or_disjoint (P.le hb) fun _ hd =>
    le_or_disjoint_of_le le_rfl hd hb]
  exact mem_filter.2 ⟨hb, le_rfl⟩

/-- Restricting the juxtaposition `P.bind Q` to a part `b` of `P` recovers `Q b`. -/
@[simp]
theorem restrict_bind {P : Finpartition a} {Q : ∀ i ∈ P.parts, Finpartition i} {b : α}
    (hb : b ∈ P.parts) : (P.bind Q).restrict (P.le hb) = Q b hb := by
  classical
  ext x
  rw [parts_restrict_of_forall_le_or_disjoint (P.le hb) fun d hd =>
    le_or_disjoint_of_le (bind_le P Q) hd hb, mem_filter, mem_bind]
  refine ⟨?_, fun hx => ⟨⟨b, hb, hx⟩, (Q b hb).le hx⟩⟩
  rintro ⟨⟨d, hd, hxd⟩, hxb⟩
  obtain rfl := eq_of_le_of_le_of_ne_bot hd hb ((Q d hd).le hxd) hxb ((Q d hd).ne_bot hxd)
  exact hxd

/-- Juxtaposing the restrictions of a refinement `Q ≤ P` to the parts of `P` recovers `Q`. -/
@[simp]
theorem bind_restrict {P Q : Finpartition a} (h : Q ≤ P) :
    (P.bind fun _ hb => Q.restrict (P.le hb)) = Q := by
  classical
  ext x
  have mem {b : α} (hb : b ∈ P.parts) :
      x ∈ (Q.restrict (P.le hb)).parts ↔ x ∈ Q.parts ∧ x ≤ b := by
    rw [parts_restrict_of_forall_le_or_disjoint (P.le hb) (fun _ hd =>
      le_or_disjoint_of_le h hd hb), mem_filter]
  rw [mem_bind]
  refine ⟨fun ⟨_, hb, hx⟩ => ((mem hb).1 hx).1, fun hx => ?_⟩
  obtain ⟨b, hb, hxb⟩ := le_def.1 h x hx
  exact ⟨b, hb, (mem hb).2 ⟨hx, hxb⟩⟩

/-- Restricting a finite partition with part `b` to a complement `c` of `b` in `a` deletes `b`. -/
theorem parts_restrict_of_disjoint_sup {P : Finpartition a} {b c : α} (hb : b ∈ P.parts)
    (hbc : Disjoint b c) (hsup : b ⊔ c = a) :
    (P.restrict (hsup ▸ le_sup_right)).parts = P.parts.erase b := by
  classical
  have hle {d : α} (hd : d ∈ P.parts) (hdb : d ≠ b) : d ≤ c :=
    (P.disjoint hd hb hdb).left_le_of_le_sup_left (hsup.symm ▸ P.le hd)
  rw [parts_restrict_of_forall_le_or_disjoint (hsup ▸ le_sup_right) fun d hd => by
    rcases eq_or_ne d b with rfl | hdb
    · exact Or.inr hbc
    · exact Or.inl (hle hd hdb)]
  ext d
  simp only [mem_filter, mem_erase, and_comm]
  refine and_congr_left fun hd =>
    ⟨fun hdc => (hbc.mono_right hdc).symm.ne (P.ne_bot hd), hle hd⟩

/-- Restricting `P.extend`, the partition `P` of `a` with the extra part `b`, back to `a` recovers
`P`. -/
@[simp]
theorem restrict_extend {b c : α} (P : Finpartition a) (hb : b ≠ ⊥) (hab : Disjoint a b)
    (hc : a ⊔ b = c) : (P.extend hb hab hc).restrict (hc ▸ le_sup_left) = P := by
  have hmem : b ∈ (P.extend hb hab hc).parts := by
    rw [extend_parts]
    exact mem_insert_self _ _
  apply Finpartition.ext
  rw [parts_restrict_of_disjoint_sup hmem hab.symm ((sup_comm b a).trans hc), extend_parts,
    Finset.erase_insert (fun h => hb (hab.symm.eq_bot_of_le (P.le h)))]

/-- **Deleting a part**: if `a = b ⊔ c` with `b ≠ ⊥` and `b` disjoint from `c`, then the partitions
of `a` that have `b` as a part correspond to the partitions of `c`, by deleting `b`. Hence the
product of a function of the remaining parts over the former is its product over the latter. -/
@[to_additive /-- **Deleting a part**: if `a = b ⊔ c` with `b ≠ ⊥` and `b` disjoint from `c`, then
the partitions of `a` that have `b` as a part correspond to the partitions of `c`, by deleting `b`.
Hence the sum of a function of the remaining parts over the former is its sum over the latter. -/]
theorem prod_filter_mem_parts_erase {M : Type*} [CommMonoid M] {b c : α}
    [Fintype (Finpartition a)] [Fintype (Finpartition c)] (hb : b ≠ ⊥) (hbc : Disjoint b c)
    (hsup : b ⊔ c = a) (f : Finset α → M) :
    ∏ P : Finpartition a with b ∈ P.parts, f (P.parts.erase b) =
      ∏ P : Finpartition c, f P.parts := by
  have hsup' : c ⊔ b = a := (sup_comm c b).trans hsup
  refine prod_nbij' (fun P => P.restrict (hsup ▸ le_sup_right))
    (fun P => P.extend hb hbc.symm hsup') (by simp) (by simp) (fun P hP => ?_)
    (fun P _ => restrict_extend P hb hbc.symm hsup') fun P hP => ?_
  · have hP := (mem_filter.1 hP).2
    ext1
    rw [extend_parts, parts_restrict_of_disjoint_sup hP hbc hsup, insert_erase hP]
  · rw [parts_restrict_of_disjoint_sup (mem_filter.1 hP).2 hbc hsup]

end DistribLattice

section GeneralizedBooleanAlgebra

variable {α : Type*} [GeneralizedBooleanAlgebra α]

/-- The finite partition of `a` cut along `b`, with parts `a ⊓ b` and `a \ b` (omitting either
when it is `⊥`). -/
def splitPartition [DecidableEq α] (a b : α) : Finpartition a :=
  ofErase {a ⊓ b, a \ b}
    (Set.PairwiseDisjoint.supIndep (by
      simp [Set.pairwiseDisjoint_insert, disjoint_inf_sdiff]))
    (by simp [sup_inf_sdiff])

/-- The parts of `splitPartition a b` are `a ⊓ b` and `a \ b`, with `⊥` omitted. -/
@[simp]
theorem parts_splitPartition [DecidableEq α] (a b : α) :
    (splitPartition a b).parts = ({a ⊓ b, a \ b} : Finset α).erase ⊥ := by
  simp only [splitPartition, ofErase_parts]

/-- When `b ≤ a` and both `b` and `a \ b` are non-bottom, the parts of `splitPartition a b` are `b`
and `a \ b`. -/
theorem parts_splitPartition_of_le [DecidableEq α] {a b : α} (hba : b ≤ a) (hb : b ≠ ⊥)
    (hab : a \ b ≠ ⊥) : (splitPartition a b).parts = {b, a \ b} := by
  rw [parts_splitPartition, inf_eq_right.2 hba, erase_eq_of_notMem]
  simp [hb.symm, hab.symm]

/-- A split partition has at most two parts. -/
theorem card_parts_splitPartition_le [DecidableEq α] (a b : α) :
    (splitPartition a b).parts.card ≤ 2 := by
  rw [parts_splitPartition]
  exact Finset.card_erase_le.trans Finset.card_le_two

/-- A non-bottom element below `a` is a part of `splitPartition a b`. -/
theorem mem_parts_splitPartition_of_ne_bot [DecidableEq α] {a b : α} (hba : b ≤ a) (hb : b ≠ ⊥) :
    b ∈ (splitPartition a b).parts := by
  simp [parts_splitPartition, inf_eq_right.2 hba, hb]

/-- A partition refines the cut along `b` exactly when each part lies below `b` or is disjoint
from it. This holds even when one side of the cut is bottom. -/
theorem le_splitPartition_iff [DecidableEq α] {a b : α} {P : Finpartition a} :
    P ≤ splitPartition a b ↔ ∀ p ∈ P.parts, p ≤ b ∨ Disjoint p b := by
  rw [le_def, parts_splitPartition]
  refine forall₂_congr fun p hp => ?_
  -- Erasing bottom cannot remove a candidate containing the non-bottom part `p`.
  calc
    _ ↔ ∃ q ∈ ({a ⊓ b, a \ b} : Finset α), p ≤ q :=
      ⟨fun ⟨q, hq, hpq⟩ => ⟨q, (mem_erase.1 hq).2, hpq⟩,
       fun ⟨q, hq, hpq⟩ => ⟨q, mem_erase.2 ⟨ne_bot_of_le_ne_bot (P.ne_bot hp) hpq, hq⟩, hpq⟩⟩
    _ ↔ _ := by simp [le_inf_iff, le_sdiff, P.le hp]

/-- **Common refinement of a finite family.** In a generalized Boolean algebra, any element `a` has
a finite partition each of whose parts lies below `K i` or is disjoint from it, for every `i ∈ s`.
In particular, taking `a = s.sup K`, each `K i` is by `Finpartition.sup_filter_le_eq` the supremum
of the parts below it. Two finite families are refined simultaneously by applying this to the
family indexed by their disjoint union. -/
theorem exists_forall_le_or_disjoint {ι : Type*} (a : α) (s : Finset ι) (K : ι → α) :
    ∃ P : Finpartition a, ∀ i ∈ s, ∀ p ∈ P.parts, p ≤ K i ∨ Disjoint p (K i) := by
  classical
  -- Cut `a` along each `K i`, then take the common refinement of all these cuts.
  let Q : ι → Finpartition a := fun i => splitPartition a (K i)
  exact ⟨s.inf Q, fun i hi => le_splitPartition_iff.1 (Finset.inf_le (f := Q) hi)⟩

end GeneralizedBooleanAlgebra

section SetPartition

variable {Ω : Type*}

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

variable {u : Set Ω} (P : Finpartition u)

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

/-- Under refinement, a part of the finer partition is either contained in a given part of the
coarser one or disjoint from it. -/
theorem inter_part_eq_self_or_eq_empty_of_le (href : Q ≤ P) {r : Set Ω} (hr : r ∈ Q.parts)
    {p : Set Ω} (hp : p ∈ P.parts) : r ∩ p = r ∨ r ∩ p = ∅ :=
  (le_or_disjoint_of_le href hr hp).imp Set.inter_eq_self_of_subset_left
    Set.disjoint_iff_inter_eq_empty.1

/-- If `P` refines `Q`, each part of `Q` is the union of the parts of `P` inside it. -/
theorem eq_sUnion_of_le (hPQ : P ≤ Q) {t : Set Ω} (ht : t ∈ Q.parts) :
    t = ⋃₀ {s ∈ (P.parts : Set (Set Ω)) | s ⊆ t} := by
  classical
  have h := (sup_filter_le_eq_of_le hPQ ht).symm
  rwa [Finset.sup_id_set_eq_sUnion, Finset.coe_filter] at h

end SetPartition

section FinsetRefinement

open scoped Finset

variable {α : Type*} [DecidableEq α] {s : Finset α} {P Q : Finpartition s}

/-- The traces of a subset of `s` on the parts of a finite partition of `s` partition it, so their
sizes sum to its size. -/
theorem sum_card_inter_parts {X : Finset α} (P : Finpartition s) (hX : X ⊆ s) :
    ∑ C ∈ P.parts, #(X ∩ C) = #X := by
  have h := P.sum_restrict hX (fun C ↦ #C) (by simp)
  rw [Finpartition.sum_card_parts] at h
  simp_rw [h, Finset.inter_comm]

/-- If `Q` refines `P`, then each part of `P` is the union of the parts of `Q` it contains. -/
theorem biUnion_filter_subset_eq_of_le {B : Finset α} (hQP : Q ≤ P) (hB : B ∈ P.parts) :
    {C ∈ Q.parts | C ⊆ B}.biUnion id = B :=
  (Finset.sup_eq_biUnion _ _).symm.trans (sup_filter_le_eq_of_le hQP hB)

/-- If all parts of `P` have size at most `m`, then `∑ A ∈ P.parts, #A ^ 2 ≤ m * #s`. -/
theorem sum_sq_card_parts_le (P : Finpartition s) {m : ℕ} (hm : ∀ A ∈ P.parts, #A ≤ m) :
    ∑ A ∈ P.parts, #A ^ 2 ≤ m * #s := by
  rw [← P.sum_card_parts, Finset.mul_sum]
  exact Finset.sum_le_sum fun A hA ↦ by rw [sq]; exact Nat.mul_le_mul_right _ (hm A hA)

/-- The sizes of the parts of a finite partition add up to the size of its support. -/
theorem sum_card_subtype {R : Type*} [AddCommMonoidWithOne R] (P : Finpartition s) :
    ∑ A : P.parts, (#A.val : R) = #s := by
  rw [Finset.sum_coe_sort P.parts fun A => (#A : R)]
  rw [← Nat.cast_sum, P.sum_card_parts]

/-- The parts of a finite partition of `s` are nonempty, so their sizes less one add up to the size
of `s` less the number of parts. -/
theorem sum_card_sub_one (P : Finpartition s) : ∑ A ∈ P.parts, (#A - 1) = #s - #P.parts := by
  rw [Finset.sum_tsub_distrib _ fun A hA => (P.nonempty_of_mem_parts hA).card_pos,
    P.sum_card_parts, ← P.parts.card_eq_sum_ones]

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

/-- Every part of a finite partition of `s` is the part through a point of `s`. -/
theorem partOf_subtype_surjective (P : Finpartition s) :
    Function.Surjective fun x : s => P.partOf x.property := fun B => by
  obtain ⟨x, hx, hB⟩ := P.part_surjOn B.property
  exact ⟨⟨x, hx⟩, Subtype.ext ((P.coe_partOf hx).trans hB)⟩

/-- The part of `P` through `x` is `B` exactly when `x` lies in `B`. -/
theorem partOf_eq_iff {x : α} (hx : x ∈ s) {B : P.parts} : P.partOf hx = B ↔ x ∈ B.val := by
  rw [Subtype.ext_iff, coe_partOf, P.part_eq_iff_mem B.property]

/-- Every part of a finite partition of a finite type is the part through some point. -/
theorem partOf_surjective [Fintype α] (P : Finpartition (univ : Finset α)) :
    Function.Surjective fun a => P.partOf (mem_univ a) := fun B =>
  (P.nonempty_of_mem_parts B.property).imp fun _ ha => (P.partOf_eq_iff _).2 ha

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

/-- Copying a partition along an equality of finsets does not change the part through a point. -/
@[simp]
theorem part_copy {t : Finset α} (P : Finpartition s) (h : s = t) (a : α) :
    (P.copy h).part a = P.part a := by
  subst h
  exact congrArg (part · a) (Finpartition.ext (copy_parts P rfl))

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
  have hdisj : Disjoint (P.part a) (P.part b) := disjoint_left.2 fun w hwa hwb =>
    hne <| (P.part_eq_of_mem (P.part_mem.2 (P.part_nonempty.1 ⟨w, hwa⟩)) hwa).symm.trans
      (P.part_eq_of_mem (P.part_mem.2 (P.part_nonempty.1 ⟨w, hwb⟩)) hwb)
  exact (hdisj.symm.sdiff_eq_of_sup_eq ((union_comm _ _).trans hab)).symm

/-- The parts of a finite partition of `s` are the parts through the points of `s`. -/
theorem image_part (P : Finpartition s) : P.part '' s = P.parts :=
  P.part_surjOn.image_eq_of_mapsTo fun _ ha => P.part_mem.2 ha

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

/-- The partition of a finite type into the classes of a setoid `r` is `P` exactly when, for every
point `x`, the points related to `x` are those of the part of `P` through `x`. -/
theorem ofSetoid_eq_iff [Fintype α] {r : Setoid α} [DecidableRel r.r]
    {P : Finpartition (univ : Finset α)} :
    ofSetoid r = P ↔ ∀ x y, r x y ↔ y ∈ P.part x := by
  refine ⟨fun h x y => by rw [← h, mem_part_ofSetoid_iff_rel], fun h => ?_⟩
  exact ext_of_part fun x _ => Finset.ext fun y => mem_part_ofSetoid_iff_rel.trans (h x y)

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

/-- A finite partition of `s` refines another exactly when any two points of `s` in the same part of
the first lie in the same part of the second. -/
theorem le_iff_forall_part_eq_part :
    P ≤ Q ↔ ∀ a ∈ s, ∀ b ∈ s, P.part a = P.part b → Q.part a = Q.part b := by
  refine ⟨fun h a _ b _ => part_eq_part_of_le h,
    fun h => le_iff_forall_part_subset.2 fun a b hb => ?_⟩
  have ha : a ∈ s := P.part_nonempty.1 ⟨b, hb⟩
  exact Q.mem_part_of_part_eq_part ha
    (h a ha b (P.part_subset a hb) (P.part_eq_of_mem (P.part_mem.2 ha) hb).symm)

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
    ({B | refinementParent h B = A} : Finset Q.parts).biUnion Subtype.val = A.val :=
  (Finset.sup_eq_biUnion _ _).symm.trans (sup_filter_refinementParent_eq h A)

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

/-- A finite partition of a set with at most two elements is either the finest partition `⊥` (into
singletons) or the coarsest partition `⊤` (which has a single part when `s` is nonempty). -/
theorem eq_bot_or_eq_top_of_card_le_two (P : Finpartition s) (hs : #s ≤ 2) : P = ⊥ ∨ P = ⊤ := by
  rcases eq_or_ne s ⊥ with rfl | hne
  · exact Or.inl (Subsingleton.elim _ _)
  have : 0 < #P.parts := card_pos.2 (P.parts_nonempty hne)
  have : #P.parts ≤ #s := P.card_parts_le_card
  have hcases : #P.parts = 1 ∨ #s ≤ #P.parts := by omega
  rcases hcases with h1 | h2
  · exact Or.inr ((card_parts_eq_one_iff hne).1 h1)
  · exact Or.inl (eq_of_le_of_card_parts_le bot_le (by rwa [card_bot])).symm

/-- In the juxtaposition `P.bind Q`, the part through a point of a part `B` of `P` is its part in
`Q B`. -/
theorem part_bind {Q : ∀ i ∈ P.parts, Finpartition i} {B : Finset α} (hB : B ∈ P.parts) {a : α}
    (ha : a ∈ B) : (P.bind Q).part a = (Q B hB).part a :=
  part_eq_of_mem _ (mem_bind.2 ⟨B, hB, (Q B hB).part_mem.2 ha⟩) ((Q B hB).mem_part_self.2 ha)

/-- Restricting the partition into singletons gives the partition into singletons. -/
@[simp]
theorem restrict_bot {t : Finset α} (hts : t ≤ s) : (⊥ : Finpartition s).restrict hts = ⊥ :=
  ext_of_part fun a ha => by
    rw [part_restrict _ _ ha, part_bot (hts ha), part_bot ha, singleton_inter_of_mem ha]

/-- Restricting a finite partition with the singleton part `{i}` to `s.erase i` deletes that
part. -/
theorem parts_restrict_erase_of_singleton_mem {i : α} (hi : {i} ∈ P.parts) :
    (P.restrict (s.erase_subset i)).parts = P.parts.erase {i} :=
  parts_restrict_of_disjoint_sup hi (disjoint_singleton_left.2 (notMem_erase i s))
    (by rw [singleton_union, insert_erase (P.le hi (mem_singleton_self i))])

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

section PartialOrder

open scoped Finset

variable {α : Type*} [PartialOrder α] [DecidableEq α] [DecidableLT α] {s : Finset α}
  (P : Finpartition s)

/-- If `m` is a least element and `x` a greatest element of the part of `m`, then the part of `m`
is its part in the restriction to the points strictly below `x`, with `x` adjoined. -/
theorem part_eq_insert_part_restrict {m x : α} (hm : ∀ y ∈ P.part m, m ≤ y) (hxm : x ∈ P.part m)
    (hmax : ∀ y ∈ P.part m, y ≤ x) :
    P.part m = insert x ((P.restrict (filter_subset (· < x) s)).part m) := by
  ext y
  rw [mem_insert]
  have hms : m ∈ s := P.part_nonempty.1 ⟨x, hxm⟩
  by_cases hmx : m < x
  · have hmt : m ∈ {y ∈ s | y < x} := mem_filter.2 ⟨hms, hmx⟩
    rw [part_restrict _ _ hmt, mem_inter, mem_filter]
    refine ⟨fun hy => (hmax y hy).eq_or_lt.imp id fun hyx => ⟨hy, P.part_subset m hy, hyx⟩, ?_⟩
    rintro (rfl | ⟨hy, -⟩)
    exacts [hxm, hy]
  · have hmt : m ∉ {y ∈ s | y < x} := fun h => hmx (mem_filter.1 h).2
    have hmeqx : m = x := (hmax m (P.mem_part hms)).eq_or_lt.resolve_right hmx
    rw [(P.restrict _).part_eq_empty.2 hmt, or_iff_left (notMem_empty y)]
    refine ⟨fun hy => le_antisymm (hmax y hy) (hmeqx ▸ hm y hy), by rintro rfl; exact hxm⟩

/-- If `x > m` is the greatest element of the part of `m`, the part of `m` is the pair `{m, x}`
exactly when `m` is its only point strictly below `x`. -/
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

end PartialOrder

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
theorem card_filter_forall_mem_part_ge : #{x ∈ s | ∀ y ∈ P.part x, x ≤ y} = #P.parts :=
  -- `αᵒᵈ` is definitionally `α` with the same decidable equality, so `s` and `P` are unchanged.
  -- Both `≤` and its decision procedure reverse their arguments, so the filter for greatest
  -- elements in the dual is definitionally the filter for least elements in `α`.
  @card_filter_forall_mem_part_le αᵒᵈ inferInstance s P

end LinearOrder

section PairSplit

/-! ### The partition with one pair part, and the partition into a subset and its complement -/

variable {α : Type*} [DecidableEq α] {s C : Finset α} {i j : α}

/-- The partition of `s` with the part `{i, j}`, all other points forming singletons. -/
def pairPartition (s : Finset α) (i j : α) (hij : {i, j} ⊆ s) : Finpartition s :=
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

/-- The part of `pairPartition s i j` through a point of `{i, j}` is `{i, j}`. -/
@[simp]
theorem part_pairPartition_of_mem {hij : {i, j} ⊆ s} {z : α} (hz : z ∈ ({i, j} : Finset α)) :
    (pairPartition s i j hij).part z = {i, j} :=
  part_eq_of_mem _ (mem_parts_pairPartition.2 (Or.inl rfl)) hz

/-- The part of `pairPartition s i j` through a point of `s` outside `{i, j}` is its singleton. -/
@[simp]
theorem part_pairPartition_of_notMem {hij : {i, j} ⊆ s} {z : α} (hz : z ∈ s)
    (hzij : z ∉ ({i, j} : Finset α)) : (pairPartition s i j hij).part z = {z} :=
  part_eq_of_mem _ (mem_parts_pairPartition.2 (Or.inr ⟨z, mem_sdiff.2 ⟨hz, hzij⟩, rfl⟩))
    (mem_singleton_self z)

/-- A partition is coarser than `pairPartition s i j` if and only if `i` and `j` share a part. -/
@[simp]
theorem pairPartition_le_iff {hij : {i, j} ⊆ s} {R : Finpartition s} :
    pairPartition s i j hij ≤ R ↔ j ∈ R.part i := by
  have hi : i ∈ s := hij (mem_insert_self i _)
  refine ⟨fun h => part_mono h i ?_, fun hR => le_def.2 fun B hB => ?_⟩
  · rw [part_pairPartition_of_mem (mem_insert_self i _)]
    exact mem_insert_of_mem (mem_singleton_self j)
  obtain rfl | ⟨k, hk, rfl⟩ := mem_parts_pairPartition.1 hB
  · refine ⟨R.part i, R.part_mem.2 hi, fun z hz => ?_⟩
    rcases mem_insert.1 hz with rfl | hz
    exacts [R.mem_part_self.2 hi, mem_singleton.1 hz ▸ hR]
  · exact ⟨R.part k, R.part_mem.2 (sdiff_subset hk),
      singleton_subset_iff.2 (R.mem_part_self.2 (sdiff_subset hk))⟩

/-- `pairPartition s i j` is the partition into singletons if and only if `i = j`. -/
@[simp]
theorem pairPartition_eq_bot_iff {hij : {i, j} ⊆ s} : pairPartition s i j hij = ⊥ ↔ i = j := by
  rw [← le_bot_iff, pairPartition_le_iff, part_bot (hij (mem_insert_self i _)), mem_singleton,
    eq_comm]

/-- The part of `splitPartition s C` through a point of `s ∩ C` is `s ∩ C`. -/
@[simp]
theorem part_splitPartition_of_mem {z : α} (hzs : z ∈ s) (hzC : z ∈ C) :
    (splitPartition s C).part z = s ∩ C := by
  have hz : z ∈ s ∩ C := mem_inter.2 ⟨hzs, hzC⟩
  refine part_eq_of_mem _ ?_ hz
  rw [parts_splitPartition]
  exact mem_erase.2 ⟨ne_empty_of_mem hz, mem_insert_self _ _⟩

/-- For `C ⊆ s`, the part of `splitPartition s C` through a point of `C` is `C`. -/
theorem part_splitPartition_of_subset_of_mem (hCs : C ⊆ s) {z : α} (hz : z ∈ C) :
    (splitPartition s C).part z = C := by
  rw [part_splitPartition_of_mem (hCs hz) hz, inter_eq_right.2 hCs]

/-- The part of `splitPartition s C` through a point of `s` outside `C` is `s \ C`. -/
@[simp]
theorem part_splitPartition_of_notMem {z : α} (hz : z ∈ s) (hzC : z ∉ C) :
    (splitPartition s C).part z = s \ C := by
  have hzsC : z ∈ s \ C := mem_sdiff.2 ⟨hz, hzC⟩
  refine part_eq_of_mem _ ?_ hzsC
  rw [parts_splitPartition]
  exact mem_erase.2 ⟨ne_empty_of_mem hzsC, mem_insert_of_mem (mem_singleton_self _)⟩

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
theorem filter_mem_injOn_parts (P : Finpartition (s.image f)) :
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
  ext y
  rw [part_comap (mem_univ _), mem_filter, part_copy, mem_map_equiv]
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
  rcases eq_or_ne s ⊥ with rfl | hs
  · exact Subsingleton.elim _ _
  · exact (card_parts_eq_one_iff hs).1 <| by
      rw [card_parts_comap, parts_top (image_nonempty.2 (nonempty_of_ne_empty hs)).ne_empty,
        card_singleton]

/-- The parts of the pullback of the finest partition of `f '' s` are the fibres of `f` in `s`. -/
theorem part_comap_bot {x : α} (hx : x ∈ s) :
    ((⊥ : Finpartition (s.image f)).comap f).part x = {y ∈ s | f y = f x} := by
  rw [part_comap hx, part_eq_of_mem _ (mem_bot_iff.2 ⟨f x, mem_image_of_mem f hx, rfl⟩)
    (mem_singleton_self (f x))]
  simp only [mem_singleton]

/-- Pulling back the finest partition of `f '' s` gives the finest partition of `s` if and only if
`f` is injective on `s`. -/
@[simp]
theorem comap_bot_eq_bot_iff : (⊥ : Finpartition (s.image f)).comap f = ⊥ ↔ Set.InjOn f s := by
  refine ⟨fun h => ?_, fun hf => ?_⟩
  · have hcard := congrArg (fun P : Finpartition s => #P.parts) h
    rw [card_parts_comap, card_bot, card_bot] at hcard
    exact card_image_iff.1 hcard
  · exact (eq_of_le_of_card_parts_le bot_le <| by
      rw [card_parts_comap, card_bot, card_bot, card_image_iff.2 hf]).symm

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

/-- Pulling back along a map `f` that is injective on `s` is a bijection from the finite
partitions of `f '' s` onto those of `s`. -/
theorem comap_bijective_of_injOn (hf : Set.InjOn f s) :
    Function.Bijective (comap f : Finpartition (s.image f) → Finpartition s) :=
  ⟨comap_injective, fun _ => exists_comap_eq_iff.2 ((comap_bot_eq_bot_iff.2 hf).trans_le bot_le)⟩

/-- Pulling back along a map `f` that is injective on `s` preserves the multiset of part sizes. -/
theorem map_card_parts_comap (hf : Set.InjOn f s) (P : Finpartition (s.image f)) :
    (P.comap f).parts.val.map card = P.parts.val.map card := by
  rw [parts_comap, image_val_of_injOn P.filter_mem_injOn_parts, Multiset.map_map]
  refine Multiset.map_congr rfl fun C hC => ?_
  rw [Function.comp_apply, ← card_image_of_injOn (hf.mono (coe_subset.2 (filter_subset _ s))),
    image_filter_mem_of_mem_parts (mem_def.2 hC)]

/-- A product over the finite partitions of `s` of a function of the multiset of part sizes is
the same product over the partitions of `Fin #s`: pull partitions back along an enumeration of
`s`. -/
@[to_additive /-- A sum over the finite partitions of `s` of a function of the multiset of part
sizes is the same sum over the partitions of `Fin #s`: pull partitions back along an enumeration of
`s`. -/]
private theorem prod_finpartition_eq_prod_finpartition_fin {M : Type*} [CommMonoid M]
    (s : Finset α) (φ : Multiset ℕ → M) :
    ∏ P : Finpartition s, φ (P.parts.val.map card) =
      ∏ P : Finpartition (univ : Finset (Fin #s)), φ (P.parts.val.map card) := by
  obtain ⟨g, hg, hgs⟩ : ∃ g : Fin #s → α, Function.Injective g ∧ univ.image g = s :=
    ⟨_, Subtype.val_injective.comp s.equivFin.symm.injective, by
      rw [← image_image, image_univ_equiv, univ_eq_attach, attach_image_val]⟩
  conv_lhs => rw [← hgs]
  exact Fintype.prod_bijective _ (comap_bijective_of_injOn hg.injOn) _ _ fun P => by
    rw [map_card_parts_comap hg.injOn]

/-- **Relabelling partitions.** A product over the finite partitions of `s` of a function of the
multiset of part sizes depends only on `#s`. -/
@[to_additive /-- **Relabelling partitions.** A sum over the finite partitions of `s` of a function
of the multiset of part sizes depends only on `#s`. -/]
theorem _root_.Finset.prod_finpartition_eq_of_card_eq {M : Type*} [CommMonoid M]
    {t : Finset β} (h : #s = #t) (φ : Multiset ℕ → M) :
    ∏ P : Finpartition s, φ (P.parts.val.map card) =
      ∏ P : Finpartition t, φ (P.parts.val.map card) := by
  rw [prod_finpartition_eq_prod_finpartition_fin s, prod_finpartition_eq_prod_finpartition_fin t, h]

/-- A product over the finite partitions of `s`, grouped by the number of parts, which is at most
`#s`. -/
@[to_additive /-- A sum over the finite partitions of `s`, grouped by the number of parts, which is
at most `#s`. -/]
theorem _root_.Finset.prod_finpartition_eq_prod_range_card_parts {M : Type*} [CommMonoid M]
    (s : Finset α) (F : Finpartition s → M) :
    ∏ P, F P = ∏ k ∈ range (#s + 1), ∏ P with #P.parts = k, F P :=
  (prod_fiberwise_of_maps_to
    (fun P _ => mem_range.2 (Nat.lt_succ_of_le P.card_parts_le_card)) F).symm

end Comap

section Setoid

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [DecidableRel (Setoid.ker (Prod.fst : α × β → α))]

/-- When `β` is nonempty, the partition of `α × β` into the fibers of the first coordinate has
the cells `{A} ×ˢ univ`, one for each `A : α`. -/
theorem ofSetoid_ker_fst_parts [Nonempty β] :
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
  rcases isEmpty_or_nonempty β with hβ | _
  · exact ((ofSetoid (Setoid.ker (Prod.fst : α × β → α))).nonempty_of_mem_parts hB).elim
      fun x _ => (hβ.false x.2).elim
  · obtain ⟨A, -, rfl⟩ := mem_image.1 (ofSetoid_ker_fst_parts (α := α) (β := β) ▸ hB)
    simp

/-- When `β` is nonempty, the partition of `α × β` into the fibers of the first coordinate has
`Fintype.card α` cells. -/
@[simp]
theorem card_ofSetoid_ker_fst_parts [Nonempty β] :
    #(ofSetoid (Setoid.ker (Prod.fst : α × β → α))).parts = Fintype.card α := by
  rw [ofSetoid_ker_fst_parts, card_image_of_injective, card_univ]
  intro A B h
  have hmem : (A, Classical.arbitrary β) ∈ {A} ×ˢ (univ : Finset β) := by simp
  simp only at h
  rw [h] at hmem
  simpa only [mem_product, mem_singleton, mem_univ, and_true] using hmem

end Setoid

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

end Finpartition
