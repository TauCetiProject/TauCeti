/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.NatCard
public import TauCeti.GroupTheory.Perm.Partition
import Mathlib.Logic.Equiv.Option
import TauCeti.GroupTheory.GroupAction.Closure
import TauCeti.GroupTheory.Perm.Cycle.Colouring
import TauCeti.GroupTheory.Perm.Cycle.Enumeration
import TauCeti.GroupTheory.Perm.ProdCongr
import TauCeti.Order.MinMax
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The number of orbits of a permutation

A permutation `σ` of a type `α` partitions `α` into the classes of `Equiv.Perm.SameCycle σ`.
This file counts them: `TauCeti.orbitCount σ` is the cardinality of that quotient. Unlike
`Equiv.Perm.cycleType`, which records only the cycles of length at least two, every fixed point
of `σ` contributes an orbit of its own here.

The file then proves how the count responds to three ways of changing a permutation: adjoining a
point, splicing a fixed point into another orbit, and merging two orbits. The first two compare a
permutation with one of a *different* type and are stated to allow that; the third compares two
permutations of the same type.

* `TauCeti.orbitCount_eq_natCard_orbitRelQuotient_zpowers`: the orbit count is the number of
  orbits of the cyclic subgroup `⟨σ⟩`.
* `TauCeti.orbitCount_conj`: conjugation does not change the number of orbits.
* `TauCeti.orbitCount_mul_comm` and `Equiv.Perm.sameCycle_mul_comm_iff`: the two products `σ * τ`
  and `τ * σ` are conjugate, so they have the same number of orbits, and their cycles correspond
  under `σ`.
* `Function.Involutive.orbitCount_eq_natCard_le`: an involution of a linear order has one orbit
  for each point `i` with `i ≤ f i`.
* `TauCeti.orbitCount_prodCongrRight_const`: permuting the second factor of a product by the same
  permutation over every point of the first multiplies the number of orbits by the size of the
  first factor.
* `Equiv.Perm.orbitCount_eq_sum_subtypePerm`: if a permutation with finitely many orbits preserves
  the fibres of a function to a finite type, then its orbit count is the sum of those of its
  restrictions to the fibres.
* `Equiv.Perm.orbitCount_eq_card_parts_partition`: on a finite type, the orbit count is the number
  of parts in Mathlib's full, fixed-point-aware permutation partition, through
  `Equiv.Perm.card_fullCycleType` of `TauCeti.GroupTheory.Perm.Partition`.
* `Equiv.Perm.card_eq_orbitCount_of_map_eq_fullCycleType`: reading `orbitCount σ` from any finite
  set whose values match `fullCycleType σ`.
* `TauCeti.orbitCount_eq_one_of_forall_sameCycle`: a transitive permutation of a nonempty type has
  orbit count one.
* `TauCeti.exists_not_sameCycle_apply_of_isPretransitive_closure`: if `σ` has more than one
  orbit but generates a transitive group together with a set `S`, then some member of `S`
  moves a point to another orbit of `σ`.
* `Equiv.Perm.orbitCount_le_card`: on a finite type, a permutation has at most as many orbits as
  the type has points, the orbits being the classes of a partition of it.
* `TauCeti.orbitCount_eq_zero_of_infinite_fixedBy`: a permutation with infinitely many fixed points
  has orbit count zero.
* `Equiv.Perm.card_image_invariantColouringEquiv_le_orbitCount` and
  `Equiv.Perm.card_image_invariantColouringEquiv_eq_orbitCount_iff`: an invariant colouring uses at
  most one colour per orbit and attains the bound exactly when its orbit labels are injective.
* `Equiv.Perm.ncard_range_le_orbitCount` and `Equiv.Perm.sameCycle_iff_apply_eq`: for a permutation
  `π` with finitely many orbits, the same for a function `f` with `f ∘ π = f`, which separates the
  orbits when it attains the bound.
* `Equiv.Perm.SameCycle.of_forall_sameCycle_apply`: a permutation moving every point within its
  cycle of `π` has each of its cycles inside a cycle of `π`.
* `Equiv.Perm.isCycleOn_fiber_of_forall_sameCycle_apply`: inserting points into the cycles of a
  permutation keeps one cycle on every fibre of an invariant map.
* `TauCeti.orbitCount_le_card_orbitRelQuotient`: a subgroup of permutations moving every point
  within its cycle of `π` has at least as many orbits as `π`.
* `Equiv.Perm.card_le_orderOf_mul_orbitCount`: conversely, the number of points is at most the
  order of the permutation times its number of orbits, each orbit length dividing the order.
* `Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount`: the sign is determined by the parity of
  the number of points minus the number of orbits, and `Equiv.Perm.neg_one_pow_card_mul_sign`
  restates this as `(-1) ^ |α| * sign σ = (-1) ^ orbitCount σ` in any ring.
* `Equiv.Perm.orbitCount_add_orbitCount_modEq`: the sign being multiplicative,
  `orbitCount σ + orbitCount τ ≡ |α| + orbitCount (σ * τ) [MOD 2]`.
* `Equiv.Perm.mul_orbitCount_of_pow_prime_eq_one`: if `σ ^ p = 1` for a prime `p`, then
  `p` times the number of orbits is the number of points plus `p - 1` times the number of fixed
  points.
* `Equiv.Perm.mul_orbitCount_of_forall_minimalPeriod_eq`: if every point has minimal period `k`,
  then `k` times the number of orbits is the number of points;
  `Equiv.Perm.minimalPeriod_add_mul_orbitCount` is the version on a finite type in which the points
  of one orbit can have another minimal period.
* `TauCeti.orbitCount_add_one_eq_of_semiconj`: if `σ : Equiv.Perm α` is carried by an injection
  `f : α → β` to `τ : Equiv.Perm β`, and `f` misses exactly one point `p` of `β`, then `τ` has one
  orbit more than `σ` — the extra orbit is the fixed point `p`.
* `TauCeti.orbitCount_mul_swap_add_one`: multiplying a permutation by a transposition that moves
  one of its fixed points splices that fixed point into another orbit, so the count drops by one.
* `List.IsSwapForest.map` transports swap forests along embeddings.
* `List.IsSwapForest.orbitCount_mul_add_length`: a swap forest of `n` transpositions removes
  `n` orbits from a permutation fixing its inserted endpoints; `orbitCount_add_length`
  specializes this to the identity.
* `TauCeti.orbitCount_add_one_of_merge`: if the orbits of `τ` are the orbits of `σ` with the orbit
  of one point and the orbit of another merged, then `τ` has one orbit fewer.

Composing `TauCeti.orbitCount_add_one_eq_of_semiconj` with `TauCeti.orbitCount_mul_swap_add_one`
says that adjoining a point to a permutation and immediately splicing it into an existing orbit
leaves the number of orbits unchanged. That composite is the reason this file exists: it is the
invariance of the number of components of a link under the stabilization move on braids, in
`TauCeti/KnotTheory/Markov/Basic.lean`.

## Implementation notes

`orbitCount` is `Nat.card` of a `Quotient`, so it is `0` when the permutation has infinitely many
orbits or no orbits at all. The three orbit-addition and orbit-removal results assume only that the
quotient of the relevant permutation by `Equiv.Perm.SameCycle` is finite; conjugation preserves
the count without any finiteness assumption.

The two cross-type results, `TauCeti.orbitCount_add_one_eq_of_semiconj` and
`TauCeti.orbitCount_mul_swap_add_one`, are deduced from one private lemma,
`orbitCount_add_one_eq_aux`, whose input is a map `F : α → β` carrying the orbits of `σ`
bijectively onto the orbits of `τ` other than a fixed point `p` of `τ`. Its `SameCycle` hypothesis
comes from Mathlib's `Equiv.Perm.sameCycle_extendDomain` for adjoining a point. For splicing a
point into an orbit, a one-step statement is propagated over all integer powers by the private
lemma `sameCycle_zpow_of_forall_sameCycle_apply`, whose public form is
`Equiv.Perm.SameCycle.map_of_forall_sameCycle_apply`. `TauCeti.orbitCount_add_one_of_merge` does not
go through that lemma: it exhibits the orbits of `τ` as the orbits of `σ` with one class removed
and finishes through `Equiv.optionSubtypeNe`.
-/

public section

namespace TauCeti

open Equiv Equiv.Perm
open scoped Finset

variable {α β : Type*}

/-- The number of orbits of the cyclic group generated by a permutation `σ`, that is, the number
of classes of `Equiv.Perm.SameCycle σ`. Every fixed point of `σ` is an orbit, so on a finite type
this counts the cycles of `σ` *together with* its fixed points, whereas
`Equiv.Perm.cycleType` records only the former. Being a `Nat.card`, it is `0` when there are
infinitely many orbits. -/
noncomputable def orbitCount (σ : Equiv.Perm α) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))

/-- The orbit count is the cardinality of the type of orbits. -/
theorem orbitCount_def (σ : Equiv.Perm α) :
    orbitCount σ = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) := (rfl)

/-- The orbit count is the number of orbits of the cyclic subgroup `⟨σ⟩`. -/
theorem orbitCount_eq_natCard_orbitRelQuotient_zpowers (σ : Equiv.Perm α) :
    orbitCount σ = Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) α) := by
  rw [orbitCount_def]
  exact Nat.card_congr (Quotient.congrRight fun _ _ ↦ (Equiv.Perm.orbitRel_zpowers_apply σ).symm)

/-- An invariant colouring uses at most one colour per orbit. -/
theorem _root_.Equiv.Perm.card_image_invariantColouringEquiv_le_orbitCount
    {ι γ : Type*} [Fintype ι] [DecidableEq γ] (π : Perm ι) (f : Quotient (SameCycle.setoid π) → γ) :
    (Finset.univ.image (invariantColouringEquiv π f).val).card ≤ orbitCount π := by
  rw [π.card_image_invariantColouringEquiv, orbitCount_def]
  exact Finite.card_range_le f

/-- An invariant colouring uses as many colours as there are orbits exactly when its orbit labels
are injective. -/
theorem _root_.Equiv.Perm.card_image_invariantColouringEquiv_eq_orbitCount_iff
    {ι γ : Type*} [Fintype ι] [DecidableEq γ] (π : Perm ι) (f : Quotient (SameCycle.setoid π) → γ) :
    (Finset.univ.image (invariantColouringEquiv π f).val).card = orbitCount π ↔
      Function.Injective f := by
  rw [π.card_image_invariantColouringEquiv, orbitCount_def]
  have h : (Set.univ : Set (Quotient (SameCycle.setoid π))).Finite := Set.finite_univ
  simpa only [Set.image_univ, Set.injOn_univ, ← Nat.card_coe_set_eq, Nat.card_univ] using
    Set.ncard_image_iff (f := f) h

/-- A function that is invariant under a permutation with finitely many orbits has at most as many
values as the permutation has orbits. -/
theorem _root_.Equiv.Perm.ncard_range_le_orbitCount {γ : Type*} (π : Perm α)
    [Finite (Quotient (SameCycle.setoid π))] {f : α → γ} (hf : ∀ a, f (π a) = f a) :
    (Set.range f).ncard ≤ orbitCount π := by
  obtain ⟨g, hg⟩ := (invariantColouringEquiv π).surjective ⟨f, funext hf⟩
  obtain rfl : (invariantColouringEquiv π g).val = f := congrArg Subtype.val hg
  rw [π.range_invariantColouringEquiv, orbitCount_def, ← Nat.card_coe_set_eq]
  exact Finite.card_range_le g

/-- If a function is invariant under a permutation with finitely many orbits and has at least as
many values as the permutation has orbits, then it separates the orbits. -/
theorem _root_.Equiv.Perm.sameCycle_iff_apply_eq {γ : Type*} (π : Perm α)
    [Finite (Quotient (SameCycle.setoid π))] {f : α → γ} (hf : ∀ a, f (π a) = f a)
    (hcard : orbitCount π ≤ (Set.range f).ncard) {a b : α} : π.SameCycle a b ↔ f a = f b := by
  obtain ⟨g, hg⟩ := (invariantColouringEquiv π).surjective ⟨f, funext hf⟩
  obtain rfl : (invariantColouringEquiv π g).val = f := congrArg Subtype.val hg
  rw [π.range_invariantColouringEquiv, orbitCount_def, ← Nat.card_coe_set_eq] at hcard
  have hbij := Set.rangeFactorization_surjective.bijective_of_nat_card_le hcard
  rw [invariantColouringEquiv_apply_coe, invariantColouringEquiv_apply_coe,
    (Set.rangeFactorization_injective.1 hbij.injective).eq_iff]
  exact (Quotient.eq (r := SameCycle.setoid π)).symm

/-- Each point of `α` is its own orbit under the identity permutation. -/
@[simp]
theorem orbitCount_one : orbitCount (1 : Equiv.Perm α) = Nat.card α := by
  refine (Nat.card_congr (Equiv.ofBijective (Quotient.mk (SameCycle.setoid (1 : Perm α)))
    ⟨fun x y hxy ↦ ?_, Quotient.mk_surjective⟩)).symm
  exact sameCycle_one.mp (Quotient.eq.mp hxy)

/-- A permutation with a single orbit on a nonempty type has orbit count one. -/
theorem orbitCount_eq_one_of_forall_sameCycle [Nonempty α] {σ : Equiv.Perm α}
    (h : ∀ x y, σ.SameCycle x y) : orbitCount σ = 1 := by
  let _ : Nonempty (Quotient (SameCycle.setoid σ)) :=
    ⟨Quotient.mk _ (Classical.choice (inferInstance : Nonempty α))⟩
  let _ : Subsingleton (Quotient (SameCycle.setoid σ)) :=
    ⟨fun q r => Quotient.inductionOn q fun x => Quotient.inductionOn r fun y =>
      Quotient.sound (h x y)⟩
  exact Nat.card_unique

/-- A permutation of a finite type has at most one orbit exactly when any two points lie in the
same cycle. On a nonempty type this means exactly one orbit, and on the empty type there are
none. -/
theorem orbitCount_le_one_iff [Finite α] {σ : Equiv.Perm α} :
    orbitCount σ ≤ 1 ↔ ∀ x y, σ.SameCycle x y := by
  rw [orbitCount_def, Finite.card_le_one_iff_subsingleton]
  refine ⟨fun _ x y ↦ Quotient.exact (Subsingleton.elim (Quotient.mk (SameCycle.setoid σ) x)
    (Quotient.mk _ y)), fun h ↦ ⟨fun q r ↦ Quotient.inductionOn₂ q r fun x y ↦
      Quotient.sound (h x y)⟩⟩

/-- If a permutation `σ` with more than one orbit generates, together with a set `S` of
permutations, a subgroup acting transitively, then some permutation in `S` moves some point to a
different orbit of `σ`. -/
theorem exists_not_sameCycle_apply_of_isPretransitive_closure [Nonempty α] {σ : Equiv.Perm α}
    {S : Set (Equiv.Perm α)} (hconn : MulAction.IsPretransitive (Subgroup.closure (insert σ S)) α)
    (hσ : orbitCount σ ≠ 1) : ∃ g ∈ S, ∃ x, ¬ σ.SameCycle x (g x) := by
  by_contra! h
  refine hσ (orbitCount_eq_one_of_forall_sameCycle fun x y ↦ Quotient.exact
    (apply_eq_apply_of_isPretransitive_closure (f := Quotient.mk (SameCycle.setoid σ)) ?_
      hconn x y))
  rintro g (rfl | hg) z
  · exact Quotient.sound ⟨-1, by simp⟩
  · exact (Quotient.sound (h g hg z)).symm

/-- A permutation of a finite type has at most as many orbits as there are points. -/
theorem _root_.Equiv.Perm.orbitCount_le_card [Finite α] (σ : Equiv.Perm α) :
    orbitCount σ ≤ Nat.card α :=
  Nat.card_le_card_of_surjective (Quotient.mk (SameCycle.setoid σ)) Quotient.mk_surjective

/-- A permutation of a finite type has as many orbits as there are points only when it is the
identity: then every orbit is a single point. -/
theorem _root_.Equiv.Perm.orbitCount_eq_card_iff [Finite α] {σ : Equiv.Perm α} :
    orbitCount σ = Nat.card α ↔ σ = 1 := by
  refine ⟨fun h ↦ Equiv.ext fun x ↦ ?_, fun h ↦ h ▸ orbitCount_one⟩
  have hinj := (Quotient.mk_surjective (s := SameCycle.setoid σ)).bijective_of_nat_card_le
    h.symm.le
  exact hinj.1 (Quotient.sound (SameCycle.refl σ x).apply_left)

/-- A permutation of a finite nonempty type has a positive number of orbits. -/
theorem _root_.Equiv.Perm.orbitCount_pos [Finite α] [Nonempty α] (σ : Equiv.Perm α) :
    0 < orbitCount σ := by
  let _ : Nonempty (Quotient (SameCycle.setoid σ)) :=
    ⟨Quotient.mk _ (Classical.choice (inferInstance : Nonempty α))⟩
  rw [orbitCount_def]
  exact Nat.card_pos

/-- A permutation with infinitely many fixed points has infinitely many orbits, so its `orbitCount`
is `0`. -/
theorem orbitCount_eq_zero_of_infinite_fixedBy {σ : Equiv.Perm α}
    (h : (MulAction.fixedBy α σ).Infinite) : orbitCount σ = 0 := by
  have := h.to_subtype
  have := Infinite.of_injective
    (fun x : MulAction.fixedBy α σ ↦ Quotient.mk (SameCycle.setoid σ) x.val) fun x _ hxy ↦ by
      have hx : σ x.val = x.val := by
        rw [← Perm.smul_def, MulAction.mem_fixedBy.1 x.property]
      -- `Quotient.eq` produces the relation of `SameCycle.setoid σ`, which is `σ.SameCycle` by
      -- definition.
      exact Subtype.ext ((Quotient.eq.1 hxy).eq_of_left hx)
  rw [orbitCount_def, Nat.card_eq_zero_of_infinite]

/-- Conjugate permutations have the same number of orbits: conjugation by `g` relabels the points
by `g`, hence relabels the orbits. -/
@[simp]
theorem orbitCount_conj (g σ : Equiv.Perm α) : orbitCount (g * σ * g⁻¹) = orbitCount σ := by
  refine (Nat.card_congr (Quotient.congr (ra := SameCycle.setoid σ)
    (rb := SameCycle.setoid (g * σ * g⁻¹)) g fun x y ↦ ?_)).symm
  have h : SameCycle (g * σ * g⁻¹) (g x) (g y) ↔ SameCycle σ x y := by
    rw [sameCycle_conj]
    simp
  exact h.symm

/-- The two products of a pair of permutations are conjugate by either factor, so a pair of points
lies in one cycle of `τ * σ` exactly when their images under `σ` lie in one cycle of `σ * τ`. -/
theorem _root_.Equiv.Perm.sameCycle_mul_comm_iff (σ τ : Equiv.Perm α) {x y : α} :
    (τ * σ).SameCycle x y ↔ (σ * τ).SameCycle (σ x) (σ y) := by
  rw [show σ * τ = σ * (τ * σ) * σ⁻¹ by group, sameCycle_conj]
  simp

/-- The two products of a pair of permutations have the same number of orbits, being conjugate
by either factor. -/
theorem orbitCount_mul_comm (σ τ : Equiv.Perm α) : orbitCount (σ * τ) = orbitCount (τ * σ) := by
  rw [← orbitCount_conj σ (τ * σ)]
  group

/-- Inverting a permutation does not change its number of orbits. -/
@[simp]
theorem _root_.Equiv.Perm.orbitCount_inv (σ : Equiv.Perm α) : orbitCount σ⁻¹ = orbitCount σ := by
  exact Nat.card_congr (Quotient.congr (ra := SameCycle.setoid σ⁻¹)
    (rb := SameCycle.setoid σ) (Equiv.refl α) fun _ _ ↦ sameCycle_inv)

/-- Transporting a permutation along an equivalence of its underlying type does not change its
number of orbits. -/
@[simp]
theorem _root_.Equiv.orbitCount_permCongr (e : α ≃ β) (σ : Equiv.Perm α) :
    orbitCount (e.permCongr σ) = orbitCount σ := by
  refine (Nat.card_congr (Quotient.congr (ra := SameCycle.setoid σ)
    (rb := SameCycle.setoid (e.permCongr σ)) e fun x y ↦ ?_)).symm
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hz : e.permCongr (σ ^ i) = (e.permCongr σ) ^ i := by
      simpa only [Equiv.permCongrHom_coe] using map_zpow e.permCongrHom σ i
    rw [← hz, Equiv.permCongr_apply, Equiv.symm_apply_apply, hi]
  · rintro ⟨i, hi⟩
    refine ⟨i, e.injective ?_⟩
    have hz : e.permCongr (σ ^ i) = (e.permCongr σ) ^ i := by
      simpa only [Equiv.permCongrHom_coe] using map_zpow e.permCongrHom σ i
    rw [← hz, Equiv.permCongr_apply, Equiv.symm_apply_apply] at hi
    exact hi

/-- An involution of a linearly ordered type has one orbit for each point `i` with `i ≤ f i`:
each orbit `{i, f i}` is represented by its least element. -/
theorem _root_.Function.Involutive.orbitCount_eq_natCard_le [LinearOrder α] {f : Equiv.Perm α}
    (hf : Function.Involutive f) : orbitCount f = Nat.card {i : α // i ≤ f i} := by
  -- each orbit `{i, f i}` is sent to its least element
  let r : α → {i : α // i ≤ f i} := fun i ↦ ⟨min i (f i), by
    rcases le_total i (f i) with h | h
    · rwa [min_eq_left h]
    · rw [min_eq_right h, hf i]
      exact h⟩
  have hr : Function.Surjective r := fun i ↦ ⟨i, Subtype.ext (min_eq_left i.property)⟩
  have hker (i j : α) : f.SameCycle i j ↔ r i = r j := by
    rw [hf.sameCycle_iff, Subtype.ext_iff]
    simpa only [r, eq_comm (a := j), eq_comm (a := f j), eq_comm (a := min j (f j))]
      using (hf.min_eq_min_iff (i := j) (j := i)).symm
  rw [orbitCount_def]
  exact Nat.card_congr ((Quotient.congrRight (r := SameCycle.setoid f) (r' := Setoid.ker r)
    hker).trans (Setoid.quotientKerEquivOfSurjective r hr))

/-- Rotating the second coordinate of `α × β` by the same permutation `τ` over every point of `α`
has one copy of each orbit of `τ` over every point of `α`. -/
theorem orbitCount_prodCongrRight_const (τ : Equiv.Perm β) :
    orbitCount (Equiv.prodCongrRight fun _ : α ↦ τ) = Nat.card α * orbitCount τ := by
  have hsc : ∀ x y : α × β, SameCycle (Equiv.prodCongrRight fun _ : α ↦ τ) x y ↔
      (1 : Equiv.Perm α).SameCycle x.1 y.1 ∧ τ.SameCycle x.2 y.2 := fun _ _ ↦
    (sameCycle_prodCongrRight_iff _).trans (and_congr_left' sameCycle_one.symm)
  rw [orbitCount_def, Nat.card_congr ((Quotient.congr (rb := (SameCycle.setoid 1).prod
    (SameCycle.setoid τ)) (Equiv.refl _) hsc).trans (Setoid.prodQuotientEquiv _ _).symm),
    Nat.card_prod, ← orbitCount_def, ← orbitCount_def, orbitCount_one]

/-- If `σ` has finitely many cycles and preserves the fibres of `π : α → ι`, then the number of
cycles of `σ` is the sum, over the fibres, of the numbers of cycles of the restrictions of `σ` to
them. An empty fibre contributes `0`. -/
theorem _root_.Equiv.Perm.orbitCount_eq_sum_subtypePerm {ι : Type*} [Fintype ι] (σ : Perm α)
    [Finite (Quotient (SameCycle.setoid σ))] (π : α → ι) (hπ : ∀ x, π (σ x) = π x) :
    orbitCount σ =
      ∑ i, orbitCount (σ.subtypePerm (p := fun x ↦ π x = i) fun x ↦ by rw [hπ]) := by
  obtain ⟨g, hg⟩ := (invariantColouringEquiv σ).surjective ⟨π, funext hπ⟩
  obtain rfl : (invariantColouringEquiv σ g).val = π := congrArg Subtype.val hg
  simp only [orbitCount_def]
  -- Count the cycles by the value of `π` on them.
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ Nat.card_congr <|
    Equiv.subtypeQuotientEquivQuotientSubtype _ _
      (fun x ↦ by rw [invariantColouringEquiv_apply_coe]) fun _ _ ↦ sameCycle_subtypePerm

section Finite

variable [Fintype α] [DecidableEq α]

/-- The number of permutation orbits is the number of parts in its full cycle partition. This
identifies `orbitCount`, defined from `SameCycle`, with Mathlib's fixed-point-aware cycle data. -/
theorem _root_.Equiv.Perm.orbitCount_eq_card_parts_partition (σ : Equiv.Perm α) :
    orbitCount σ = σ.partition.parts.card := by
  rw [orbitCount_def, ← Equiv.Perm.card_fullCycleType, Equiv.Perm.fullCycleType_def]

/-- If a multiset of values of `w` on a finite set `s` equals `fullCycleType σ`, then `s` has
`orbitCount σ` elements. -/
theorem _root_.Equiv.Perm.card_eq_orbitCount_of_map_eq_fullCycleType {ι : Type*}
    {s : Finset ι} {w : ι → ℕ} {σ : Equiv.Perm α}
    (h : s.val.map w = Equiv.Perm.fullCycleType σ) :
    s.card = orbitCount σ := by
  have hc := congrArg Multiset.card h
  rwa [Multiset.card_map, Finset.card_val, Equiv.Perm.fullCycleType_def,
    ← Equiv.Perm.orbitCount_eq_card_parts_partition] at hc

/-- The sign of a finite permutation is the parity of the number of points minus the number of
orbits. Fixed points contribute once to both numbers and hence do not affect the sign. -/
theorem _root_.Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount (σ : Equiv.Perm α) :
    Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (Fintype.card α - orbitCount σ) := by
  rw [Equiv.Perm.sign_of_parts_partition, ← orbitCount_eq_card_parts_partition]
  have hle := σ.orbitCount_le_card.trans_eq Nat.card_eq_fintype_card
  have h : Fintype.card α + orbitCount σ =
      (Fintype.card α - orbitCount σ) + 2 * orbitCount σ := by
    omega
  rw [h, pow_add, pow_mul]
  simp

/-- The sign of a finite permutation times `(-1) ^ |α|` is `(-1)` to the number of orbits, in any
ring. -/
theorem _root_.Equiv.Perm.neg_one_pow_card_mul_sign {R : Type*} [Ring R] (σ : Equiv.Perm α) :
    (-1 : R) ^ Fintype.card α * ((Equiv.Perm.sign σ : ℤ) : R) = (-1 : R) ^ orbitCount σ := by
  have hle := σ.orbitCount_le_card.trans_eq Nat.card_eq_fintype_card
  have hadd : Fintype.card α + (Fintype.card α - orbitCount σ) =
      orbitCount σ + 2 * (Fintype.card α - orbitCount σ) := by
    omega
  rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one, ← pow_add, hadd, pow_add, pow_mul]
  simp

omit [DecidableEq α] in
/-- **The parity of orbit counts**: since the sign is multiplicative,
`orbitCount σ + orbitCount τ ≡ |α| + orbitCount (σ * τ) [MOD 2]`. -/
theorem _root_.Equiv.Perm.orbitCount_add_orbitCount_modEq (σ τ : Equiv.Perm α) :
    orbitCount σ + orbitCount τ ≡ Fintype.card α + orbitCount (σ * τ) [MOD 2] := by
  classical
  have hs : (sign σ : ℤ) * sign σ = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have ht : (sign τ : ℤ) * sign τ = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hn : (-1 : ℤ) ^ Fintype.card α * (-1) ^ Fintype.card α = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have h :
      (-1 : ℤ) ^ (orbitCount σ + orbitCount τ + (Fintype.card α + orbitCount (σ * τ))) = 1 := by
    rw [pow_add, pow_add, pow_add, ← σ.neg_one_pow_card_mul_sign, ← τ.neg_one_pow_card_mul_sign,
      ← (σ * τ).neg_one_pow_card_mul_sign, sign_mul, Units.val_mul, Int.cast_id, Int.cast_id,
      Int.cast_mul, Int.cast_id, Int.cast_id]
    -- Regroup into the three squares `((-1) ^ |α|) ^ 2`, `(sign σ) ^ 2` and `(sign τ) ^ 2`.
    rw [show ∀ m s t : ℤ,
        m * s * (m * t) * (m * (m * (s * t))) = m * m * (m * m) * (s * s) * (t * t)
      from fun _ _ _ ↦ by ac_rfl, hn, hs, ht, one_mul, one_mul, one_mul]
  rw [neg_one_pow_eq_one_iff_even (by decide), Nat.even_iff] at h
  unfold Nat.ModEq
  omega

/-- If `σ ^ p = 1` for a prime `p`, every orbit of `σ` is a fixed point or has exactly `p` points,
so `p` times the number of orbits is the number of points plus `p - 1` times the number of fixed
points. -/
theorem _root_.Equiv.Perm.mul_orbitCount_of_pow_prime_eq_one {p : ℕ} [Fact p.Prime]
    {σ : Equiv.Perm α} (hσ : σ ^ p = 1) :
    p * orbitCount σ = Fintype.card α + (p - 1) * #{x | σ x = x} := by
  have hfix : #{x | σ x = x} = Fintype.card α - #σ.supportFinset := by
    rw [← count_one_fullCycleType_eq_card_filter, count_one_fullCycleType]
  have hsum := σ.sum_cycleType
  rw [cycleType_of_pow_prime_eq_one hσ, Multiset.sum_replicate, smul_eq_mul] at hsum
  obtain ⟨F, hF⟩ := Nat.exists_eq_add_of_le (Finset.card_le_univ σ.supportFinset)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt (Fact.out : p.Prime).pos
  rw [orbitCount_eq_card_parts_partition, card_parts_partition, hfix, hF, ← hsum]
  simp only [zero_add, Nat.add_sub_cancel_left, Nat.add_sub_cancel]
  ring

end Finite

/-- If every point has minimal period `k` under `σ`, then `k` times the number of orbits of `σ` is
the number of points. If `α` is infinite, then both sides are `0`. -/
theorem _root_.Equiv.Perm.mul_orbitCount_of_forall_minimalPeriod_eq {σ : Equiv.Perm α} {k : ℕ}
    (h : ∀ x, Function.minimalPeriod σ x = k) : k * orbitCount σ = Nat.card α := by
  have hcard (q : σ.SameCycleQuotient) : Nat.card (σ.CycleCarrier q) = k :=
    (Nat.card_coe_set_eq {x | σ.SameCycle q.out x}).trans
      ((σ.ncard_setOf_sameCycle q.out).trans (h q.out))
  rw [Nat.card_congr σ.equivSigmaCycleCarrier, Nat.card_sigma_of_forall_card_eq hcard,
    orbitCount_def]

/-- If all the points of a finite type outside the orbit of `r` have minimal period `k` under `σ`,
then the minimal period of `r` plus `k` times the number of the other orbits is the number of
points. The number of the other orbits is `orbitCount σ - 1`; the subtraction is avoided by adding
`k` to both sides. -/
theorem _root_.Equiv.Perm.minimalPeriod_add_mul_orbitCount [Finite α] {σ : Equiv.Perm α} {k : ℕ}
    {r : α} (h : ∀ x, ¬ σ.SameCycle x r → Function.minimalPeriod σ x = k) :
    Function.minimalPeriod σ r + k * orbitCount σ = Nat.card α + k := by
  classical
  have := Fintype.ofFinite α
  let q : σ.SameCycleQuotient := ⟦r⟧
  have hother : ∀ p ∈ ({q} : Finset σ.SameCycleQuotient)ᶜ, Function.minimalPeriod σ p.out = k :=
    fun p hp ↦ h _ fun hpr ↦ by simp [q, ← σ.sameCycle_out_iff.1 hpr] at hp
  have hroot : Function.minimalPeriod σ q.out = Function.minimalPeriod σ r :=
    (σ.sameCycle_out_iff.2 rfl).minimalPeriod_eq
  have hcard : #({q} : Finset σ.SameCycleQuotient)ᶜ + 1 = orbitCount σ := by
    rw [orbitCount_def, Nat.card_eq_fintype_card, ← Finset.card_compl_add_card {q},
      Finset.card_singleton]
  have hsum : ∑ p : σ.SameCycleQuotient, Function.minimalPeriod σ p.out = Nat.card α := by
    simpa using σ.sum_quotient_sameCycle_sum_range fun _ ↦ (1 : ℕ)
  rw [Fintype.sum_eq_add_sum_compl q, hroot, Finset.sum_const_nat hother] at hsum
  rw [← hsum, ← hcard]
  ring

/-- A permutation of a finite type has at least `Nat.card α / orderOf σ` orbits: every orbit has
length dividing the order of `σ`, so at most `orderOf σ` points. -/
theorem _root_.Equiv.Perm.card_le_orderOf_mul_orbitCount [Finite α] (σ : Equiv.Perm α) :
    Nat.card α ≤ orderOf σ * orbitCount σ := by
  classical
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, orbitCount_eq_card_parts_partition, mul_comm, ← smul_eq_mul]
  exact σ.partition.parts_sum.symm.le.trans <| Multiset.sum_le_card_nsmul _ _ fun k hk ↦
    Nat.le_of_dvd (orderOf_pos σ) (dvd_of_mem_parts_partition hk)

/-- Propagate a one-step comparison over all integer powers: if every point `x` of `β` lies in the
same `π`-cycle as its image `g x` does after one step of `σ`, then it lies in the same `π`-cycle
as its image after any number of steps, forwards or backwards. -/
private theorem sameCycle_zpow_of_forall_sameCycle_apply {π : Equiv.Perm α}
    {σ : Equiv.Perm β} {g : β → α}
    (h : ∀ x, SameCycle π (g x) (g (σ x))) (i : ℤ) (x : β) :
    SameCycle π (g x) (g ((σ ^ i) x)) := by
  have hinv : ∀ x, SameCycle π (g x) (g (σ⁻¹ x)) := fun x ↦ by
    have hx : σ (σ⁻¹ x) = x := by simp
    have hstep := h (σ⁻¹ x)
    rw [hx] at hstep
    exact hstep.symm
  have hneg : (σ : Equiv.Perm β) ^ (-1 : ℤ) = σ⁻¹ := by simp
  induction i using Int.induction_on generalizing x with
  | zero => simpa using SameCycle.refl π (g x)
  | succ k ih =>
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact (h x).trans (ih (σ x))
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, hneg, Equiv.Perm.mul_apply]
    exact (hinv x).trans (ih (σ⁻¹ x))

/-- If a map `g` carries every point and its image under `σ` into one cycle of `π`, then it carries
each cycle of `σ` into a cycle of `π`. -/
theorem _root_.Equiv.Perm.SameCycle.map_of_forall_sameCycle_apply {π : Equiv.Perm α}
    {σ : Equiv.Perm β} {g : β → α} (h : ∀ x, π.SameCycle (g x) (g (σ x))) {x y : β}
    (hxy : σ.SameCycle x y) : π.SameCycle (g x) (g y) := by
  obtain ⟨i, rfl⟩ := hxy
  exact sameCycle_zpow_of_forall_sameCycle_apply h i x

/-- If `τ` moves every point within its cycle of `π`, then each cycle of `τ` lies in a cycle of
`π`. -/
theorem _root_.Equiv.Perm.SameCycle.of_forall_sameCycle_apply {π τ : Equiv.Perm α}
    (h : ∀ x, π.SameCycle x (τ x)) {x y : α} (hxy : τ.SameCycle x y) : π.SameCycle x y :=
  hxy.map_of_forall_sameCycle_apply (g := id) h

/-- **Inserting points into cycles keeps one cycle per fibre.** Suppose `σ` is one cycle on every
fibre of `f : β → ι`, and `π` preserves a map `g : α → ι` which restricts to `f` along `e`. If `e`
carries each step of `σ` into a cycle of `π` and every point of `α` lies on the cycle of some
`e x`, then `π` is one cycle on every fibre of `g`. This is the situation of a permutation `π`
whose cycles are those of `σ` with new points inserted between consecutive points, read through
the inclusion `e` of the old points. -/
theorem _root_.Equiv.Perm.isCycleOn_fiber_of_forall_sameCycle_apply {ι : Type*}
    {σ : Equiv.Perm β} {π : Equiv.Perm α} {e : β → α} {f : β → ι} {g : α → ι}
    (hσ : ∀ i, σ.IsCycleOn {x | f x = i}) (hg : ∀ y, g (π y) = g y)
    (hge : ∀ x, g (e x) = f x) (hstep : ∀ x, π.SameCycle (e x) (e (σ x)))
    (hcover : ∀ y, ∃ x, π.SameCycle (e x) y) (i : ι) :
    π.IsCycleOn {y | g y = i} := by
  refine ⟨π.bijOn fun y => by simp [hg], fun y hy z hz => ?_⟩
  obtain ⟨x, hx⟩ := hcover y
  obtain ⟨x', hx'⟩ := hcover z
  have hxi : f x = i := by rw [← hge, hx.apply_eq_of_apply_eq hg]; exact hy
  have hxi' : f x' = i := by rw [← hge, hx'.apply_eq_of_apply_eq hg]; exact hz
  exact hx.symm.trans
    ((SameCycle.map_of_forall_sameCycle_apply hstep ((hσ i).2 hxi hxi')).trans hx')

/-- If every permutation in a subgroup `H` moves every point within its cycle of `π`, then `H` has
at least as many orbits as `π`: each orbit of `H` lies in a cycle of `π`. -/
theorem orbitCount_le_card_orbitRelQuotient [Finite α] {π : Equiv.Perm α}
    {H : Subgroup (Equiv.Perm α)} (hH : ∀ g ∈ H, ∀ x, π.SameCycle x (g x)) :
    orbitCount π ≤ Nat.card (MulAction.orbitRel.Quotient H α) := by
  let f : MulAction.orbitRel.Quotient H α → Quotient (SameCycle.setoid π) :=
    fun q => Quotient.liftOn' q (fun x => Quotient.mk'' x) fun a b hab => by
      apply Quotient.sound
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hab
      obtain ⟨g, rfl⟩ := hab
      exact (hH g g.property b).symm
  have hf : Function.Surjective f := by
    intro q
    induction q using Quotient.inductionOn
    exact ⟨Quotient.mk'' _, rfl⟩
  rw [orbitCount_def]
  exact Nat.card_le_card_of_surjective f hf

/-- The counting step shared by the two results below. A map `F : α → β` whose fibrewise behaviour
identifies the `σ`-orbits with the `τ`-orbits, and whose image is exactly the complement of a
fixed point `p` of `τ`, exhibits `τ` as having one orbit more than `σ`. -/
private theorem orbitCount_add_one_eq_aux {σ : Equiv.Perm α} {τ : Equiv.Perm β}
    [Finite (Quotient (SameCycle.setoid τ))]
    {F : α → β} {p : β} (hiff : ∀ x y, SameCycle σ x y ↔ SameCycle τ (F x) (F y))
    (hne : ∀ x, F x ≠ p) (hp : τ p = p) (hsurj : ∀ y, y ≠ p → ∃ x, F x = y) :
    orbitCount σ + 1 = orbitCount τ := by
  classical
  -- The orbits of `σ` are exactly the orbits of `τ` other than the singleton `{p}`.
  have key : Quotient (SameCycle.setoid σ) ≃
      { c : Quotient (SameCycle.setoid τ) // c ≠ Quotient.mk _ p } := by
    refine Equiv.ofBijective
      (fun c ↦ ⟨Quotient.map F (fun x y hxy ↦ (hiff x y).mp hxy) c, ?_⟩) ⟨?_, ?_⟩
    · induction c using Quotient.ind with
      | _ x =>
        refine fun hx ↦ hne x ?_
        exact (Quotient.eq.mp hx).eq_of_right (by simpa [Function.IsFixedPt] using hp)
    · refine fun c d hcd ↦ ?_
      induction c using Quotient.ind with
      | _ x =>
        induction d using Quotient.ind with
        | _ y =>
          exact Quotient.sound ((hiff x y).mpr (Quotient.eq.mp (congrArg Subtype.val hcd)))
    · rintro ⟨c, hc⟩
      induction c using Quotient.ind with
      | _ y =>
        obtain ⟨x, rfl⟩ := hsurj y fun hy ↦ hc (congrArg _ hy)
        exact ⟨Quotient.mk _ x, rfl⟩
  unfold orbitCount
  rw [Nat.card_congr key,
    ← Finite.card_option (α := { c : Quotient (SameCycle.setoid τ) // c ≠ Quotient.mk _ p })]
  exact Nat.card_congr (Equiv.optionSubtypeNe (Quotient.mk (SameCycle.setoid τ) p))

/-- **Adjoining a fixed point adds one orbit.** If an injection `f : α → β` intertwines
`σ : Equiv.Perm α` with `τ : Equiv.Perm β` and its image is the complement of a single point `p`,
then `p` is a fixed point of `τ` and is the only orbit of `τ` that is not an orbit of `σ`. -/
theorem orbitCount_add_one_eq_of_semiconj {f : α → β} {p : β} {σ : Equiv.Perm α}
    {τ : Equiv.Perm β} [Finite (Quotient (SameCycle.setoid τ))]
    (hf : Function.Injective f) (hfp : ∀ x, f x ≠ p)
    (hsurj : ∀ y, y ≠ p → ∃ x, f x = y) (hcomm : Function.Semiconj f σ τ) :
    orbitCount σ + 1 = orbitCount τ := by
  -- The point `p` is missed by `f`, and `τ` preserves the image of `f`, so `τ` fixes `p`.
  have hp : τ p = p := by
    by_contra hcon
    obtain ⟨x, hx⟩ := hsurj (τ p) hcon
    refine hfp (σ⁻¹ x) (τ.injective ?_)
    rw [← hcomm (σ⁻¹ x)]
    simp [hx]
  classical
  let e : α ≃ {y : β // y ≠ p} := Equiv.ofBijective (fun x ↦ ⟨f x, hfp x⟩) ⟨
    fun x y hxy ↦ hf (Subtype.ext_iff.mp hxy), fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, rfl⟩ := hsurj y hy
      exact ⟨x, rfl⟩⟩
  have hτ : τ = σ.extendDomain e := by
    ext y
    by_cases hy : y = p
    · subst y
      rw [Equiv.Perm.extendDomain_apply_not_subtype]
      · exact hp
      · exact fun h ↦ h rfl
    · obtain ⟨x, rfl⟩ := hsurj y hy
      have he : (e x : β) = f x := rfl
      rw [← he, Equiv.Perm.extendDomain_apply_image]
      exact (hcomm x).symm
  refine orbitCount_add_one_eq_aux (F := f) (fun x y ↦ ?_) hfp hp hsurj
  rw [hτ]
  exact (Equiv.Perm.sameCycle_extendDomain (g := σ) (f := e)).symm

/-- **Splicing a fixed point into another orbit removes one orbit.** If `τ` fixes `p` and `a ≠ p`,
then in `τ * Equiv.swap a p` the point `p` has joined the orbit of `a`, and no other orbit has
changed. -/
theorem orbitCount_mul_swap_add_one [DecidableEq β] {τ : Equiv.Perm β}
    [Finite (Quotient (SameCycle.setoid τ))] {p a : β}
    (hp : τ p = p) (hne : a ≠ p) :
    orbitCount (τ * Equiv.swap a p) + 1 = orbitCount τ := by
  classical
  set σ : Equiv.Perm β := τ * Equiv.swap a p with hσdef
  -- The three values of `σ` that differ from those of `τ`.
  have hσp : σ p = τ a := by rw [hσdef, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  have hσa : σ a = p := by rw [hσdef, Equiv.Perm.mul_apply, Equiv.swap_apply_left, hp]
  have hσx : ∀ x, x ≠ a → x ≠ p → σ x = τ x := fun x hxa hxp ↦ by
    rw [hσdef, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxp]
  have hτne : ∀ x, x ≠ p → τ x ≠ p := fun x hx h ↦ hx (τ.injective (h.trans hp.symm))
  -- `F` collapses `p` onto `a`, matching the `σ`-orbits with the `τ`-orbits other than `{p}`.
  set F : β → β := fun x ↦ if x = p then a else x with hFdef
  have hFp : F p = a := by simp [hFdef]
  have hFx : ∀ x, x ≠ p → F x = x := fun x hx ↦ by simp [hFdef, hx]
  have hFne : ∀ x, F x ≠ p := fun x ↦ by
    rcases eq_or_ne x p with rfl | hx
    · rw [hFp]; exact hne
    · rw [hFx x hx]; exact hx
  -- One step of `σ` keeps `F` inside a single `τ`-orbit.
  have hstep : ∀ x, SameCycle τ (F x) (F (σ x)) := by
    intro x
    rcases eq_or_ne x p with rfl | hxp
    · rw [hFp, hσp, hFx _ (hτne a hne)]
      exact sameCycle_apply_right.mpr (SameCycle.refl τ a)
    rcases eq_or_ne x a with rfl | hxa
    · rw [hFx _ hxp, hσa, hFp]
    · rw [hFx _ hxp, hσx x hxa hxp, hFx _ (hτne x hxp)]
      exact sameCycle_apply_right.mpr (SameCycle.refl τ x)
  -- One step of `τ` keeps a point inside a single `σ`-orbit.
  have hback : ∀ x, SameCycle σ x (τ x) := by
    intro x
    rcases eq_or_ne x p with rfl | hxp
    · exact ⟨0, by simp [hp]⟩
    rcases eq_or_ne x a with rfl | hxa
    · have h1 : SameCycle σ x p := ⟨1, by simpa using hσa⟩
      have h2 : SameCycle σ p (τ x) := ⟨1, by simpa using hσp⟩
      exact h1.trans h2
    · exact ⟨1, by simpa using hσx x hxa hxp⟩
  -- Every point lies in the same `σ`-orbit as its image under `F`.
  have hFsame : ∀ x, SameCycle σ x (F x) := by
    intro x
    rcases eq_or_ne x p with rfl | hx
    · rw [hFp]
      have h1 : SameCycle σ a x := ⟨1, by simpa using hσa⟩
      exact h1.symm
    · rw [hFx x hx]
  refine orbitCount_add_one_eq_aux (F := F) (fun x y ↦ ⟨?_, ?_⟩) hFne hp fun y hy ↦ ⟨y, hFx y hy⟩
  · rintro ⟨i, rfl⟩
    exact sameCycle_zpow_of_forall_sameCycle_apply hstep i x
  · rintro ⟨i, hi⟩
    have hxy : SameCycle σ (F x) (F y) := by
      refine (sameCycle_zpow_of_forall_sameCycle_apply (π := σ) (σ := τ) (g := id) hback i
        (F x)).trans ?_
      rw [id, hi]
    exact ((hFsame x).trans hxy).trans (hFsame y).symm

/-- A list of transpositions `[(a₁, p₁), …, (aₙ, pₙ)]` is a *swap forest* if each factor
`Equiv.swap aᵢ pᵢ` moves a point `pᵢ ≠ aᵢ` that the product of the later factors still fixes. The
head of the list is the rightmost factor of the product
`(factors.reverse.map (Function.uncurry Equiv.swap)).prod`, so each factor splices a fixed point
into another orbit, as in `TauCeti.orbitCount_mul_swap_add_one`. -/
def _root_.List.IsSwapForest [DecidableEq β] : List (β × β) → Prop
  | [] => True
  | (a, p) :: factors =>
      factors.IsSwapForest ∧
        (factors.reverse.map (Function.uncurry Equiv.swap)).prod p = p ∧ a ≠ p

/-- The empty list of transpositions is a swap forest. -/
@[simp] theorem _root_.List.isSwapForest_nil [DecidableEq β] :
    ([] : List (β × β)).IsSwapForest :=
  trivial

/-- Unfolding `List.IsSwapForest` at a cons: the tail is a swap forest and the new factor
moves a point `p ≠ a` fixed by the product of the tail. -/
@[simp] theorem _root_.List.isSwapForest_cons [DecidableEq β] (a p : β)
    (factors : List (β × β)) :
    ((a, p) :: factors).IsSwapForest ↔
      factors.IsSwapForest ∧
        (factors.reverse.map (Function.uncurry Equiv.swap)).prod p = p ∧ a ≠ p :=
  Iff.rfl

/-- Embedding the endpoints of a swap forest preserves the forest property. -/
theorem _root_.List.IsSwapForest.map {γ : Type*} [DecidableEq β] [DecidableEq γ]
    {factors : List (β × β)} (hforest : factors.IsSwapForest) (e : β ↪ γ) :
    (factors.map (fun factor ↦ (e factor.1, e factor.2))).IsSwapForest := by
  have hprod : ∀ (pairs : List (β × β)) (x : β),
      (pairs.map (fun factor ↦ Equiv.swap (e factor.1) (e factor.2))).prod (e x) =
        e ((pairs.map (Function.uncurry Equiv.swap)).prod x) := by
    intro pairs x
    induction pairs with
    | nil => simp
    | cons factor pairs ih =>
        simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
        rw [ih, ← e.injective.map_swap]
        rfl
  induction factors with
  | nil => simp
  | cons factor factors ih =>
      rcases factor with ⟨a, p⟩
      simp only [List.map_cons, List.isSwapForest_cons]
      refine ⟨ih hforest.1, ?_, fun h ↦ hforest.2.2 (e.injective h)⟩
      simpa only [← List.map_reverse, List.map_map, Function.comp_def,
        Function.uncurry_def] using
        (hprod factors.reverse p).trans (congrArg e hforest.2.1)

/-- **A swap forest splices fixed points into a permutation.** If the permutation fixes the
second endpoint of every factor, multiplying by the forest removes one orbit per factor. -/
theorem _root_.List.IsSwapForest.orbitCount_mul_add_length [DecidableEq β] [Finite β]
    {factors : List (β × β)} (hforest : factors.IsSwapForest) (τ : Equiv.Perm β)
    (hfix : ∀ factor ∈ factors, τ factor.2 = factor.2) :
    orbitCount (τ * (factors.reverse.map (Function.uncurry Equiv.swap)).prod) +
      factors.length = orbitCount τ := by
  induction factors with
  | nil => simp
  | cons factor factors ih =>
      rcases factor with ⟨a, p⟩
      have hfixed : (τ * (factors.reverse.map (Function.uncurry Equiv.swap)).prod) p = p := by
        rw [Equiv.Perm.mul_apply, hforest.2.1]
        exact hfix (a, p) (by simp)
      have hstep := orbitCount_mul_swap_add_one hfixed hforest.2.2
      have htail := ih hforest.1 (fun factor hf ↦ hfix factor (List.mem_cons_of_mem _ hf))
      simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, Function.uncurry_apply_pair, List.length_cons, mul_assoc] at hstep ⊢
      omega

/-- **A swap forest removes one orbit per factor.** The product of a swap forest of `n`
transpositions on a finite type has `n` orbits fewer than the identity. -/
theorem _root_.List.IsSwapForest.orbitCount_add_length [DecidableEq β] [Finite β]
    {factors : List (β × β)} (hforest : factors.IsSwapForest) :
    orbitCount (factors.reverse.map (Function.uncurry Equiv.swap)).prod + factors.length =
      Nat.card β := by
  simpa [orbitCount_one] using hforest.orbitCount_mul_add_length 1 (by simp)

/-- **A swap forest splices fixed points on the left.** If a permutation fixes the second
endpoint of every factor, multiplying by the factors in their listed order removes one orbit
per factor. -/
theorem _root_.List.IsSwapForest.orbitCount_prod_mul_add_length [DecidableEq β] [Finite β]
    {factors : List (β × β)} (hforest : factors.IsSwapForest) (τ : Equiv.Perm β)
    (hfix : ∀ factor ∈ factors, τ factor.2 = factor.2) :
    orbitCount ((factors.map (Function.uncurry Equiv.swap)).prod * τ) + factors.length =
      orbitCount τ := by
  have hfix' : ∀ factor ∈ factors, τ⁻¹ factor.2 = factor.2 := by
    intro factor hf
    apply τ.injective
    simp [hfix factor hf]
  have hcount := hforest.orbitCount_mul_add_length τ⁻¹ hfix'
  have hprod : (factors.reverse.map (Function.uncurry Equiv.swap)).prod =
      (factors.map (Function.uncurry Equiv.swap)).prod⁻¹ := by
    rw [List.map_reverse, List.prod_reverse_noncomm, List.map_map]
    simp only [Function.comp_def, Function.uncurry_def, Equiv.swap_inv]
  rw [hprod, ← mul_inv_rev, Equiv.Perm.orbitCount_inv, Equiv.Perm.orbitCount_inv] at hcount
  exact hcount

/-- **Merging two orbits removes one orbit.** If every orbit of `σ` is contained in an orbit of
`τ`, if two points `a` and `b` lying in different orbits of `σ` lie in one orbit of `τ`, and if no
orbit of `τ` merges more than those two, then `τ` has exactly one orbit fewer than `σ`. The last
hypothesis is the honest content: without it nothing stops `τ` from gluing the orbits of `σ`
wholesale. -/
theorem orbitCount_add_one_of_merge {σ τ : Equiv.Perm α}
    [Finite (Quotient (SameCycle.setoid σ))] {a b : α}
    (hle : ∀ {u v : α}, SameCycle σ u v → SameCycle τ u v)
    (hmerge : ∀ {u v : α}, SameCycle τ u v → SameCycle σ u v ∨
      ((SameCycle σ u a ∨ SameCycle σ u b) ∧ (SameCycle σ v a ∨ SameCycle σ v b)))
    (hab : SameCycle τ a b) (hnab : ¬ SameCycle σ a b) :
    orbitCount τ + 1 = orbitCount σ := by
  classical
  -- The orbits of `τ` are the orbits of `σ` other than the orbit of `b`, which has been absorbed
  -- into the orbit of `a`.
  have key : {c : Quotient (SameCycle.setoid σ) // c ≠ Quotient.mk _ b} ≃
      Quotient (SameCycle.setoid τ) := by
    refine Equiv.ofBijective (fun c ↦ Quotient.map id (fun _ _ h ↦ hle h) c.val) ⟨?_, ?_⟩
    · rintro ⟨c, hc⟩ ⟨d, hd⟩ hcd
      obtain ⟨u, rfl⟩ := Quotient.exists_rep c
      obtain ⟨v, rfl⟩ := Quotient.exists_rep d
      have hub : ¬ SameCycle σ u b := fun h ↦ hc (Quotient.sound h)
      have hvb : ¬ SameCycle σ v b := fun h ↦ hd (Quotient.sound h)
      refine Subtype.ext (Quotient.sound ?_)
      rcases hmerge (Quotient.exact hcd) with huv | ⟨hu, hv⟩
      · exact huv
      · exact (hu.resolve_right hub).trans (hv.resolve_right hvb).symm
    · intro c
      obtain ⟨z, rfl⟩ := Quotient.exists_rep c
      by_cases hzb : SameCycle σ z b
      · exact ⟨⟨Quotient.mk _ a, fun h ↦ hnab (Quotient.exact h)⟩,
          Quotient.sound (hab.trans (hle hzb).symm)⟩
      · exact ⟨⟨Quotient.mk _ z, fun h ↦ hzb (Quotient.exact h)⟩, rfl⟩
  unfold orbitCount
  rw [← Nat.card_congr key, ← Finite.card_option]
  exact Nat.card_congr (Equiv.optionSubtypeNe (Quotient.mk (SameCycle.setoid σ) b))

end TauCeti
