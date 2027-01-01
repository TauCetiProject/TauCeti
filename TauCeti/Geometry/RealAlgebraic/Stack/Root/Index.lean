/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Stack.Delineation
public import TauCeti.Data.Finset.Sort

/-!
# The roots of one member of a delineation

For a delineation `D` of a family `P k x` of real polynomials, we follow the `Polynomial.roots`
convention: for a nonzero member `P k x`, `(P k x).roots.toFinset` is its finset of distinct real
roots, while for a zero (nullified) member `P k x = 0`, `(0 : ℝ[X]).roots.toFinset = ∅` and
`D.multiplicity k i = 0` at every stack position `i`. Thus `(P k x).roots.toFinset` consists of the
stack values `D.root i x` at the positions `i` where `P k` has positive multiplicity.

These positions `D.rootIndices k` do not depend on `x` (and are empty for a nullified member). So
the increasing enumeration of `(P k x).roots.toFinset` is the stack root at the corresponding
position of the increasing enumeration `D.rootOrderEmb k` of `D.rootIndices k`, uniformly over the
base: the element with exactly `a` smaller elements of `(P k x).roots.toFinset` below it is
`D.root (D.rootOrderEmb k a) x`. In particular `#(P k x).roots.toFinset` does not depend on `x`.

A fixed member `k` and an in-range root rank `b : Fin #(D.rootIndices k)` therefore identify a
single stack section `sectionSet D.root (D.rootOrderEmb k b)` over the base, whose points `(x, t)`
are recognized by `t ∈ (P k x).roots.toFinset` and `#{s ∈ (P k x).roots.toFinset | s < t} = b`.
Conversely, every stack section arises in this way from some member and rank.

## Main declarations

* `TauCeti.Delineation.rootIndices`: the stack positions of the roots of one member.
* `TauCeti.Delineation.rootOrderEmb`: their increasing enumeration.
* `TauCeti.Delineation.rootOrderEmb_def`: `D.rootOrderEmb k` is `Finset.orderEmbOfFin` on
  `D.rootIndices k`.
* `TauCeti.Delineation.rootIndices_eq_empty`: a nullified member has no root positions.
* `TauCeti.Delineation.card_filter_castSucc_lt_rootIndices`: the number of root positions below a
  sector, counted in `ℕ`.
* `TauCeti.Delineation.roots_toFinset_eq_image`: `(P k x).roots.toFinset` is the image of
  `D.rootIndices k` under `fun i ↦ D.root i x`.
* `TauCeti.Delineation.exists_root_mem_roots_toFinset`: every stack value is a root of some
  member.
* `TauCeti.Delineation.orderEmbOfFin_roots_toFinset`: the increasing enumeration of
  `(P k x).roots.toFinset` is `fun b ↦ D.root (D.rootOrderEmb k b) x`.
* `TauCeti.Delineation.mem_roots_toFinset_and_card_filter_lt_iff`: the element of
  `(P k x).roots.toFinset` with exactly `a` smaller elements below it is the stack root at position
  `D.rootOrderEmb k a`.
* `TauCeti.Delineation.exists_rootOrderEmb_eq`: every stack section is a root position of some
  member.
* `TauCeti.Delineation.mem_sectionSet_rootOrderEmb_iff`: member-indexed description of a stack
  section by membership and rank in `(P k x).roots.toFinset`.
* `TauCeti.Delineation.sectionSet_rootOrderEmb`: the stack section at position
  `D.rootOrderEmb k b` is the graph of the `b`-th root of `P k`.
-/

public section

open Finset Polynomial

namespace TauCeti.Delineation

variable {X ι : Type*} [TopologicalSpace X] {P : ι → X → ℝ[X]} (D : Delineation P)

/-- The positions in the stack of the roots of the `k`-th member: the root functions in which it
has positive multiplicity. -/
def rootIndices (k : ι) : Finset (Fin D.count) :=
  {i | 0 < D.multiplicity k i}

/-- The increasing enumeration of the stack positions of the roots of the `k`-th member. -/
noncomputable def rootOrderEmb (k : ι) : Fin #(D.rootIndices k) ↪o Fin D.count :=
  (D.rootIndices k).orderEmbOfFin rfl

/-- The increasing enumeration of a member's root positions is `Finset.orderEmbOfFin` on
`D.rootIndices k`. -/
theorem rootOrderEmb_def (k : ι) :
    D.rootOrderEmb k = (D.rootIndices k).orderEmbOfFin rfl :=
  (rfl)

/-- A stack position lies in `D.rootIndices k` iff the `k`-th member has positive multiplicity
there. -/
@[simp]
theorem mem_rootIndices {k : ι} {i : Fin D.count} :
    i ∈ D.rootIndices k ↔ 0 < D.multiplicity k i := by
  simp [rootIndices]

/-- Every enumerated root position of the `k`-th member belongs to `D.rootIndices k`. -/
theorem rootOrderEmb_mem_rootIndices (k : ι) (b : Fin #(D.rootIndices k)) :
    D.rootOrderEmb k b ∈ D.rootIndices k := by
  rw [D.rootOrderEmb_def k]
  exact orderEmbOfFin_mem (D.rootIndices k) rfl b

/-- The `k`-th member has positive multiplicity at each of its enumerated root positions. -/
@[simp]
theorem multiplicity_rootOrderEmb_pos (k : ι) (b : Fin #(D.rootIndices k)) :
    0 < D.multiplicity k (D.rootOrderEmb k b) :=
  D.mem_rootIndices.1 (D.rootOrderEmb_mem_rootIndices k b)

/-- The range of `D.rootOrderEmb k` is the set of root positions `D.rootIndices k`. -/
@[simp]
theorem range_rootOrderEmb (k : ι) :
    Set.range (D.rootOrderEmb k) = D.rootIndices k := by
  rw [D.rootOrderEmb_def k, range_orderEmbOfFin]

/-- A member that is the zero polynomial at some point of the base has no root positions. -/
theorem rootIndices_eq_empty {k : ι} {x : X} (hk : P k x = 0) : D.rootIndices k = ∅ :=
  filter_eq_empty_iff.2 fun i _ ↦ by simp [D.multiplicity_eq_zero hk i]

/-- The number of root positions of the `k`-th member below the sector `j` is the number of their
values in `ℕ` below `j`. -/
theorem card_filter_castSucc_lt_rootIndices (k : ι) (j : Fin (D.count + 1)) :
    #{i ∈ D.rootIndices k | i.castSucc < j} =
      #{n ∈ (D.rootIndices k).map Fin.valEmbedding | n < j.val} := by
  rw [filter_map, card_map]
  simp only [Function.comp_def, Fin.valEmbedding_apply, Fin.lt_def, Fin.val_castSucc]

/-- The finset `(P k x).roots.toFinset` (the distinct real roots when `P k x ≠ 0`, and `∅` when
`P k x = 0` by `Polynomial.roots` convention) consists of the stack values at the root positions
of the `k`-th member. -/
theorem roots_toFinset_eq_image (k : ι) (x : X) :
    (P k x).roots.toFinset = (D.rootIndices k).image fun i ↦ D.root i x := by
  ext t
  simp only [Multiset.mem_toFinset, mem_roots', mem_image, mem_rootIndices]
  constructor
  · rintro ⟨hk, ht⟩
    obtain ⟨i, heq, hpos⟩ := (D.isRoot_iff hk t).1 ht
    exact ⟨i, hpos, heq⟩
  · rintro ⟨i, hi, rfl⟩
    exact (D.multiplicity_pos_iff x).1 hi

/-- Every stack value is a root of some member: it belongs to `(P k x).roots.toFinset` for some
`k`. -/
theorem exists_root_mem_roots_toFinset (i : Fin D.count) (x : X) :
    ∃ k, D.root i x ∈ (P k x).roots.toFinset := by
  obtain ⟨k, hk⟩ := D.exists_multiplicity_pos i
  refine ⟨k, ?_⟩
  rw [D.roots_toFinset_eq_image]
  exact mem_image_of_mem _ (D.mem_rootIndices.2 hk)

/-- The cardinality `#(P k x).roots.toFinset` (the number of distinct real roots when `P k x ≠ 0`,
and `0` when `P k x = 0` by `Polynomial.roots` convention) equals `#(D.rootIndices k)` at every
point. -/
theorem card_roots_toFinset (k : ι) (x : X) :
    #(P k x).roots.toFinset = #(D.rootIndices k) := by
  rw [D.roots_toFinset_eq_image k x, card_image_of_injective _ (D.strictMono_root x).injective]

/-- The increasing enumeration of `(P k x).roots.toFinset` (vacuous when `P k x = 0`, where both
sets are empty by `Polynomial.roots` convention) is the stack root at the corresponding root
position of the member. -/
theorem orderEmbOfFin_roots_toFinset (k : ι) (x : X) (b : Fin #(D.rootIndices k)) :
    (P k x).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k x) b =
      D.root (D.rootOrderEmb k b) x := by
  refine (congrFun (orderEmbOfFin_unique (D.card_roots_toFinset k x) (fun b ↦ ?_)
    ((D.strictMono_root x).comp (D.rootOrderEmb k).strictMono)) b).symm
  rw [D.roots_toFinset_eq_image k x]
  exact mem_image_of_mem _ (D.rootOrderEmb_mem_rootIndices k b)

/-- **Root indices.** The element of `(P k x).roots.toFinset` (empty when `P k x = 0` by
`Polynomial.roots` convention) with exactly `a` smaller elements below it is the stack root at
position `D.rootOrderEmb k a`. The enumeration does not depend on the point. -/
theorem mem_roots_toFinset_and_card_filter_lt_iff {k : ι} {x : X} {a : ℕ} {t : ℝ} :
    t ∈ (P k x).roots.toFinset ∧ #{s ∈ (P k x).roots.toFinset | s < t} = a ↔
      ∃ h : a < #(D.rootIndices k), D.root (D.rootOrderEmb k ⟨a, h⟩) x = t := by
  simp only [← D.orderEmbOfFin_roots_toFinset k x, orderEmbOfFin_eq_iff]
  refine ⟨fun ⟨ht, hcard⟩ ↦ ⟨?_, ht, hcard⟩, fun ⟨_, h⟩ ↦ h⟩
  obtain ⟨b, rfl⟩ : ∃ b, (P k x).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k x) b = t :=
    by
      rw [← Set.mem_range, range_orderEmbOfFin]
      exact mem_coe.2 ht
  rw [← hcard, card_filter_lt_orderEmbOfFin]
  exact b.isLt

/-- Every stack section of a delineation is the `b`-th root position of some member of the
family. -/
theorem exists_rootOrderEmb_eq (i : Fin D.count) :
    ∃ (k : ι) (b : Fin #(D.rootIndices k)), D.rootOrderEmb k b = i := by
  obtain ⟨k, hk⟩ := D.exists_multiplicity_pos i
  refine ⟨k, ?_⟩
  rw [← Set.mem_range, D.range_rootOrderEmb k]
  exact mem_coe.2 (D.mem_rootIndices.2 hk)

/-- A point `z` lies on the stack section at position `D.rootOrderEmb k b` if and only if `z.2`
belongs to `(P k z.1).roots.toFinset` and has exactly `b` elements of `(P k z.1).roots.toFinset`
strictly below it. -/
theorem mem_sectionSet_rootOrderEmb_iff {k : ι} {b : Fin #(D.rootIndices k)} {z : X × ℝ} :
    z ∈ sectionSet D.root (D.rootOrderEmb k b) ↔
      z.2 ∈ (P k z.1).roots.toFinset ∧ #{s ∈ (P k z.1).roots.toFinset | s < z.2} = b.val := by
  rw [mem_sectionSet, ← D.orderEmbOfFin_roots_toFinset k z.1 b, orderEmbOfFin_eq_iff]

/-- The stack section at position `D.rootOrderEmb k b` is the graph of the `b`-th distinct real
root of the `k`-th member, in increasing order. -/
theorem sectionSet_rootOrderEmb {k : ι} (b : Fin #(D.rootIndices k)) :
    sectionSet D.root (D.rootOrderEmb k b) = {z : X × ℝ |
      (P k z.1).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k z.1) b = z.2} := by
  ext z
  simp only [Set.mem_ofPred_eq, mem_sectionSet, D.orderEmbOfFin_roots_toFinset]

end TauCeti.Delineation
