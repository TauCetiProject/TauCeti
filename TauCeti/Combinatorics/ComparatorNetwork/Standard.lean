/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ComparatorNetwork.Depth
public import TauCeti.Combinatorics.ComparatorNetwork.Primitive

/-!
# The standard form of a comparator network

A comparator `(i, j)` is standard when `i < j`, so that the smaller value goes to the wire of
smaller index, and a network is standard when all its comparators are. A standard network leaves
every monotone input unchanged.

Every network `c` has a standard form: a standard network `c'` whose output, on every input from
every linear order, is the output of `c` with one fixed permutation `ρ` of the wires applied. It
has at most as many comparators as `c` and at most its depth. To build it, read the comparators
of `c` in order and keep track of `ρ`, which says that the wire `k` of `c'` carries the value of
the wire `ρ k` of `c`. A comparator `(i, i)` is dropped. A comparator `(i, j)` with `i ≠ j` joins
the wires `u` and `v` of `c'` with `ρ u = i` and `ρ v = j`. If `u < v`, then `c'` gets the
comparator `(u, v)`. If `v < u`, it gets `(v, u)`, which puts the two values the other way round,
and `ρ` is followed by the exchange of `i` and `j`.

If `c` sorts, then `ρ` is the identity: both networks return the monotone input `0, 1, …, n - 1`
unchanged, `c` because it sorts and `c'` because it is standard. So `c'` sorts as well.

## Main definitions

* `TauCeti.ComparatorNetwork.IsStandard`: every comparator `(i, j)` has `i < j`.

## Main results

* `TauCeti.ComparatorNetwork.IsStandard.apply_eq_self`: a standard network leaves every monotone
  input unchanged.
* `TauCeti.ComparatorNetwork.exists_isStandard_apply_eq_comp`: every network has a standard form
  with the same outputs up to one permutation of the wires.
* `TauCeti.ComparatorNetwork.exists_isStandard_sorts`: for every network that sorts `Bool` there
  is a standard one with at most as many comparators and at most the same depth.

## References

* Donald E. Knuth, *The Art of Computer Programming*, Volume 3, *Sorting and Searching*, second
  edition, Addison-Wesley, 1998, Section 5.3.4, for the standard form of a sorting network, which
  is an exercise there. An equivalent construction exchanges two wires in all later
  comparators whenever it turns a comparator round; here `ρ` collects these exchanges. The
  theorem for networks that need not sort is proved here without following a source.
-/

public section

namespace TauCeti

namespace ComparatorNetwork

variable {n : ℕ} {β : Type*} [LinearOrder β]

/-- A comparator network is standard when each of its comparators `(i, j)` has `i < j`, that is,
puts the smaller value on the wire of smaller index. -/
def IsStandard (c : ComparatorNetwork n) : Prop :=
  ∀ p ∈ c, p.1 < p.2

/-- The definition of `IsStandard` as a statement. -/
theorem isStandard_iff {c : ComparatorNetwork n} : c.IsStandard ↔ ∀ p ∈ c, p.1 < p.2 :=
  Iff.rfl

/-- The empty network is standard. -/
@[simp]
theorem isStandard_nil : IsStandard ([] : ComparatorNetwork n) := by
  simp [isStandard_iff]

/-- The network `p :: c` is standard exactly when `p.1 < p.2` and `c` is standard. -/
@[simp]
theorem isStandard_cons {p : Fin n × Fin n} {c : ComparatorNetwork n} :
    IsStandard (p :: c) ↔ p.1 < p.2 ∧ c.IsStandard := by
  simp [isStandard_iff]

/-- A concatenation is standard exactly when both networks are. -/
@[simp]
theorem isStandard_append {c c' : ComparatorNetwork n} :
    (c ++ c').IsStandard ↔ c.IsStandard ∧ c'.IsStandard := by
  simp [isStandard_iff, or_imp, forall_and]

/-- A primitive network is standard. -/
theorem IsPrimitive.isStandard {c : ComparatorNetwork n} (hc : c.IsPrimitive) : c.IsStandard :=
  isStandard_iff.2 fun p hp => (isPrimitive_iff.1 hc p hp).lt

/-- A standard network leaves every monotone input unchanged. -/
theorem IsStandard.apply_eq_self {c : ComparatorNetwork n} (hc : c.IsStandard) {x : Fin n → β}
    (hx : Monotone x) : c.apply x = x := by
  induction c with
  | nil => exact apply_nil x
  | cons p c ih =>
    obtain ⟨hp, hc⟩ := isStandard_cons.1 hc
    rw [apply_cons, comparator_eq_self_of_le (hx hp.le), ih hc]

/-- **Standard form.** For every network `c` there are a standard network `c'` with at most as many
comparators as `c` and a permutation `ρ` of the wires such that, for every wire `k`, the depth of
`k` in `c'` is at most the depth of `ρ k` in `c`, and on every input from every linear order the
output of `c'` on `k` is the output of `c` on `ρ k`. -/
theorem exists_isStandard_apply_eq_comp (c : ComparatorNetwork n) :
    ∃ (c' : ComparatorNetwork n) (ρ : Equiv.Perm (Fin n)), c'.IsStandard ∧
      c'.length ≤ c.length ∧ (∀ k, c'.wireDepth k ≤ c.wireDepth (ρ k)) ∧
        ∀ (β : Type*) [LinearOrder β] (x : Fin n → β), c'.apply x = c.apply x ∘ ρ := by
  induction c using List.reverseRecOn with
  | nil => exact ⟨[], Equiv.refl _, by simp⟩
  | append_singleton c p ih =>
    obtain ⟨c', ρ, hstd, hlen, hdepth, happly⟩ := ih
    obtain ⟨i, j⟩ := p
    obtain ⟨u, rfl⟩ := ρ.surjective i
    obtain ⟨v, rfl⟩ := ρ.surjective j
    have hu := hdepth u
    have hv := hdepth v
    rcases lt_trichotomy u v with huv | rfl | hvu
    · refine ⟨c' ++ [(u, v)], ρ, by simp [hstd, huv], by simpa using hlen, fun k => ?_,
        fun β _ x => ?_⟩
      · simp only [wireDepth_append_singleton, ρ.injective.eq_iff]
        split_ifs
        · omega
        · exact hdepth k
      · simp only [apply_append, apply_cons, apply_nil, happly,
          comparator_comp_of_injective ρ.injective]
    · refine ⟨c', ρ, hstd, by simpa using Nat.le_succ_of_le hlen, fun k => ?_, fun β _ x => ?_⟩
      · exact (hdepth k).trans (wireDepth_le_of_prefix (List.prefix_append ..) _)
      · simp only [apply_append, apply_cons, apply_nil, happly, comparator_self]
    · refine ⟨c' ++ [(v, u)], ρ.trans (Equiv.swap (ρ u) (ρ v)), by simp [hstd, hvu],
        by simpa using hlen, fun k => ?_, fun β _ x => ?_⟩
      · -- Both wires of the comparator get the same depth, so exchanging them is harmless.
        simp only [wireDepth_append_singleton, Equiv.trans_apply]
        rcases eq_or_ne k u with rfl | hku
        · simp only [Equiv.swap_apply_left, or_true, ↓reduceIte]
          omega
        rcases eq_or_ne k v with rfl | hkv
        · simp only [Equiv.swap_apply_right, true_or, ↓reduceIte]
          omega
        · simpa only [Equiv.swap_apply_of_ne_of_ne (ρ.injective.ne hku) (ρ.injective.ne hkv),
            ρ.injective.eq_iff, hku, hkv, or_self, ↓reduceIte] using hdepth k
      · simp only [apply_append, apply_cons, apply_nil, happly,
          comparator_comp_of_injective ρ.injective, comparator_swap (ρ u) (ρ v), Equiv.coe_trans,
          Function.comp_assoc]

/-- **Standard form of a sorting network.** For every network `c` that sorts `Bool`, and so every
linear order, there is a standard network that sorts `Bool`, with at most as many comparators as
`c` and depth at most the depth of `c`. -/
theorem exists_isStandard_sorts (c : ComparatorNetwork n) (h : c.Sorts Bool) :
    ∃ c' : ComparatorNetwork n, c'.IsStandard ∧ c'.Sorts Bool ∧ c'.length ≤ c.length ∧
      c'.depth ≤ c.depth := by
  obtain ⟨c', ρ, hstd, hlen, hdepth, happly⟩ := c.exists_isStandard_apply_eq_comp
  -- On the monotone input `id` both networks return the input, so `ρ` is the identity.
  have hρ : (id : Fin n → Fin n) = ρ := by
    simpa only [hstd.apply_eq_self monotone_id,
      (c.sorts_of_sorts_bool h (Fin n)).apply_eq_self monotone_id, Function.id_comp] using
      happly (Fin n) id
  refine ⟨c', hstd, sorts_iff.2 fun x => ?_, hlen,
    (depth_le_iff _ _).2 fun k => (hdepth k).trans (c.wireDepth_le_depth _)⟩
  rw [happly, ← hρ, Function.comp_id]
  exact sorts_iff.1 h x

/-! ### Examples -/

example : IsStandard ([(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)] : ComparatorNetwork 4) := by
  simp

-- The comparator `(2, 0)` puts the smaller value on the wire `2`.
example : ¬IsStandard ([(2, 0)] : ComparatorNetwork 3) := by
  simp

-- The network `(1, 0), (0, 1)` is not standard; `(0, 1), (0, 1)` is, with the same outputs.
example : ¬IsStandard ([(1, 0), (0, 1)] : ComparatorNetwork 2) := by
  simp

example (x : Fin 2 → β) : apply ([(0, 1), (0, 1)] : ComparatorNetwork 2) x =
    apply ([(1, 0), (0, 1)] : ComparatorNetwork 2) x := by
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> simp [min_comm, max_comm]

-- The comparator `(1, 0)` alone does not sort: it exchanges the values of the input `(0, 1)`.
example : ¬Sorts ([(1, 0)] : ComparatorNetwork 2) Bool := fun h => by
  simpa using congrFun ((sorts_of_sorts_bool _ h (Fin 2)).apply_eq_self monotone_id) 0

-- On one wire the network `(0, 0)` sorts, but the only standard network is empty. So the number of
-- comparators of a standard form can be smaller.
example : Sorts ([(0, 0)] : ComparatorNetwork 1) Bool :=
  sorts_iff.2 fun _ => Subsingleton.monotone _

example (c : ComparatorNetwork 1) (hc : c.IsStandard) : c = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun p hp =>
    (isStandard_iff.1 hc p hp).ne (Subsingleton.elim _ _)

end ComparatorNetwork

end TauCeti
