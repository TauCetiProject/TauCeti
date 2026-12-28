/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.ModularLattice
public import TauCeti.Order.Catenary
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Order.Interval.Set.OrdConnected
import TauCeti.Order.KrullDimension

/-!
# Krull dimension of upper modular lattices, and complements adapted to a flag

In an upper modular (semimodular) lattice, and so in every modular lattice, Krull dimension is
additive on intervals: for `a ≤ b ≤ c`, `dim [a, c] = dim [a, b] + dim [b, c]`, finite or not.
Consequently every saturated chain from `a` to `c`, that is every composition series of the interval
`[a, c]`, has length `dim [a, c]`, and an upper modular lattice of finite Krull dimension is
catenary. For the lattice of submodules of a module this is the additivity of length and the
Jordan–Hölder theorem for lengths; the same statements hold for the lattice of subobjects of an
object of an abelian category, which is modular.

In a complemented modular lattice a flag `a ≤ b` has adapted complements: there are `m` and `q`
with `a ⊔ m = b` and `q` complementary to `b`, so that `⊤` is the independent supremum of `a`, `m`
and `q`. For the lattice of subrepresentations of a semisimple representation this is an
invariant splitting `V = A ⊕ M ⊕ Q` with `A ⊕ M = B`.

## Main results

* `Order.krullDim_Icc_eq_krullDim_Icc_add_krullDim_Icc`: in an upper modular lattice,
  `dim [a, c] = dim [a, b] + dim [b, c]` for `a ≤ b ≤ c`.
* `CovBy.krullDim_Icc_left_eq_add_one`, `CovBy.krullDim_Icc_right_eq_add_one`: in an upper modular
  lattice, `dim [m, b] = dim [a, b] + 1` for `m ⋖ a ≤ b`, and `dim [m, y] = dim [m, x] + 1` for
  `m ≤ x ⋖ y`.
* `Order.krullDim_eq_krullDim_Iic_add_krullDim_Ici`: in a bounded upper modular lattice,
  `dim α = dim (Iic a) + dim (Ici a)`. In particular the interval below a coatom, and the interval
  above an atom, have dimension one less than `α` (`Order.krullDim_Iic_add_one_of_isCoatom`,
  `Order.krullDim_Ici_add_one_of_isAtom`).
* `Order.krullDim_Icc_eq_length_of_covBy`: in an upper modular lattice, the interval between the
  endpoints of a saturated chain has Krull dimension the length of the chain; and
  `Order.krullDim_eq_length_of_covBy`: a bounded upper modular lattice with a composition series
  from `⊥` to `⊤` of length `n` has Krull dimension `n`, so that every strict chain has length at
  most `n`.
* `TauCeti.Order.IsCatenary.of_isUpperModularLattice`: an upper modular lattice of finite Krull
  dimension is catenary.
* `TauCeti.exists_sup_eq_and_isCompl_of_le`: in a complemented modular lattice, complements
  `⊤ = a ⊕ m ⊕ q` adapted to a flag `a ≤ b`, with `a ⊔ m = b`.
* `TauCeti.le_sup_inf_sup_of_le_sup`: in a modular lattice, if `c ≤ a ⊔ b`, then `c` lies below its
  projection `(c ⊔ b) ⊓ a` onto `a` along `b`, joined with `b`.

## Implementation notes

The inequality `dim [a, b] + dim [b, c] ≤ dim [a, c]` holds in every preorder
(`Order.krullDim_Icc_add_krullDim_Icc_le`), and settles the case where `[a, b]` has infinite
dimension. Otherwise the lower end of the interval moves from `b` down to `a` through finitely many
covers, and each cover `m ⋖ a` raises the dimension by one: the monotone map `x ↦ a ⊔ x` from
`[m, b]` to `[a, b]` stalls at most once along a strict chain. The statements about saturated chains
then follow from the description of catenary orders by additivity
(`TauCeti.Order.krullDim_Icc_eq_length_of_add`, `TauCeti.Order.isCatenary_iff_krullDim_Icc_add`).

## References

* G. Birkhoff, *Lattice Theory*, 3rd ed., AMS Colloquium Publications 25 (1967), Chapters I
  and II, for modular and semimodular lattices and the Jordan–Dedekind chain condition.
-/

public section

section

open Order

variable {L : Type*} [Lattice L] [IsUpperModularLattice L] {m a b : L}

/-- If `m ⋖ a ≤ b` in an upper modular lattice, then the length of `[m, b]` is the length of
`[a, b]` plus one. Both may be infinite. -/
theorem CovBy.krullDim_Icc_left_eq_add_one (h : m ⋖ a) (hab : a ≤ b) :
    krullDim (Set.Icc m b) = krullDim (Set.Icc a b) + 1 := by
  refine le_antisymm ?_ ?_
  swap
  · rw [add_comm, ← h.krullDim_Icc]
    exact krullDim_Icc_add_krullDim_Icc_le h.le hab
  let f : Set.Icc m b → Set.Icc a b := fun c ↦ ⟨a ⊔ c, le_sup_left, sup_le hab c.property.2⟩
  have hf : Monotone f := fun c d hcd ↦ sup_le_sup_left (Subtype.coe_le_coe.2 hcd) a
  -- If `f` stalls at a step `c < d`, then `d = a ⊔ c`, so `f` stalls only where a chain enters
  -- the elements above `a`.
  have hstall {c d : Set.Icc m b} (hcd : c < d) (hfcd : ¬f c < f d) :
      ¬a ≤ (c : L) ∧ a ≤ (d : L) := by
    have heq : a ⊔ (c : L) = a ⊔ d :=
      congrArg Subtype.val ((hf hcd.le).eq_or_lt.resolve_right hfcd)
    have hcd' : (c : L) < d := Subtype.coe_lt_coe.2 hcd
    have hac : ¬a ≤ (c : L) := fun hac ↦
      hcd'.not_ge (le_sup_right.trans (heq.symm.trans (sup_eq_right.2 hac)).le)
    have hinf : a ⊓ c = m := (h.eq_or_eq (le_inf h.le c.property.1) inf_le_left).resolve_right
      fun he ↦ hac (inf_eq_left.1 he)
    have hcov : (c : L) ⋖ a ⊔ c := covBy_sup_of_inf_covBy_left (hinf.symm ▸ h)
    have hd : (d : L) = a ⊔ c :=
      (hcov.eq_or_eq hcd'.le (heq ▸ le_sup_right)).resolve_left hcd'.ne'
    exact ⟨hac, hd ▸ le_sup_left⟩
  refine krullDim_le_krullDim_add_of_monotone f hf (n := 1) fun p ↦ ?_
  have key {i j : Fin p.length} (hi : ¬f (p i.castSucc) < f (p i.succ))
      (hj : ¬f (p j.castSucc) < f (p j.succ)) : ¬i < j := fun hij ↦
    (hstall (p.strictMono j.castSucc_lt_succ) hj).1 <|
      (hstall (p.strictMono i.castSucc_lt_succ) hi).2.trans <|
        p.strictMono.monotone (Fin.succ_le_castSucc_iff.2 hij)
  have : Subsingleton {i : Fin p.length // ¬f (p i.castSucc) < f (p i.succ)} :=
    ⟨fun i j ↦ Subtype.ext <|
      le_antisymm (not_lt.1 (key j.property i.property)) (not_lt.1 (key i.property j.property))⟩
  exact_mod_cast Finite.card_le_one_iff_subsingleton.2 this

end

namespace Order

variable {α : Type*} [Lattice α] [IsUpperModularLattice α]

/-- **Krull dimension is additive on intervals of an upper modular lattice**: for `a ≤ b ≤ c`,
`dim [a, c] = dim [a, b] + dim [b, c]`. Both sides may be infinite. -/
theorem krullDim_Icc_eq_krullDim_Icc_add_krullDim_Icc {a b c : α} (hab : a ≤ b) (hbc : b ≤ c) :
    krullDim (Set.Icc a c) = krullDim (Set.Icc a b) + krullDim (Set.Icc b c) := by
  have hle := krullDim_Icc_add_krullDim_Icc_le hab hbc
  by_cases htop : krullDim (Set.Icc a b) = ⊤
  · have hbot : krullDim (Set.Icc b c) ≠ ⊥ := krullDim_ne_bot_iff.2 ⟨⟨b, le_rfl, hbc⟩⟩
    rw [htop, WithBot.top_add_of_ne_bot hbot] at hle ⊢
    exact top_le_iff.1 hle
  have : Nonempty (Set.Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  have : FiniteDimensionalOrder (Set.Icc a b) :=
    finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.2 ⟨krullDim_ne_bot_iff.2 this, htop⟩
  have := FiniteDimensionalOrder.wellFoundedLT (α := Set.Icc a b)
  have := FiniteDimensionalOrder.wellFoundedGT (α := Set.Icc a b)
  -- Move the lower end of the interval from `b` down to `a`, one cover at a time.
  suffices ∀ x : Set.Icc a b,
      krullDim (Set.Icc (x : α) c) = krullDim (Set.Icc (x : α) b) + krullDim (Set.Icc b c) from
    this ⟨a, le_rfl, hab⟩
  intro x
  induction x using WellFoundedGT.induction with
  | ind x ih =>
    by_cases hx : IsMax x
    · have hxb : (x : α) = b :=
        x.property.2.antisymm (Subtype.coe_le_coe.2 (hx (b := ⟨b, hab, le_rfl⟩) x.property.2))
      rw [hxb, Set.Icc_self, krullDim_eq_zero_of_unique (α := ({b} : Set α)), zero_add]
    · obtain ⟨y, hxy⟩ := exists_covBy_of_wellFoundedLT hx
      have hxy' : (x : α) ⋖ y := Set.ordConnected_Icc.coe_covBy_coe.2 hxy
      rw [hxy'.krullDim_Icc_left_eq_add_one (y.property.2.trans hbc),
        hxy'.krullDim_Icc_left_eq_add_one y.property.2, ih y hxy.lt, add_right_comm]

/-- **Krull dimension is additive in a bounded upper modular lattice**: `dim α` is the sum of the
Krull dimensions of the intervals below and above any element. -/
theorem krullDim_eq_krullDim_Iic_add_krullDim_Ici [BoundedOrder α] (a : α) :
    krullDim α = krullDim (Set.Iic a) + krullDim (Set.Ici a) := by
  rw [← krullDim_eq_of_orderIso ((Set.orderIsoOfEq _ _ Set.Icc_bot_top).trans OrderIso.Set.univ),
    krullDim_Icc_eq_krullDim_Icc_add_krullDim_Icc (bot_le : ⊥ ≤ a) le_top,
    krullDim_eq_of_orderIso (Set.orderIsoOfEq _ _ (Set.Icc_bot (a := a))),
    krullDim_eq_of_orderIso (Set.orderIsoOfEq _ _ (Set.Icc_top (a := a)))]

/-- The interval below a coatom of a bounded upper modular lattice has Krull dimension one less than
the whole lattice. -/
theorem krullDim_Iic_add_one_of_isCoatom [BoundedOrder α] {a : α} (ha : IsCoatom a) :
    krullDim (Set.Iic a) + 1 = krullDim α := by
  have := Set.isSimpleOrder_Ici_iff_isCoatom.2 ha
  rw [krullDim_eq_krullDim_Iic_add_krullDim_Ici a, krullDim_of_isSimpleOrder (α := Set.Ici a)]

/-- The interval above an atom of a bounded upper modular lattice has Krull dimension one less than
the whole lattice. -/
theorem krullDim_Ici_add_one_of_isAtom [BoundedOrder α] {a : α} (ha : IsAtom a) :
    krullDim (Set.Ici a) + 1 = krullDim α := by
  have := Set.isSimpleOrder_Iic_iff_isAtom.2 ha
  rw [krullDim_eq_krullDim_Iic_add_krullDim_Ici a, krullDim_of_isSimpleOrder (α := Set.Iic a),
    add_comm]

/-- In an upper modular lattice, the interval between the endpoints of a saturated chain, a
composition series of that interval, has Krull dimension the length of the chain. In particular all
saturated chains with the same endpoints have the same length. -/
theorem krullDim_Icc_eq_length_of_covBy (s : RelSeries {(x, y) : α × α | x ⋖ y}) :
    krullDim (Set.Icc s.head s.last) = s.length :=
  TauCeti.Order.krullDim_Icc_eq_length_of_add
    (fun _ _ _ ↦ krullDim_Icc_eq_krullDim_Icc_add_krullDim_Icc) s

/-- A bounded upper modular lattice with a composition series from `⊥` to `⊤` of length `n` has
Krull dimension `n`: every strict chain has length at most `n`. -/
theorem krullDim_eq_length_of_covBy [BoundedOrder α] (s : RelSeries {(x, y) : α × α | x ⋖ y})
    (hhead : s.head = ⊥) (hlast : s.last = ⊤) : krullDim α = s.length := by
  rw [← krullDim_Icc_eq_length_of_covBy, hhead, hlast]
  exact (krullDim_eq_of_orderIso
    ((Set.orderIsoOfEq _ _ Set.Icc_bot_top).trans OrderIso.Set.univ)).symm

end Order

section

open Order

variable {L : Type*} [Lattice L] [IsUpperModularLattice L] {m x y : L}

/-- If `m ≤ x ⋖ y` in an upper modular lattice, then the length of `[m, y]` is the length of
`[m, x]` plus one. Both may be infinite. -/
theorem CovBy.krullDim_Icc_right_eq_add_one (h : x ⋖ y) (hm : m ≤ x) :
    krullDim (Set.Icc m y) = krullDim (Set.Icc m x) + 1 := by
  rw [krullDim_Icc_eq_krullDim_Icc_add_krullDim_Icc hm h.le, h.krullDim_Icc]

end

namespace TauCeti.Order.IsCatenary

open _root_.Order

/-- **An upper modular lattice of finite Krull dimension is catenary**: its intervals have finite
Krull dimension, which is additive on them (`Order.krullDim_Icc_eq_krullDim_Icc_add_krullDim_Icc`).
-/
instance of_isUpperModularLattice {α : Type*} [Lattice α] [IsUpperModularLattice α]
    [FiniteDimensionalOrder α] : IsCatenary α :=
  isCatenary_iff_krullDim_Icc_add.2 ⟨fun a b _ ↦ ne_top_of_le_ne_top
    krullDim_ne_top_of_finiteDimensionalOrder
    (krullDim_le_of_strictMono (fun x : Set.Icc a b ↦ (x : α)) (Subtype.val_strictMono _)),
    fun _ _ _ ↦ krullDim_Icc_eq_krullDim_Icc_add_krullDim_Icc⟩

end TauCeti.Order.IsCatenary

namespace TauCeti

/-- In a modular lattice, if `c ≤ a ⊔ b`, then the projection `(c ⊔ b) ⊓ a` of `c` onto `a` along
`b`, followed by adding `b` back, contains `c`. -/
theorem le_sup_inf_sup_of_le_sup {α : Type*} [Lattice α] [IsModularLattice α] {a b c : α}
    (hc : c ≤ a ⊔ b) : c ≤ (c ⊔ b) ⊓ a ⊔ b := by
  rw [inf_sup_assoc_of_le _ le_sup_right]
  exact le_inf le_sup_left hc

/-- **Complements adapted to a flag.** In a complemented modular lattice, for `a ≤ b` there are
`m` and `q` with `a ⊔ m = b` and `q` complementary to `b`. Then `⊤` is the independent supremum
of `a`, `m` and `q`: each of `a` and `m` is complementary to the supremum of the other two. -/
theorem exists_sup_eq_and_isCompl_of_le {α : Type*} [Lattice α] [BoundedOrder α]
    [IsModularLattice α] [ComplementedLattice α] {a b : α} (h : a ≤ b) :
    ∃ m q : α, a ⊔ m = b ∧ IsCompl b q ∧ IsCompl a (m ⊔ q) ∧ IsCompl m (a ⊔ q) := by
  obtain ⟨m, hm, hm'⟩ := IsModularLattice.exists_disjoint_and_sup_eq h
  obtain ⟨q, hq⟩ := exists_isCompl b
  exact ⟨m, q, hm', hq, hm.isCompl_sup_right_of_isCompl_sup_left (hm' ▸ hq),
    hm.symm.isCompl_sup_right_of_isCompl_sup_left ((sup_comm m a ▸ hm') ▸ hq)⟩

end TauCeti
