/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Atoms
import Mathlib.Order.Minimal
import TauCeti.Order.Atoms.Interval

/-!
# Relative complements in atomistic upper modular lattices

A lattice is *relatively complemented* when for all `a ≤ x ≤ b` there is `y` with `x ⊓ y = a` and
`x ⊔ y = b`, that is, when all its closed intervals are complemented. A finite upper modular
(semimodular) lattice is relatively complemented exactly when it is atomistic: every element is the
join of the atoms below it. The finite atomistic upper modular lattices are the *geometric
lattices*. This file proves the criterion, and that intervals of geometric lattices are geometric.

Finiteness is replaced by what the proofs use. Complements exist under the ascending chain
condition; that relatively complemented lattices are atomistic needs an atom below every nonzero
element, and no semimodularity; and passing to intervals needs no finiteness.

## Main results

* `IsAtom.covBy_sup_iff`: in an upper modular lattice, the join `a ⊔ b` of an atom `a` with `b`
  covers `b` exactly when `a ≰ b`. The dual is `IsCoatom.inf_covBy_iff`.
* `TauCeti.isUpperModularLattice_iff_forall_isAtom_covBy_sup`: for an atomistic lattice, this
  property of the atoms is equivalent to upper modularity.
* `Set.Icc.instIsUpperModularLattice`, `Set.Icc.instIsAtomistic`: closed intervals of an upper
  modular lattice are upper modular, and they are atomistic if the lattice is moreover atomistic
  and has a least element. The dual of the first is `Set.Icc.instIsLowerModularLattice`.
* `Maximal.isCompl_of_isLUB_atoms`: in an upper modular lattice whose greatest element is the join
  of the atoms, an element maximal among those disjoint from `x` is a complement of `x`.
* `TauCeti.complementedLattice_of_isLUB_atoms`: such a lattice is complemented if it satisfies the
  ascending chain condition.
* `TauCeti.exists_inf_eq_and_sup_eq_of_isAtomistic`: relative complements in an atomistic upper
  modular lattice with the ascending chain condition.
* `TauCeti.isAtomistic_of_forall_complementedLattice_Iic`: an atomic lattice whose principal ideals
  are complemented is atomistic. The dual is
  `TauCeti.isCoatomistic_of_forall_complementedLattice_Ici`.
* `TauCeti.isCoatomistic_of_isAtomistic`: a bounded atomistic upper modular lattice with the
  ascending chain condition is coatomistic.
* `TauCeti.relativelyComplemented_iff_isAtomistic`: the criterion.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  §3.3, Proposition 3.3.3.
* C. Defant, AxiomMath, *EnumerativeCombinatorics*, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0,
  <https://github.com/AxiomMath/EnumerativeCombinatorics>. The criterion and the argument with a
  maximal disjoint element are adapted from
  `EnumerativeCombinatorics.isRelativelyComplemented_iff_isAtomistic`, and `IsAtom.covBy_sup_iff`
  is `EnumerativeCombinatorics.covBy_sup_of_isAtom_of_not_le_of_isWeakUpperModularLattice` for upper
  modular lattices, with a direct proof; both are in
  `EnumerativeCombinatorics/Poset/Lattice/Basic.lean`. The upper modularity of intervals is adapted
  from `EnumerativeCombinatorics.isWeakUpperModularLattice_Icc` in
  `EnumerativeCombinatorics/IncidenceAlgebra/SemimodularMoebius.lean`.
-/

public section

variable {α : Type*} [Lattice α]

/-- In an upper modular lattice, the join of an atom `a` with `b` covers `b` exactly when `a` does
not lie below `b`. -/
@[to_dual inf_covBy_iff
/-- In a lower modular lattice, `b` covers its meet with a coatom `a` exactly when `b` does not lie
below `a`. -/]
theorem IsAtom.covBy_sup_iff [OrderBot α] [IsUpperModularLattice α] {a b : α} (ha : IsAtom a) :
    b ⋖ a ⊔ b ↔ ¬a ≤ b := by
  refine ⟨fun h hab ↦ h.ne (sup_eq_right.2 hab).symm, fun h ↦ covBy_sup_of_inf_covBy_left ?_⟩
  rw [(ha.not_le_iff_disjoint.1 h).eq_bot]
  exact ha.bot_covBy

/-- An atomistic lattice is upper modular exactly when the join of an atom `a` with an element `b`
not above `a` always covers `b`. -/
@[to_dual isLowerModularLattice_iff_forall_isCoatom_inf_covBy
/-- A coatomistic lattice is lower modular exactly when every element `b` covers its meet with each
coatom `a` that is not above `b`. -/]
theorem TauCeti.isUpperModularLattice_iff_forall_isAtom_covBy_sup [OrderBot α] [IsAtomistic α] :
    IsUpperModularLattice α ↔ ∀ a b : α, IsAtom a → ¬a ≤ b → b ⋖ a ⊔ b := by
  refine ⟨fun _ _ _ ha ↦ ha.covBy_sup_iff.2, fun h ↦ ⟨fun {x y} hxy ↦ ?_⟩⟩
  -- An atom `a` below `x` but not below `x ⊓ y` generates `x` over `x ⊓ y`.
  obtain ⟨a, ha, hax, hay⟩ : ∃ a, IsAtom a ∧ a ≤ x ∧ ¬a ≤ x ⊓ y := by
    obtain ⟨S, hS, hatom⟩ := isLUB_atoms x
    by_contra! H
    exact hxy.lt.not_ge (hS.2 fun a ha ↦ H a (hatom a ha) (hS.1 ha))
  have hx : a ⊔ x ⊓ y = x := (hxy.eq_or_eq le_sup_right (sup_le hax hxy.le)).resolve_left
    fun h ↦ hay (sup_eq_right.1 h)
  have hxy' : x ⊔ y = a ⊔ y := by
    rw [← hx, sup_assoc, sup_eq_right.2 (inf_le_right : x ⊓ y ≤ y)]
  exact hxy' ▸ h a y ha fun hy ↦ hay (le_inf hax hy)

namespace Set.Icc

variable {a b : α}

/-- The closed intervals of an upper modular lattice are upper modular. -/
@[to_dual /-- The closed intervals of a lower modular lattice are lower modular. -/]
instance instIsUpperModularLattice [IsUpperModularLattice α] : IsUpperModularLattice (Icc a b) where
  covBy_sup_of_inf_covBy {x y} hxy := by
    rw [← OrdConnected.apply_covBy_apply_iff (OrderEmbedding.subtype (· ∈ Icc a b))
      (by rw [OrderEmbedding.coe_subtype, Subtype.range_coe]; exact ordConnected_Icc),
      OrderEmbedding.coe_subtype] at hxy ⊢
    rw [Icc.coe_inf] at hxy
    rw [Icc.coe_sup]
    exact covBy_sup_of_inf_covBy_left hxy

/-- The closed intervals of an atomistic upper modular lattice are atomistic. No finiteness is
needed. -/
instance instIsAtomistic [OrderBot α] [IsUpperModularLattice α] [IsAtomistic α] [Fact (a ≤ b)] :
    IsAtomistic (Icc a b) where
  isLUB_atoms x := by
    refine ⟨{y | IsAtom y ∧ y ≤ x}, ⟨fun y hy ↦ hy.2, fun w hw ↦ ?_⟩, fun y hy ↦ hy.1⟩
    refine Subtype.coe_le_coe.1 (le_iff_atom_le_imp.2 fun p hp hpx ↦ ?_)
    by_cases hpa : p ≤ a
    · exact hpa.trans w.property.1
    · have hx : p ⊔ a ≤ x := sup_le hpx x.property.1
      let q : Icc a b := ⟨p ⊔ a, le_sup_right, hx.trans x.property.2⟩
      have hq : q ≤ w := hw ⟨isAtom_iff.2 (hp.covBy_sup_iff.2 hpa), Subtype.coe_le_coe.1 hx⟩
      exact le_sup_left.trans (Subtype.coe_le_coe.2 hq)

end Set.Icc

/-- In an upper modular lattice whose greatest element is the join of the atoms, for instance in a
bounded atomistic one, an element maximal among those disjoint from `x` is a complement of `x`. -/
theorem Maximal.isCompl_of_isLUB_atoms [BoundedOrder α] [IsUpperModularLattice α] {x y : α}
    (hy : Maximal (Disjoint x) y) (h : IsLUB {p : α | IsAtom p} ⊤) : IsCompl x y := by
  refine ⟨hy.prop, codisjoint_iff_le_sup.2 ((isLUB_le_iff h).2 fun p hp ↦ ?_)⟩
  by_contra hpxy
  have hpy : ¬p ≤ y := fun h ↦ hpxy (h.trans le_sup_right)
  -- `p ⊔ y` covers `y` and does not lie below `x ⊔ y`, so it meets `x ⊔ y` in `y`.
  have hinf : (x ⊔ y) ⊓ (p ⊔ y) = y :=
    (hp.covBy_sup_iff.2 hpy).eq_or_eq (le_inf le_sup_right le_sup_right) inf_le_right
      |>.resolve_right fun h ↦ hpxy (le_sup_left.trans (inf_eq_right.1 h))
  -- Hence `p ⊔ y` is still disjoint from `x`, against the maximality of `y`.
  have hdisj : Disjoint x (p ⊔ y) := disjoint_iff_inf_le.2 <|
    (le_inf inf_le_left ((inf_le_inf_right _ le_sup_left).trans hinf.le)).trans hy.prop.le_bot
  exact hpy (le_sup_left.trans (hy.le_of_ge hdisj le_sup_right))

namespace TauCeti

/-- An upper modular lattice with the ascending chain condition whose greatest element is the join
of the atoms is complemented. -/
theorem complementedLattice_of_isLUB_atoms [BoundedOrder α] [IsUpperModularLattice α]
    [WellFoundedGT α] (h : IsLUB {p : α | IsAtom p} ⊤) : ComplementedLattice α where
  exists_isCompl x :=
    have ⟨y, hy⟩ := exists_maximal_of_wellFoundedGT (Disjoint x) ⟨⊥, disjoint_bot_right⟩
    ⟨y, hy.isCompl_of_isLUB_atoms h⟩

/-- An atomistic upper modular lattice with the ascending chain condition is relatively
complemented. In particular, every geometric lattice is relatively complemented. -/
theorem exists_inf_eq_and_sup_eq_of_isAtomistic [OrderBot α] [IsUpperModularLattice α]
    [IsAtomistic α] [WellFoundedGT α] {a x b : α} (hax : a ≤ x) (hxb : x ≤ b) :
    ∃ y, x ⊓ y = a ∧ x ⊔ y = b := by
  have : Fact (a ≤ b) := ⟨hax.trans hxb⟩
  have : ComplementedLattice (Set.Icc a b) := complementedLattice_of_isLUB_atoms isLUB_atoms_top
  obtain ⟨y, hy⟩ := exists_isCompl (⟨x, hax, hxb⟩ : Set.Icc a b)
  exact ⟨y, Set.Icc.isCompl_iff.1 hy⟩

/-- An atomic lattice whose principal ideals are complemented is atomistic. -/
@[to_dual
/-- A coatomic lattice whose principal filters are complemented is coatomistic. -/]
theorem isAtomistic_of_forall_complementedLattice_Iic [OrderBot α] [IsAtomic α]
    (h : ∀ b : α, ComplementedLattice (Set.Iic b)) : IsAtomistic α where
  isLUB_atoms x := by
    refine ⟨{p | IsAtom p ∧ p ≤ x}, ⟨fun p hp ↦ hp.2, fun w hw ↦ ?_⟩, fun p hp ↦ hp.1⟩
    -- A complement `y` of `x ⊓ w` in `[⊥, x]` has no atom below it, so it is `⊥`.
    obtain ⟨y, hyx, hinf, hsup⟩ := Set.Iic.complementedLattice_iff.1 (h x) (x ⊓ w) inf_le_left
    obtain rfl | ⟨p, hp, hpy⟩ := eq_bot_or_exists_atom_le y
    · rwa [sup_bot_eq, inf_eq_left] at hsup
    · have hpx := hpy.trans hyx
      exact absurd (le_bot_iff.1 (hinf ▸ le_inf (le_inf hpx (hw ⟨hp, hpx⟩)) hpy)) hp.ne_bot

/-- A bounded atomistic upper modular lattice with the ascending chain condition is coatomistic. In
particular, every geometric lattice is coatomistic. -/
theorem isCoatomistic_of_isAtomistic [BoundedOrder α] [IsUpperModularLattice α] [IsAtomistic α]
    [WellFoundedGT α] : IsCoatomistic α :=
  isCoatomistic_of_forall_complementedLattice_Ici fun _ ↦
    Set.Ici.complementedLattice_iff.2 fun x hx ↦ by
      obtain ⟨y, rfl, hy⟩ := exists_inf_eq_and_sup_eq_of_isAtomistic hx (le_top : x ≤ ⊤)
      exact ⟨y, inf_le_right, hy, rfl⟩

/-- An upper modular lattice that is atomic and satisfies the ascending chain condition is
relatively complemented exactly when it is atomistic. Every finite lattice with a least element is
atomic and satisfies the chain condition. -/
theorem relativelyComplemented_iff_isAtomistic [OrderBot α] [IsUpperModularLattice α] [IsAtomic α]
    [WellFoundedGT α] :
    (∀ a x b : α, a ≤ x → x ≤ b → ∃ y, a ≤ y ∧ y ≤ b ∧ x ⊓ y = a ∧ x ⊔ y = b) ↔
      IsAtomistic α := by
  refine ⟨fun h ↦ isAtomistic_of_forall_complementedLattice_Iic fun b ↦
    Set.Iic.complementedLattice_iff.2 fun x hx ↦ ?_, fun _ a x b hax hxb ↦ ?_⟩
  · obtain ⟨y, -, hy⟩ := h ⊥ x b bot_le hx
    exact ⟨y, hy⟩
  · obtain ⟨y, rfl, rfl⟩ := exists_inf_eq_and_sup_eq_of_isAtomistic hax hxb
    exact ⟨y, inf_le_right, le_sup_right, rfl, rfl⟩

end TauCeti
