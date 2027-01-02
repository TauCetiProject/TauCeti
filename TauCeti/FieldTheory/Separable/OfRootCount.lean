/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable

/-!
# A polynomial that attains its degree in distinct roots is separable

A polynomial has at most `natDegree p` roots counted with multiplicity, and at most that many
distinct ones. If a nonzero polynomial has at least that many *distinct* roots then both bounds
are equalities: it splits, and none of its roots repeats — which is separability.

No closure assumption is needed: the root count already forces `p` to split; assuming an
algebraically closed field would only be a way of guaranteeing the hypothesis, not of using it.

Mathlib has the corresponding equivalence as `Polynomial.card_rootSet_eq_natDegree_iff_of_splits`,
phrased with `rootSet` over an extension and with splitting and equality as hypotheses. A counting
argument supplies none of those: it supplies a lower bound on the number of roots in the field
itself. This is that form, and it is the shape every root-counting proof of separability ends in.

The same bound can be read on the root set in any commutative domain `F`-algebra, without assuming
that the algebra is a field or that the polynomial splits.

## Main results

* `Polynomial.separable_of_natDegree_le_card_roots`
* `Polynomial.separable_of_natDegree_le_card_rootSet`
* `Polynomial.splits_map_of_natDegree_le_card_rootSet`: under the same bound on the root set in a
  commutative domain algebra over any commutative ring, the polynomial splits there.
-/

public section

namespace Polynomial

open Finset

/-- **A nonzero polynomial with at least as many distinct roots as its degree is separable.** The
hypothesis is a lower bound because that is what a counting argument gives; the reverse inequality
always holds, and the two together force `p` to split with distinct roots. -/
theorem separable_of_natDegree_le_card_roots {F : Type*} [Field F] [DecidableEq F]
    {p : F[X]} (hp : p ≠ 0) (h : p.natDegree ≤ #p.roots.toFinset) : p.Separable := by
  -- The chain `p.natDegree ≤ #p.roots.toFinset ≤ p.roots.card ≤ p.natDegree` forces both
  -- `p.roots.card = p.natDegree` (splitting) and `#p.roots.toFinset = p.roots.card` (`Nodup`).
  have hle₁ : #p.roots.toFinset ≤ p.roots.card := Multiset.toFinset_card_le p.roots
  have hle₂ : p.roots.card ≤ p.natDegree := card_roots' p
  exact (nodup_roots_iff_of_splits hp (splits_iff_card_roots.mpr (by omega))).mp
    (Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega))

/-- A nonzero polynomial over a field with at least its degree in distinct roots in a commutative
domain algebra is separable. No separate splitting or monicity hypothesis is needed. -/
theorem separable_of_natDegree_le_card_rootSet {F E : Type*} [Field F] [CommRing E] [IsDomain E]
    [Algebra F E] {p : F[X]} (hp : p ≠ 0) (h : p.natDegree ≤ Fintype.card (p.rootSet E)) :
    p.Separable := by
  classical
  let i : E →+* FractionRing E := algebraMap E (FractionRing E)
  let j : F →+* FractionRing E := i.comp (algebraMap F E)
  have hi : Function.Injective i := IsFractionRing.injective E (FractionRing E)
  have hsub : (p.aroots E).toFinset.image i ⊆ (p.map j).roots.toFinset := by
    rw [← Multiset.toFinset_map, aroots_def, Multiset.toFinset_subset, ← Polynomial.map_map]
    exact Multiset.subset_of_le (map_roots_le_of_injective _ hi)
  have hcard : (p.map j).natDegree ≤ #(p.map j).roots.toFinset := by
    rw [natDegree_map]
    calc p.natDegree ≤ Fintype.card (p.rootSet E) := h
      _ = #(p.aroots E).toFinset := by simp [rootSet_def]
      _ = #((p.aroots E).toFinset.image i) := (Finset.card_image_of_injective _ hi).symm
      _ ≤ #(p.map j).roots.toFinset := Finset.card_le_card hsub
  exact (separable_map j).mp (separable_of_natDegree_le_card_roots (map_ne_zero hp) hcard)

/-- A polynomial over a commutative ring splits in a commutative domain algebra that contains at
least as many distinct roots of it as its degree. -/
theorem splits_map_of_natDegree_le_card_rootSet {F E : Type*} [CommRing F] [CommRing E] [IsDomain E]
    [Algebra F E] {p : F[X]} (h : p.natDegree ≤ Fintype.card (p.rootSet E)) :
    (p.map (algebraMap F E)).Splits := by
  classical
  refine splits_iff_card_roots.2 ((card_roots' _).antisymm (natDegree_map_le.trans ?_))
  calc p.natDegree ≤ Fintype.card (p.rootSet E) := h
    _ = #(p.aroots E).toFinset := by simp [rootSet_def]
    _ ≤ (p.map (algebraMap F E)).roots.card := Multiset.toFinset_card_le _

end Polynomial

end
