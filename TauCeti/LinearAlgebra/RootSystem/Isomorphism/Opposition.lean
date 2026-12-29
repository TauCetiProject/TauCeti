/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Isomorphism.Pairing
public import TauCeti.LinearAlgebra.RootSystem.Opposition.Basic

/-!
# Weyl groups and opposition under Cartan-matching root bijections

A bijection `e` between the simple roots of two bases preserving the Cartan matrix extends to the
root-index bijection `RootPairing.Base.indexEquivOfCartanMatrixEq`, which intertwines the simple
reflections and preserves positivity. This file shows that it intertwines the whole Weyl groups,
on root indices, and as a consequence the longest elements and the opposition involutions
`α ↦ -w₀ α`. In particular `e` carries the opposition involution of the first base to that of the
second.

For an equivalence of root pairings over one ring this is `RootPairing.opposition_map`. Here, as for
`RootPairing.Base.indexEquivOfCartanMatrixEq` itself, the coefficient rings may be different
characteristic-zero domains and the roots need not span. This lets the opposition involution of a
root system arising elsewhere, for instance from a Cartan subalgebra of a Lie algebra over a
field, be read off the pinned model of its Dynkin type over `ℤ`.

## Main results

* `RootPairing.Base.exists_indexEquivOfCartanMatrixEq_weylGroupToPerm`: every Weyl-group
  permutation of the first pairing is carried to a Weyl-group permutation of the second.
* `RootPairing.Base.indexEquivOfCartanMatrixEq_weylGroupToPerm_longestElement`: the longest
  elements correspond.
* `RootPairing.Base.indexEquivOfCartanMatrixEq_opposition` and
  `RootPairing.Base.oppositionPerm_apply_of_cartanMatrix_eq`: the opposition involutions
  correspond, on all roots and on the simple roots.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Chapter VI, §1, no. 5 and no. 6,
  Corollary 3 of Proposition 17.
-/

public section

namespace RootPairing.Base

open TauCeti

variable {ι R M N ι₂ R₂ M₂ N₂ : Type*}
  [CommRing R] [IsDomain R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [CommRing R₂] [IsDomain R₂] [CharZero R₂]
  [AddCommGroup M₂] [Module R₂ M₂] [AddCommGroup N₂] [Module R₂ N₂]
  {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic] [P.IsReduced]
  {P₂ : RootPairing ι₂ R₂ M₂ N₂} [Finite ι₂] [P₂.IsCrystallographic] [P₂.IsReduced]
  (b : P.Base) (b₂ : P₂.Base) (e : b.support ≃ b₂.support)
  (he : ∀ i j, b₂.cartanMatrix (e i) (e j) = b.cartanMatrix i j)

/-- **The Cartan-matching root bijection intertwines the Weyl groups.** For every element `w` of
the Weyl group of `P` some element of the Weyl group of `P₂` acts on root indices as the transport
of `w`. -/
theorem exists_indexEquivOfCartanMatrixEq_weylGroupToPerm (w : P.weylGroup) :
    ∃ w₂ : P₂.weylGroup, ∀ j, b.indexEquivOfCartanMatrixEq b₂ e he (P.weylGroupToPerm w j) =
      P₂.weylGroupToPerm w₂ (b.indexEquivOfCartanMatrixEq b₂ e he j) := by
  induction w using RootPairing.weylGroup_induction_on_mul_ofIdx (b := b) with
  | one => exact ⟨1, fun j ↦ by simp⟩
  | mul_ofIdx v i hi _ ih =>
    obtain ⟨v₂, hv₂⟩ := ih
    refine ⟨v₂ * RootPairing.weylGroup.ofIdx P₂ (e ⟨i, hi⟩ : ι₂), fun j ↦ ?_⟩
    have hrefl := indexEquivOfCartanMatrixEq_reflectionPerm b b₂ e he ⟨i, hi⟩ j
    simp only [map_mul, Equiv.Perm.mul_apply, RootPairing.weylGroupToPerm_ofIdx_apply, hv₂,
      hrefl]

/-- **The Cartan-matching root bijection carries the longest element to the longest element**, on
root indices. -/
theorem indexEquivOfCartanMatrixEq_weylGroupToPerm_longestElement (j : ι) :
    b.indexEquivOfCartanMatrixEq b₂ e he (P.weylGroupToPerm (longestElement P b) j) =
      P₂.weylGroupToPerm (longestElement P₂ b₂) (b.indexEquivOfCartanMatrixEq b₂ e he j) := by
  set E := b.indexEquivOfCartanMatrixEq b₂ e he
  obtain ⟨w₂, hw₂⟩ := exists_indexEquivOfCartanMatrixEq_weylGroupToPerm b b₂ e he
    (longestElement P b)
  -- the transported element inverts every positive root, so it is the longest element
  suffices hw : w₂ = longestElement P₂ b₂ by rw [hw₂, hw]
  refine eq_longestElement_of_inversions_eq_posRoots (Set.ext fun k ↦ ?_)
  obtain ⟨j, rfl⟩ := E.surjective k
  have hlong := (mem_inversions P b (longestElement P b) j)
  rw [inversions_longestElement, mem_posRoots] at hlong
  rw [mem_inversions, mem_posRoots, ← hw₂, isPos_indexEquivOfCartanMatrixEq_iff,
    isPos_indexEquivOfCartanMatrixEq_iff, ← hlong]

/-- **The Cartan-matching root bijection intertwines the opposition involutions** of the two
bases. -/
@[simp]
theorem indexEquivOfCartanMatrixEq_opposition (i : ι) :
    b.indexEquivOfCartanMatrixEq b₂ e he (opposition P b i) =
      opposition P₂ b₂ (b.indexEquivOfCartanMatrixEq b₂ e he i) := by
  rw [opposition_def, opposition_def,
    indexEquivOfCartanMatrixEq_reflectionPerm_self,
    indexEquivOfCartanMatrixEq_weylGroupToPerm_longestElement]

include he in
/-- **A Cartan-matrix-preserving bijection of simple roots intertwines the opposition
involutions**: the opposite of the simple root `e i` is the image of the opposite of `i`. -/
theorem oppositionPerm_apply_of_cartanMatrix_eq (i : b.support) :
    oppositionPerm P₂ b₂ (e i) = e (oppositionPerm P b i) := by
  apply Subtype.ext
  rw [coe_oppositionPerm, ← indexEquivOfCartanMatrixEq_apply_support b b₂ e he,
    ← indexEquivOfCartanMatrixEq_apply_support b b₂ e he, coe_oppositionPerm,
    indexEquivOfCartanMatrixEq_opposition]

end RootPairing.Base
