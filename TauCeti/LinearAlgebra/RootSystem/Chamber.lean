/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import TauCeti.LinearAlgebra.RootSystem.Positive
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Group
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.LinearAlgebra.RootSystem.Base.SimplePairing
import TauCeti.LinearAlgebra.RootSystem.Dominance
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Positive.Reduction
import TauCeti.LinearAlgebra.RootSystem.Reduced

/-!
# The dominant chamber of a base

Over a linearly ordered coefficient ring the simple coroots of a base cut the weight space into
sign-pattern cones, the Weyl chambers. This file introduces the dominant one, both closed and
open, and proves that it meets every Weyl orbit: every weight can be moved into the closed
dominant chamber by some element of the Weyl group. Equivalently, the Weyl translates of the
closed dominant chamber cover the whole weight space.

The two chambers are defined by the signs of the *simple* coroot functionals. Since the coroot of
a positive root is a nonnegative integer combination of the simple coroots, the same sign
conditions in fact hold for all of the positive roots at once, and the file ends by recording that
description of both chambers.

The proof is the classical maximization argument. The Weyl group of a finite root system is
finite, so the sum of the coroot functionals indexed by the positive roots, evaluated along an
orbit, attains a maximum. A simple reflection `sᵢ` permutes the positive roots other than `αᵢ`
and sends `αᵢ` to `-αᵢ`, so applying `sᵢ` changes that sum by `-2⟨αᵢ^∨, x⟩`; maximality
therefore forces `⟨αᵢ^∨, x⟩ ≥ 0` for every simple root, which is dominance.

The weights lying on none of the walls are the **regular** ones. Regularity is defined here too,
since it is the condition separating the two chambers: a dominant weight is strictly dominant
exactly when it is regular. It is stated with no order on the coefficient ring, and is manifestly
Weyl-invariant.

## Main definitions

* `RootPairing.IsRegularWeight` is regularity of a weight: no coroot functional vanishes on it.
* `RootPairing.dominantChamber` is the closed dominant chamber of a base.
* `RootPairing.openDominantChamber` is its open counterpart.
* `RootPairing.leviDominantChamber` is the cone of weights dominant for the Levi subgroup of a set
  of simple roots, cut out by their coroots alone.
* `RootPairing.posCorootSum` is the sum of the positive coroot functionals evaluated at a weight.

## Main results

* `RootPairing.isRegularWeight_smul` and `RootPairing.isRegularWeight_neg`: regularity is
  invariant under the Weyl group and under negation.
* `RootPairing.IsRegularWeight.ne_zero`: if there is a root, a regular weight is nonzero.
* `RootPairing.isRegularWeight_iff_forall_posRoots`: regularity can be checked on the positive
  roots of a base.
* `RootPairing.smul_dominantChamber` and `RootPairing.smul_openDominantChamber`: an automorphism
  of the root pairing carries both chambers of a base to those of the transported base.
* `RootPairing.Equiv.weightEquiv_mem_dominantChamber_map_iff` and
  `RootPairing.Equiv.weightEquiv_mem_openDominantChamber_map_iff`: an equivalence of root pairings
  matches both chambers of a base with those of the transported base.
* `RootPairing.add_reflection_mem_dominantChamber`: the sum of a dominant weight and its image under
  a simple reflection is dominant.
* `RootPairing.coroot'_le_coroot'_apply_of_mem_dominantChamber`: a linear map preserving dominance
  and carrying a simple root to a root with positive coroot does not decrease the corresponding
  coroot on dominant weights.
* `RootPairing.convex_dominantChamber`: the closed dominant chamber is convex.
* `RootPairing.mem_openDominantChamber_of_isRegularWeight` and
  `RootPairing.isRegularWeight_of_mem_openDominantChamber`: strict dominance is equivalent to
  regular dominance.
* `RootPairing.Base.exists_coroot'_pos_of_mem_dominantChamber`: a dominant weight that some coroot
  does not kill is positive on some simple coroot.
* `RootPairing.coroot'_add_height_flip_pos_iff_of_mem_dominantChamber` and
  `RootPairing.coroot'_add_height_flip_neg_iff_of_mem_dominantChamber`: over a partially ordered
  domain, for dominant `x` the sign of `⟨x, β^∨⟩ + ht(β^∨)` is the sign of the root `β`, even
  when `ρ` does not exist in the weight lattice.
* `RootPairing.posCorootSum_reflection`: a simple reflection shifts `posCorootSum` by minus twice
  its simple coroot functional.
* `RootPairing.exists_mem_dominantChamber_of_finite_weylGroup` and
  `RootPairing.exists_mem_dominantChamber`: every weight is Weyl-conjugate into the closed dominant
  chamber.
* `RootPairing.iff_exists_weylGroup_smul_eq_of_forall_mem_dominantChamber`: a nonempty
  Weyl-invariant set of weights with at most one dominant element is a single Weyl orbit.
* `RootPairing.iUnion_smul_dominantChamber_eq_univ`: the Weyl translates of the closed dominant
  chamber cover the weight space.
* `RootPairing.ofIdx_smul_notMem_dominantChamber` and
  `RootPairing.ofIdx_smul_ne_of_mem_openDominantChamber`: a simple reflection moves every point
  of the open dominant chamber, and moves it out of the closed chamber.
* `RootPairing.mem_dominantChamber_of_forall_toLinearMap_smul_apply_le`: a weight that maximizes,
  over its Weyl orbit, the pairing with a coweight positive on the simple roots is dominant.
* `RootPairing.mem_dominantChamber_of_forall_exists_natCast`: a weight with natural number values on
  the simple coroots is dominant.
* `RootPairing.toLinearMap_sum_smul_coroot_nonpos` and
  `RootPairing.toLinearMap_sum_smul_coroot_nonneg_iff`: an antidominant weight, one whose negative
  is dominant, is nonpositive on every combination of the simple coroots with nonnegative
  coefficients, and against one with strictly positive coefficients it is nonnegative exactly
  when every simple coroot kills it.
* `RootPairing.mem_dominantChamber_iff_forall_mem_posRoots` and
  `RootPairing.mem_openDominantChamber_iff_forall_mem_posRoots`: both chambers are cut out by
  all of the positive coroot functionals, not just the simple ones.
* `RootPairing.exists_pos_coroot'_eq_of_mem_posRoots`,
  `RootPairing.exists_neg_coroot'_eq_of_mem_negRoots`, `RootPairing.exists_ne_zero_coroot'_eq`
  and `RootPairing.isRegularWeight_of_forall_exists_pos_coroot'_eq`: over a coefficient ring that
  need not be ordered, if every simple coroot takes a value `φ t` with `0 < t` on a weight, for an
  additive map `φ` from an ordered group `S`, then every positive, negative or arbitrary coroot
  takes a value `φ t` there with `t` positive, negative or nonzero in `S` respectively, and the
  weight is regular when `φ` is injective.
* `RootPairing.root'_pos_of_isPos` and `RootPairing.root'_neg_of_not_isPos`: on the coweight
  space, where the simple roots are positive, so are the positive roots, and the negative roots
  are negative.
* `RootPairing.Base.root'_pos_of_isPos_of_ne`: where one simple root is nonnegative and the others
  are positive, every other positive root of a reduced pairing is positive.
* `RootPairing.Base.exists_forall_root'_eq`: over a field the simple roots take arbitrary
  prescribed values at some point of the coweight space.

## Implementation notes

The chamber definitions use a preorder on the coefficient ring. Each closure lemma assumes
only the monotonicity of addition or multiplication it needs. Reflection sign changes and
nonnegative coroot expansions use only ordered addition; strict positivity of the expansions
also uses a partial order. The criterion that a weight maximizing the pairing with a coweight
positive on the simple roots is dominant also cancels a positive factor (`MulPosReflectLE`). The
orbit-maximization argument needs a linear order compatible with addition on an integral domain,
which is then of characteristic zero, but no compatibility of the order with multiplication.

The maximization argument is proved as `exists_mem_dominantChamber_of_finite_weylGroup`, which
does not require the roots to span: it assumes `Finite P.weylGroup` directly, together with
`Finite ι`, `P.IsCrystallographic` and `P.IsReduced` for the positive-root permutation step.
The theorem `exists_mem_dominantChamber` is the root-system case,
where that finiteness comes from `RootPairing.finite_weylGroup`.

Regularity quantifies over *all* root indices, not just the positive ones. The two are equivalent,
since the coroot functional of a negated root is the negative of the original, and quantifying
over everything keeps the predicate manifestly Weyl-invariant, which is what the chamber arguments
downstream use.

In the `PosRoots` section the unshifted lemmas assume `P.flip.IsReduced`
alongside `P.IsReduced`. Mathlib's `RootPairing.instFlipIsReduced` supplies the former whenever
`N` is torsion free, which is automatic over a field. The sign lemmas for
`⟨x, β^∨⟩ + ht(β^∨)` assume neither instance, since the base supplies both.

## References

The argument is the one in J. E. Humphreys, *Introduction to Lie Algebras and Representation
Theory*, GTM 9, Ch. III, §10.3.
-/

public section

namespace RootPairing

open Pointwise Set TauCeti

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

/-! ### Regular weights -/

/-- A weight is **regular** when no coroot functional vanishes on it, that is, when it lies on none
of the walls `ker αᵢ^∨`. -/
def IsRegularWeight (x : M) : Prop := ∀ i, P.coroot' i x ≠ 0

/-- The defining condition of `RootPairing.IsRegularWeight`, as an `Iff`: this introduces and
eliminates the predicate without unfolding it outside this file.

Not a `simp` lemma: unfolding the predicate would take `RootPairing.isRegularWeight_smul` out of
simp-normal form, and would dissolve `IsRegularWeight` out of the goals its own API is stated
about. Use it explicitly, as `rw [isRegularWeight_iff]` or `simp [isRegularWeight_iff]`. -/
lemma isRegularWeight_iff (x : M) : IsRegularWeight P x ↔ ∀ i, P.coroot' i x ≠ 0 := Iff.rfl

variable {P} in
/-- A regular weight is nonzero as soon as there is a root: every coroot functional vanishes at
zero. -/
lemma IsRegularWeight.ne_zero [Nonempty ι] {x : M} (hx : IsRegularWeight P x) : x ≠ 0 :=
  fun h ↦ hx (Classical.arbitrary ι) (by rw [h, map_zero])

/-- **Regularity is a Weyl-invariant condition on weights.** A Weyl-group element matches the
coroot functional of a root with that of its image, so it can neither create nor destroy a
zero. -/
@[simp]
lemma isRegularWeight_smul (w : P.weylGroup) (x : M) :
    IsRegularWeight P (w • x) ↔ IsRegularWeight P x := by
  simpa only [isRegularWeight_iff, _root_.Equiv.symm_symm, coroot'_weylGroupToPerm_smul] using
    (P.weylGroupToPerm w).symm.forall_congr_left
      (p := fun i ↦ P.coroot' i (w • x) ≠ 0)

/-- **Regularity is invariant under negation**: the coroot functionals are linear. -/
@[simp]
lemma isRegularWeight_neg (x : M) : IsRegularWeight P (-x) ↔ IsRegularWeight P x := by
  simp only [isRegularWeight_iff, map_neg, neg_ne_zero]

/-- **Regularity can be checked on the positive roots**: the coroot functional of the negative of a
root is the negative of its coroot functional, and every root is positive or negative. -/
lemma isRegularWeight_iff_forall_posRoots [CharZero R] (b : P.Base) (x : M) :
    IsRegularWeight P x ↔ ∀ i ∈ posRoots P b, P.coroot' i x ≠ 0 := by
  refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  rcases mem_posRoots_or_mem_negRoots P b i with hi | hi
  · exact h i hi
  · simpa using h _ ((reflectionPerm_self_mem_posRoots_iff_mem_negRoots P b i).2 hi)

/-! ### The dominant chamber -/

variable (b : P.Base)

/-- Vanishing of every simple coroot functional `P.coroot' i` on `x` is equivalent to vanishing of
the pairing `P.toLinearMap x (P.coroot i)` on `b.support`. -/
lemma forall_mem_support_coroot'_eq_zero_iff_forall_toLinearMap_coroot_eq_zero (x : M) :
    (∀ i ∈ b.support, P.coroot' i x = 0) ↔ ∀ i : b.support, P.toLinearMap x (P.coroot i) = 0 :=
  ⟨fun h i ↦ (P.toLinearMap.flip_apply _ _).symm.trans (h i.val i.property),
    fun h i hi ↦ (P.toLinearMap.flip_apply _ _).trans (h ⟨i, hi⟩)⟩

section Preorder

variable [Preorder R]

/-- The closed dominant chamber of a base: the weights on which every simple coroot is
nonnegative. -/
def dominantChamber : Set M := {x | ∀ i ∈ b.support, 0 ≤ P.coroot' i x}

/-! #### Weights dominant for a Levi subgroup -/

section Levi

variable (J : Set b.support)

/-- The cone of weights **dominant for the Levi subgroup** of the standard parabolic subgroup of a
set `J` of simple roots: the weights on which every simple coroot of `J` is nonnegative. -/
def leviDominantChamber : Set M := {x | ∀ j ∈ J, 0 ≤ P.coroot' j x}

variable {P b J} in
/-- Membership in the cone of weights dominant for the Levi subgroup. -/
@[simp]
theorem mem_leviDominantChamber {x : M} :
    x ∈ P.leviDominantChamber b J ↔ ∀ j ∈ J, 0 ≤ P.coroot' j x :=
  Iff.rfl

/-- A dominant weight is dominant for every Levi subgroup. -/
theorem dominantChamber_subset_leviDominantChamber :
    dominantChamber P b ⊆ P.leviDominantChamber b J :=
  fun _ hx j _ ↦ hx j j.property

/-- **The torus**: for the empty set of simple roots every weight is dominant for the Levi
subgroup. -/
@[simp]
theorem leviDominantChamber_empty : P.leviDominantChamber b ∅ = univ :=
  eq_univ_of_forall fun _ _ h ↦ (notMem_empty _ h).elim

/-- **The whole group**: for the set of all simple roots, dominance for the Levi subgroup is
dominance. -/
@[simp]
theorem leviDominantChamber_univ : P.leviDominantChamber b univ = dominantChamber P b :=
  ext fun _ ↦ ⟨fun hx i hi ↦ hx ⟨i, hi⟩ (mem_univ _), fun hx j _ ↦ hx j j.property⟩

end Levi

/-- The open dominant chamber of a base: the weights on which every simple coroot is positive. -/
def openDominantChamber : Set M := {x | ∀ i ∈ b.support, 0 < P.coroot' i x}

/-- Membership in the closed dominant chamber. -/
@[simp]
lemma mem_dominantChamber (x : M) :
    x ∈ dominantChamber P b ↔ ∀ i ∈ b.support, 0 ≤ P.coroot' i x := Iff.rfl

/-- A coweight is dominant if and only if it is nonnegative on the simple roots. -/
lemma mem_dominantChamber_flip_iff (y : N) :
    y ∈ dominantChamber P.flip b.flip ↔ ∀ i ∈ b.support, 0 ≤ P.root' i y := by
  simp only [mem_dominantChamber, Base.flip_support, coroot', root', flip_toLinearMap,
    LinearMap.flip_flip, flip_coroot]

/-- Membership in the closed dominant chamber, with the simple roots indexed through an
equivalence `e : κ ≃ b.support`, such as a fixed numbering of the nodes of the Dynkin diagram. -/
lemma mem_dominantChamber_iff_forall_equiv {κ : Type*} (e : κ ≃ b.support) (x : M) :
    x ∈ dominantChamber P b ↔ ∀ k, 0 ≤ P.coroot' (e k) x :=
  (Subtype.forall (q := fun i : b.support ↦ 0 ≤ P.coroot' i x)).symm.trans
    e.forall_congr_right.symm

/-- Membership in the open dominant chamber. -/
@[simp]
lemma mem_openDominantChamber (x : M) :
    x ∈ openDominantChamber P b ↔ ∀ i ∈ b.support, 0 < P.coroot' i x := Iff.rfl

section Transport

variable {P} {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  {Q : RootPairing ι₂ R M₂ N₂} (e : P.Equiv Q) {x : M}

/-- **An equivalence of root pairings matches the closed dominant chambers of a base and of the
transported base.** -/
@[simp↓]
theorem Equiv.weightEquiv_mem_dominantChamber_map_iff :
    e.weightEquiv x ∈ dominantChamber Q (b.map e) ↔ x ∈ dominantChamber P b := by
  classical
  simp only [mem_dominantChamber, Base.support_map_eq, Finset.forall_mem_image,
    Equiv.coroot'_weightEquiv]

/-- **An equivalence of root pairings matches the open dominant chambers of a base and of the
transported base.** -/
@[simp↓]
theorem Equiv.weightEquiv_mem_openDominantChamber_map_iff :
    e.weightEquiv x ∈ openDominantChamber Q (b.map e) ↔ x ∈ openDominantChamber P b := by
  classical
  simp only [mem_openDominantChamber, Base.support_map_eq, Finset.forall_mem_image,
    Equiv.coroot'_weightEquiv]

end Transport

/-- **An automorphism carries the closed dominant chamber of a base to that of the transported
base.** -/
theorem smul_dominantChamber (g : P.Aut) :
    g • dominantChamber P b = dominantChamber P (b.map g) := by
  ext x
  obtain ⟨x, rfl⟩ : ∃ y, g • y = x := MulAction.surjective g x
  rw [smul_mem_smul_set_iff, ← Equiv.weightHom_apply_eq_smul, Equiv.weightHom_apply,
    Equiv.weightEquiv_mem_dominantChamber_map_iff]

/-- **An automorphism carries the open dominant chamber of a base to that of the transported
base.** -/
theorem smul_openDominantChamber (g : P.Aut) :
    g • openDominantChamber P b = openDominantChamber P (b.map g) := by
  ext x
  obtain ⟨x, rfl⟩ : ∃ y, g • y = x := MulAction.surjective g x
  rw [smul_mem_smul_set_iff, ← Equiv.weightHom_apply_eq_smul, Equiv.weightHom_apply,
    Equiv.weightEquiv_mem_openDominantChamber_map_iff]

/-- The open dominant chamber is contained in the closed one. -/
lemma openDominantChamber_subset_dominantChamber :
    openDominantChamber P b ⊆ dominantChamber P b :=
  fun _ hx i hi ↦ (hx i hi).le

/-- The origin is dominant. -/
lemma zero_mem_dominantChamber : (0 : M) ∈ dominantChamber P b := by
  simp

/-- The closed dominant chamber is closed under addition. -/
lemma add_mem_dominantChamber [IsOrderedAddMonoid R] {x y : M} (hx : x ∈ dominantChamber P b)
    (hy : y ∈ dominantChamber P b) : x + y ∈ dominantChamber P b :=
  fun i hi ↦ by simpa using add_nonneg (hx i hi) (hy i hi)

/-- A weight killed by every simple coroot lies in the closed dominant chamber. -/
lemma mem_dominantChamber_of_forall_coroot'_eq_zero {x : M}
    (hx : ∀ i ∈ b.support, P.coroot' i x = 0) :
    x ∈ dominantChamber P b :=
  (mem_dominantChamber P b x).mpr fun i hi ↦ (hx i hi).ge

/-- Adding a weight killed by every simple coroot preserves and reflects membership in the closed
dominant chamber. -/
lemma add_mem_dominantChamber_iff_of_forall_coroot'_eq_zero {x y : M}
    (hy : ∀ i ∈ b.support, P.coroot' i y = 0) :
    x + y ∈ dominantChamber P b ↔ x ∈ dominantChamber P b :=
  forall₂_congr fun i hi ↦ by simp only [map_add, hy i hi, add_zero]

/-- Translating a dominant weight by a weight killed by every simple coroot pairing preserves
dominance. -/
lemma add_mem_dominantChamber_of_forall_toLinearMap_coroot_eq_zero {x y : M}
    (hx : x ∈ dominantChamber P b) (hy : ∀ i : b.support, P.toLinearMap y (P.coroot i) = 0) :
    x + y ∈ dominantChamber P b :=
  (P.add_mem_dominantChamber_iff_of_forall_coroot'_eq_zero b
    ((P.forall_mem_support_coroot'_eq_zero_iff_forall_toLinearMap_coroot_eq_zero b y).mpr
      hy)).mpr hx

/-- The closed dominant chamber is closed under nonnegative scaling. -/
lemma smul_mem_dominantChamber [PosMulMono R] {t : R} (ht : 0 ≤ t) {x : M}
    (hx : x ∈ dominantChamber P b) :
    t • x ∈ dominantChamber P b :=
  fun i hi ↦ by simpa using mul_nonneg ht (hx i hi)

/-- The closed dominant chamber is closed under natural-number scaling. -/
lemma nsmul_mem_dominantChamber [IsOrderedAddMonoid R] (n : ℕ) {x : M}
    (hx : x ∈ dominantChamber P b) :
    n • x ∈ dominantChamber P b :=
  fun i hi ↦ by simpa using nsmul_nonneg (hx i hi) n

variable {P b} in
/-- Every simple coroot is nonpositive on an antidominant weight, one whose negative is
dominant. -/
lemma coroot'_nonpos_of_neg_mem_dominantChamber [IsOrderedAddMonoid R] {x : M}
    (hx : -x ∈ dominantChamber P b) {i : ι} (hi : i ∈ b.support) : P.coroot' i x ≤ 0 := by
  simpa using (mem_dominantChamber P b _).mp hx i hi

/-- The open dominant chamber is closed under addition. -/
lemma add_mem_openDominantChamber [AddLeftStrictMono R] {x y : M} (hx : x ∈ openDominantChamber P b)
    (hy : y ∈ openDominantChamber P b) : x + y ∈ openDominantChamber P b :=
  fun i hi ↦ by simpa using add_pos (hx i hi) (hy i hi)

/-- The open dominant chamber is closed under positive scaling. -/
lemma smul_mem_openDominantChamber [PosMulStrictMono R] {t : R} (ht : 0 < t) {x : M}
    (hx : x ∈ openDominantChamber P b) : t • x ∈ openDominantChamber P b :=
  fun i hi ↦ by simpa using mul_pos ht (hx i hi)

end Preorder

/-- **The closed dominant chamber is convex.** -/
theorem convex_dominantChamber [PartialOrder R] [IsOrderedAddMonoid R] [PosMulMono R] :
    Convex R (dominantChamber P b) :=
  fun _ hx _ hy _ _ hs ht _ ↦ add_mem_dominantChamber P b (smul_mem_dominantChamber P b hs hx)
    (smul_mem_dominantChamber P b ht hy)

section PartialOrder

variable [PartialOrder R]

/-- A dominant weight is strictly dominant as soon as it is regular: nonnegativity that is never
an equality is positivity. -/
lemma mem_openDominantChamber_of_isRegularWeight {x : M} (hx : x ∈ dominantChamber P b)
    (hreg : IsRegularWeight P x) : x ∈ openDominantChamber P b :=
  (mem_openDominantChamber P b x).mpr fun i hi ↦
    lt_of_le_of_ne ((mem_dominantChamber P b x).mp hx i hi) (Ne.symm (hreg i))

variable {P} in
/-- A dominant weight that some coroot does not kill is positive on some simple coroot. -/
theorem Base.exists_coroot'_pos_of_mem_dominantChamber {x : M} (hx : x ∈ dominantChamber P b)
    (hne : x ∉ P.corootKer) : ∃ i ∈ b.support, 0 < P.coroot' i x := by
  by_contra! h
  refine hne (mem_corootKer.mpr (P.coroot'_eq_zero_of_forall_mem_support b fun i hi ↦ ?_))
  exact (((mem_dominantChamber P b x).mp hx i hi).eq_of_not_lt (h i hi)).symm

variable {P b} in
/-- **The sum of a dominant weight and its image under a simple reflection is dominant.** -/
theorem add_reflection_mem_dominantChamber [IsOrderedRing R] {x : M}
    (hx : x ∈ dominantChamber P b) {i : ι} (hi : i ∈ b.support) :
    x + P.reflection i x ∈ dominantChamber P b := by
  rw [mem_dominantChamber] at hx ⊢
  intro j hj
  rw [map_add, reflection_apply, map_sub, map_smul, root_coroot'_eq_pairing, smul_eq_mul]
  -- `x + sᵢ x = 2x - ⟨x, αᵢ^∨⟩ αᵢ` pairs to `0` with `αᵢ^∨`, and distinct simple roots pair
  -- nonpositively
  obtain rfl | hij := eq_or_ne i j
  · simp [mul_two]
  · exact add_nonneg (hx j hj) <| sub_nonneg.mpr <| (mul_nonpos_of_nonneg_of_nonpos (hx i hi)
      (b.pairing_le_zero_of_ne hij hi hj)).trans (hx j hj)

variable {P b} in
/-- A weight that takes natural number values on the simple coroots is dominant. -/
theorem mem_dominantChamber_of_forall_exists_natCast [IsOrderedAddMonoid R] [ZeroLEOneClass R]
    {x : M} (hx : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) : x ∈ dominantChamber P b :=
  (mem_dominantChamber P b x).mpr fun i hi ↦ by
    obtain ⟨n, hn⟩ := hx i hi
    exact hn ▸ n.cast_nonneg'

variable {P b} in
/-- **An antidominant weight is nonpositive on a nonnegative combination of simple coroots.** -/
theorem toLinearMap_sum_smul_coroot_nonpos [IsOrderedRing R] {x : M}
    (hx : -x ∈ dominantChamber P b) {c : ι → R} (hc : ∀ i ∈ b.support, 0 ≤ c i) :
    P.toLinearMap x (∑ i ∈ b.support, c i • P.coroot i) ≤ 0 := by
  simpa using Finset.sum_nonpos fun i hi ↦
    mul_nonpos_of_nonneg_of_nonpos (hc i hi) (coroot'_nonpos_of_neg_mem_dominantChamber hx hi)

variable {P b} in
/-- **Against a strictly positive combination of simple coroots, an antidominant weight is
nonnegative if and only if every simple coroot kills it.** -/
theorem toLinearMap_sum_smul_coroot_nonneg_iff [IsStrictOrderedRing R] {x : M}
    (hx : -x ∈ dominantChamber P b) {c : ι → R} (hc : ∀ i ∈ b.support, 0 < c i) :
    0 ≤ P.toLinearMap x (∑ i ∈ b.support, c i • P.coroot i) ↔
      ∀ i ∈ b.support, P.coroot' i x = 0 := by
  have hterm (i : ι) (hi : i ∈ b.support) : c i * P.coroot' i x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hc i hi).le (coroot'_nonpos_of_neg_mem_dominantChamber hx hi)
  have hsum : P.toLinearMap x (∑ i ∈ b.support, c i • P.coroot i) =
      ∑ i ∈ b.support, c i * P.coroot' i x := by
    simp
  have hle := toLinearMap_sum_smul_coroot_nonpos hx fun i hi ↦ (hc i hi).le
  rw [hsum] at hle ⊢
  refine ⟨fun h i hi ↦ ?_, fun h ↦ (Finset.sum_eq_zero fun i hi ↦ by rw [h i hi, mul_zero]).ge⟩
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos hterm).mp (le_antisymm hle h)
  by_contra hne
  exact (mul_neg_of_pos_of_neg (hc i hi)
    ((coroot'_nonpos_of_neg_mem_dominantChamber hx hi).lt_of_ne hne)).ne (hzero i hi)

end PartialOrder

variable {P b} in
/-- If a linear map carries dominant weights to dominant weights and a simple root to a root whose
coroot is a sum of simple coroots, then the coroot of the first is at most that of the second on
dominant weights. The second root need not be simple: the generator of the root lattice of `A₁` may
map to the highest root of `A₂`. -/
theorem coroot'_le_coroot'_apply_of_mem_dominantChamber [LinearOrder R] [IsOrderedRing R]
    {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
    {Q : RootPairing ι₂ R M₂ N₂} {c : Q.Base} {f : M →ₗ[R] M₂}
    (hdom : ∀ x ∈ dominantChamber P b, f x ∈ dominantChamber Q c) {i : ι} (hi : i ∈ b.support)
    {j : ι₂} (hj : Q.coroot j ∈ posRootCone Q.flip c.flip) (hij : f (P.root i) = Q.root j) {x : M}
    (hx : x ∈ dominantChamber P b) : P.coroot' i x ≤ Q.coroot' j (f x) := by
  have h : 0 ≤ Q.coroot' j (f (x + P.reflection i x)) :=
    Q.flip.toLinearMap_apply_nonneg_of_mem_posRootCone (b := c.flip)
      ((mem_dominantChamber Q c _).mp (hdom _ (add_reflection_mem_dominantChamber hx hi))) hj
  simp only [reflection_apply, map_add, map_sub, map_smul, hij, root_coroot'_eq_pairing,
    pairing_same, smul_eq_mul] at h
  rw [← add_sub_assoc, sub_nonneg, mul_two, ← two_nsmul, ← two_nsmul] at h
  exact (nsmul_le_nsmul_iff_right two_ne_zero).mp h

section Reflections

variable [Preorder R] [IsOrderedAddMonoid R]

/-- A simple reflection carries a weight out of the closed dominant chamber whenever its
corresponding simple coroot is positive on that weight. -/
theorem ofIdx_smul_notMem_dominantChamber {i : ι} (hi : i ∈ b.support) {x : M}
    (hx : 0 < P.coroot' i x) :
    RootPairing.weylGroup.ofIdx P i • x ∉ dominantChamber P b := by
  intro hmem
  have h := hmem i hi
  simp only [weylGroup.ofIdx_smul, Equiv.reflection_smul, coroot'_reflection_self,
    neg_nonneg] at h
  exact hx.not_ge h

omit [IsOrderedAddMonoid R] in
/-- No simple reflection fixes a point of the open dominant chamber. This needs only a preorder on
the coefficient ring, with no compatibility with addition. -/
theorem ofIdx_smul_ne_of_mem_openDominantChamber {i : ι} (hi : i ∈ b.support) {x : M}
    (hx : x ∈ openDominantChamber P b) :
    RootPairing.weylGroup.ofIdx P i • x ≠ x := by
  intro hfix
  -- A fixed point is moved by the multiple `⟨x, αᵢ^∨⟩ • αᵢ` of the simple root `αᵢ` to itself,
  -- and the simple roots are linearly independent, so the positive coefficient is zero.
  have hsmul : P.coroot' i x • P.root i = 0 := by
    rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
      RootPairing.reflection_apply, sub_eq_self] at hfix
    exact hfix
  have hzero : P.coroot' i x = 0 :=
    b.linearIndepOn_root.smul_left_injective ⟨i, hi⟩ (by simpa using hsmul)
  exact (hx i hi).ne' hzero

variable [MulPosReflectLE R] in
/-- **A weight that maximizes, over its Weyl orbit, the pairing with a coweight `c` positive on
the simple roots is dominant**: if a simple coroot were not nonnegative on `x`, the pairing of the
reflected weight `sᵢ x = x - ⟨x, αᵢ^∨⟩ αᵢ` with `c` could not be at most that of `x`. -/
theorem mem_dominantChamber_of_forall_toLinearMap_smul_apply_le {x : M} {c : N}
    (hc : ∀ i ∈ b.support, 0 < P.root' i c)
    (hx : ∀ w : P.weylGroup, P.toLinearMap (w • x) c ≤ P.toLinearMap x c) :
    x ∈ dominantChamber P b := (mem_dominantChamber P b x).mpr fun i hi ↦ by
  have h := hx (weylGroup.ofIdx P i)
  simp only [weylGroup.ofIdx_smul, Equiv.reflection_smul, reflection_apply, map_sub,
    LinearMap.sub_apply, LinearMap.map_smul₂, smul_eq_mul, sub_le_self_iff] at h
  exact le_of_mul_le_mul_right (by simpa using h) (hc i hi)

end Reflections

section Finite

variable [Finite ι] [CharZero R]

/-- The sum of the coroot functionals indexed by the positive roots, evaluated at `x`. Up to the
factor two this is the pairing of `x` with the Weyl vector on the coroot side. -/
noncomputable def posCorootSum (x : M) : R :=
  ∑ i ∈ posRootsFinset P b, P.coroot' i x

/-- Definitional expansion of `posCorootSum` as the sum over `posRootsFinset P b`. -/
theorem posCorootSum_def (x : M) :
    posCorootSum P b x = ∑ i ∈ posRootsFinset P b, P.coroot' i x :=
  (rfl)

variable [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- A simple reflection changes `posCorootSum` by twice the value of its own simple coroot. The
reflection permutes the positive roots other than its own simple root, and negates that one. -/
theorem posCorootSum_reflection {i : ι} (hi : i ∈ b.support) (x : M) :
    posCorootSum P b (P.reflection i x) = posCorootSum P b x - 2 * P.coroot' i x := by
  classical
  -- Work with the underlying sums rather than leaning on `posCorootSum` unfolding silently.
  rw [posCorootSum_def, posCorootSum_def]
  have his : i ∈ posRootsFinset P b :=
    (mem_posRootsFinset P b i).mpr (support_subset_posRoots P b hi)
  -- Reflecting the argument reindexes the summand along `P.reflectionPerm i`.
  have hreindex : ∑ j ∈ posRootsFinset P b, P.coroot' j (P.reflection i x) =
      ∑ j ∈ posRootsFinset P b, P.coroot' (P.reflectionPerm i j) x :=
    Finset.sum_congr rfl fun _ _ ↦ P.coroot'_reflection x
  -- The reflected simple coroot is the negative of the original.
  have hself : P.coroot' (P.reflectionPerm i i) x = -P.coroot' i x := by
    rw [RootPairing.coroot'_reflectionPerm_self]
    simp
  -- Away from `i` the reflection is a bijection of the punctured positive roots.
  have hpunctured : ∑ j ∈ (posRootsFinset P b).erase i, P.coroot' (P.reflectionPerm i j) x =
      ∑ j ∈ (posRootsFinset P b).erase i, P.coroot' j x :=
    sum_posRootsFinset_erase_comp_reflectionPerm P b hi fun j ↦ P.coroot' j x
  have hexpand : ∑ j ∈ posRootsFinset P b, P.coroot' j x =
      P.coroot' i x + ∑ j ∈ (posRootsFinset P b).erase i, P.coroot' j x :=
    (Finset.add_sum_erase _ _ his).symm
  rw [hreindex, ← Finset.add_sum_erase _ _ his, hpunctured, hself, hexpand]
  ring

section FiniteWeylGroup

variable [LinearOrder R] [IsOrderedAddMonoid R] [Finite P.weylGroup]

omit [CharZero R] in
/-- **Every weight is Weyl-conjugate into the closed dominant chamber**, for a crystallographic
reduced pairing with finitely many roots whose Weyl group is finite. Maximizing `posCorootSum`
along the orbit produces the dominant representative. -/
theorem exists_mem_dominantChamber_of_finite_weylGroup (x : M) :
    ∃ w : P.weylGroup, w • x ∈ dominantChamber P b := by
  -- A nontrivial linearly ordered additive group is torsion free, so the ring has characteristic
  -- zero.
  have : CharZero R := CharZero.of_hasUniqueDiv R R
  obtain ⟨w, hw⟩ := Finite.exists_max fun w : P.weylGroup ↦ posCorootSum P b (w • x)
  refine ⟨w, fun i hi ↦ ?_⟩
  have hsmul : (RootPairing.weylGroup.ofIdx P i * w) • x = P.reflection i (w • x) := by
    simp [mul_smul]
  have hle := hw (RootPairing.weylGroup.ofIdx P i * w)
  rw [hsmul, posCorootSum_reflection P b hi] at hle
  rw [sub_le_self_iff, two_mul, ← two_nsmul] at hle
  exact (nsmul_nonneg_iff (by decide : 2 ≠ 0)).mp hle

omit [CharZero R] in
variable {P b} in
/-- **A Weyl-invariant set of weights with at most one dominant element is a single orbit**: if the
predicate `p` is preserved by the Weyl group, holds at `x`, and holds at most at one dominant
weight, then it holds exactly on the Weyl orbit of `x`. -/
theorem iff_exists_weylGroup_smul_eq_of_forall_mem_dominantChamber {p : M → Prop}
    (hp : ∀ (w : P.weylGroup) (x : M), p x → p (w • x))
    (huniq : ∀ x ∈ dominantChamber P b, ∀ y ∈ dominantChamber P b, p x → p y → x = y)
    {x y : M} (hx : p x) : p y ↔ ∃ w : P.weylGroup, w • x = y := by
  refine ⟨fun hy ↦ ?_, fun ⟨w, hw⟩ ↦ hw ▸ hp w x hx⟩
  obtain ⟨v, hv⟩ := exists_mem_dominantChamber_of_finite_weylGroup P b x
  obtain ⟨w, hw⟩ := exists_mem_dominantChamber_of_finite_weylGroup P b y
  exact ⟨w⁻¹ * v, by rw [mul_smul, inv_smul_eq_iff, huniq _ hv _ hw (hp v x hx) (hp w y hy)]⟩

omit [CharZero R] in
/-- Every Weyl orbit meets the closed dominant chamber. -/
theorem orbit_inter_dominantChamber_nonempty (x : M) :
    (MulAction.orbit P.weylGroup x ∩ dominantChamber P b).Nonempty := by
  obtain ⟨w, hw⟩ := exists_mem_dominantChamber_of_finite_weylGroup P b x
  exact ⟨w • x, ⟨w, rfl⟩, hw⟩

omit [CharZero R] in
/-- **The Weyl translates of the closed dominant chamber cover the weight space.** -/
theorem iUnion_smul_dominantChamber_eq_univ :
    ⋃ w : P.weylGroup, w • dominantChamber P b = (univ : Set M) := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨w, hw⟩ := exists_mem_dominantChamber_of_finite_weylGroup P b x
  refine Set.mem_iUnion.mpr ⟨w⁻¹, ?_⟩
  exact ⟨w • x, hw, inv_smul_smul w x⟩

end FiniteWeylGroup

omit [CharZero R] in
/-- **Every weight is Weyl-conjugate into the closed dominant chamber.** Together with the
uniqueness of that representative this says the closed dominant chamber is a fundamental domain
for the Weyl group. -/
theorem exists_mem_dominantChamber [LinearOrder R] [IsOrderedAddMonoid R] [P.IsRootSystem]
    (x : M) :
    ∃ w : P.weylGroup, w • x ∈ dominantChamber P b :=
  letI := RootPairing.finite_weylGroup P
  exists_mem_dominantChamber_of_finite_weylGroup P b x

end Finite

section PosRoots

variable [CharZero R] [IsDomain R] [Finite ι]
  [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced]

variable {x : M}

section Preorder

variable [Preorder R] [IsOrderedAddMonoid R]

/-- Every positive coroot functional is nonnegative on the closed dominant chamber. -/
theorem coroot'_nonneg_of_mem_posRoots (hx : x ∈ dominantChamber P b) {i : ι}
    (hi : i ∈ posRoots P b) : 0 ≤ P.coroot' i x := by
  obtain ⟨f, -, hsum⟩ := exists_coroot'_eq_sum_nat_of_mem_posRoots P b hi
  rw [hsum, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, Nat.cast_smul_eq_nsmul]
  exact Finset.sum_nonneg fun j hj ↦ nsmul_nonneg (hx j hj) _

/-- Every negative coroot functional is nonpositive on the closed dominant chamber. -/
theorem coroot'_nonpos_of_mem_negRoots (hx : x ∈ dominantChamber P b) {i : ι}
    (hi : i ∈ negRoots P b) : P.coroot' i x ≤ 0 := by
  have h := coroot'_nonneg_of_mem_posRoots P b hx
    ((reflectionPerm_self_mem_posRoots_iff_mem_negRoots P b i).mpr hi)
  rw [RootPairing.coroot'_reflectionPerm_self] at h
  simpa using h

/-- **The closed dominant chamber is cut out by the positive coroot functionals**, not just by the
simple ones. -/
theorem mem_dominantChamber_iff_forall_mem_posRoots :
    x ∈ dominantChamber P b ↔ ∀ i ∈ posRoots P b, 0 ≤ P.coroot' i x := by
  refine ⟨fun hx _ hi ↦ coroot'_nonneg_of_mem_posRoots P b hx hi, fun h ↦ ?_⟩
  exact (mem_dominantChamber P b x).mpr fun i hi ↦ h i (support_subset_posRoots P b hi)

end Preorder

section ShiftedPairing

omit [P.IsReduced] [P.flip.IsReduced]

variable {P b} [PartialOrder R] [IsOrderedAddMonoid R]
  [ZeroLEOneClass R]

/-- At a dominant weight `⟨x, β^∨⟩ + ht(β^∨)` is positive exactly for the positive roots `β`. -/
theorem coroot'_add_height_flip_pos_iff_of_mem_dominantChamber {x : M}
    (hx : x ∈ dominantChamber P b)
    {i : ι} : 0 < P.coroot' i x + (b.flip.height i : R) ↔ b.IsPos i := by
  have := b.isReduced
  have := P.flip_isReduced
  have hpos {j : ι} (hj : b.IsPos j) : 0 < P.coroot' j x + (b.flip.height j : R) :=
    add_pos_of_nonneg_of_pos (coroot'_nonneg_of_mem_posRoots P b hx ((mem_posRoots P b j).mpr hj))
      (Int.cast_pos.mpr ((Base.isPos_iff _).mp ((Base.isPos_flip_iff P b j).mpr hj)))
  refine ⟨fun h ↦ by_contra fun hi ↦ ?_, hpos⟩
  have hneg := hpos ((isPos_reflectionPerm_self_iff_mem_negRoots P b i).mpr
    ((mem_negRoots P b i).mpr hi))
  rw [Base.coroot'_add_height_flip_reflectionPerm_self, neg_pos] at hneg
  exact hneg.asymm h

/-- At a dominant weight `⟨x, β^∨⟩ + ht(β^∨)` is negative exactly for the negative roots `β`. -/
theorem coroot'_add_height_flip_neg_iff_of_mem_dominantChamber {x : M}
    (hx : x ∈ dominantChamber P b)
    {i : ι} : P.coroot' i x + (b.flip.height i : R) < 0 ↔ ¬ b.IsPos i := by
  rw [← neg_pos, ← Base.coroot'_add_height_flip_reflectionPerm_self,
    coroot'_add_height_flip_pos_iff_of_mem_dominantChamber hx,
    isPos_reflectionPerm_self_iff_mem_negRoots, mem_negRoots]

/-- At a dominant weight none of the numbers `⟨x, β^∨⟩ + ht(β^∨)` is zero. -/
theorem coroot'_add_height_flip_ne_zero_of_mem_dominantChamber {x : M}
    (hx : x ∈ dominantChamber P b)
    (i : ι) : P.coroot' i x + (b.flip.height i : R) ≠ 0 := by
  by_cases hi : b.IsPos i
  · exact ((coroot'_add_height_flip_pos_iff_of_mem_dominantChamber hx).mpr hi).ne'
  · exact ((coroot'_add_height_flip_neg_iff_of_mem_dominantChamber hx).mpr hi).ne

end ShiftedPairing

/-! #### Simple coroot values in an ordered group

The coefficient ring need not be ordered: it suffices that the simple coroots take positive values
of an ordered additive group `S` mapping to `R`, as for a weight of a complex root system on which
the simple coroots take positive real values. The open dominant chamber is the case `S = R`. -/

section Values

variable {S F : Type*} [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [FunLike F S R]
  [AddMonoidHomClass F S R] (φ : F)

/-- If every simple coroot takes the value `φ t` of some `0 < t` on `x`, so does every positive
coroot. -/
theorem exists_pos_coroot'_eq_of_mem_posRoots
    (hx : ∀ j ∈ b.support, ∃ t : S, 0 < t ∧ P.coroot' j x = φ t) {i : ι}
    (hi : i ∈ posRoots P b) : ∃ t : S, 0 < t ∧ P.coroot' i x = φ t := by
  -- Some simple coroot really occurs in the expansion, because a coroot is never zero.
  obtain ⟨f, ⟨j, hj, hfj⟩, hsum⟩ := exists_coroot'_eq_sum_nat_of_mem_posRoots P b hi
  choose! t ht hxt using hx
  refine ⟨∑ k ∈ b.support, f k • t k, Finset.sum_pos' (fun k hk ↦ nsmul_nonneg (ht k hk).le _)
    ⟨j, hj, nsmul_pos (ht j hj) hfj⟩, ?_⟩
  rw [hsum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [LinearMap.smul_apply, hxt k hk, map_nsmul, Nat.cast_smul_eq_nsmul]

/-- If every simple coroot takes the value `φ t` of some `0 < t` on `x`, every negative coroot
takes the value `φ t` of some `t < 0` there. -/
theorem exists_neg_coroot'_eq_of_mem_negRoots
    (hx : ∀ j ∈ b.support, ∃ t : S, 0 < t ∧ P.coroot' j x = φ t) {i : ι}
    (hi : i ∈ negRoots P b) : ∃ t : S, t < 0 ∧ P.coroot' i x = φ t := by
  obtain ⟨t, ht, hxt⟩ := exists_pos_coroot'_eq_of_mem_posRoots P b φ hx
    ((reflectionPerm_self_mem_posRoots_iff_mem_negRoots P b i).mpr hi)
  refine ⟨-t, neg_neg_of_pos ht, ?_⟩
  rw [RootPairing.coroot'_reflectionPerm_self, LinearMap.neg_apply, neg_eq_iff_eq_neg] at hxt
  rw [hxt, map_neg]

/-- If every simple coroot takes the value `φ t` of some `0 < t` on `x`, every coroot takes the
value `φ t` of some `t ≠ 0` there. -/
theorem exists_ne_zero_coroot'_eq
    (hx : ∀ j ∈ b.support, ∃ t : S, 0 < t ∧ P.coroot' j x = φ t) (i : ι) :
    ∃ t : S, t ≠ 0 ∧ P.coroot' i x = φ t := by
  rcases mem_posRoots_or_mem_negRoots P b i with hi | hi
  · obtain ⟨t, ht, hxt⟩ := exists_pos_coroot'_eq_of_mem_posRoots P b φ hx hi
    exact ⟨t, ht.ne', hxt⟩
  · obtain ⟨t, ht, hxt⟩ := exists_neg_coroot'_eq_of_mem_negRoots P b φ hx hi
    exact ⟨t, ht.ne, hxt⟩

/-- **A weight on which the simple coroots take positive values of an ordered group is regular**,
for an injective additive map `φ` from that group. -/
theorem isRegularWeight_of_forall_exists_pos_coroot'_eq (hφ : Function.Injective φ)
    (hx : ∀ j ∈ b.support, ∃ t : S, 0 < t ∧ P.coroot' j x = φ t) : IsRegularWeight P x := by
  intro i
  obtain ⟨t, ht, hxt⟩ := exists_ne_zero_coroot'_eq P b φ hx i
  rw [hxt]
  exact (map_ne_zero_iff φ hφ).mpr ht

end Values

variable [PartialOrder R] [IsOrderedAddMonoid R]

/-- Every positive coroot functional is positive on the open dominant chamber. -/
theorem coroot'_pos_of_mem_posRoots (hx : x ∈ openDominantChamber P b) {i : ι}
    (hi : i ∈ posRoots P b) : 0 < P.coroot' i x := by
  obtain ⟨t, ht, hxt⟩ := exists_pos_coroot'_eq_of_mem_posRoots P b (AddMonoidHom.id R)
    (fun j hj ↦ ⟨_, (mem_openDominantChamber P b x).mp hx j hj, rfl⟩) hi
  rw [hxt]
  exact ht

/-- Every negative coroot functional is negative on the open dominant chamber. -/
theorem coroot'_neg_of_mem_negRoots (hx : x ∈ openDominantChamber P b) {i : ι}
    (hi : i ∈ negRoots P b) : P.coroot' i x < 0 := by
  obtain ⟨t, ht, hxt⟩ := exists_neg_coroot'_eq_of_mem_negRoots P b (AddMonoidHom.id R)
    (fun j hj ↦ ⟨_, (mem_openDominantChamber P b x).mp hx j hj, rfl⟩) hi
  rw [hxt]
  exact ht

/-- **A strictly dominant weight is regular.** Every root is positive or negative, and the two
kinds of coroot functional are respectively positive and negative on the open dominant chamber. -/
theorem isRegularWeight_of_mem_openDominantChamber (hx : x ∈ openDominantChamber P b) :
    IsRegularWeight P x :=
  isRegularWeight_of_forall_exists_pos_coroot'_eq P b (AddMonoidHom.id R) Function.injective_id
    fun j hj ↦ ⟨_, (mem_openDominantChamber P b x).mp hx j hj, rfl⟩

/-- **The open dominant chamber is cut out by the positive coroot functionals**, not just by the
simple ones. -/
theorem mem_openDominantChamber_iff_forall_mem_posRoots :
    x ∈ openDominantChamber P b ↔ ∀ i ∈ posRoots P b, 0 < P.coroot' i x := by
  refine ⟨fun hx _ hi ↦ coroot'_pos_of_mem_posRoots P b hx hi, fun h ↦ ?_⟩
  exact (mem_openDominantChamber P b x).mpr fun i hi ↦ h i (support_subset_posRoots P b hi)

end PosRoots

/-! ### Root functionals on the coweight space -/

section RootValues

variable [CharZero R] [Preorder R] [IsOrderedAddMonoid R] {P b} {x : N}

/-- **A positive root is positive wherever the simple roots are.** This is the root-side
counterpart of `RootPairing.coroot'_pos_of_mem_posRoots`; it needs no reducedness, as a positive
root is a nonnegative combination of the simple roots. -/
theorem root'_pos_of_isPos (hx : ∀ i ∈ b.support, 0 < P.root' i x) {j : ι} (hj : b.IsPos j) :
    0 < P.root' j x := by
  have h := P.toLinearMap_apply_lt_of_rootLE_of_ne b
    ((P.rootLE_zero_left_iff b _).mpr
      (root_mem_posRootCone_of_mem_posRoots P b ((mem_posRoots P b j).mpr hj)))
    (P.ne_zero j).symm hx
  rwa [map_zero, LinearMap.zero_apply] at h

/-- **A negative root is negative wherever the simple roots are positive.** -/
theorem root'_neg_of_not_isPos (hx : ∀ i ∈ b.support, 0 < P.root' i x) {j : ι}
    (hj : ¬ b.IsPos j) : P.root' j x < 0 := by
  let := P.indexNeg
  -- translation is an order isomorphism, so it is strictly monotone
  have : AddLeftStrictMono R := ⟨fun a _ _ h ↦ (OrderIso.addLeft a).strictMono h⟩
  simpa [root', root_neg_index] using root'_pos_of_isPos hx ((Base.IsPos.neg_iff_not b j).mpr hj)

/-- In a reduced pairing, a positive root other than the simple root `αᵢ` is positive wherever
`αᵢ` is nonnegative and the other simple roots are positive. -/
theorem Base.root'_pos_of_isPos_of_ne [P.IsReduced] (b : P.Base) {i : ι}
    (hi : i ∈ b.support) {z : N} (hz0 : 0 ≤ P.root' i z)
    (hz : ∀ l ∈ b.support, l ≠ i → 0 < P.root' l z) {j : ι} (hj : b.IsPos j) (hji : j ≠ i) :
    0 < P.root' j z := by
  obtain ⟨n, -, hn⟩ := exists_root_eq_sum_nat_of_mem_posRoots P b ((mem_posRoots P b j).mpr hj)
  have hneg : P.root j ≠ -P.root i := fun h ↦
    not_isPos_of_root_eq_neg (b.isPos_of_mem_support hi) h hj
  -- some other simple root occurs in `αⱼ`
  obtain ⟨l, hl, hli, hnl⟩ : ∃ l ∈ b.support, l ≠ i ∧ n l ≠ 0 := by
    by_contra! h
    rw [Finset.sum_eq_single_of_mem i hi fun l hl hli ↦ by rw [h l hl hli, zero_smul]] at hn
    have := LinearIndependent.pair_iff.mp (IsReduced.linearIndependent P hji hneg) 1 (-(n i : R))
      (by rw [hn, one_smul, neg_smul, Nat.cast_smul_eq_nsmul, add_neg_cancel])
    exact one_ne_zero this.1
  have hsum : P.root' j z = ∑ l ∈ b.support, n l • P.root' l z := by
    simp only [root', hn, map_sum, map_nsmul, LinearMap.sum_apply, LinearMap.smul_apply]
  have : AddLeftStrictMono R := ⟨fun a _ _ h ↦ (OrderIso.addLeft a).strictMono h⟩
  rw [hsum]
  refine Finset.sum_pos' (fun m hm ↦ ?_) ⟨l, hl, nsmul_pos (hz l hl hli) hnl⟩
  rcases eq_or_ne m i with rfl | h
  · exact nsmul_nonneg hz0 _
  · exact nsmul_nonneg (hz m hm h).le _

end RootValues

end RootPairing

namespace RootPairing

variable {ι R M N : Type*} [Field R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} (b : P.Base)

/-- **The simple roots take arbitrary prescribed values** at some point of the coweight space:
they are linearly independent and the pairing is perfect. -/
theorem Base.exists_forall_root'_eq (c : ι → R) : ∃ x : N, ∀ i ∈ b.support, P.root' i x = c i := by
  have hli := b.linearIndepOn_root.linearIndependent
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ((Module.Basis.span hli).constr R fun i ↦ c i)
  refine ⟨P.flip.toPerfPair.symm φ, fun i hi ↦ ?_⟩
  have h := LinearMap.congr_fun hφ (Module.Basis.span hli ⟨i, hi⟩)
  rw [Module.Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply,
    Module.Basis.span_apply] at h
  rw [← h, ← LinearMap.flip_apply (m := P.root i), ← flip_toLinearMap,
    ← LinearMap.toPerfPair_apply, LinearEquiv.apply_symm_apply]

end RootPairing
