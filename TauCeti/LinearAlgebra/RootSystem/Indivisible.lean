/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
public import TauCeti.LinearAlgebra.RootSystem.Base.Exists
public import TauCeti.LinearAlgebra.RootSystem.Finite.SimpleSystem
public import TauCeti.LinearAlgebra.RootSystem.ProportionalRoot
public import TauCeti.LinearAlgebra.RootSystem.Restrict
import TauCeti.LinearAlgebra.RootSystem.Height

/-!
# The indivisible roots of a root pairing

A root `α` of a root pairing is *indivisible* when `α / 2` is not a root, that is, when `α` is not
twice a root (`RootPairing.IsIndivisible`). A reflection carries roots to roots and twice a root to
twice a root, so it permutes the indivisible roots. Hence the indivisible roots, with their coroots,
form a root pairing on the same weight and coweight spaces (`RootPairing.indivisible`), with the
same pairing.

A crystallographic root pairing may be nonreduced: the restricted roots of `𝔰𝔲(n, 1)`, `n ≥ 2`, are
`±λ` and `±2λ`. In a finite crystallographic root pairing over a domain of characteristic zero, the
two pairings of a pair of roots are integers with product at most `4`
(Mathlib's `RootPairing.pairingIn_pairingIn_mem_set_of_isCrystallographic`). Four times a root
would pair to `8` with it, so a root that is not indivisible is twice an indivisible root
(`RootPairing.exists_isIndivisible_root_eq_two_smul`), and two linearly dependent indivisible roots
agree up to sign: the indivisible subsystem is reduced (`RootPairing.instIsReducedIndivisible`).
Its roots span the same space; over a field, so do its coroots, since the coroot of `2α` is half
that of `α`. The reflections at `α` and `2α` agree (`RootPairing.reflection_eq_of_root_eq_smul`),
so the indivisible subsystem has the same reflections and the same Weyl group as the root pairing.

This is the standard reduction of nonreduced root systems to reduced ones: results stated for
reduced root pairings, such as Mathlib's `RootPairing.nonempty_base`, apply to the indivisible
subsystem, and every root is a nonnegative or a nonpositive integer combination of the simple roots
of one of its bases (`RootPairing.root_mem_or_neg_mem_closure_indivisible`). Over a linearly
ordered field this identifies the positive systems, the sets of roots on which a linear form `f`
vanishing on no root is positive, with the bases of the indivisible subsystem: each positive
system is the set of roots that are nonnegative integer combinations of the simple roots of some
base (`RootPairing.exists_base_indivisible_forall_pos_iff`), and each base arises in this way
(`RootPairing.exists_dual_forall_pos_iff_mem_closure_indivisible`).

## Main definitions

* `RootPairing.IsIndivisible`: the root indexed by `i` is not twice a root.
* `RootPairing.indivisible`: the root pairing of the indivisible roots.
* `RootPairing.Base.indivisible`: a base of a root pairing all of whose roots are indivisible, as a
  base of the indivisible subsystem.

## Main results

* `RootPairing.isIndivisible_reflectionPerm_iff`: reflections preserve indivisibility.
* `RootPairing.isIndivisible_of_isReduced`: in a reduced root pairing every root is indivisible.
* `RootPairing.exists_isIndivisible_root_eq_two_smul`: in a finite crystallographic root pairing,
  a root that is not indivisible is twice an indivisible root.
* `RootPairing.instIsReducedIndivisible`: the indivisible subsystem is reduced.
* `RootPairing.isReduced_of_forall_isIndivisible`: a finite crystallographic root pairing in which
  no root is twice a root is reduced.
* `RootPairing.Base.isCrystallographic`: a root pairing which has a base is crystallographic.
* `RootPairing.Base.isReduced`: a finite crystallographic root pairing over a domain of
  characteristic zero which has a base is reduced.
* `RootPairing.instIsRootSystemIndivisible`: over a field, the indivisible subsystem of a root
  system is a root system.
* `RootPairing.range_reflection_indivisible`,
  `RootPairing.range_weylGroup_weightHom_indivisible`: the indivisible subsystem has the same
  reflections and the same Weyl group, acting on the weight space;
  `RootPairing.exists_weylGroup_indivisible_smul_eq` and
  `RootPairing.exists_weylGroup_smul_eq_indivisible` match their elements.
* `RootPairing.root_mem_or_neg_mem_closure_indivisible`: every root is a nonnegative or a
  nonpositive integer combination of the simple roots of a base of the indivisible subsystem.
* `RootPairing.pos_apply_smul_root_iff_of_forall_isIndivisible`: an automorphism carrying the
  indivisible roots positive for a linear form `f`, vanishing on no root, to roots positive for `g`
  carries every root positive for `f` to a root positive for `g`, and conversely.
* `RootPairing.root_eq_or_eq_two_smul_of_isIndivisible`: over a linearly ordered field, a root of
  a finite crystallographic root pairing that is a positive multiple of an indivisible root `α` is
  `α` or `2α`.
* `RootPairing.pos_apply_root_of_root_eq_smul_add_smul`: let `f` be a linear form vanishing on no
  root and `α` a simple root for `f` of the indivisible subsystem. If `β` is a root positive for `f`
  and not proportional to `α`, then `f` is positive on every root `q β + r α` with `q > 0`.
* `RootPairing.pos_apply_root_iff_mem_closure_indivisible`: a linear form positive on the simple
  roots is positive on a root exactly when the root is a nonnegative integer combination of them.
* `RootPairing.exists_base_indivisible_forall_pos_iff`,
  `RootPairing.exists_dual_forall_pos_iff_mem_closure_indivisible`: every positive system is cut
  out by a base of the indivisible subsystem, and every such base by a positive system.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter II, §5 and Chapter VI, §4.
* J.-P. Serre, *Complex Semisimple Lie Algebras*, Ch. V, §8–9.
-/

public section

open Function Module Set Submodule

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-! ### Indivisible roots -/

/-- The root indexed by `i` is **indivisible** when it is not twice a root. -/
def IsIndivisible (i : ι) : Prop :=
  ∀ j, P.root i ≠ (2 : R) • P.root j

variable {P} in
theorem isIndivisible_iff {i : ι} : P.IsIndivisible i ↔ ∀ j, P.root i ≠ (2 : R) • P.root j :=
  Iff.rfl

variable {P} in
theorem not_isIndivisible_iff {i : ι} :
    ¬ P.IsIndivisible i ↔ ∃ j, P.root i = (2 : R) • P.root j := by
  simp [isIndivisible_iff]

/-- A reflection carries indivisible roots to indivisible roots. -/
@[simp]
theorem isIndivisible_reflectionPerm_iff (k i : ι) :
    P.IsIndivisible (P.reflectionPerm k i) ↔ P.IsIndivisible i := by
  rw [← not_iff_not, not_isIndivisible_iff, not_isIndivisible_iff,
    (P.reflectionPerm k).surjective.exists]
  simp only [root_reflectionPerm, ← map_smul, (P.reflection k).injective.eq_iff]

/-- In a reduced root pairing every root is indivisible. -/
theorem isIndivisible_of_isReduced [CharZero R] [HasUniqueDiv M] [P.IsReduced] (i : ι) :
    P.IsIndivisible i := fun j h ↦
  P.nsmul_notMem_range_root (n := 2) (i := j) ⟨i, by rw [h, ofNat_smul_eq_nsmul]⟩

/-! ### The indivisible subsystem -/

/-- The **indivisible subsystem** of a root pairing: the root pairing on the same weight and
coweight spaces, with the same pairing, whose roots are the indivisible roots and whose coroots are
their coroots. -/
def indivisible : RootPairing {i // P.IsIndivisible i} R M N :=
  P.restrictIdx P.IsIndivisible fun i _ ↦ P.isIndivisible_reflectionPerm_iff i

/-- The indivisible subsystem is the restriction of `P` to the indivisible roots. -/
theorem indivisible_def : P.indivisible =
    P.restrictIdx P.IsIndivisible fun i _ ↦ P.isIndivisible_reflectionPerm_iff i :=
  (rfl)

@[simp]
theorem indivisible_toLinearMap : P.indivisible.toLinearMap = P.toLinearMap :=
  P.restrictIdx_toLinearMap _ _

@[simp]
theorem indivisible_root (i : {i // P.IsIndivisible i}) : P.indivisible.root i = P.root i :=
  P.restrictIdx_root _ _ i

@[simp]
theorem indivisible_coroot (i : {i // P.IsIndivisible i}) : P.indivisible.coroot i = P.coroot i :=
  P.restrictIdx_coroot _ _ i

@[simp]
theorem coe_indivisible_reflectionPerm (i j : {i // P.IsIndivisible i}) :
    (P.indivisible.reflectionPerm i j : ι) = P.reflectionPerm i j :=
  P.coe_restrictIdx_reflectionPerm _ _ i j

@[simp]
theorem indivisible_pairing (i j : {i // P.IsIndivisible i}) :
    P.indivisible.pairing i j = P.pairing i j :=
  P.restrictIdx_pairing _ _ i j

@[simp]
theorem indivisible_reflection (i : {i // P.IsIndivisible i}) :
    P.indivisible.reflection i = P.reflection i :=
  P.restrictIdx_reflection _ _ i

instance {S : Type*} [CommRing S] [Algebra S R] [P.IsValuedIn S] :
    P.indivisible.IsValuedIn S :=
  inferInstanceAs ((P.restrictIdx _ _).IsValuedIn S)

@[simp]
theorem indivisible_pairingIn {S : Type*} [CommRing S] [Algebra S R] [P.IsValuedIn S]
    (i j : {i // P.IsIndivisible i}) : P.indivisible.pairingIn S i j = P.pairingIn S i j :=
  P.restrictIdx_pairingIn _ _ i j

variable {P} in
/-- When every root is indivisible, a function of the indices has the same image on a set of indices
as on the corresponding set in the subtype of indivisible indices. -/
private theorem image_map_subtypeUnivEquiv_symm {X : Type*} (h : ∀ i, P.IsIndivisible i)
    (s : Finset ι) (f : ι → X) : (fun i : {i // P.IsIndivisible i} ↦ f i) ''
      (s.map (Equiv.subtypeUnivEquiv h).symm.toEmbedding) = f '' s := by
  simp [Equiv.subtypeUnivEquiv, image_image]

variable {P} in
/-- A base of a root pairing in which every root is indivisible, as a base of the indivisible
subsystem. -/
def Base.indivisible (b : P.Base) (h : ∀ i, P.IsIndivisible i) : P.indivisible.Base where
  support := b.support.map (Equiv.subtypeUnivEquiv h).symm.toEmbedding
  linearIndepOn_root := by
    rw [Finset.coe_map]
    refine LinearIndepOn.image_of_comp _ _ (b.linearIndepOn_root.congr fun i _ ↦ ?_)
    simp [Equiv.subtypeUnivEquiv]
  linearIndepOn_coroot := by
    rw [Finset.coe_map]
    refine LinearIndepOn.image_of_comp _ _ (b.linearIndepOn_coroot.congr fun i _ ↦ ?_)
    simp [Equiv.subtypeUnivEquiv]
  root_mem_or_neg_mem i := by
    have := b.root_mem_or_neg_mem i
    rwa [← image_map_subtypeUnivEquiv_symm h, ← funext P.indivisible_root,
      ← P.indivisible_root] at this
  coroot_mem_or_neg_mem i := by
    have := b.coroot_mem_or_neg_mem i
    rwa [← image_map_subtypeUnivEquiv_symm h, ← funext P.indivisible_coroot,
      ← P.indivisible_coroot] at this

variable {P} in
@[simp]
theorem Base.mem_support_indivisible {b : P.Base} {h : ∀ i, P.IsIndivisible i}
    {i : {i // P.IsIndivisible i}} : i ∈ (b.indivisible h).support ↔ (i : ι) ∈ b.support := by
  simp [Base.indivisible, Finset.mem_map_equiv]

/-- An element of the Weyl group of the indivisible subsystem permutes the indivisible roots by its
action on the weight space. -/
theorem root_indivisible_weylGroupToPerm (w : P.indivisible.weylGroup)
    (i : {i // P.IsIndivisible i}) :
    P.root (P.indivisible.weylGroupToPerm w i) = w • P.root i := by
  simpa only [indivisible_root] using (P.indivisible.weylGroup_apply_root w i).symm

variable {P} in
/-- **A root pairing which has a base is crystallographic.** The difference of a root and its
reflection in a simple root is an integer combination of the simple roots, and every coroot is an
integer combination of the simple coroots. -/
theorem Base.isCrystallographic (b : P.Base) : P.IsCrystallographic := by
  -- `⟨αⱼ, αᵢ^∨⟩ αᵢ = αⱼ - sᵢ αⱼ` is an integer combination of the simple roots, which are linearly
  -- independent, so its coefficient is an integer if `αᵢ` is simple.
  have hsimple : ∀ i ∈ b.support, ∀ j, ∃ z : ℤ, (z : R) = P.pairing j i := fun i hi j ↦ by
    have hmem : P.pairing j i • P.root i ∈ Submodule.span ℤ (P.root '' b.support) := by
      have h := sub_mem (b.root_mem_span_int j) (b.root_mem_span_int (P.reflectionPerm i j))
      rwa [root_reflectionPerm, reflection_apply_root, sub_sub_cancel] at h
    obtain ⟨l, hl, h⟩ := (Finsupp.mem_span_image_iff_linearCombination ℤ).mp hmem
    refine ⟨l i, ?_⟩
    have h0 := (linearIndepOn_iff.mp b.linearIndepOn_root)
      (l.mapRange (Int.castAddHom R) (map_zero _) - Finsupp.single i (P.pairing j i))
      (sub_mem (fun k hk ↦ hl (Finsupp.support_mapRange hk)) (Finsupp.single_mem_supported R _ hi))
      (by
        rw [map_sub, Finsupp.linearCombination_single, sub_eq_zero, ← h,
          Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
          Finsupp.sum_mapRange_index (by simp)]
        simp [Int.cast_smul_eq_zsmul])
    simpa [sub_eq_zero] using DFunLike.congr_fun h0 i
  -- Every coroot is an integer combination of the simple ones.
  refine ⟨fun j i ↦ ?_⟩
  have hspan : ∀ y ∈ Submodule.span ℤ (P.coroot '' b.support),
      ∃ z : ℤ, (z : R) = P.toLinearMap (P.root j) y := fun y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      exact hsimple i hi j
    | zero => exact ⟨0, by simp⟩
    | add y y' _ _ h h' =>
      obtain ⟨⟨z, hz⟩, ⟨z', hz'⟩⟩ := And.intro h h'
      exact ⟨z + z', by simp [hz, hz']⟩
    | smul n y _ h =>
      obtain ⟨z, hz⟩ := h
      exact ⟨n * z, by simp [hz]⟩
  simpa using hspan _ (b.coroot_mem_span_int i)

/-! ### Finite crystallographic root pairings -/

section Crystallographic

variable [Finite ι] [IsDomain R] [CharZero R] [P.IsCrystallographic]

/-- In a finite crystallographic root pairing, a root that is not indivisible is twice an
indivisible root: four times a root is never a root. -/
theorem exists_isIndivisible_root_eq_two_smul {i : ι} (hi : ¬ P.IsIndivisible i) :
    ∃ j, P.IsIndivisible j ∧ P.root i = (2 : R) • P.root j := by
  obtain ⟨j, hj⟩ := not_isIndivisible_iff.mp hi
  refine ⟨j, fun k hk ↦ ?_, hj⟩
  have h8 : algebraMap ℤ R (P.pairingIn ℤ i k) = algebraMap ℤ R 8 := by
    rw [algebraMap_pairingIn, ← root_coroot_eq_pairing, hj, hk]
    norm_num [smul_smul]
  have hmem := P.pairingIn_pairingIn_mem_set_of_isCrystallographic i k
  simp [(algebraMap ℤ R).injective_int h8] at hmem

/-- In a finite crystallographic root pairing, every root is an indivisible root or twice one. -/
theorem exists_isIndivisible_root_eq_or_eq_two_smul (i : ι) :
    ∃ j : {i // P.IsIndivisible i}, P.root i = P.root j ∨ P.root i = (2 : R) • P.root j := by
  by_cases hi : P.IsIndivisible i
  · exact ⟨⟨i, hi⟩, .inl rfl⟩
  · obtain ⟨j, hj, h⟩ := P.exists_isIndivisible_root_eq_two_smul hi
    exact ⟨⟨j, hj⟩, .inr h⟩

/-- In a finite crystallographic root pairing over a domain of characteristic zero, the
indivisible subsystem is reduced. -/
instance instIsReducedIndivisible : P.indivisible.IsReduced := by
  have : IsReflexive R M := .of_isPerfPair P.toLinearMap
  have : IsReflexive R N := .of_isPerfPair P.flip.toLinearMap
  refine ⟨fun i j hij ↦ ?_⟩
  simp only [indivisible_root] at hij ⊢
  have h4 : P.pairingIn ℤ i j * P.pairingIn ℤ j i = 4 :=
    (P.coxeterWeightIn_eq_four_iff_not_linearIndependent ℤ).mpr hij
  have hmem := P.pairingIn_pairingIn_mem_set_of_isCrystallographic i j
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hmem
  -- Of the seventeen possible pairs of pairings, six have product `4`. The first four make one
  -- root `±2` times the other, contradicting indivisibility.
  have h6 : P.pairingIn ℤ i j = 4 ∧ P.pairingIn ℤ j i = 1 ∨
      P.pairingIn ℤ i j = 1 ∧ P.pairingIn ℤ j i = 4 ∨
      P.pairingIn ℤ i j = -4 ∧ P.pairingIn ℤ j i = -1 ∨
      P.pairingIn ℤ i j = -1 ∧ P.pairingIn ℤ j i = -4 ∨
      P.pairingIn ℤ i j = 2 ∧ P.pairingIn ℤ j i = 2 ∨
      P.pairingIn ℤ i j = -2 ∧ P.pairingIn ℤ j i = -2 := by
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      rw [h.1, h.2] at h4 ⊢ <;> omega
  rcases h6 with h | h | h | h | h | h
  · exact absurd ((P.pairingIn_one_four_iff ℤ j i).mp ⟨h.2, h.1⟩) (i.property j)
  · exact absurd ((P.pairingIn_one_four_iff ℤ i j).mp h) (j.property i)
  · refine absurd ((P.pairingIn_neg_one_neg_four_iff ℤ j i).mp ⟨h.2, h.1⟩) fun hi ↦
      i.property (P.reflectionPerm j j) ?_
    simp [hi]
  · refine absurd ((P.pairingIn_neg_one_neg_four_iff ℤ i j).mp h) fun hj ↦
      j.property (P.reflectionPerm i i) ?_
    simp [hj]
  · exact .inl (congrArg _ ((P.pairingIn_two_two_iff ℤ i j).mp h))
  · exact .inr ((P.pairingIn_neg_two_neg_two_iff ℤ i j).mp h)

/-- A finite crystallographic root pairing over a domain of characteristic zero is reduced as soon
as every root is indivisible, that is, no root is twice a root: it is then its own indivisible
subsystem. -/
theorem isReduced_of_forall_isIndivisible (h : ∀ i, P.IsIndivisible i) : P.IsReduced :=
  ⟨fun i j hij ↦ by
    simpa using IsReduced.eq_or_eq_neg (P := P.indivisible) ⟨i, h i⟩ ⟨j, h j⟩ (by simpa using hij)⟩

variable {P} in
/-- Twice a root of positive height is not a root, by induction on the height. If `2αᵢ` were a root,
then a simple root `αₖ` pairing positively with `αᵢ` would satisfy `⟨αᵢ, αₖ^∨⟩ = 1`, and the
reflection in `αₖ` would carry `αᵢ` and `2αᵢ` to such a pair of smaller height. -/
private theorem Base.root_ne_two_smul_root_of_height_eq (b : P.Base) (n : ℕ) :
    ∀ i j, b.height i = n → P.root j ≠ (2 : R) • P.root i := by
  induction n with
  | zero => exact fun i _ hi ↦ absurd hi (b.height_ne_zero i)
  | succ n ih =>
    intro i j hi hj
    have : IsReflexive R M := .of_isPerfPair P.toLinearMap
    have : IsReflexive R N := .of_isPerfPair P.flip.toLinearMap
    have : HasUniqueDiv M := .of_isTorsionFree R M
    have : HasUniqueDiv N := .of_isTorsionFree R N
    have hpos : b.IsPos i := (Base.isPos_iff b).mpr (by omega)
    obtain ⟨k, hk, hik⟩ := hpos.exists_mem_support_pos_pairingIn
    have hjk : P.pairingIn ℤ j k = 2 * P.pairingIn ℤ i k := by
      apply FaithfulSMul.algebraMap_injective ℤ R
      rw [map_mul, algebraMap_pairingIn, algebraMap_pairingIn, ← root_coroot_eq_pairing, hj]
      simp
    have hkj : P.pairingIn ℤ k i = 2 * P.pairingIn ℤ k j := by
      apply FaithfulSMul.algebraMap_injective ℤ R
      rw [map_mul, algebraMap_pairingIn, algebraMap_pairingIn, ← root_coroot_eq_pairing,
        coroot_eq_smul_coroot_iff.mpr hj]
      simp
    have hki : i ≠ k := by
      rintro rfl
      rcases b.eq_one_or_neg_one_of_mem_support_of_smul_mem i hk 2 ⟨j, hj⟩ with h | h <;>
        norm_num at h
    have h1 : P.pairingIn ℤ i k = 1 := by
      have hmem := P.pairingIn_pairingIn_mem_set_of_isCrystallographic j k
      have hne : ¬ (P.pairingIn ℤ i k = 2 ∧ P.pairingIn ℤ k i = 2) :=
        fun h ↦ hki ((P.pairingIn_two_two_iff ℤ i k).mp h)
      simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hmem
      omega
    refine ih (P.reflectionPerm k i) (P.reflectionPerm k j) ?_ ?_
    · rw [b.height_reflectionPerm_of_mem_support hk, h1, hi]
      push_cast
      ring
    · rw [root_reflectionPerm, root_reflectionPerm, hj, map_smul]

variable {P} in
/-- **A finite crystallographic root pairing over a domain of characteristic zero which has a base
is reduced.** A base in the sense of Mathlib's `RootPairing.Base` contains bases of both the roots
and the coroots, which excludes the nonreduced root systems. -/
theorem Base.isReduced (b : P.Base) : P.IsReduced := by
  refine P.isReduced_of_forall_isIndivisible fun j i hj ↦ ?_
  rcases Base.IsPos.or_neg b i with hi | hi
  · rw [Base.isPos_iff] at hi
    exact b.root_ne_two_smul_root_of_height_eq _ i j (Int.toNat_of_nonneg hi.le).symm hj
  · rw [Base.isPos_iff] at hi
    refine b.root_ne_two_smul_root_of_height_eq _ (P.reflectionPerm i i) (P.reflectionPerm j j)
      (Int.toNat_of_nonneg hi.le).symm ?_
    rw [root_reflectionPerm, root_reflectionPerm, reflection_apply_self, reflection_apply_self, hj,
      smul_neg]

/-- The roots of the indivisible subsystem span the same space as all the roots. -/
theorem span_root_indivisible :
    span R (range P.indivisible.root) = span R (range P.root) := by
  refine le_antisymm (span_mono ?_) (span_le.mpr ?_)
  · rintro - ⟨i, rfl⟩
    exact ⟨i, (P.indivisible_root i).symm⟩
  · rintro - ⟨i, rfl⟩
    obtain ⟨j, h | h⟩ := P.exists_isIndivisible_root_eq_or_eq_two_smul i <;> rw [h]
    · exact subset_span ⟨j, P.indivisible_root j⟩
    · exact smul_mem _ _ (subset_span ⟨j, P.indivisible_root j⟩)

/-- The indivisible subsystem has the same reflections as the root pairing: the reflection at
`2α` is the reflection at `α`. -/
theorem range_reflection_indivisible : range P.indivisible.reflection = range P.reflection := by
  have : IsReflexive R M := .of_isPerfPair P.toLinearMap
  have : IsReflexive R N := .of_isPerfPair P.flip.toLinearMap
  have : HasUniqueDiv M := .of_isTorsionFree R M
  have : HasUniqueDiv N := .of_isTorsionFree R N
  refine Subset.antisymm ?_ ?_
  · rintro - ⟨i, rfl⟩
    exact ⟨i, (P.indivisible_reflection i).symm⟩
  · rintro - ⟨i, rfl⟩
    obtain ⟨j, h | h⟩ := P.exists_isIndivisible_root_eq_or_eq_two_smul i
    · exact ⟨j, by rw [indivisible_reflection, P.root.injective h]⟩
    · exact ⟨j, by rw [indivisible_reflection, P.reflection_eq_of_root_eq_smul h]⟩

/-- The indivisible subsystem has the same Weyl group as the root pairing, as a group of linear
automorphisms of the weight space. -/
theorem range_weylGroup_weightHom_indivisible :
    ((Equiv.weightHom P.indivisible).domRestrict P.indivisible.weylGroup).range =
      ((Equiv.weightHom P).domRestrict P.weylGroup).range := by
  rw [range_weylGroup_weightHom, range_weylGroup_weightHom, range_reflection_indivisible]

/-- Every element of the Weyl group acts on the weight space as an element of the Weyl group of
the indivisible subsystem. -/
theorem exists_weylGroup_indivisible_smul_eq (w : P.weylGroup) :
    ∃ w' : P.indivisible.weylGroup, ∀ x : M, w' • x = w • x := by
  have hw : Equiv.weightHom P w ∈ ((Equiv.weightHom P).domRestrict P.weylGroup).range := ⟨w, rfl⟩
  rw [← range_weylGroup_weightHom_indivisible] at hw
  obtain ⟨w', hw'⟩ := hw
  -- The action of an automorphism on the weight space is defined as `Equiv.weightHom`.
  exact ⟨w', fun x ↦ congr($hw' x)⟩

/-- Every element of the Weyl group of the indivisible subsystem acts on the weight space as an
element of the Weyl group. -/
theorem exists_weylGroup_smul_eq_indivisible (w' : P.indivisible.weylGroup) :
    ∃ w : P.weylGroup, ∀ x : M, w • x = w' • x := by
  have hw' : Equiv.weightHom P.indivisible w' ∈
      ((Equiv.weightHom P.indivisible).domRestrict P.indivisible.weylGroup).range := ⟨w', rfl⟩
  rw [range_weylGroup_weightHom_indivisible] at hw'
  obtain ⟨w, hw⟩ := hw'
  -- The action of an automorphism on the weight space is defined as `Equiv.weightHom`.
  exact ⟨w, fun x ↦ congr($hw x)⟩

/-- Every root is a nonnegative or a nonpositive integer combination of the simple roots of a
base of the indivisible subsystem. -/
theorem root_mem_or_neg_mem_closure_indivisible (b : P.indivisible.Base) (i : ι) :
    P.root i ∈ AddSubmonoid.closure (P.indivisible.root '' b.support) ∨
      -P.root i ∈ AddSubmonoid.closure (P.indivisible.root '' b.support) := by
  obtain ⟨j, h | h⟩ := P.exists_isIndivisible_root_eq_or_eq_two_smul i
  · rw [h, ← P.indivisible_root j]
    exact b.root_mem_or_neg_mem j
  · rw [h, two_smul, neg_add, ← P.indivisible_root j]
    exact (b.root_mem_or_neg_mem j).imp (fun h ↦ add_mem h h) fun h ↦ add_mem h h

end Crystallographic

/-! ### Ordered rings -/

section OrderedRing

variable [LinearOrder R] [IsStrictOrderedRing R] [Finite ι] [P.IsCrystallographic]

variable {P} in
/-- An automorphism `w` carrying every indivisible root positive for `f` to a root positive for `g`
carries the positive system of `f` onto that of `g`, provided `f` vanishes on no root:
`g (w α) > 0` exactly when `f α > 0`, for every root `α`. -/
theorem pos_apply_smul_root_iff_of_forall_isIndivisible {f g : Dual R M} {w : P.Aut}
    (hf : ∀ i, f (P.root i) ≠ 0)
    (h : ∀ i, P.IsIndivisible i → 0 < f (P.root i) → 0 < g (w • P.root i)) (i : ι) :
    0 < g (w • P.root i) ↔ 0 < f (P.root i) := by
  -- A root is an indivisible root or twice one, and doubling preserves the signs of `f` and `g`.
  have hpos (i : ι) (hi : 0 < f (P.root i)) : 0 < g (w • P.root i) := by
    obtain ⟨j, hj | hj⟩ := P.exists_isIndivisible_root_eq_or_eq_two_smul i <;>
      rw [hj] at hi ⊢
    · exact h j j.property hi
    · rw [smul_comm, map_smul, smul_eq_mul, mul_pos_iff_of_pos_left zero_lt_two]
      rw [map_smul, smul_eq_mul, mul_pos_iff_of_pos_left zero_lt_two] at hi
      exact h j j.property hi
  -- The negative of a root on which `f` is negative is a root on which `f` is positive.
  refine ⟨fun hg ↦ (hf i).lt_or_gt.resolve_left fun hneg ↦ ?_, hpos i⟩
  have := hpos (P.reflectionPerm i i) (by simpa using hneg)
  rw [root_reflectionPerm, reflection_apply_self, smul_neg, map_neg, neg_pos] at this
  exact this.not_gt hg

end OrderedRing

/-! ### Fields -/

section Field

variable {K : Type*} [Field K] [CharZero K] [Module K M] [Module K N] (P : RootPairing ι K M N)
  [Finite ι] [P.IsCrystallographic]

/-- Over a field, the coroots of the indivisible subsystem span the same space as all the
coroots: the coroot of `2α` is half that of `α`. -/
theorem span_coroot_indivisible :
    span K (range P.indivisible.coroot) = span K (range P.coroot) := by
  refine le_antisymm (span_mono ?_) (span_le.mpr ?_)
  · rintro - ⟨i, rfl⟩
    exact ⟨i, (P.indivisible_coroot i).symm⟩
  · rintro - ⟨i, rfl⟩
    obtain ⟨j, h | h⟩ := P.exists_isIndivisible_root_eq_or_eq_two_smul i
    · rw [P.root.injective h]
      exact subset_span ⟨j, P.indivisible_coroot j⟩
    · have : HasUniqueDiv M := .of_isTorsionFree K M
      have : HasUniqueDiv N := .of_isTorsionFree K N
      have hc : P.coroot j = (2 : K) • P.coroot i := coroot_eq_smul_coroot_iff.mpr h
      have hc' : P.coroot i = (2 : K)⁻¹ • P.coroot j := by
        rw [hc, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      rw [hc']
      exact smul_mem _ _ (subset_span ⟨j, P.indivisible_coroot j⟩)

/-- Over a field, the indivisible subsystem of a finite crystallographic root system is a root
system. -/
instance instIsRootSystemIndivisible [P.IsRootSystem] : P.indivisible.IsRootSystem where
  span_root_eq_top := by rw [span_root_indivisible, IsRootSystem.span_root_eq_top]
  span_coroot_eq_top := by rw [span_coroot_indivisible, IsRootSystem.span_coroot_eq_top]

end Field

/-! ### Positive systems -/

section PositiveSystem

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Module K M] [Module K N]
  (P : RootPairing ι K M N) [Finite ι] [P.IsCrystallographic]

omit [Finite ι] [P.IsCrystallographic] in
variable {P} in
/-- If a linear form `f` is positive on the simple roots of a base of the indivisible subsystem,
then it is positive on every root that is a nonnegative integer combination of them. -/
theorem pos_apply_root_of_mem_closure_indivisible {b : P.indivisible.Base} {f : Dual K M}
    (hf : ∀ i ∈ b.support, 0 < f (P.indivisible.root i)) {i : ι}
    (hi : P.root i ∈ AddSubmonoid.closure (P.indivisible.root '' b.support)) :
    0 < f (P.root i) := by
  refine (AddSubmonoid.mem_closure_image_pos_iff P.root (f : M →+ K) i (P.ne_zero i)).mp
    (AddSubmonoid.closure_mono ?_ hi)
  rintro - ⟨j, hj, rfl⟩
  rw [indivisible_root]
  exact ⟨j, by simpa using hf j hj, rfl⟩

omit [Finite ι] [P.IsCrystallographic] in
variable {P} in
/-- If a linear form `f` is positive on the simple roots of a base of the indivisible subsystem,
then it is negative on every root that is a nonpositive integer combination of them. -/
theorem apply_root_neg_of_neg_mem_closure_indivisible {b : P.indivisible.Base} {f : Dual K M}
    (hf : ∀ i ∈ b.support, 0 < f (P.indivisible.root i)) {i : ι}
    (hi : -P.root i ∈ AddSubmonoid.closure (P.indivisible.root '' b.support)) :
    f (P.root i) < 0 := by
  simpa using pos_apply_root_of_mem_closure_indivisible hf (i := P.reflectionPerm i i)
    (by rwa [root_reflectionPerm, reflection_apply_self])

variable {P} in
/-- If a linear form `f` is positive on the simple roots of a base of the indivisible subsystem,
then a root is positive under `f` exactly when it is a nonnegative integer combination of the
simple roots. -/
theorem pos_apply_root_iff_mem_closure_indivisible {b : P.indivisible.Base} {f : Dual K M}
    (hf : ∀ i ∈ b.support, 0 < f (P.indivisible.root i)) (i : ι) :
    0 < f (P.root i) ↔ P.root i ∈ AddSubmonoid.closure (P.indivisible.root '' b.support) :=
  ⟨fun h ↦ (P.root_mem_or_neg_mem_closure_indivisible b i).resolve_right fun hi ↦
    (apply_root_neg_of_neg_mem_closure_indivisible hf hi).not_gt h,
    pos_apply_root_of_mem_closure_indivisible hf⟩

variable {P} in
/-- A linear form that is positive on the simple roots of a base of the indivisible subsystem
vanishes on no root. -/
theorem apply_root_ne_zero_of_forall_mem_support {b : P.indivisible.Base} {f : Dual K M}
    (hf : ∀ i ∈ b.support, 0 < f (P.indivisible.root i)) (i : ι) : f (P.root i) ≠ 0 := by
  rcases P.root_mem_or_neg_mem_closure_indivisible b i with hi | hi
  · exact (pos_apply_root_of_mem_closure_indivisible hf hi).ne'
  · exact (apply_root_neg_of_neg_mem_closure_indivisible hf hi).ne

/-- Every root is a positive multiple of an indivisible root. -/
private theorem exists_isIndivisible_root_eq_pos_smul (i : ι) :
    ∃ j : {i // P.IsIndivisible i}, ∃ c : K, 0 < c ∧ P.root i = c • P.root j := by
  obtain ⟨j, h | h⟩ := P.exists_isIndivisible_root_eq_or_eq_two_smul i
  · exact ⟨j, 1, one_pos, by rw [h, one_smul]⟩
  · exact ⟨j, 2, two_pos, h⟩

variable {P} in
/-- In a finite crystallographic root pairing, a root that is a positive multiple of an indivisible
root `α` is `α` or `2α`. -/
theorem root_eq_or_eq_two_smul_of_isIndivisible {i j : ι} (hi : P.IsIndivisible i) {c : K}
    (hc : 0 < c) (h : P.root j = c • P.root i) :
    P.root j = P.root i ∨ P.root j = (2 : K) • P.root i := by
  obtain ⟨k, hk⟩ := P.exists_isIndivisible_root_eq_or_eq_two_smul j
  obtain ⟨d, hd, hkd⟩ : ∃ d : K, 0 < d ∧ P.root k = d • P.root i := by
    rcases hk with hk | hk
    · exact ⟨c, hc, hk ▸ h⟩
    · refine ⟨2⁻¹ * c, by positivity, ?_⟩
      rw [mul_smul, ← h, hk, inv_smul_smul₀ two_ne_zero]
  have hdep : ¬ LinearIndependent K ![P.indivisible.root ⟨i, hi⟩, P.indivisible.root k] := by
    rw [LinearIndependent.pair_iff]
    push Not
    exact ⟨d, -1, by simp [hkd], fun _ ↦ by simp⟩
  have hki : P.root k = P.root i := by
    rcases IsReduced.eq_or_eq_neg _ _ hdep with h' | h'
    · simpa using h'.symm
    · refine absurd ?_ (smul_ne_zero (by positivity : d + 1 ≠ 0) (P.ne_zero i))
      have h' : P.root i = -P.root k := by simpa using h'
      rw [add_smul, ← hkd, one_smul, h', add_neg_cancel]
  rwa [hki] at hk

variable {P} in
/-- Let `f` be a linear form vanishing on no root, `α` a simple root for `f` of the indivisible
subsystem, and `β` a root positive for `f` that is not proportional to `α`. Then `f` is positive on
every root of the form `q β + r α` with `q > 0`. -/
theorem pos_apply_root_of_root_eq_smul_add_smul {f : Dual K M} (hf : ∀ k, f (P.root k) ≠ 0)
    {i : {i // P.IsIndivisible i}} (hi : i ∈ P.indivisible.simpleSystem f) {j k : ι}
    (hj : 0 < f (P.root j)) (hji : P.root j ∉ K ∙ P.root i) {q r : K} (hq : 0 < q)
    (hk : P.root k = q • P.root j + r • P.root i) : 0 < f (P.root k) := by
  obtain ⟨j', c, hc, hj'⟩ := P.exists_isIndivisible_root_eq_pos_smul j
  obtain ⟨k', d, hd, hk'⟩ := P.exists_isIndivisible_root_eq_pos_smul k
  rw [hj', map_smul, smul_eq_mul] at hj
  have hne : j' ≠ i := by
    rintro rfl
    exact hji (hj' ▸ smul_mem _ _ (mem_span_singleton_self _))
  have hroot : P.indivisible.root k' =
      (d⁻¹ * (q * c)) • P.indivisible.root j' + (d⁻¹ * r) • P.indivisible.root i := by
    simp only [indivisible_root]
    rw [← inv_smul_smul₀ hd.ne' (P.root k'), ← hk', hk, hj']
    module
  have h := mem_positiveSystem_of_root_eq_smul_add_smul (fun l ↦ by simpa using hf l) hi
    (by simpa using pos_of_mul_pos_right hj hc.le) hne (by positivity) hroot
  rw [hk', map_smul, smul_eq_mul]
  exact mul_pos hd (by simpa using h)

/-- **The base of a positive system.** For a linear form `f` that vanishes on no root, there is a
base of the indivisible subsystem whose nonnegative integer combinations contain exactly the roots
on which `f` is positive. -/
theorem exists_base_indivisible_forall_pos_iff [P.IsRootSystem] (f : Dual K M)
    (hf : ∀ i, f (P.root i) ≠ 0) :
    ∃ b : P.indivisible.Base, ∀ i,
      0 < f (P.root i) ↔ P.root i ∈ AddSubmonoid.closure (P.indivisible.root '' b.support) := by
  let := P.indivisible.indexNeg
  have hf' (i : {i // P.IsIndivisible i}) : f (P.indivisible.root i) ≠ 0 := by
    simpa using hf i
  let s := IsAddIndecomposable.baseOf P.indivisible.root (f : M →+ K)
  let b := Base.mk' P.indivisible s (P.indivisible.linearIndepOn_root_baseOf' f hf')
    fun i ↦ IsAddIndecomposable.mem_or_neg_mem_closure_baseOf P.indivisible.root _ i (hf' i)
      (by simp)
  refine ⟨b, pos_apply_root_iff_mem_closure_indivisible fun j hj ↦ ?_⟩
  exact IsAddIndecomposable.baseOf_subset_pos _ _ ((Base.mem_support_mk' ..).mp hj)

/-- **The positive system of a base.** Every base of the indivisible subsystem arises from a
positive system: some linear form vanishing on no root is positive on a root exactly when the root
is a nonnegative integer combination of the simple roots. -/
theorem exists_dual_forall_pos_iff_mem_closure_indivisible (b : P.indivisible.Base) :
    ∃ f : Dual K M, (∀ i, f (P.root i) ≠ 0) ∧ ∀ i,
      0 < f (P.root i) ↔ P.root i ∈ AddSubmonoid.closure (P.indivisible.root '' b.support) := by
  obtain ⟨f, hf⟩ := exists_dual_forall_apply_eq_one b.linearIndepOn_root
  have hpos (i) (hi : i ∈ b.support) : 0 < f (P.indivisible.root i) := by
    rw [hf i hi]
    exact one_pos
  exact ⟨f, apply_root_ne_zero_of_forall_mem_support hpos,
    pos_apply_root_iff_mem_closure_indivisible hpos⟩

end PositiveSystem

end RootPairing
