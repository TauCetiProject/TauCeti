/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import TauCeti.LinearAlgebra.RootSystem.Indivisible
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Bases
import TauCeti.Algebra.Order.Field.Pi
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Finite
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Restrict.WeylGroup
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# The Weyl group acts simply transitively on positive systems

Let `P` be a finite crystallographic root pairing over a linearly ordered field, possibly
nonreduced, such as the restricted roots `{±λ, ±2λ}` of `𝔰𝔲(n, 1)`. A *positive system* is the set
of roots on which a linear form `f` of the weight space, vanishing on no root, is positive. This
file proves that the Weyl group `W` acts simply transitively on the positive systems: for two such
forms `f` and `g` there is exactly one `w ∈ W` carrying the roots positive for `f` onto the roots
positive for `g` (`RootPairing.existsUnique_weylGroup_forall_pos_iff`). In particular only the
identity of `W` preserves a positive system (`RootPairing.eq_one_of_forall_pos_apply_smul_root`).
The roots need not span the weight space: the Weyl group is unchanged by restricting to the span of
the roots (`RootPairing.weylGroupRestrictScalars'Equiv`), where the roots form a root system.

For a reduced root system this is the simple transitivity of `W` on the bases
(`RootPairing.Base.existsUnique_map_eq`). The general case reduces to the indivisible subsystem
`P.indivisible`, which is reduced and has the same Weyl group acting on the weight space
(`RootPairing.range_weylGroup_weightHom_indivisible`): its elements correspond to those of `W`
(`RootPairing.exists_weylGroup_indivisible_smul_eq`,
`RootPairing.exists_weylGroup_smul_eq_indivisible`). Each positive system is cut out by a base of
`P.indivisible` (`RootPairing.exists_base_indivisible_forall_pos_iff`), and every root is an
indivisible root or twice one, so an automorphism of `P` carries the positive system of `f` onto
that of `g` as soon as it does so on the indivisible roots
(`RootPairing.pos_apply_smul_root_iff_of_forall_isIndivisible`).

## Main results

* `RootPairing.eq_one_of_forall_pos_apply_smul_root`: a Weyl-group element preserving a positive
  system is the identity.
* `RootPairing.existsUnique_weylGroup_forall_pos_iff`: **the Weyl group acts simply transitively
  on the positive systems.**
* `RootPairing.exists_regular_forall_root'_pos_and_neg`: every vector of the coroot space can be
  moved to a regular one without changing the sign of a root that is nonzero on it.
* `RootPairing.exists_dual_forall_pos_iff_pos_or_eq_zero_and_pos`: the lexicographic positive system
  of a vector and a regular vector of the coroot space.
* `RootPairing.pos_apply_root_and_notMem_span_of_root_eq_smul_add_smul`: the positive roots that are
  not proportional to a simple root `α` are stable under adding multiples of `α`.
* `RootPairing.subgroup_le_of_forall_mem_simpleSystem`: if the reflections permute a family of
  subgroups indexed by the roots, by conjugation with elements of a subgroup `S`, and `S` contains
  the members for the simple roots, then it contains all of them.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.5.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter II, §6.
-/

public section

open Module Set
open scoped Pointwise

namespace RootPairing

/-! ### Positive systems -/

section IsRootSystem

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] [AddCommGroup N] [Module K N] (P : RootPairing ι K M N) [Finite ι]
  [P.IsCrystallographic] [P.IsRootSystem]

/-- The indivisible roots positive for a linear form `f`, vanishing on no root, are the positive
roots of a base of the indivisible subsystem. -/
private theorem exists_base_indivisible_mem_posRoots_iff (f : Dual K M)
    (hf : ∀ i, f (P.root i) ≠ 0) :
    ∃ b : P.indivisible.Base, ∀ j, j ∈ TauCeti.posRoots P.indivisible b ↔ 0 < f (P.root j) := by
  obtain ⟨b, hb⟩ := P.exists_base_indivisible_forall_pos_iff f hf
  exact ⟨b, fun j ↦ by
    rw [TauCeti.mem_posRoots, b.isPos_iff_root_mem_closure, hb, indivisible_root]⟩

/-- The root-system case of `RootPairing.eq_one_of_forall_pos_apply_smul_root`. -/
private theorem eq_one_of_forall_pos_apply_smul_root_of_isRootSystem (f : Dual K M)
    (hf : ∀ i, f (P.root i) ≠ 0)
    {w : P.weylGroup} (h : ∀ i, 0 < f (P.root i) → 0 < f (w • P.root i)) : w = 1 := by
  obtain ⟨b, hb⟩ := P.exists_base_indivisible_mem_posRoots_iff f hf
  obtain ⟨w', hw'⟩ := P.exists_weylGroup_indivisible_smul_eq w
  -- The corresponding element of the Weyl group of the reduced indivisible subsystem keeps the
  -- positive roots of `b` positive, so it is the identity.
  have h1 : w' = 1 := TauCeti.eq_one_of_mapsTo_posRoots (b := b) fun j hj ↦ by
    rw [hb, root_indivisible_weylGroupToPerm, hw']
    exact h j ((hb j).mp hj)
  exact weylGroup.eq_one_of_smul_eq_self fun x ↦ by rw [← hw' x, h1, one_smul]

/-- The existence part of `RootPairing.existsUnique_weylGroup_forall_pos_iff` for a root system. -/
private theorem exists_weylGroup_forall_pos_iff_of_isRootSystem (f g : Dual K M)
    (hf : ∀ i, f (P.root i) ≠ 0) (hg : ∀ i, g (P.root i) ≠ 0) :
    ∃ w : P.weylGroup, ∀ i, 0 < g (w • P.root i) ↔ 0 < f (P.root i) := by
  obtain ⟨bf, hbf⟩ := P.exists_base_indivisible_mem_posRoots_iff f hf
  obtain ⟨bg, hbg⟩ := P.exists_base_indivisible_mem_posRoots_iff g hg
  -- An element of the Weyl group of the indivisible subsystem carrying the positive roots of `bf`
  -- to those of `bg`, and the element of the Weyl group acting in the same way.
  obtain ⟨w', hw'⟩ := bf.exists_mapsTo_posRoots bg
  obtain ⟨w, hw⟩ := P.exists_weylGroup_smul_eq_indivisible w'
  exact ⟨w, pos_apply_smul_root_iff_of_forall_isIndivisible hf fun j hj hfj ↦ by
    have := (hbg _).mp (hw' ((hbf ⟨j, hj⟩).mpr hfj))
    rwa [root_indivisible_weylGroupToPerm, ← hw] at this⟩

end IsRootSystem

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] [AddCommGroup N] [Module K N] (P : RootPairing ι K M N) [Finite ι]

/-- A vector `v` of the coroot space can be moved to a regular vector `w`, one on which no root
vanishes, without changing the sign of a root that is nonzero on `v`. -/
theorem exists_regular_forall_root'_pos_and_neg (v : N) :
    ∃ w : N, (∀ i, P.root' i w ≠ 0) ∧ (∀ i, 0 < P.root' i v → 0 < P.root' i w) ∧
      ∀ i, P.root' i v < 0 → P.root' i w < 0 := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨w, hpos, hw⟩ := TauCeti.exists_forall_pos_and_forall_notMem v
    ((Finset.univ.filter fun i ↦ 0 < P.root' i v).image P.root') (by simp)
    (Finset.univ.image fun i ↦ LinearMap.ker (P.root' i)) (by
      simp only [Finset.forall_mem_image, Finset.mem_univ, forall_const, ne_eq,
        LinearMap.ker_eq_top]
      exact fun i h ↦ by simpa using LinearMap.congr_fun h (P.coroot i))
  have hpos (i : ι) (hi : 0 < P.root' i v) : 0 < P.root' i w :=
    hpos _ (Finset.mem_image_of_mem _ (by simpa using hi))
  refine ⟨w, fun i ↦ by simpa using hw _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hpos,
    fun i hi ↦ ?_⟩
  -- Apply the positive case to the opposite root.
  simpa [root'_reflectionPerm_self] using
    hpos (P.reflectionPerm i i) (by simpa [root'_reflectionPerm_self] using hi)

/-- A linear form of the weight space and its restriction to the span of the roots have the same
values on the roots. -/
private theorem domRestrict_restrictScalars'_root (f : Dual K M) (i : ι) :
    f.domRestrict (.span K (range P.root)) ((P.restrictScalars' K).root i) = f (P.root i) := by
  rw [LinearMap.domRestrict_apply, restrictScalars_coe_root]

/-- A linear form of the weight space and its restriction to the span of the roots have the same
values on the images of the roots under corresponding elements of the two Weyl groups. -/
private theorem domRestrict_weylGroupRestrictScalars'Equiv_smul_root (f : Dual K M)
    (w : P.weylGroup) (i : ι) :
    f.domRestrict (.span K (range P.root))
      (P.weylGroupRestrictScalars'Equiv K w • (P.restrictScalars' K).root i) =
        f (w • P.root i) := by
  rw [LinearMap.domRestrict_apply, coe_weylGroupRestrictScalars'Equiv_smul,
    restrictScalars_coe_root]

/-- For a vector `v` and a regular vector `p` of the coroot space there is a linear form that
vanishes on no root, whose positive roots are the roots positive on `v` and, among the roots that
vanish on `v`, those positive on `p`. -/
theorem exists_dual_forall_pos_iff_pos_or_eq_zero_and_pos (v : N) {p : N}
    (hp : ∀ i, P.root' i p ≠ 0) : ∃ f : Dual K M, (∀ i, f (P.root i) ≠ 0) ∧
      ∀ i, 0 < f (P.root i) ↔ 0 < P.root' i v ∨ P.root' i v = 0 ∧ 0 < P.root' i p := by
  obtain ⟨c, -, h⟩ :=
    TauCeti.exists_pos_forall_pos_add_mul (fun i ↦ P.root' i v) fun i ↦ P.root' i p
  have hf (i : ι) :
      P.toLinearMap.flip (v + c • p) (P.root i) = P.root' i v + c * P.root' i p := by
    simp [root']
  -- A root that fails the condition has a negative that satisfies it.
  have hneg (i : ι) (hi : ¬ (0 < P.root' i v ∨ P.root' i v = 0 ∧ 0 < P.root' i p)) :
      P.root' i v + c * P.root' i p < 0 := by
    have := h (P.reflectionPerm i i) (by
      simp only [root'_reflectionPerm_self, LinearMap.neg_apply]
      grind)
    simp only [root'_reflectionPerm_self, LinearMap.neg_apply] at this
    linarith
  refine ⟨P.toLinearMap.flip (v + c • p), fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hf]
    by_cases hi : 0 < P.root' i v ∨ P.root' i v = 0 ∧ 0 < P.root' i p
    · exact (h i hi).ne'
    · exact (hneg i hi).ne
  · rw [hf]
    exact ⟨fun hi ↦ not_not.mp fun hi' ↦ (hneg i hi').not_gt hi, h i⟩

variable {P} in
/-- Let `f` be a linear form vanishing on no root of a finite reduced root pairing, and `V` a family
of subgroups of a group indexed by the roots. Let `S` be a subgroup that contains `V a` for every
simple root `a` for `f`, and that contains for each of these roots an element which conjugates every
`V b` onto `V (s_a b)`. Then `S` contains every `V b`. -/
theorem subgroup_le_of_forall_mem_simpleSystem [P.IsReduced] {G : Type*} [Group G] {f : Dual K M}
    (hf : ∀ i, f (P.root i) ≠ 0) {V : ι → Subgroup G} {S : Subgroup G}
    (h : ∀ i ∈ P.simpleSystem f, V i ≤ S)
    (hS : ∀ i ∈ P.simpleSystem f, ∃ m ∈ S, ∀ j,
      ConjAct.toConjAct m • V j = V (P.reflectionPerm i j)) (j : ι) : V j ≤ S := by
  have key : ∀ w ∈ Subgroup.closure (weylGroup.ofIdx P '' P.simpleSystem f),
      ∀ k, V (P.weylGroupToPerm w k) ≤ S ↔ V k ≤ S := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem w hw =>
      obtain ⟨i, hi, rfl⟩ := hw
      intro k
      obtain ⟨m, hmS, hm⟩ := hS i hi
      rw [weylGroupToPerm_ofIdx_apply, ← hm k]
      nth_rw 1 [← Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hmS)]
      exact Subgroup.pointwise_smul_le_pointwise_smul_iff
    | one => simp
    | mul v w _ _ hv hw => exact fun k ↦ by rw [map_mul, Equiv.Perm.mul_apply, hv, hw]
    | inv w _ hw => exact fun k ↦ by rw [← hw, map_inv, ← Equiv.Perm.mul_apply,
        mul_inv_cancel, Equiv.Perm.one_apply]
  obtain ⟨w, hw, hwj⟩ := exists_weylGroupToPerm_mem_simpleSystem hf j
  exact (key w hw j).mp (h _ hwj)

variable [P.IsCrystallographic]

variable {P} in
/-- Let `f` be a linear form vanishing on no root, `α` a simple root for `f` of the indivisible
subsystem, `β` a multiple of `α`, and `γ` a root positive for `f` that is not proportional to `α`.
Then every root of the form `p β + q γ` with `q > 0` is positive for `f` and not proportional
to `α`. -/
theorem pos_apply_root_and_notMem_span_of_root_eq_smul_add_smul {f : Dual K M}
    (hf : ∀ k, f (P.root k) ≠ 0) {i : {i // P.IsIndivisible i}}
    (hi : i ∈ P.indivisible.simpleSystem f) {j k l : ι} {c p q : K} (hj : P.root j = c • P.root i)
    (hk : 0 < f (P.root k)) (hki : P.root k ∉ K ∙ P.root i) (hq : 0 < q)
    (hl : P.root l = p • P.root j + q • P.root k) :
    0 < f (P.root l) ∧ P.root l ∉ K ∙ P.root i := by
  have hl' : P.root l = q • P.root k + (p * c) • P.root i := by rw [hl, hj, mul_smul, add_comm]
  refine ⟨pos_apply_root_of_root_eq_smul_add_smul hf hi hk hki hq hl', fun hli ↦ hki ?_⟩
  rw [hl'] at hli
  exact (Submodule.smul_mem_iff _ hq.ne').mp ((Submodule.add_mem_iff_left _
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))).mp hli)

/-- **A Weyl-group element preserving a positive system is the identity.** If a linear form `f`
vanishes on no root and `w ∈ W` keeps every root positive for `f` positive, then `w = 1`. The roots
need not span the weight space. -/
theorem eq_one_of_forall_pos_apply_smul_root (f : Dual K M) (hf : ∀ i, f (P.root i) ≠ 0)
    {w : P.weylGroup} (h : ∀ i, 0 < f (P.root i) → 0 < f (w • P.root i)) : w = 1 := by
  -- Restrict to the span of the roots, where the roots form a root system with the same Weyl group
  -- acting in the same way on the roots.
  refine (map_eq_one_iff _ (P.weylGroupRestrictScalars'Equiv K).injective).mp <|
    (P.restrictScalars' K).eq_one_of_forall_pos_apply_smul_root_of_isRootSystem
      (f.domRestrict (.span K (range P.root))) (fun i ↦ ?_) fun i ↦ ?_
  · rw [domRestrict_restrictScalars'_root]
    exact hf i
  · rw [domRestrict_restrictScalars'_root, domRestrict_weylGroupRestrictScalars'Equiv_smul_root]
    exact h i

/-- **The Weyl group acts simply transitively on the positive systems.** For linear forms `f` and
`g` of the weight space vanishing on no root, exactly one element `w` of the Weyl group carries
the roots positive for `f` onto the roots positive for `g`: `g (w α) > 0` exactly when `f α > 0`,
for every root `α`. The roots need not span the weight space. -/
theorem existsUnique_weylGroup_forall_pos_iff (f g : Dual K M) (hf : ∀ i, f (P.root i) ≠ 0)
    (hg : ∀ i, g (P.root i) ≠ 0) :
    ∃! w : P.weylGroup, ∀ i, 0 < g (w • P.root i) ↔ 0 < f (P.root i) := by
  obtain ⟨w', hw'⟩ := (P.restrictScalars' K).exists_weylGroup_forall_pos_iff_of_isRootSystem _ _
    (fun i ↦ (P.domRestrict_restrictScalars'_root f i).trans_ne (hf i))
    (fun i ↦ (P.domRestrict_restrictScalars'_root g i).trans_ne (hg i))
  obtain ⟨w, rfl⟩ := (P.weylGroupRestrictScalars'Equiv K).surjective w'
  have hw (i : ι) : 0 < g (w • P.root i) ↔ 0 < f (P.root i) := by
    rw [← domRestrict_weylGroupRestrictScalars'Equiv_smul_root, hw',
      domRestrict_restrictScalars'_root]
  refine ⟨w, hw, fun v hv ↦ ?_⟩
  -- If `v` also does, then `w⁻¹ v` preserves the positive system of `f`.
  refine (inv_mul_eq_one.mp (P.eq_one_of_forall_pos_apply_smul_root f hf fun i hi ↦ ?_)).symm
  have := (hw (P.weylGroupToPerm w⁻¹ (P.weylGroupToPerm v i))).mp
  simp only [← weylGroup_apply_root, smul_inv_smul, mul_smul] at this ⊢
  exact this ((hv i).mpr hi)

end RootPairing
