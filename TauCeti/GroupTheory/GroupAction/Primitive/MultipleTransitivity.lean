/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import TauCeti.GroupTheory.NormalSubgroup.Socle
public import TauCeti.GroupTheory.TrivialIntersection
import TauCeti.Algebra.Group.Action.Faithful
import TauCeti.GroupTheory.GroupAction.FixedPoints
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.GroupTheory.GroupAction.MultipleTransitivity
import TauCeti.GroupTheory.GroupAction.Primitive.Basic
import TauCeti.GroupTheory.GroupAction.Primitive.Socle
import TauCeti.GroupTheory.GroupAction.Regular.MultipleTransitivity
import TauCeti.RepresentationTheory.FrobeniusGroup.Basic

/-!
# Normal subgroups of doubly transitive groups

Let a group `G` act doubly transitively on `Ω`. This file proves Burnside's theorem: a finite
minimal normal subgroup `N` of `G` that acts faithfully on `Ω` is either regular and elementary
abelian, or a simple group that is not commutative and acts primitively and not regularly. If `G`
acts faithfully, then `N` contains its centralizer, so it is the only minimal normal subgroup of
`G` and is contained in every nontrivial normal subgroup.

## Regular or primitive

Let `N` be a normal subgroup of `G`. Suppose that `N` has a block `B` other than `Ω` that is
minimal among its blocks with at least two points. Then an element of `N` fixing two distinct
points fixes every point. Indeed, call the translates `g • B`, for `g` in `G`, lines. Every line is
a minimal block of `N`, so two distinct lines share at most one point, and by double transitivity
any two points lie on a line. An element `n` of `N` fixing a point of a line maps the line to
itself. So if `n` fixes two distinct points `x` and `y` of a line `L`, and `z` is not on `L`, then
`n` preserves a line through `x` and `z` and a line through `y` and `z`; these lines are distinct
and both contain `z` and `n • z`, so `n • z = z`. There is a point `z` off `L`, and the same
argument for the pair `x`, `z` shows that `n` fixes the remaining points of `L`.

If `Ω` is finite and `N` does not act primitively, such a block exists as soon as `N` moves a
point, since `N` is then transitive.

Now let `N` act faithfully. If `Ω` is finite and `N` is not primitive, the stabilizer in `N` of a
point `a` is therefore a trivial-intersection subgroup of `N`. Let `N` be moreover a finite
minimal normal subgroup; it moves a point, so it is transitive. By Frobenius's theorem the
Frobenius kernel of that stabilizer, the identity together with the elements of `N` with no fixed
point, is a subgroup of `N`. It is invariant under conjugation by `G` and is not trivial, so it is
all of `N` by minimality, and the stabilizer of `a` in `N` is trivial. Hence `N` acts freely, and
so regularly, or primitively.

## Simple if not regular

Let `N` be a finite minimal normal subgroup of `G` acting faithfully and not freely, hence
primitively. If `N` is not a simple group, it has `(Nat.card Ω) ^ 2` elements
(`Subgroup.IsMinimalNormal.isSimpleGroup_or_natCard_eq_sq`), so its point stabilizers have
`Nat.card Ω` elements, which is coprime to `Nat.card Ω - 1`. They would fix every point
(`Subgroup.smul_eq_self_of_normal_of_coprime_natCard_stabilizer`) and be trivial, and `N` would
act freely. So `N` is simple.

## The two cases

A finite normal subgroup of `G` that acts faithfully acts freely if and only if it is commutative
(`Subgroup.isCancelSMul_iff_isMulCommutative_of_normal`). This separates the two cases of
Burnside's theorem: a finite minimal normal subgroup of `G` that acts faithfully and freely is
regular and elementary abelian (`Subgroup.exists_prime_pow_eq_one_of_normal_of_ne_bot`), and one
that does not act freely is primitive, simple and not commutative.

Let `G` act faithfully. A finite minimal normal subgroup of `G` that is commutative is its own
centralizer, and one that is not commutative acts primitively and not freely, so its centralizer
is trivial. A nontrivial finite normal subgroup of `G` contains a minimal normal subgroup of `G`,
which is finite, and hence contains its own centralizer. For a finite minimal normal subgroup `N`
this gives, through `Subgroup.IsMinimalNormal.eq_of_centralizer_le`,
`Subgroup.IsMinimalNormal.socle_eq_of_centralizer_le` and
`Subgroup.IsMinimalNormal.le_of_centralizer_le`, that `N` is the only minimal normal subgroup of
`G`, is the socle of `G`, and is contained in every nontrivial normal subgroup of `G`. In
particular the socle of a finite group acting faithfully and doubly transitively on at least two
points is a minimal normal subgroup, and the two cases can be stated for it.

Double transitivity and primitivity are Mathlib's `MulAction.IsMultiplyPretransitive G Ω 2` and
`MulAction.IsPreprimitive`, which ask for no minimum number of points, and an action is free when
it is `IsCancelSMul`.

## Main results

* `Subgroup.smul_eq_self_of_normal_of_minimal_isBlock_nontrivial`: in a doubly transitive action,
  let a normal subgroup have a block other than the whole type that is minimal among its blocks
  with at least two points; then an element of it fixing two distinct points fixes every point.
* `Subgroup.smul_eq_self_of_normal_of_not_isPreprimitive`: in a doubly transitive action on a
  finite type, the same holds for a normal subgroup that does not act primitively.
* `Subgroup.isTISubgroup_stabilizer_of_normal_of_not_isPreprimitive`: if moreover the normal
  subgroup acts faithfully, its point stabilizers are trivial-intersection subgroups of it.
* `Subgroup.IsMinimalNormal.isCancelSMul_or_isPreprimitive`: a finite minimal normal subgroup of a
  group acting doubly transitively acts freely or primitively, if it acts faithfully.
* `Subgroup.IsMinimalNormal.isSimpleGroup_of_not_isCancelSMul`: a finite minimal normal subgroup
  of a group acting doubly transitively is a simple group, if it acts faithfully and not freely.
* `Subgroup.IsMinimalNormal.isMulCommutative_or_isSimpleGroup`: **Burnside's theorem**. A finite
  minimal normal subgroup of a group acting doubly transitively, if it acts faithfully, is regular
  and elementary abelian, or simple, not commutative, primitive and not free.
* `Subgroup.centralizer_le_self_of_normal_of_isMultiplyPretransitive_two`: a nontrivial finite
  normal subgroup of a group acting faithfully and doubly transitively contains its centralizer.
* `Subgroup.isMinimalNormal_socle_of_isMultiplyPretransitive_two`: the socle of a finite group
  acting faithfully and doubly transitively on at least two points is a minimal normal subgroup.
* `Subgroup.socle_le_of_normal_of_isMultiplyPretransitive_two`: the socle of a finite group
  acting faithfully and doubly transitively is contained in every nontrivial normal subgroup.
* `Subgroup.exists_isCancelSMul_or_isSimpleGroup_of_isMultiplyPretransitive_two`: a finite group
  acting faithfully and doubly transitively has a normal subgroup contained
  in every nontrivial normal subgroup that is regular and elementary abelian, or simple, not
  commutative, with trivial centralizer, primitive and not free.

## References

* W. Burnside, *Theory of Groups of Finite Order*, 2nd ed., Cambridge University Press, 1911,
  §154.
* P. J. Cameron, *Finite permutation groups and finite simple groups*, Bull. London Math. Soc. 13
  (1981), 1-22, Proposition 5.2.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, Theorem 4.1B, Theorem 7.2C and Theorem 7.2E.
* P. J. Cameron, *Permutation Groups*, London Mathematical Society Student Texts 45, Cambridge
  University Press, 1999, Theorem 4.3.
-/

public section

namespace Subgroup

open MulAction
open scoped Pointwise

variable {G Ω : Type*} [Group G] [MulAction G Ω] {N : Subgroup G}

/-- Let `G` act doubly transitively on `Ω`, and let `N` be a normal subgroup of `G` with a block
`B` other than `Ω` that is minimal among the blocks of `N` with at least two points. An element of
`N` fixing two distinct points fixes every point. -/
theorem smul_eq_self_of_normal_of_minimal_isBlock_nontrivial [N.Normal]
    [IsMultiplyPretransitive G Ω 2] {B : Set Ω}
    (hB : Minimal (fun B : Set Ω ↦ IsBlock N B ∧ B.Nontrivial) B) (hBuniv : B ≠ Set.univ) {n : N}
    {x y : Ω} (hxy : x ≠ y) (hx : n • x = x) (hy : n • y = y) (w : Ω) : n • w = w := by
  have hmin := minimal_isBlock_nontrivial_smul_of_normal hB
  -- Call the translates of `B` lines. If `n` fixes two points of a line, it fixes every point `z`
  -- off that line: the lines through `z` and each of the two points are distinct.
  have key {x y z : Ω} {g : G} (hxy : x ≠ y) (hx : n • x = x) (hy : n • y = y)
      (hxL : x ∈ g • B) (hyL : y ∈ g • B) (hz : z ∉ g • B) : n • z = z := by
    obtain ⟨p, hxP, hzP⟩ := exists_mem_smul_set_and_mem_smul_set (G := G) hB.prop.2 x z
    obtain ⟨q, hyQ, hzQ⟩ := exists_mem_smul_set_and_mem_smul_set (G := G) hB.prop.2 y z
    refine smul_eq_self_of_minimal_isBlock_nontrivial_of_ne (hmin p) (hmin q) (fun hPQ ↦ hz ?_)
      hx hy hxP hyQ hzP hzQ
    exact (hmin g).prop.1.subset_of_minimal_of_nontrivial_inter (hmin q)
      ⟨x, ⟨hPQ ▸ hxP, hxL⟩, y, ⟨hyQ, hyL⟩, hxy⟩ hzQ
  -- A line `L` through `x` and `y`, and a point `z` off it, which `n` fixes.
  obtain ⟨g, hxL, hyL⟩ := exists_mem_smul_set_and_mem_smul_set (G := G) hB.prop.2 x y
  obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem (g • B)).mp
    (mt (Set.smul_set_eq_univ (a := g)).mp hBuniv)
  have hnz := key hxy hx hy hxL hyL hz
  by_cases hw : w ∈ g • B
  · -- A point `w ≠ x` of `L` is off the line `M` through `x` and `z`.
    obtain rfl | hxw := eq_or_ne x w
    · exact hx
    obtain ⟨k, hxM, hzM⟩ := exists_mem_smul_set_and_mem_smul_set (G := G) hB.prop.2 x z
    exact key (ne_of_mem_of_not_mem hxL hz) hx hnz hxM hzM fun hwM ↦
      hz ((hmin g).prop.1.subset_of_minimal_of_nontrivial_inter (hmin k)
        ⟨x, ⟨hxM, hxL⟩, w, ⟨hwM, hw⟩, hxw⟩ hzM)
  · exact key hxy hx hy hxL hyL hw

/-- Let `G` act doubly transitively on a finite type `Ω`, and let `N` be a normal subgroup of `G`
that does not act primitively on `Ω`. An element of `N` fixing two distinct points fixes every
point. -/
theorem smul_eq_self_of_normal_of_not_isPreprimitive [Finite Ω] [N.Normal]
    [IsMultiplyPretransitive G Ω 2] (hN : ¬ IsPreprimitive N Ω) {n : N} {x y : Ω} (hxy : x ≠ y)
    (hx : n • x = x) (hy : n • y = y) (w : Ω) : n • w = w := by
  -- If `N` moves a point, it is transitive, since `G` is primitive, and so has a minimal block.
  by_cases hfix : fixedPoints N Ω = Set.univ
  · exact mem_fixedPoints.mp (hfix.ge (Set.mem_univ w)) n
  have := isPreprimitive_of_is_two_pretransitive (G := G) (α := Ω) inferInstance
  have : IsPretransitive N Ω := IsQuasiPreprimitive.isPretransitive_of_normal hfix
  obtain ⟨B, hB, hBuniv⟩ := exists_minimal_isBlock_nontrivial_ne_univ hN
  exact smul_eq_self_of_normal_of_minimal_isBlock_nontrivial hB hBuniv hxy hx hy w

/-- Let `G` act doubly transitively on a finite type `Ω`, and let `N` be a normal subgroup of `G`
that acts faithfully and not primitively on `Ω`. The stabilizer in `N` of a point is a
trivial-intersection subgroup of `N`. -/
theorem isTISubgroup_stabilizer_of_normal_of_not_isPreprimitive [Finite Ω] [N.Normal]
    [FaithfulSMul N Ω] [IsMultiplyPretransitive G Ω 2] (hN : ¬ IsPreprimitive N Ω) (a : Ω) :
    TauCeti.IsTISubgroup (stabilizer N a) :=
  TauCeti.isTISubgroup_stabilizer_iff.mpr fun _ _ _ hxa hn hx ↦ eq_of_smul_eq_smul fun w : Ω ↦
    (smul_eq_self_of_normal_of_not_isPreprimitive hN hxa.symm hn hx w).trans (one_smul N w).symm

/-- Let `G` act doubly transitively on `Ω`. A finite minimal normal subgroup of `G` that acts
faithfully on `Ω` acts freely, and so regularly, or primitively on `Ω`. -/
theorem IsMinimalNormal.isCancelSMul_or_isPreprimitive [Finite N] [FaithfulSMul N Ω]
    [IsMultiplyPretransitive G Ω 2] (hN : N.IsMinimalNormal) :
    IsCancelSMul N Ω ∨ IsPreprimitive N Ω := by
  have := hN.normal
  have := isPreprimitive_of_is_two_pretransitive (G := G) (α := Ω) inferInstance
  -- `N` is not trivial and acts faithfully, so it moves a point, and is therefore transitive.
  have := (nontrivial_iff_ne_bot N).mpr hN.ne_bot
  have hfix : fixedPoints N Ω ≠ Set.univ := TauCeti.fixedPoints_top N Ω ▸
    TauCeti.MulAction.fixedPoints_ne_univ_of_ne_bot (G := N) (α := Ω) (N := ⊤) top_ne_bot
  have : IsPretransitive N Ω := IsQuasiPreprimitive.isPretransitive_of_normal hfix
  refine or_iff_not_imp_right.mpr fun hprim ↦ isCancelSMul_iff_stabilizer_eq_bot.mpr fun a ↦ ?_
  have : Finite Ω := Finite.of_surjective (fun n : N ↦ n • a) (exists_smul_eq N a)
  -- By Frobenius's theorem the Frobenius kernel `K` of the stabilizer of `a` in `N` is a
  -- subgroup of `N`. It is not trivial, since `N` moves a point.
  have hTI := isTISubgroup_stabilizer_of_normal_of_not_isPreprimitive (G := G) hprim a
  have hK : TauCeti.frobeniusKernelSubgroup hTI ≠ ⊥ := by
    refine TauCeti.frobeniusKernelSubgroup_ne_bot hTI fun htop ↦ hfix ?_
    have ha (n : N) : n • a = a := mem_stabilizer_iff.mp (htop.ge (mem_top n))
    refine Set.eq_univ_of_forall fun b ↦ mem_fixedPoints.mpr fun n ↦ ?_
    obtain ⟨m, rfl⟩ := exists_smul_eq N a b
    rw [← mul_smul, ha, ha]
  -- `K` is invariant under conjugation by `G`, so it is all of `N`, and the stabilizer of `a`,
  -- which meets `K` trivially, is trivial.
  by_contra hstab
  refine TauCeti.frobeniusKernelSubgroup_ne_top hTI hstab (eq_top_iff.mpr ?_)
  rw [← hN.iSup_map_conjNormal_eq_top hK]
  refine iSup_le fun g ↦ map_le_iff_le_comap.mpr fun n hn ↦ ?_
  rw [← SetLike.mem_coe, TauCeti.coe_frobeniusKernelSubgroup] at hn
  rw [mem_comap, MonoidHom.coe_ofClass, ← SetLike.mem_coe, TauCeti.coe_frobeniusKernelSubgroup]
  exact TauCeti.conjNormal_mem_frobeniusKernel_stabilizer_iff.mpr hn

/-! ### Burnside's theorem -/

/-- Let `G` act doubly transitively on `Ω`. A finite minimal normal subgroup of `G` that acts
faithfully and not freely on `Ω` is a simple group. Indeed, it acts primitively, so if it is not
simple it has `(Nat.card Ω) ^ 2` elements; its point stabilizers then have `Nat.card Ω` elements,
which is coprime to `Nat.card Ω - 1`, so they fix every point. -/
theorem IsMinimalNormal.isSimpleGroup_of_not_isCancelSMul [Finite N] [FaithfulSMul N Ω]
    [IsMultiplyPretransitive G Ω 2] (hN : N.IsMinimalNormal) (h : ¬ IsCancelSMul N Ω) :
    IsSimpleGroup N := by
  have := hN.normal
  have := hN.isCancelSMul_or_isPreprimitive.resolve_left h
  refine hN.isSimpleGroup_or_natCard_eq_sq (Ω := Ω) |>.resolve_right fun hcard ↦ h ?_
  refine isCancelSMul_iff_stabilizer_eq_bot.mpr fun a ↦ ?_
  have : Finite Ω := Finite.of_surjective (fun n : N ↦ n • a) (exists_smul_eq N a)
  have : Nonempty Ω := ⟨a⟩
  -- The stabilizer of `a` in `N` has index `Nat.card Ω`, hence order `Nat.card Ω`.
  have hstab : Nat.card (stabilizer N a) = Nat.card Ω := by
    have hmul := (stabilizer N a).index_mul_card
    rw [index_stabilizer_of_transitive, hcard, sq] at hmul
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hmul
  have hcop : (Nat.card (stabilizer N a)).Coprime (Nat.card Ω - 1) := by
    rw [hstab, Nat.coprime_self_sub_right Nat.card_pos]
    exact Nat.coprime_one_right _
  -- So it fixes every point, and it is trivial because `N` acts faithfully.
  refine (eq_bot_iff_forall _).mpr fun n hn ↦ eq_of_smul_eq_smul fun w : Ω ↦ ?_
  rw [one_smul]
  exact smul_eq_self_of_normal_of_coprime_natCard_stabilizer hcop (mem_stabilizer_iff.mp hn) w

/-- **Burnside's theorem.** Let `G` act doubly transitively on `Ω`, and let `N` be a finite minimal
normal subgroup of `G` that acts faithfully on `Ω`. Then either `N` is regular and elementary
abelian, that is, `N` acts transitively and freely, is commutative, and there is a prime `p` with
`n ^ p = 1` for all `n : N`, and then the number of points is a power of `p`; or `N` acts
primitively and not freely, and is a simple group that is not commutative. -/
theorem IsMinimalNormal.isMulCommutative_or_isSimpleGroup [Finite N] [FaithfulSMul N Ω]
    [IsMultiplyPretransitive G Ω 2] (hN : N.IsMinimalNormal) :
    (IsPretransitive N Ω ∧ IsCancelSMul N Ω ∧ IsMulCommutative N ∧
        ∃ p : ℕ, p.Prime ∧ (∀ n : N, n ^ p = 1) ∧ ∃ d : ℕ, Nat.card Ω = p ^ d) ∨
      (IsPreprimitive N Ω ∧ ¬ IsCancelSMul N Ω ∧ IsSimpleGroup N ∧ ¬ IsMulCommutative N) := by
  have := hN.normal
  by_cases hfree : IsCancelSMul N Ω
  · -- The nontrivial subgroup `N` acts faithfully, so `Ω` has a point.
    have := (nontrivial_iff_ne_bot N).mpr hN.ne_bot
    have := FaithfulSMul.nonempty N Ω
    obtain ⟨htrans, hab⟩ := N.exists_prime_pow_eq_one_of_normal_of_ne_bot (Ω := Ω) hN.ne_bot
    exact Or.inl ⟨htrans, hfree, hab⟩
  · exact Or.inr ⟨hN.isCancelSMul_or_isPreprimitive.resolve_left hfree, hfree,
      hN.isSimpleGroup_of_not_isCancelSMul hfree,
      mt (isCancelSMul_iff_isMulCommutative_of_normal N).mpr hfree⟩

variable (Ω) in
/-- Let `G` act faithfully and doubly transitively on `Ω`. A nontrivial finite normal subgroup `N`
of `G` contains its centralizer. Indeed, `N` contains a minimal normal subgroup `M`, whose
centralizer contains that of `N`; if `M` is commutative it is its own centralizer, and otherwise
`M` acts primitively and not freely, so its centralizer is trivial.

In particular a finite minimal normal subgroup `N` of `G` is the only minimal normal subgroup of
`G`, is the socle of `G`, and is contained in every nontrivial normal subgroup of `G`: these are
`Subgroup.IsMinimalNormal.eq_of_centralizer_le`,
`Subgroup.IsMinimalNormal.socle_eq_of_centralizer_le` and
`Subgroup.IsMinimalNormal.le_of_centralizer_le`. -/
theorem centralizer_le_self_of_normal_of_isMultiplyPretransitive_two [FaithfulSMul G Ω]
    [IsMultiplyPretransitive G Ω 2] (N : Subgroup G) [N.Normal] [Finite N] (hN : N ≠ ⊥) :
    centralizer (N : Set G) ≤ N := by
  have := isPreprimitive_of_is_two_pretransitive (G := G) (α := Ω) inferInstance
  obtain ⟨M, hM, hMN⟩ := exists_isMinimalNormal_le hN
  have := hM.normal
  have : Finite M := Finite.of_injective _ (inclusion_injective hMN)
  refine (centralizer_le (SetLike.coe_subset_coe.mpr hMN)).trans (le_trans ?_ hMN)
  by_cases hfree : IsCancelSMul M Ω
  · have := (isCancelSMul_iff_isMulCommutative_of_normal M).mp hfree
    exact (centralizer_eq_self_of_normal_of_isMulCommutative Ω M hM.ne_bot).le
  · have := hM.isCancelSMul_or_isPreprimitive.resolve_left hfree
    exact (centralizer_eq_bot_of_isPreprimitive_of_not_isCancelSMul M hfree).trans_le bot_le

variable (Ω) in
/-- Let a finite group `G` act faithfully and doubly transitively on a type `Ω` with at least two
points. Then the socle of `G` is a minimal normal subgroup of `G`, and so the only one. -/
theorem isMinimalNormal_socle_of_isMultiplyPretransitive_two [Finite G] [Nontrivial Ω]
    [FaithfulSMul G Ω] [IsMultiplyPretransitive G Ω 2] : (socle G).IsMinimalNormal := by
  -- `G` is transitive on at least two points, so it is not trivial, and has a minimal normal
  -- subgroup `M`.
  have := isPretransitive_of_is_two_pretransitive (G := G) (α := Ω)
  have : Nontrivial G := (surjective_smul G (Classical.arbitrary Ω)).nontrivial
  obtain ⟨M, hM, -⟩ := exists_isMinimalNormal_le (M := (⊤ : Subgroup G)) top_ne_bot
  have := hM.normal
  rwa [hM.socle_eq_of_centralizer_le
    (centralizer_le_self_of_normal_of_isMultiplyPretransitive_two Ω M hM.ne_bot)]

variable (Ω) in
/-- Let a finite group `G` act faithfully and doubly transitively on `Ω`. Every nontrivial normal
subgroup of `G` contains the socle of `G`. -/
theorem socle_le_of_normal_of_isMultiplyPretransitive_two [Finite G] [FaithfulSMul G Ω]
    [IsMultiplyPretransitive G Ω 2] (M : Subgroup G) [M.Normal] (hM : M ≠ ⊥) : socle G ≤ M := by
  obtain _ | _ := subsingleton_or_nontrivial Ω
  · -- A group acting faithfully on at most one point is trivial, so it has no nontrivial subgroup.
    have := FaithfulSMul.subsingleton G Ω
    exact absurd (eq_bot_of_subsingleton M) hM
  have hS := isMinimalNormal_socle_of_isMultiplyPretransitive_two (G := G) Ω
  exact hS.le_of_centralizer_le
    (centralizer_le_self_of_normal_of_isMultiplyPretransitive_two Ω (socle G) hS.ne_bot)
    inferInstance hM

/-- **Burnside's theorem**, in its combined form. A finite group `G` acting faithfully and doubly
transitively on a type `Ω` has a normal subgroup contained in every nontrivial normal subgroup,
and it is either regular and elementary abelian, or a simple group that is not commutative, has
trivial centralizer, and acts primitively and not freely. When `Ω` has at least two points, this
subgroup is the socle of `G`; when `Ω` has at most one point, `G` is trivial and the first
alternative holds for the trivial subgroup. The statement combines
`Subgroup.isMinimalNormal_socle_of_isMultiplyPretransitive_two`,
`Subgroup.IsMinimalNormal.isMulCommutative_or_isSimpleGroup` and
`Subgroup.centralizer_le_self_of_normal_of_isMultiplyPretransitive_two`. -/
theorem exists_isCancelSMul_or_isSimpleGroup_of_isMultiplyPretransitive_two [Finite G]
    [FaithfulSMul G Ω] [IsMultiplyPretransitive G Ω 2] :
    (∃ N : Subgroup G, N.Normal ∧ IsPretransitive N Ω ∧ IsCancelSMul N Ω ∧
        (∃ p : ℕ, p.Prime ∧ ∀ n : N, n ^ p = 1) ∧ IsMulCommutative N ∧
        ∀ M : Subgroup G, M.Normal → M ≠ ⊥ → N ≤ M) ∨
      (∃ T : Subgroup G, T.Normal ∧ IsSimpleGroup T ∧ ¬ IsMulCommutative T ∧
        centralizer (T : Set G) = ⊥ ∧ IsPreprimitive T Ω ∧ ¬ IsCancelSMul T Ω ∧
        ∀ M : Subgroup G, M.Normal → M ≠ ⊥ → T ≤ M) := by
  obtain _ | _ := subsingleton_or_nontrivial Ω
  · -- A group acting faithfully on at most one point is trivial.
    exact Or.inl ⟨⊥, inferInstance, inferInstance, isCancelSMul_of_subsingleton,
      ⟨2, Nat.prime_two, fun _ ↦ Subsingleton.elim _ _⟩, inferInstance, fun _ _ _ ↦ bot_le⟩
  have hS := isMinimalNormal_socle_of_isMultiplyPretransitive_two (G := G) Ω
  have hle (M : Subgroup G) (_ : M.Normal) :=
    socle_le_of_normal_of_isMultiplyPretransitive_two Ω M
  obtain ⟨ht, hf, hc, p, hp, hpow, -⟩ | ⟨hprim, hf, hs, hnc⟩ :=
    hS.isMulCommutative_or_isSimpleGroup (Ω := Ω)
  · exact Or.inl ⟨socle G, hS.normal, ht, hf, ⟨p, hp, hpow⟩, hc, hle⟩
  · exact Or.inr ⟨socle G, hS.normal, hs, hnc,
      centralizer_eq_bot_of_isPreprimitive_of_not_isCancelSMul (socle G) hf, hprim, hf, hle⟩

end Subgroup
