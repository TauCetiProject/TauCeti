/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import TauCeti.GroupTheory.NormalSubgroup.Lattice
public import TauCeti.GroupTheory.TrivialIntersection
import TauCeti.GroupTheory.GroupAction.FixedPoints
import TauCeti.GroupTheory.GroupAction.MultipleTransitivity
import TauCeti.GroupTheory.GroupAction.Primitive.Basic
import TauCeti.GroupTheory.NormalSubgroup.MinimalNormal
import TauCeti.RepresentationTheory.FrobeniusGroup.Basic

/-!
# Minimal normal subgroups of doubly transitive groups are regular or primitive

Let a group `G` act doubly transitively on `Ω`, and let `N` be a normal subgroup of `G`.

Suppose that `N` has a block `B` other than `Ω` that is minimal among its blocks with at least two
points. Then an element of `N` fixing two distinct points fixes every point. Indeed, call the
translates `g • B`, for `g` in `G`, lines. Every line is a minimal block of `N`, so two distinct
lines share at most one point, and by double transitivity any two points lie on a line. An element
`n` of `N` fixing a point of a line maps the line to itself. So if `n` fixes two distinct points
`x` and `y` of a line `L`, and `z` is not on `L`, then `n` preserves a line through `x` and `z` and
a line through `y` and `z`; these lines are distinct and both contain `z` and `n • z`, so
`n • z = z`. There is a point `z` off `L`, and the same argument for the pair `x`, `z` shows that
`n` fixes the remaining points of `L`.

If `Ω` is finite and `N` does not act primitively, such a block exists as soon as `N` moves a
point, since `N` is then transitive.

Now let `N` act faithfully. If `Ω` is finite and `N` is not primitive, the stabilizer in `N` of a
point `a` is therefore a trivial-intersection subgroup of `N`. Let `N` be moreover a finite
minimal normal subgroup; it moves a point, so it is transitive. By Frobenius's theorem the
Frobenius kernel of that stabilizer, the identity together with the elements of `N` with no fixed
point, is a subgroup of `N`. It is invariant under conjugation by `G` and is not trivial, so it is
all of `N` by minimality, and the stabilizer of `a` in `N` is trivial. Hence `N` acts freely, and
so regularly, or primitively.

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

## References

* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, Theorem 4.1B, Theorem 7.2C and the proof of Theorem 7.2E.
* P. J. Cameron, *Permutation Groups*, London Mathematical Society Student Texts 45, Cambridge
  University Press, 1999, proof of Theorem 4.3.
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

end Subgroup
