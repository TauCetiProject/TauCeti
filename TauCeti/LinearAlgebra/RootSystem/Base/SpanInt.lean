/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# The span of the roots and the simple roots of a base

The simple roots of a base `b` of a root pairing `P` span the same submodule as all the roots, over
every ring of scalars. So the elements of the root span are the linear combinations of the simple
roots.

Mathlib's `RootPairing.Base.root_mem_span_int` says that every root of `P` lies in the `ℤ`-span of
the simple roots of a base `b` of `P`. This file extends the statement to any crystallographic
root pairing `Q` on the same root indices whose reflections permute them as those of `P` do, with
the simple indices of `b` (a rescaling of `P`, or its flip, for instance), under the hypotheses of
Mathlib's `RootPairing.Base.induction_reflect` on `P`.

## Main results

* `RootPairing.Base.mem_rootSpan_iff_exists_sum_smul_root`: the elements of the span of the roots
  are the linear combinations of the simple roots.
* `RootPairing.Base.rootSpan_addMonoidHom_ext`: an additive map out of the root lattice is
  determined by its values on the simple roots.
* `RootPairing.Base.isCrystallographic`: a root pairing which has a base is crystallographic.
* `RootPairing.Base.root_mem_span_int_of_reflectionPerm_eq`: the roots of `Q` lie in the `ℤ`-span
  of `{Q.root i : i ∈ b.support}`.
-/

public section

namespace RootPairing

/-- **The elements of the span of the roots are the linear combinations of the simple roots**, over
every ring of scalars `S`. For `S = ℤ` this describes the root lattice. -/
theorem Base.mem_rootSpan_iff_exists_sum_smul_root {ι R S M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
    [CommRing S] [Module S M] (b : P.Base) {x : M} :
    x ∈ P.rootSpan S ↔ ∃ c : ι → S, x = ∑ i ∈ b.support, c i • P.root i := by
  rw [rootSpan, ← Submodule.span_span_of_tower ℤ, ← b.span_int_root_support,
    Submodule.span_span_of_tower, Submodule.mem_span_image_finset_iff_exists_fun']
  simp only [eq_comm]

/-- An additive map out of the root lattice is determined by its values on the simple roots. -/
theorem Base.rootSpan_addMonoidHom_ext {ι R M N G : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)
    [AddMonoid G] {f g : P.rootSpan ℤ →+ G}
    (h : ∀ i ∈ b.support, f (P.rootSpanMem ℤ i) = g (P.rootSpanMem ℤ i)) : f = g :=
  AddMonoidHom.eq_of_eqOn_dense (by
    rw [← Submodule.span_int_eq_addSubgroupClosure, b.spanIntRootSupport,
      Submodule.top_toAddSubgroup]) (Set.forall_mem_image.2 h)

/-- **A root pairing which has a base is crystallographic.** The difference of a root and its
reflection in a simple root is an integer combination of the simple roots, and every coroot is an
integer combination of the simple coroots. -/
theorem Base.isCrystallographic {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base) :
    P.IsCrystallographic := by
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

/-- **The roots of a crystallographic pairing with the reflection permutations of `P` lie in the
`ℤ`-span of its simple roots for a base of `P`.** This extends Mathlib's
`RootPairing.Base.root_mem_span_int` to pairings `Q` sharing the reflection permutations of `P`,
under the hypotheses of `RootPairing.Base.induction_reflect`. -/
theorem Base.root_mem_span_int_of_reflectionPerm_eq {ι R M N : Type*} [CommRing R] [CharZero R]
    [IsDomain R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Finite ι]
    {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
    {S M' N' : Type*} [CommRing S] [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
    (Q : RootPairing ι S M' N') [Q.IsCrystallographic]
    (hQ : ∀ i, Q.reflectionPerm i = P.reflectionPerm i) (i : ι) :
    Q.root i ∈ Submodule.span ℤ (Q.root '' b.support) := by
  -- the span contains the simple roots and is stable under negation and simple reflections
  refine b.induction_reflect i (fun k hk ↦ ?_)
    (fun k hk ↦ Submodule.subset_span (Set.mem_image_of_mem Q.root hk)) (fun k j hk hj ↦ ?_)
  · rw [← hQ, root_reflectionPerm, reflection_apply_self]
    exact neg_mem hk
  · rw [← hQ, root_reflectionPerm, Q.reflection_apply_root' ℤ]
    exact sub_mem hk (zsmul_mem (Submodule.subset_span (Set.mem_image_of_mem Q.root hj)) _)

end RootPairing
