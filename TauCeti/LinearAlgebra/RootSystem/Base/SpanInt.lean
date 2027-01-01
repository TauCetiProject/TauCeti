/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.LinearAlgebra.RootSystem.Positive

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
* `RootPairing.Hom.indexEquiv_mem_support_iff`: a morphism which carries simple roots to simple
  roots reflects simple roots.
* `RootPairing.Base.exists_intCast_eq_coroot'_of_sub_reflection_mem_rootSpan`: a simple coroot takes
  an integer value on a weight that its reflection moves by an element of the root lattice.
* `RootPairing.Base.rootSpan_addMonoidHom_ext`: an additive map out of the root lattice is
  determined by its values on the simple roots.
* `RootPairing.Base.apply_ofAdd_root_eq_one`: a homomorphism on the weight space, written
  multiplicatively, that is trivial on the simple roots is trivial on all roots.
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

/-- **A morphism which carries simple roots to simple roots reflects simple roots**: if `αᵢ` is not
simple, its image lies in the span of the other simple roots of the target. -/
theorem Hom.indexEquiv_mem_support_iff {ι ι₂ R M N M₂ N₂ : Type*} [CommRing R] [Nontrivial R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₂] [Module R N₂] {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂}
    {b : P.Base} {c : Q.Base} (f : P.Hom Q) (hbase : ∀ i ∈ b.support, f.indexEquiv i ∈ c.support)
    (i : ι) : f.indexEquiv i ∈ c.support ↔ i ∈ b.support := by
  refine ⟨fun hi ↦ by_contra fun hib ↦ c.linearIndepOn_root.notMem_span hi ?_, hbase i⟩
  obtain ⟨d, hd⟩ := (b.mem_rootSpan_iff_exists_sum_smul_root (S := R)).mp 
    (Submodule.subset_span (Set.mem_range_self i))
  rw [← f.root_weightMap_apply, hd, map_sum]
  refine sum_mem fun j hj ↦ ?_
  rw [map_smul, f.root_weightMap_apply]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨hbase j hj, fun h ↦ hib ?_⟩, rfl⟩)
  rwa [← f.indexEquiv.injective h]

/-- **A simple coroot is integral on a weight moved by its reflection inside the root lattice**: if
`x - sᵢ x = ⟨x, αᵢ^∨⟩ αᵢ` is an integer combination of roots, then `⟨x, αᵢ^∨⟩` is an integer, its
coefficient on `αᵢ`. -/
theorem Base.exists_intCast_eq_coroot'_of_sub_reflection_mem_rootSpan {ι R M N : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing ι R M N} (b : P.Base) {i : ι} (hi : i ∈ b.support) {x : M}
    (hx : x - P.reflection i x ∈ P.rootSpan ℤ) : ∃ z : ℤ, P.coroot' i x = z := by
  rw [reflection_apply, sub_sub_cancel, rootSpan, ← b.span_int_root_support,
    Set.image_eq_range] at hx
  simpa only [eq_intCast] using
    b.linearIndepOn_root.linearIndependent.exists_algebraMap_eq_of_smul_mem_span (i := ⟨i, hi⟩) hx

/-- An additive map out of the root lattice is determined by its values on the simple roots. -/
theorem Base.rootSpan_addMonoidHom_ext {ι R M N G : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)
    [AddMonoid G] {f g : P.rootSpan ℤ →+ G}
    (h : ∀ i ∈ b.support, f (P.rootSpanMem ℤ i) = g (P.rootSpanMem ℤ i)) : f = g :=
  AddMonoidHom.eq_of_eqOn_dense (by
    rw [← Submodule.span_int_eq_addSubgroupClosure, b.spanIntRootSupport,
      Submodule.top_toAddSubgroup]) (Set.forall_mem_image.2 h)

/-- A homomorphism on the weight space, written multiplicatively, that is trivial on the simple
roots is trivial on every root. For a root datum, the homomorphisms to the units of an algebra are
the points of the torus. -/
theorem Base.apply_ofAdd_root_eq_one {ι R M N G : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)
    [Monoid G] {t : Multiplicative M →* G}
    (ht : ∀ i ∈ b.support, t (.ofAdd (P.root i)) = 1) (i : ι) : t (.ofAdd (P.root i)) = 1 := by
  have h : t.toAdditiveRight.comp (P.rootSpan ℤ).subtype.toAddMonoidHom = 0 :=
    b.rootSpan_addMonoidHom_ext fun i hi ↦ by simp [ht i hi]
  simpa using DFunLike.congr_fun h (P.rootSpanMem ℤ i)

/-- **A root pairing which has a base is crystallographic**: its pairings `⟨αⱼ, αᵢ^∨⟩` are integers,
over every commutative ring of scalars. So `[P.IsCrystallographic]` need not be assumed when a base
is given. -/
theorem Base.isCrystallographic {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base) :
    P.IsCrystallographic := by
  refine ⟨fun j i ↦ ?_⟩
  -- `αⱼ - sₖ αⱼ` is a difference of two roots, so the simple coroots are integral on `αⱼ`.
  obtain ⟨z, hz⟩ := P.exists_intCast_eq_coroot'_of_forall_mem_support b (x := P.root j)
    (fun k hk ↦ b.exists_intCast_eq_coroot'_of_sub_reflection_mem_rootSpan hk <| by
      rw [← root_reflectionPerm]
      exact sub_mem (Submodule.subset_span (Set.mem_range_self j))
        (Submodule.subset_span (Set.mem_range_self _))) i
  exact ⟨z, by rw [algebraMap_int_eq, Int.coe_castRingHom, ← hz, root_coroot'_eq_pairing]⟩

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
