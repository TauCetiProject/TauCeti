/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Directions of affine spans under preimages and products

Under an affine map, the direction of the affine span of an image is the linear image of the
original direction (Mathlib's `AffineMap.map_vectorSpan`). This file adds the corresponding
statements for preimages under linear surjections and for products.

For a linear surjection `A : V → V'` and a nonempty set `S ⊆ V'`, the differences of points of
`A⁻¹(S)` are exactly the preimage of the differences of points of `S`, so by Mathlib's
`Submodule.span_preimage_eq` the direction of the affine span of `A⁻¹(S)` is the preimage of the
direction of the affine span of `S`. Taking the product with a fixed nonempty set preserves and
reflects equality of affine spans, and for nonempty sets also equality of their directions.

An affine equivalence preserves the dimension of the vector span of a set.

The complement of an affine subspace through a point `p` is the translate by `p` of the complement
of its direction.

A predicate describing a set can be restricted to its own affine span without changing that set.

The vector span of a Minkowski sum of nonempty sets is the sum of the vector spans.

The vector span of a finite family of points is spanned by its edge vectors from the initial
point.

A linear map whose kernel contains the direction of a set is constant on that set. If `f` is
constant on a nonempty set `W₁` whose affine span is a fiber of `ν`, then `ker ν ≤ ker f`.

## Main results

* `LinearMap.direction_affineSpan_preimage`: under a linear surjection, the direction of the affine
  span of the preimage of a nonempty set is the preimage of its direction.
* `TauCeti.affineSpan_prod_eq_iff`: for a nonempty `u`, `affineSpan (s ×ˢ u) = affineSpan (t ×ˢ u)`
  if and only if `affineSpan s = affineSpan t`.
* `TauCeti.direction_affineSpan_prod_eq_iff`: the same for directions, for nonempty `s`, `t`
  and `u`.
* `TauCeti.span_range_succ_vsub_zero_eq_vectorSpan`: the edge vectors `p j.succ -ᵥ p 0` of a
  family `p : Fin (n + 1) → P` span its vector span.
* `TauCeti.vectorSpan_range_le_iff_forall_succ_vsub_castSucc_mem`: a submodule contains the vector
  span of such a family exactly when it contains the differences `p j.succ -ᵥ p j.castSucc`.
* `TauCeti.vectorSpan_union_of_mem`: the vector span of a union, from the vector spans of the two
  sets and one difference between their points.
* `TauCeti.span_range_sumElim_vsub`: the differences of two sets with a point of each span the sum
  of the two vector spans.
* `TauCeti.vectorSpan_add`: the vector span of the Minkowski sum of two nonempty sets is the sum
  of their vector spans.
* `AffineSubspace.image_vaddConst_compl_direction`: the complement of an affine subspace through `p`
  is the image of the complement of its direction under `v ↦ v +ᵥ p`.
* `AffineMap.finrank_vectorSpan_image_of_injective`: an injective affine map preserves the
  finrank of the vector span of a set.
* `AffineEquiv.finrank_vectorSpan_image`: an affine equivalence preserves the dimension of the
  vector span of a set.
* `Function.Injective.closure_preimage_image_vsub_image`: for an injective additive map `f`, the
  elements whose images are differences of two points of `f '' t` generate the `vectorSpan` of `t`
  over `ℤ`.
* `LinearMap.map_eq_zero_of_affineSpan_eq`: if `f` is constant on a set `W₁` containing a point
  `y`, and `affineSpan W₁ = affineSpan W₂` is a fiber of `ν`, then `ν q = 0` implies `f q = 0`.

## Attribution

Adapted from `Mei/Geometry/Affine/Span.lean` in Mei at commit
`68536122a97fed8e87bc6870b9427151971b9ab2`. Original copyright and author credit are retained.
`AffineSubspace.image_vaddConst_compl_direction` and
`Function.Injective.closure_preimage_image_vsub_image` were added in Tau Ceti and are not from Mei.

Source: https://github.com/yuma-mizuno-lean/Mei/blob/68536122a97fed8e87bc6870b9427151971b9ab2/Mei/Geometry/Affine/Span.lean
-/

public section

open scoped Pointwise

namespace AffineMap

/-- An injective affine map `f` preserves the finrank of the vector span of a set `s`. -/
theorem finrank_vectorSpan_image_of_injective
    {k V₁ V₂ P₁ P₂ : Type*} [Ring k] [AddCommGroup V₁] [Module k V₁] [AddTorsor V₁ P₁]
    [AddCommGroup V₂] [Module k V₂] [AddTorsor V₂ P₂]
    (f : P₁ →ᵃ[k] P₂) (hf : Function.Injective f) (s : Set P₁) :
    Module.finrank k (vectorSpan k (f '' s)) = Module.finrank k (vectorSpan k s) := by
  rw [← AffineMap.map_vectorSpan]
  have hlin := f.linear_injective_iff.mpr hf
  exact ((vectorSpan k s).equivMapOfInjective f.linear hlin).finrank_eq.symm

end AffineMap

namespace AffineEquiv

/-- An affine equivalence preserves the dimension of the vector span of a set. -/
@[simp]
theorem finrank_vectorSpan_image {k V₁ V₂ P₁ P₂ : Type*} [Ring k] [AddCommGroup V₁] [Module k V₁]
    [AddTorsor V₁ P₁] [AddCommGroup V₂] [Module k V₂] [AddTorsor V₂ P₂] (e : P₁ ≃ᵃ[k] P₂)
    (s : Set P₁) :
    Module.finrank k (vectorSpan k (e '' s)) = Module.finrank k (vectorSpan k s) := by
  rw [← e.coe_toAffineMap, ← AffineMap.map_vectorSpan, linear_toAffineMap]
  exact e.linear.finrank_map_eq _

end AffineEquiv

namespace AffineSubspace

/-- The complement of an affine subspace through `p` is the image under `v ↦ v +ᵥ p` of the
complement of its direction. -/
theorem image_vaddConst_compl_direction {k V P : Type*} [Ring k] [AddCommGroup V] [Module k V]
    [AddTorsor V P] {S : AffineSubspace k P} {p : P} (hp : p ∈ S) :
    Equiv.vaddConst p '' (S.direction : Set V)ᶜ = (S : Set P)ᶜ := by
  ext x
  rw [Equiv.image_eq_preimage_symm, Set.mem_preimage, Equiv.coe_vaddConst_symm, Set.mem_compl_iff,
    Set.mem_compl_iff, SetLike.mem_coe, SetLike.mem_coe, ← S.vadd_mem_iff_mem_direction _ hp,
    vsub_vadd]

end AffineSubspace

namespace Function.Injective

/-- Let `f : N →+ F` be injective. The elements of `N` whose images are differences of two points of
`f '' t` generate the `vectorSpan` of `t` over `ℤ`. -/
theorem closure_preimage_image_vsub_image {N F : Type*} [AddCommGroup N] [AddGroup F] {f : N →+ F}
    (hf : Function.Injective f) (t : Set N) :
    AddSubgroup.closure (f ⁻¹' (f '' t -ᵥ f '' t)) = (vectorSpan ℤ t).toAddSubgroup := by
  have h : f ⁻¹' (f '' t -ᵥ f '' t) = t -ᵥ t := by
    ext z
    simp only [Set.mem_preimage, Set.mem_vsub, Set.exists_mem_image, vsub_eq_sub, ← map_sub,
      hf.eq_iff]
  rw [h, vectorSpan_def, Submodule.span_int_eq_addSubgroupClosure]

end Function.Injective

namespace LinearMap

/-- A linear map whose kernel contains the direction of a set is constant on that set. -/
theorem apply_eq_of_direction_le_ker {K V W : Type*} [Ring K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) {P : Set V}
    (hf : (affineSpan K P).direction ≤ f.ker) {x y : V} (hx : x ∈ P) (hy : y ∈ P) :
    f x = f y := by
  have hd := hf (AffineSubspace.vsub_mem_direction (subset_affineSpan K P hx)
    (subset_affineSpan K P hy))
  rwa [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at hd

/-- Let `f` be constant, with value `c`, on a set `W₁` containing the point `y`, and let the
affine span of `W₁` equal that of `W₂`, which is the fiber `ν = b`. Then every vector in the
kernel of `ν` is in the kernel of `f`. The point `y` makes `W₁` nonempty, which is needed: for
empty sets the fiber hypothesis can hold with `ν = 0`. -/
theorem map_eq_zero_of_affineSpan_eq {K V E F : Type*} [Ring K] [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    {W₁ W₂ : Set V} (f : V →ₗ[K] E) (ν : V →ₗ[K] F) {c : E} {b : F}
    (hheight : ∀ x ∈ W₁, f x = c) (hspan : (affineSpan K W₂ : Set V) = {x | ν x = b})
    (heq : affineSpan K W₁ = affineSpan K W₂) {y q : V} (hy : y ∈ W₁) (hq : ν q = 0) :
    f q = 0 := by
  have hyν : ν y = b := (hspan.subset) (heq ▸ subset_affineSpan K _ hy)
  have hyq : y + q ∈ affineSpan K W₁ := by
    rw [heq]
    apply hspan.symm.subset
    simpa only [Set.mem_ofPred_eq, map_add, hq, add_zero] using hyν
  have hh := AffineMap.eqOn_affineSpan
    (f := f.toAffineMap) (g := AffineMap.const K V c) hheight hyq
  simpa only [LinearMap.coe_toAffineMap, AffineMap.const_apply, map_add,
    hheight _ hy, add_eq_left] using hh

/-- The supporting direction of a preimage of a nonempty set under a linear surjection is
the preimage of the original supporting direction. -/
theorem direction_affineSpan_preimage {K V V' : Type*} [Ring K] [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] (A : V →ₗ[K] V') (hA : Function.Surjective A)
    {S : Set V'} (hS : S.Nonempty) :
    (affineSpan K (A ⁻¹' S)).direction = (affineSpan K S).direction.comap A := by
  have hvsub : A ⁻¹' S -ᵥ A ⁻¹' S = A ⁻¹' (S -ᵥ S) := by
    ext z
    simp only [Set.mem_vsub, Set.mem_preimage, vsub_eq_sub]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨A x, hx, A y, hy, (map_sub A x y).symm⟩
    · rintro ⟨s₁, hs₁, s₂, hs₂, h⟩
      obtain ⟨y, rfl⟩ := hA s₂
      refine ⟨z + y, ?_, y, hs₂, add_sub_cancel_right z y⟩
      rwa [map_add, ← h, sub_add_cancel]
  rw [direction_affineSpan, direction_affineSpan, vectorSpan_def, vectorSpan_def, hvsub,
    Submodule.span_preimage_eq (hS.vsub hS) (by simp [LinearMap.range_eq_top.mpr hA])]

/-- A linear map vanishing on a set kills its vector span. -/
theorem vectorSpan_le_ker_of_forall_eq_zero {R V W : Type*} [Ring R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (f : V →ₗ[R] W) {S : Set V} (h : ∀ x ∈ S, f x = 0) : vectorSpan R S ≤ LinearMap.ker f := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  simp [h x hx, h y hy]

end LinearMap

namespace TauCeti

/-- A set description may be restricted to its own affine span without changing its carrier. -/
theorem eq_setOf_mem_affineSpan_and {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]
    {P : Set V} {p : V → Prop} (hP : P = {x | p x}) :
    P = {x | x ∈ affineSpan k P ∧ p x} := by
  rw [Set.ofPred_and, SetLike.setOfPred_mem_eq, ← hP]
  exact (Set.inter_eq_right.mpr (subset_affineSpan k P)).symm

variable {k V E P Q : Type*} [Ring k]
  [AddCommGroup V] [Module k V] [AddTorsor V P]
  [AddCommGroup E] [Module k E] [AddTorsor E Q]

/-- The span of the edge vectors from the initial vertex of a finite family is its vector span. -/
theorem span_range_succ_vsub_zero_eq_vectorSpan {n : ℕ} (p : Fin (n + 1) → P) :
    Submodule.span k (Set.range fun j : Fin n => p j.succ -ᵥ p 0) =
      vectorSpan k (Set.range p) := by
  rw [vectorSpan_range_eq_span_range_vsub_right_ne k p 0]
  congr 1
  simpa only [Function.comp_def, finSuccAboveEquiv_apply, Fin.succAbove_zero] using
    (finSuccAboveEquiv 0).surjective.range_comp
      (fun j : {j : Fin (n + 1) // j ≠ 0} => p j -ᵥ p 0)

/-- A submodule contains the vector span of a finite family exactly when it contains the differences
of consecutive points. -/
theorem vectorSpan_range_le_iff_forall_succ_vsub_castSucc_mem {n : ℕ} {p : Fin (n + 1) → P}
    {S : Submodule k V} :
    vectorSpan k (Set.range p) ≤ S ↔ ∀ j : Fin n, p j.succ -ᵥ p j.castSucc ∈ S := by
  refine ⟨fun h j => h (vsub_mem_vectorSpan k (Set.mem_range_self _) (Set.mem_range_self _)),
    fun h => ?_⟩
  rw [vectorSpan_range_eq_span_range_vsub_right k p 0, Submodule.span_le, Set.range_subset_iff]
  intro j
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [← vsub_add_vsub_cancel (p j.succ) (p j.castSucc) (p 0)]
    exact S.add_mem (h j) ih

/-- Taking the product with a fixed nonempty set preserves and reflects equality of affine spans,
including for empty `s` and `t`. -/
theorem affineSpan_prod_eq_iff {s t : Set P} {u : Set Q} (hu : u.Nonempty) :
    affineSpan k (s ×ˢ u) = affineSpan k (t ×ˢ u) ↔ affineSpan k s = affineSpan k t := by
  rw [affineSpan_prod_eq, affineSpan_prod_eq, ← SetLike.coe_set_eq, AffineSubspace.coe_prod,
    AffineSubspace.coe_prod, Set.prod_eq_iff_eq (hu.mono (subset_affineSpan k u)),
    SetLike.coe_set_eq]

/-- Taking the product with a fixed nonempty set preserves and reflects equality of the
directions of affine spans of nonempty sets. -/
theorem direction_affineSpan_prod_eq_iff {s t : Set P} {u : Set Q}
    (hs : s.Nonempty) (ht : t.Nonempty) (hu : u.Nonempty) :
    (affineSpan k (s ×ˢ u)).direction = (affineSpan k (t ×ˢ u)).direction ↔
      (affineSpan k s).direction = (affineSpan k t).direction := by
  simp only [direction_affineSpan]
  rw [vectorSpan_prod_eq hs hu, vectorSpan_prod_eq ht hu]
  constructor
  · intro h
    simpa only [Submodule.prod_map_fst] using
      congrArg (Submodule.map (LinearMap.fst k V E)) h
  · exact fun h => congrArg (fun S : Submodule k V => S.prod (vectorSpan k u)) h

/-- The vector span of a union is spanned by the vector spans of the two sets and any one difference
between their points. -/
theorem vectorSpan_union_of_mem {s t : Set P} {p q : P} (hp : p ∈ s) (hq : q ∈ t) :
    vectorSpan k (s ∪ t) = vectorSpan k s ⊔ vectorSpan k t ⊔ Submodule.span k {q -ᵥ p} := by
  simp_rw [← direction_affineSpan, AffineSubspace.span_union,
    AffineSubspace.direction_sup (mem_affineSpan k hp) (mem_affineSpan k hq)]

/-- The differences of the other points of `s` with a point `p ∈ s`, together with those of the
other points of `t` with a point `q ∈ t`, span the sum of the two vector spans. -/
theorem span_range_sumElim_vsub {s t : Set P} {p q : P} (hp : p ∈ s) (hq : q ∈ t) :
    Submodule.span k (Set.range (Sum.elim (fun x : ↥(s \ {p}) ↦ (x : P) -ᵥ p)
      fun y : ↥(t \ {q}) ↦ (y : P) -ᵥ q)) = vectorSpan k s ⊔ vectorSpan k t := by
  rw [vectorSpan_eq_span_vsub_set_right_ne k hp, vectorSpan_eq_span_vsub_set_right_ne k hq,
    ← Submodule.span_union, Set.Sum.elim_range, Set.image_eq_range, Set.image_eq_range]

/-- The vector span of the Minkowski sum of two nonempty sets is the sum of their vector
spans. -/
theorem vectorSpan_add {k V : Type*} [Ring k] [AddCommGroup V] [Module k V] {s t : Set V}
    (hs : s.Nonempty) (ht : t.Nonempty) :
    vectorSpan k (s + t) = vectorSpan k s ⊔ vectorSpan k t := by
  obtain ⟨p, hp⟩ := hs
  obtain ⟨q, hq⟩ := ht
  rw [vectorSpan_eq_span_vsub_set_right k hp, vectorSpan_eq_span_vsub_set_right k hq,
    vectorSpan_eq_span_vsub_set_right k (Set.add_mem_add hp hq), ← Submodule.span_union]
  simp only [vsub_eq_sub]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    simp only [SetLike.mem_coe, add_sub_add_comm]
    exact Submodule.add_mem _ (Submodule.subset_span (Or.inl ⟨x, hx, rfl⟩))
      (Submodule.subset_span (Or.inr ⟨y, hy, rfl⟩))
  · rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact Submodule.subset_span ⟨x + q, Set.add_mem_add hx hq, add_sub_add_right_eq_sub x p q⟩
    · exact Submodule.subset_span ⟨p + y, Set.add_mem_add hp hy, add_sub_add_left_eq_sub y q p⟩

end TauCeti
