/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.GroupTheory.GroupAction.Blocks

/-!
# Conic sets

A set `s` in a module over an ordered semiring `𝕜` is *conic* (`TauCeti.IsConic 𝕜 s`) when it
is invariant under multiplication by positive scalars: `c • x ∈ s` whenever `0 < c` and `x ∈ s`.
In the literature such a set is often simply called a cone; it need not be convex, need not
contain `0`, and need not be closed under addition. Over a linearly ordered semifield the convex
conic sets are the carriers of Mathlib's bundled `ConvexCone`s
(`TauCeti.IsConic.exists_convexCone`, `ConvexCone.isConic`), and the sets
invariant under *all* scalars are Mathlib's `MulAction.IsInvariantBlock`, equivalently the
carriers of `SubMulAction`s (`TauCeti.isInvariantBlock_iff_exists_subMulAction`, in
`TauCeti.GroupTheory.GroupAction.SubMulAction`).

Non-convex conic sets occur as the sets `x - y ∈ C` defining a non-transitive order relation,
as in the theory of monotone flows with respect to cones of rank `k`, where `C` is conic and
symmetric under negation, and as the cones of directions of microlocal analysis. Symmetry is
written as the hypothesis `∀ x ∈ s, -x ∈ s` throughout, as Mathlib does.

## Main declarations

* `TauCeti.IsConic`: invariance under multiplication by positive scalars.
* `TauCeti.isConic_iff_smul_set_subset`: a set is conic exactly when `c • s ⊆ s` for every
  `0 < c`; over a linearly ordered semifield then `c • s = s` (`TauCeti.IsConic.smul_set_eq`).
* `TauCeti.isInvariantBlock_iff_isConic`: over a linearly ordered ring, a set is invariant under
  all scalars exactly when it is conic, symmetric, and contains `0` if it is nonempty.
* `TauCeti.IsConic.isInvariantBlock_union_neg`: over a linearly ordered ring, `s ∪ -s` is
  invariant under all scalars when `s` is conic and contains `0`.
* `TauCeti.IsConic.smul_mem_iff`, `TauCeti.IsConic.smul_mem_iff_of_ne_zero`: over a linearly
  ordered (semi)field, a positive, respectively nonzero, multiple of `x` lies in a conic,
  respectively symmetric conic, set exactly when `x` does.
* `TauCeti.IsConic.exists_convexCone`, `MulAction.IsInvariantBlock.exists_submodule`: a convex
  conic set is a convex cone, and a nonempty convex set invariant under all scalars is a
  submodule.
* Conicity is preserved by unions, intersections, products, negation (`TauCeti.isConic_neg`),
  pointwise sums, adjoining `0`, images and preimages under equivariant maps, and preimages under
  homogeneous maps (`TauCeti.IsConic.preimage_of_map_smul_pow`). Over a linearly ordered
  semifield, also by complements and differences (`TauCeti.isConic_compl`,
  `TauCeti.IsConic.sdiff`).

The topological properties of conic sets are in `TauCeti.Topology.Algebra.Module.Conic`.
-/

public section

open Set
open scoped Pointwise

namespace TauCeti

section Defs

variable (𝕜 : Type*) {M : Type*} [Zero 𝕜] [LT 𝕜] [SMul 𝕜 M]

/-- A set `s` is *conic* when it is invariant under multiplication by positive scalars:
`c • x ∈ s` for all `0 < c` and `x ∈ s`. -/
def IsConic (s : Set M) : Prop :=
  ∀ c : 𝕜, 0 < c → ∀ x ∈ s, c • x ∈ s

end Defs

variable {𝕜 M N : Type*}

section SMul

variable [Zero 𝕜] [LT 𝕜] [SMul 𝕜 M] [SMul 𝕜 N] {s t : Set M} {c : 𝕜} {x : M}

/-- Unfolding of `TauCeti.IsConic`. -/
theorem isConic_iff : IsConic 𝕜 s ↔ ∀ c : 𝕜, 0 < c → ∀ x ∈ s, c • x ∈ s :=
  Iff.rfl

/-- A set is conic exactly when it contains its scaling `c • s` by every positive scalar. -/
theorem isConic_iff_smul_set_subset : IsConic 𝕜 s ↔ ∀ c : 𝕜, 0 < c → c • s ⊆ s :=
  forall₂_congr fun _ _ ↦ smul_set_subset_iff.symm

/-- A conic set contains the positive multiples of its points. -/
theorem IsConic.smul_mem (h : IsConic 𝕜 s) (hc : 0 < c) (hx : x ∈ s) : c • x ∈ s :=
  h c hc x hx

@[simp]
theorem isConic_univ : IsConic 𝕜 (univ : Set M) :=
  fun _ _ _ _ ↦ mem_univ _

@[simp]
theorem isConic_empty : IsConic 𝕜 (∅ : Set M) :=
  fun _ _ _ hx ↦ hx

theorem IsConic.union (hs : IsConic 𝕜 s) (ht : IsConic 𝕜 t) : IsConic 𝕜 (s ∪ t) :=
  fun c hc x hx ↦ hx.imp (hs c hc x) (ht c hc x)

theorem IsConic.inter (hs : IsConic 𝕜 s) (ht : IsConic 𝕜 t) : IsConic 𝕜 (s ∩ t) :=
  fun c hc x hx ↦ ⟨hs c hc x hx.1, ht c hc x hx.2⟩

theorem isConic_iUnion {ι : Sort*} {s : ι → Set M} (h : ∀ i, IsConic 𝕜 (s i)) :
    IsConic 𝕜 (⋃ i, s i) := fun c hc x hx ↦ by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨i, h i c hc x hi⟩

theorem isConic_iInter {ι : Sort*} {s : ι → Set M} (h : ∀ i, IsConic 𝕜 (s i)) :
    IsConic 𝕜 (⋂ i, s i) :=
  fun c hc x hx ↦ mem_iInter.2 fun i ↦ h i c hc x (mem_iInter.1 hx i)

theorem isConic_sUnion {S : Set (Set M)} (h : ∀ s ∈ S, IsConic 𝕜 s) : IsConic 𝕜 (⋃₀ S) :=
  fun c hc x hx ↦ by
    obtain ⟨s, hs, hxs⟩ := mem_sUnion.1 hx
    exact mem_sUnion.2 ⟨s, hs, h s hs c hc x hxs⟩

theorem isConic_sInter {S : Set (Set M)} (h : ∀ s ∈ S, IsConic 𝕜 s) : IsConic 𝕜 (⋂₀ S) :=
  fun c hc x hx ↦ mem_sInter.2 fun s hs ↦ h s hs c hc x (mem_sInter.1 hx s hs)

theorem IsConic.prod {t : Set N} (hs : IsConic 𝕜 s) (ht : IsConic 𝕜 t) :
    IsConic 𝕜 (s ×ˢ t) :=
  fun c hc x hx ↦ mem_prod.2 ⟨hs c hc x.1 hx.1, ht c hc x.2 hx.2⟩

/-- The image of a conic set under an equivariant map, such as a linear map, is conic. -/
theorem IsConic.image {F : Type*} [FunLike F M N] [MulActionHomClass F 𝕜 M N] (f : F)
    (hs : IsConic 𝕜 s) : IsConic 𝕜 (f '' s) := by
  rintro c hc _ ⟨x, hx, rfl⟩
  exact ⟨c • x, hs c hc x hx, map_smul f c x⟩

/-- The preimage of a conic set under an equivariant map, such as a linear map, is conic. -/
theorem IsConic.preimage {F : Type*} [FunLike F M N] [MulActionHomClass F 𝕜 M N] (f : F)
    {t : Set N} (ht : IsConic 𝕜 t) : IsConic 𝕜 (f ⁻¹' t) := fun c hc x hx ↦ by
  rw [mem_preimage, map_smul]
  exact ht c hc _ hx

/-- The carrier of a submodule, a sub-`MulAction`, or any set-like object closed under scalar
multiplication is conic. -/
theorem isConic_coe {S : Type*} [SetLike S M] [SMulMemClass S 𝕜 M] (p : S) :
    IsConic 𝕜 (p : Set M) :=
  fun c _ _ hx ↦ SMulMemClass.smul_mem c hx

/-- A set invariant under all scalars is conic. -/
theorem _root_.MulAction.IsInvariantBlock.isConic (h : MulAction.IsInvariantBlock 𝕜 s) :
    IsConic 𝕜 s :=
  isConic_iff_smul_set_subset.2 fun c _ ↦ h c

end SMul

section SMulZeroClass

variable [Zero 𝕜] [LT 𝕜] [Zero M] [SMulZeroClass 𝕜 M] {s : Set M}

@[simp]
theorem isConic_singleton_zero : IsConic 𝕜 ({0} : Set M) := by
  rintro c - _ rfl
  exact smul_zero c

/-- Adjoining `0` to a conic set keeps it conic. -/
theorem IsConic.insert_zero (h : IsConic 𝕜 s) : IsConic 𝕜 (insert 0 s) := by
  rw [insert_eq]
  exact isConic_singleton_zero.union h

end SMulZeroClass

section DistribSMul

variable [Zero 𝕜] [LT 𝕜] {s t : Set M}

/-- The pointwise sum of two conic sets is conic. -/
theorem IsConic.add [AddZeroClass M] [DistribSMul 𝕜 M] (hs : IsConic 𝕜 s) (ht : IsConic 𝕜 t) :
    IsConic 𝕜 (s + t) := by
  rintro c hc _ ⟨a, ha, b, hb, rfl⟩
  exact ⟨c • a, hs c hc a ha, c • b, ht c hc b hb, (smul_add c a b).symm⟩

/-- The pointwise negation of a conic set is conic. -/
theorem IsConic.neg [AddGroup M] [DistribSMul 𝕜 M] (h : IsConic 𝕜 s) : IsConic 𝕜 (-s) :=
  fun c hc x hx ↦ by
    rw [mem_neg, ← smul_neg]
    exact h c hc _ hx

/-- The pointwise negation of a set is conic exactly when the set is. -/
@[simp]
theorem isConic_neg [AddGroup M] [DistribSMul 𝕜 M] : IsConic 𝕜 (-s) ↔ IsConic 𝕜 s :=
  ⟨fun h ↦ neg_neg s ▸ h.neg, IsConic.neg⟩

end DistribSMul

/-- The preimage of a conic set under a map that is positively homogeneous of some degree `n`,
that is `f (c • x) = c ^ n • f x` for `0 < c`, is conic. -/
theorem IsConic.preimage_of_map_smul_pow [Semiring 𝕜] [PartialOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [SMul 𝕜 M] [SMul 𝕜 N] {f : M → N} {n : ℕ}
    (hf : ∀ c : 𝕜, 0 < c → ∀ x, f (c • x) = c ^ n • f x) {t : Set N} (ht : IsConic 𝕜 t) :
    IsConic 𝕜 (f ⁻¹' t) := fun c hc x hx ↦ by
  rw [mem_preimage, hf c hc x]
  exact ht _ (pow_pos hc n) _ hx

/-- The carrier of a convex cone is conic. -/
theorem _root_.ConvexCone.isConic [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid M] [SMul 𝕜 M]
    (K : ConvexCone 𝕜 M) : IsConic 𝕜 (K : Set M) :=
  fun _ hc _ hx ↦ K.smul_mem hc hx

/-- The carrier of a pointed cone is conic for the scalars of the ambient module. -/
theorem _root_.PointedCone.isConic [Semiring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜]
    [AddCommMonoid M] [Module 𝕜 M] (C : PointedCone 𝕜 M) : IsConic 𝕜 (C : Set M) :=
  (C : ConvexCone 𝕜 M).isConic

section LinearOrderedRing

variable [Ring 𝕜] [LinearOrder 𝕜] [IsOrderedRing 𝕜] [AddCommGroup M] [Module 𝕜 M] {s : Set M}
  {c : 𝕜} {x : M}

/-- A symmetric conic set contains the nonzero multiples of its points. -/
theorem IsConic.smul_mem_of_ne_zero (h : IsConic 𝕜 s) (hneg : ∀ x ∈ s, -x ∈ s) (hc : c ≠ 0)
    (hx : x ∈ s) : c • x ∈ s := by
  rcases hc.lt_or_gt with hc | hc
  · rw [← neg_neg c, neg_smul]
    exact hneg _ (h _ (neg_pos.2 hc) x hx)
  · exact h c hc x hx

/-- Over a linearly ordered ring, a set is invariant under all scalars exactly when it is conic,
symmetric, and contains `0` as soon as it is nonempty. -/
theorem isInvariantBlock_iff_isConic :
    MulAction.IsInvariantBlock 𝕜 s ↔
      IsConic 𝕜 s ∧ (∀ x ∈ s, -x ∈ s) ∧ (s.Nonempty → (0 : M) ∈ s) := by
  refine ⟨fun h ↦ ⟨h.isConic, fun x hx ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩, fun ⟨hs, hneg, h0⟩ c ↦ ?_⟩
  · simpa using h (-1) (smul_mem_smul_set hx)
  · simpa using h 0 (smul_mem_smul_set hx)
  · rintro _ ⟨x, hx, rfl⟩
    rcases eq_or_ne c 0 with rfl | hc
    · simpa using h0 ⟨x, hx⟩
    · exact hs.smul_mem_of_ne_zero hneg hc hx

/-- The union of a conic set and its negation is invariant under all scalars, provided the set
contains `0` as soon as it is nonempty. -/
theorem IsConic.isInvariantBlock_union_neg (h : IsConic 𝕜 s) (h0 : s.Nonempty → (0 : M) ∈ s) :
    MulAction.IsInvariantBlock 𝕜 (s ∪ -s) := by
  refine isInvariantBlock_iff_isConic.2 ⟨h.union h.neg, fun x hx ↦ ?_, fun hne ↦ ?_⟩
  · simpa [or_comm] using hx
  · exact .inl (h0 (by simpa [union_nonempty] using hne))

end LinearOrderedRing

section LinearOrderedSemifield

variable [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {s t : Set M} {c : 𝕜} {x y : M}

section MulAction

variable [MulAction 𝕜 M]

/-- A positive multiple of `x` lies in a conic set exactly when `x` does. -/
theorem IsConic.smul_mem_iff (h : IsConic 𝕜 s) (hc : 0 < c) : c • x ∈ s ↔ x ∈ s :=
  ⟨fun hx ↦ inv_smul_smul₀ hc.ne' x ▸ h _ (inv_pos.2 hc) _ hx, h c hc x⟩

/-- Over a linearly ordered semifield, scaling a conic set by a positive scalar leaves it
unchanged. -/
theorem IsConic.smul_set_eq (h : IsConic 𝕜 s) (hc : 0 < c) : c • s = s :=
  Subset.antisymm (isConic_iff_smul_set_subset.1 h c hc) fun x hx ↦
    ⟨c⁻¹ • x, h _ (inv_pos.2 hc) x hx, smul_inv_smul₀ hc.ne' x⟩

/-- Over a linearly ordered semifield, the complement of a conic set is conic. -/
theorem IsConic.compl (h : IsConic 𝕜 s) : IsConic 𝕜 sᶜ :=
  fun _ hc _ hx hcx ↦ hx ((h.smul_mem_iff hc).1 hcx)

/-- Over a linearly ordered semifield, the complement of a set is conic exactly when the set
is. -/
@[simp]
theorem isConic_compl : IsConic 𝕜 sᶜ ↔ IsConic 𝕜 s :=
  ⟨fun h ↦ compl_compl s ▸ h.compl, IsConic.compl⟩

/-- Over a linearly ordered semifield, the difference of two conic sets is conic. -/
theorem IsConic.sdiff (hs : IsConic 𝕜 s) (ht : IsConic 𝕜 t) : IsConic 𝕜 (s \ t) :=
  hs.inter ht.compl

end MulAction

section Module

variable [AddCommMonoid M] [Module 𝕜 M]

/-- A convex conic set is closed under addition. -/
theorem IsConic.add_mem (h : IsConic 𝕜 s) (hs : Convex 𝕜 s) (hx : x ∈ s) (hy : y ∈ s) :
    x + y ∈ s := by
  have hmid : (2⁻¹ : 𝕜) • x + (2⁻¹ : 𝕜) • y ∈ s :=
    hs hx hy (by positivity) (by positivity) (by norm_num)
  have h2 : (2 : 𝕜) • ((2⁻¹ : 𝕜) • x + (2⁻¹ : 𝕜) • y) = x + y := by
    rw [smul_add, smul_inv_smul₀ two_ne_zero, smul_inv_smul₀ two_ne_zero]
  exact h2 ▸ h 2 two_pos _ hmid

/-- Over a linearly ordered semifield, a convex conic set is the carrier of a convex cone. -/
theorem IsConic.exists_convexCone (h : IsConic 𝕜 s) (hs : Convex 𝕜 s) :
    ∃ K : ConvexCone 𝕜 M, (K : Set M) = s :=
  ⟨⟨s, fun c hc x hx ↦ h c hc x hx, fun _ hx _ hy ↦ h.add_mem hs hx hy⟩, rfl⟩

/-- Over a linearly ordered semifield, a nonempty convex set invariant under all scalars is the
carrier of a submodule. -/
theorem _root_.MulAction.IsInvariantBlock.exists_submodule (h : MulAction.IsInvariantBlock 𝕜 s)
    (hs : Convex 𝕜 s) (hne : s.Nonempty) : ∃ p : Submodule 𝕜 M, (p : Set M) = s := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨⟨⟨⟨s, fun hy hz ↦ h.isConic.add_mem hs hy hz⟩, by simpa using h 0 (smul_mem_smul_set hx)⟩,
    fun c _ hy ↦ h c (smul_mem_smul_set hy)⟩, rfl⟩

end Module

end LinearOrderedSemifield

/-- Over a linearly ordered field, a nonzero multiple of `x` lies in a symmetric conic set exactly
when `x` does. -/
theorem IsConic.smul_mem_iff_of_ne_zero [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [Module 𝕜 M] {s : Set M} {c : 𝕜} {x : M} (h : IsConic 𝕜 s)
    (hneg : ∀ x ∈ s, -x ∈ s) (hc : c ≠ 0) : c • x ∈ s ↔ x ∈ s :=
  ⟨fun hx ↦ inv_smul_smul₀ hc x ▸ h.smul_mem_of_ne_zero hneg (inv_ne_zero hc) hx,
    h.smul_mem_of_ne_zero hneg hc⟩

end TauCeti
