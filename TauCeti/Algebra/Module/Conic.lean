/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Conic sets

A set `s` in a module over an ordered semiring `𝕜` is *conic*, `TauCeti.IsConic 𝕜 s`, when it is
closed under multiplication by positive scalars. In the literature such a set is often called a
cone; microlocal analysis calls it conic. Unlike Mathlib's bundled `ConvexCone 𝕜 M` and
`PointedCone 𝕜 M`, conicity is a predicate on sets and asks for no convexity: the union of the two
coordinate axes of `ℝ²`, or the set where a quadratic form is nonpositive, is conic and not
convex. Such sets are the cones of rank `k` with respect to which monotone flows are studied, and
the frequency cones of microlocal analysis.

A set is *symmetric* when `∀ x ∈ s, -x ∈ s`; this is written out as a hypothesis, as Mathlib
does. Invariance under all scalars is Mathlib's `MulAction.IsInvariantBlock 𝕜 s`; over a linearly
ordered field it says exactly that `s` is conic, symmetric, and contains `0` unless it is empty
(`TauCeti.isInvariantBlock_iff_isConic`).

## Main definitions

* `TauCeti.IsConic 𝕜 s`: `c • x ∈ s` for every `c > 0` and every `x ∈ s`.
* `TauCeti.IsConic.toConvexCone`: a convex conic set as a `ConvexCone`.
* `MulAction.IsInvariantBlock.toSubMulAction`: a set invariant under all scalars as a
  `SubMulAction`.
* `MulAction.IsInvariantBlock.toSubmodule`: a nonempty convex set invariant under all scalars as a
  `Submodule`.

## Main results

* `ConvexCone.isConic`, `PointedCone.isConic`, `Submodule.isConic`, `SubMulAction.isConic`: the
  carriers of Mathlib's cones, submodules and sub-actions are conic.
* `TauCeti.isConic_and_convex_iff`: over a linearly ordered field, a set is conic and convex if and
  only if it is the carrier of a `ConvexCone`.
* `TauCeti.isInvariantBlock_iff_isConic`: over a linearly ordered field, a set is invariant under
  all scalars if and only if it is conic, symmetric, and contains `0` when nonempty.
* `TauCeti.isInvariantBlock_iff_exists_subMulAction`: a set is invariant under all scalars if and
  only if it is the carrier of a `SubMulAction`.
* `TauCeti.IsConic.smul_mem_iff`, `TauCeti.IsConic.smul_mem_iff_of_ne_zero`: membership of
  `c • x`.
* Stability of conicity under unions, intersections, negation, sums, products, complements,
  `insert 0`, and images and preimages under equivariant maps; `Set.univ`, `∅` and `{0}` are
  conic.
* `TauCeti.IsConic.preimage_of_homogeneous`, `QuadraticMap.isConic_preimage`: preimages of conic
  sets under positively homogeneous maps, in particular under quadratic maps, are conic; for
  instance `{x | Q x ≤ 0}`, `{x | 0 ≤ Q x}` and `{x | Q x = 0}` for a quadratic form `Q`.

## References

* L. A. Sánchez, *Cones of rank 2 and the Poincaré–Bendixson property for a new class of
  monotone systems*, J. Differential Equations 246 (2009), 1978–1990, Definition 1.
* L. Feng, Y. Wang, J. Wu, *Semiflows "monotone with respect to high-rank cones" on a Banach
  space*, SIAM J. Math. Anal. 49 (2017), Definition 2.1.
-/

public section

open Set
open scoped Pointwise

namespace TauCeti

variable {𝕜 M N F : Type*} {ι : Sort*}

section Defs

variable (𝕜) [Zero 𝕜] [LT 𝕜] [SMul 𝕜 M]

/-- A set `s` is *conic* over `𝕜` when it is closed under multiplication by positive scalars:
`c • x ∈ s` for all `c > 0` and `x ∈ s`. No convexity is required. -/
def IsConic (s : Set M) : Prop :=
  ∀ c : 𝕜, 0 < c → ∀ x ∈ s, c • x ∈ s

variable {𝕜}

theorem isConic_iff {s : Set M} : IsConic 𝕜 s ↔ ∀ c : 𝕜, 0 < c → ∀ x ∈ s, c • x ∈ s :=
  Iff.rfl

theorem IsConic.smul_mem {s : Set M} (hs : IsConic 𝕜 s) {c : 𝕜} (hc : 0 < c) {x : M}
    (hx : x ∈ s) : c • x ∈ s :=
  hs c hc x hx

end Defs

/-! ### Set operations -/

section SetOperations

variable [Zero 𝕜] [LT 𝕜]

section SMul

variable [SMul 𝕜 M] [SMul 𝕜 N] {s t : Set M}

variable (𝕜 M) in
@[simp]
theorem isConic_univ : IsConic 𝕜 (univ : Set M) :=
  fun _ _ _ _ ↦ mem_univ _

variable (𝕜 M) in
@[simp]
theorem isConic_empty : IsConic 𝕜 (∅ : Set M) :=
  fun _ _ _ hx ↦ hx.elim

theorem isConic_iUnion {s : ι → Set M} (hs : ∀ i, IsConic 𝕜 (s i)) : IsConic 𝕜 (⋃ i, s i) :=
  fun c hc x hx ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, (hs i).smul_mem hc hi⟩

theorem isConic_sUnion {S : Set (Set M)} (hS : ∀ s ∈ S, IsConic 𝕜 s) : IsConic 𝕜 (⋃₀ S) := by
  rw [sUnion_eq_iUnion]
  exact isConic_iUnion fun s ↦ hS s s.property

theorem IsConic.union (hs : IsConic 𝕜 s) (ht : IsConic 𝕜 t) : IsConic 𝕜 (s ∪ t) := by
  rw [union_eq_iUnion]
  exact isConic_iUnion fun b ↦ by cases b <;> assumption

theorem isConic_iInter {s : ι → Set M} (hs : ∀ i, IsConic 𝕜 (s i)) : IsConic 𝕜 (⋂ i, s i) :=
  fun _ hc _ hx ↦ mem_iInter.2 fun i ↦ (hs i).smul_mem hc (mem_iInter.1 hx i)

theorem isConic_sInter {S : Set (Set M)} (hS : ∀ s ∈ S, IsConic 𝕜 s) : IsConic 𝕜 (⋂₀ S) := by
  rw [sInter_eq_iInter]
  exact isConic_iInter fun s ↦ hS s s.property

theorem IsConic.inter (hs : IsConic 𝕜 s) (ht : IsConic 𝕜 t) : IsConic 𝕜 (s ∩ t) :=
  fun _ hc _ hx ↦ ⟨hs.smul_mem hc hx.1, ht.smul_mem hc hx.2⟩

theorem IsConic.prod (hs : IsConic 𝕜 s) {t : Set N} (ht : IsConic 𝕜 t) :
    IsConic 𝕜 (s ×ˢ t) :=
  fun _ hc _ hx ↦ ⟨hs.smul_mem hc hx.1, ht.smul_mem hc hx.2⟩

/-- The image of a conic set under an equivariant map, such as a linear map, is conic. -/
theorem IsConic.image [FunLike F M N] [MulActionHomClass F 𝕜 M N] (hs : IsConic 𝕜 s) (f : F) :
    IsConic 𝕜 (f '' s) := by
  rintro c hc _ ⟨x, hx, rfl⟩
  exact ⟨c • x, hs.smul_mem hc hx, map_smul f c x⟩

/-- The preimage of a conic set under an equivariant map, such as a linear map, is conic. -/
theorem IsConic.preimage [FunLike F M N] [MulActionHomClass F 𝕜 M N] {t : Set N}
    (ht : IsConic 𝕜 t) (f : F) : IsConic 𝕜 (f ⁻¹' t) := fun c hc x hx ↦ by
  rw [mem_preimage, map_smul]
  exact ht.smul_mem hc hx

end SMul

section SMulZeroClass

variable [Zero M] [SMulZeroClass 𝕜 M] {s : Set M}

variable (𝕜 M) in
@[simp]
theorem isConic_singleton_zero : IsConic 𝕜 ({0} : Set M) := by
  rintro c - _ rfl
  exact smul_zero c

theorem IsConic.insert_zero (hs : IsConic 𝕜 s) : IsConic 𝕜 (insert 0 s) := by
  rw [insert_eq]
  exact (isConic_singleton_zero 𝕜 M).union hs

end SMulZeroClass

theorem IsConic.neg [AddGroup M] [DistribSMul 𝕜 M] {s : Set M} (hs : IsConic 𝕜 s) :
    IsConic 𝕜 (-s) := fun c hc x hx ↦ by
  rw [mem_neg, ← smul_neg]
  exact hs.smul_mem hc hx

theorem IsConic.add [AddZeroClass M] [DistribSMul 𝕜 M] {s t : Set M} (hs : IsConic 𝕜 s)
    (ht : IsConic 𝕜 t) : IsConic 𝕜 (s + t) := by
  rintro c hc _ ⟨x, hx, y, hy, rfl⟩
  exact ⟨c • x, hs.smul_mem hc hx, c • y, ht.smul_mem hc hy, (smul_add c x y).symm⟩

end SetOperations

/-- In a symmetric set, `-x` lies in the set exactly when `x` does. -/
theorem neg_mem_iff_of_forall_neg_mem [InvolutiveNeg M] {s : Set M} (hneg : ∀ x ∈ s, -x ∈ s)
    {x : M} : -x ∈ s ↔ x ∈ s :=
  ⟨fun h ↦ neg_neg x ▸ hneg _ h, hneg x⟩

/-! ### Membership over a linearly ordered field -/

section LinearOrderedField

variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

section MulAction

variable [MulAction 𝕜 M] {s : Set M}

/-- For `c > 0`, `c • x` lies in a conic set exactly when `x` does. -/
theorem IsConic.smul_mem_iff (hs : IsConic 𝕜 s) {c : 𝕜} (hc : 0 < c) {x : M} :
    c • x ∈ s ↔ x ∈ s :=
  ⟨fun h ↦ inv_smul_smul₀ hc.ne' x ▸ hs.smul_mem (inv_pos.2 hc) h, hs.smul_mem hc⟩

/-- The complement of a conic set is conic. -/
theorem IsConic.compl (hs : IsConic 𝕜 s) : IsConic 𝕜 sᶜ :=
  fun _ hc _ hx h ↦ hx ((hs.smul_mem_iff hc).1 h)

end MulAction

variable [AddCommGroup M] [Module 𝕜 M] {s : Set M}

/-- For `c ≠ 0`, `c • x` lies in a symmetric conic set exactly when `x` does. -/
theorem IsConic.smul_mem_iff_of_ne_zero (hs : IsConic 𝕜 s) (hneg : ∀ x ∈ s, -x ∈ s) {c : 𝕜}
    (hc : c ≠ 0) {x : M} : c • x ∈ s ↔ x ∈ s := by
  rcases hc.lt_or_gt with hc | hc
  · rw [← neg_neg c, neg_smul, neg_mem_iff_of_forall_neg_mem hneg,
      hs.smul_mem_iff (neg_pos.2 hc)]
  · exact hs.smul_mem_iff hc

/-- Over a linearly ordered field, a set is invariant under multiplication by every scalar if and
only if it is conic, symmetric, and contains `0` when it is nonempty. -/
theorem isInvariantBlock_iff_isConic :
    MulAction.IsInvariantBlock 𝕜 s ↔
      IsConic 𝕜 s ∧ (∀ x ∈ s, -x ∈ s) ∧ (s.Nonempty → 0 ∈ s) := by
  refine ⟨fun h ↦ ⟨fun c _ x hx ↦ h c (smul_mem_smul_set hx), fun x hx ↦ ?_, ?_⟩, ?_⟩
  · simpa using h (-1) (smul_mem_smul_set hx)
  · rintro ⟨x, hx⟩
    simpa using h 0 (smul_mem_smul_set hx)
  · rintro ⟨hs, hneg, h0⟩ c _ ⟨x, hx, rfl⟩
    rcases eq_or_ne c 0 with rfl | hc
    · simpa using h0 ⟨x, hx⟩
    · exact (hs.smul_mem_iff_of_ne_zero hneg hc).2 hx

end LinearOrderedField

/-! ### Cones, submodules and sub-actions -/

section Carriers

variable [Semiring 𝕜] [PartialOrder 𝕜]

theorem _root_.ConvexCone.isConic [AddCommMonoid M] [SMul 𝕜 M] (C : ConvexCone 𝕜 M) :
    IsConic 𝕜 (C : Set M) :=
  fun _ hc _ hx ↦ C.smul_mem hc hx

theorem _root_.SubMulAction.isConic [SMul 𝕜 M] (p : SubMulAction 𝕜 M) : IsConic 𝕜 (p : Set M) :=
  fun c _ _ hx ↦ p.smul_mem c hx

theorem _root_.Submodule.isConic [AddCommMonoid M] [Module 𝕜 M] (p : Submodule 𝕜 M) :
    IsConic 𝕜 (p : Set M) :=
  p.toSubMulAction.isConic

theorem _root_.PointedCone.isConic [IsOrderedRing 𝕜] [AddCommMonoid M] [Module 𝕜 M]
    (C : PointedCone 𝕜 M) : IsConic 𝕜 (C : Set M) :=
  C.toConvexCone.isConic

end Carriers

section ConvexCone

variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommMonoid M] [Module 𝕜 M]
  {s : Set M}

/-- A convex conic set is closed under addition. -/
theorem IsConic.add_mem (hs : IsConic 𝕜 s) (hc : Convex 𝕜 s) {x y : M} (hx : x ∈ s)
    (hy : y ∈ s) : x + y ∈ s := by
  have h2 : (0 : 𝕜) < 2 := two_pos
  have hmid : (2⁻¹ : 𝕜) • x + (2⁻¹ : 𝕜) • y ∈ s :=
    hc hx hy (inv_pos.2 h2).le (inv_pos.2 h2).le (by norm_num)
  simpa [smul_add, smul_smul] using hs.smul_mem h2 hmid

/-- A convex conic set, as a `ConvexCone`. -/
def IsConic.toConvexCone (hs : IsConic 𝕜 s) (hc : Convex 𝕜 s) : ConvexCone 𝕜 M where
  carrier := s
  smul_mem' _ hc' _ hx := hs.smul_mem hc' hx
  add_mem' _ hx _ hy := hs.add_mem hc hx hy

@[simp]
theorem IsConic.coe_toConvexCone (hs : IsConic 𝕜 s) (hc : Convex 𝕜 s) :
    (hs.toConvexCone hc : Set M) = s :=
  (rfl)

@[simp]
theorem IsConic.mem_toConvexCone (hs : IsConic 𝕜 s) (hc : Convex 𝕜 s) {x : M} :
    x ∈ hs.toConvexCone hc ↔ x ∈ s :=
  Iff.rfl

/-- Over a linearly ordered field, a set is conic and convex if and only if it is the carrier of a
`ConvexCone`. -/
theorem isConic_and_convex_iff :
    IsConic 𝕜 s ∧ Convex 𝕜 s ↔ ∃ C : ConvexCone 𝕜 M, (C : Set M) = s := by
  refine ⟨fun h ↦ ⟨h.1.toConvexCone h.2, rfl⟩, ?_⟩
  rintro ⟨C, rfl⟩
  exact ⟨C.isConic, C.convex⟩

end ConvexCone

end TauCeti

/-! ### Invariance under all scalars -/

namespace SubMulAction

variable {𝕜 M : Type*} [SMul 𝕜 M]

/-- The carrier of a `SubMulAction` is invariant under all scalars. -/
theorem isInvariantBlock (p : SubMulAction 𝕜 M) : MulAction.IsInvariantBlock 𝕜 (p : Set M) := by
  rintro c _ ⟨x, hx, rfl⟩
  exact p.smul_mem c hx

end SubMulAction

namespace MulAction.IsInvariantBlock

variable {𝕜 M : Type*}

section SMul

variable [SMul 𝕜 M] {s : Set M}

/-- A set invariant under all scalars, as a `SubMulAction`. -/
def toSubMulAction (h : IsInvariantBlock 𝕜 s) : SubMulAction 𝕜 M where
  carrier := s
  smul_mem' c _ hx := h c (smul_mem_smul_set hx)

@[simp]
theorem coe_toSubMulAction (h : IsInvariantBlock 𝕜 s) : (h.toSubMulAction : Set M) = s :=
  (rfl)

@[simp]
theorem mem_toSubMulAction (h : IsInvariantBlock 𝕜 s) {x : M} :
    x ∈ h.toSubMulAction ↔ x ∈ s :=
  Iff.rfl

end SMul

section Submodule

variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M] [Module 𝕜 M]
  {s : Set M}

/-- A nonempty convex set invariant under all scalars, as a `Submodule`. -/
def toSubmodule (h : IsInvariantBlock 𝕜 s) (hc : Convex 𝕜 s) (hne : s.Nonempty) :
    Submodule 𝕜 M where
  carrier := s
  zero_mem' := (TauCeti.isInvariantBlock_iff_isConic.1 h).2.2 hne
  add_mem' hx hy := (TauCeti.isInvariantBlock_iff_isConic.1 h).1.add_mem hc hx hy
  smul_mem' c _ hx := h c (smul_mem_smul_set hx)

@[simp]
theorem coe_toSubmodule (h : IsInvariantBlock 𝕜 s) (hc : Convex 𝕜 s) (hne : s.Nonempty) :
    (h.toSubmodule hc hne : Set M) = s :=
  (rfl)

@[simp]
theorem mem_toSubmodule (h : IsInvariantBlock 𝕜 s) (hc : Convex 𝕜 s) (hne : s.Nonempty)
    {x : M} : x ∈ h.toSubmodule hc hne ↔ x ∈ s :=
  Iff.rfl

end Submodule

end MulAction.IsInvariantBlock

namespace TauCeti

variable {𝕜 M N : Type*}

/-- A set is invariant under all scalars if and only if it is the carrier of a `SubMulAction`. -/
theorem isInvariantBlock_iff_exists_subMulAction [SMul 𝕜 M] {s : Set M} :
    MulAction.IsInvariantBlock 𝕜 s ↔ ∃ p : SubMulAction 𝕜 M, (p : Set M) = s :=
  ⟨fun h ↦ ⟨h.toSubMulAction, rfl⟩, by rintro ⟨p, rfl⟩; exact p.isInvariantBlock⟩

/-! ### Homogeneous maps and quadratic maps -/

section Homogeneous

variable [Semiring 𝕜] [PartialOrder 𝕜] [IsStrictOrderedRing 𝕜] [SMul 𝕜 M] [SMul 𝕜 N]

/-- The preimage of a conic set under a map that is positively homogeneous of some degree `n`,
`f (c • x) = c ^ n • f x` for `c > 0`, is conic. -/
theorem IsConic.preimage_of_homogeneous {f : M → N} {n : ℕ}
    (hf : ∀ c : 𝕜, 0 < c → ∀ x, f (c • x) = c ^ n • f x) {t : Set N} (ht : IsConic 𝕜 t) :
    IsConic 𝕜 (f ⁻¹' t) := fun c hc x hx ↦ by
  rw [mem_preimage, hf c hc x]
  exact ht.smul_mem (pow_pos hc n) hx

end Homogeneous

section Ordered

variable [Zero 𝕜] [Preorder 𝕜] [Zero N] [Preorder N] [SMulWithZero 𝕜 N] [PosSMulMono 𝕜 N]

variable (𝕜 N) in
/-- The nonnegative elements of an ordered module form a conic set. -/
theorem isConic_Ici_zero : IsConic 𝕜 (Ici (0 : N)) :=
  fun _ hc _ hx ↦ smul_nonneg hc.le hx

variable (𝕜 N) in
/-- The nonpositive elements of an ordered module form a conic set. -/
theorem isConic_Iic_zero : IsConic 𝕜 (Iic (0 : N)) :=
  fun _ hc _ hx ↦ smul_nonpos_of_nonneg_of_nonpos hc.le hx

end Ordered

end TauCeti

namespace QuadraticMap

open TauCeti

variable {𝕜 M N : Type*}

/-- The preimage of a conic set under a quadratic map is conic, since `Q (c • x) = (c * c) • Q x`.
For a quadratic form `Q`, this applies to `{x | Q x ≤ 0} = Q ⁻¹' Iic 0` (by `isConic_Iic_zero`),
to `{x | 0 ≤ Q x} = Q ⁻¹' Ici 0` (by `isConic_Ici_zero`) and to `{x | Q x = 0} = Q ⁻¹' {0}` (by
`isConic_singleton_zero`). -/
theorem isConic_preimage [CommSemiring 𝕜] [PartialOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommMonoid M] [Module 𝕜 M] [AddCommMonoid N] [Module 𝕜 N] (Q : QuadraticMap 𝕜 M N)
    {t : Set N} (ht : IsConic 𝕜 t) : IsConic 𝕜 (Q ⁻¹' t) :=
  ht.preimage_of_homogeneous (n := 2) fun c _ x ↦ by rw [Q.map_smul, pow_two]

/-- The preimage of any set under a quadratic map is symmetric, since `Q (-x) = Q x`. -/
theorem neg_mem_preimage [CommRing 𝕜] [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N]
    [Module 𝕜 N] (Q : QuadraticMap 𝕜 M N) {t : Set N} {x : M} (hx : x ∈ Q ⁻¹' t) :
    -x ∈ Q ⁻¹' t := by
  rwa [mem_preimage, Q.map_neg]

end QuadraticMap
