/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Order
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Prod
import Mathlib.Geometry.Convex.Cone.Dual

/-!
# Salience and functional-sign bounds for cones, and the line spanned by a ray

Mathlib's `ConvexCone.Salient` records that a convex cone contains no line. This file proves the
two closure properties of salience that concern standard cone constructions, the image under an
injective linear map and the product of two pointed cones, together with the salience of the cone
hull of a single vector and of the cone hull of a set on which some linear functional is positive.
It records the sign bounds behind that salience: a linear functional nonnegative (respectively
positive) on a set is nonnegative on its cone hull (respectively positive on the nonzero vectors
of it), and it gives a cone-hull inclusion for the image of a set under an indexing map, splitting
off one index, and describes the convex cone hull of such an image by positive combinations. It
also computes the dimension of the linear span of the cone hull of a single nonzero vector, which
is the one-dimensionality making such a cone a ray, and the invariance of that dimension under
multiplying a cone by the zero cone. None of these statements involves a
lattice, so they belong to the generic convex-cone API rather than to any consumer of it.

## Main declarations

* `ConvexCone.Salient.map`: the image of a salient convex cone under an injective linear map is
  salient.
* `ConvexCone.Salient.prod`: a product of salient pointed cones is salient.
* `ConvexCone.Salient.nonneg_of_smul_mem`: a nonzero element of a salient cone has no negative
  multiple in the cone.
* `ConvexCone.Salient.eq_of_sub_mem_of_sub_mem`: in a salient cone, `x ≤ y ≤ x` in the cone
  order forces `y = x`.
* `ConvexCone.Salient.le_of_sub_mem_of_sub_mem`: in a salient cone, `a • x ≤ y ≤ b • x` with `x`
  a nonzero element of the cone forces `a ≤ b`.
* `ConvexCone.Salient.convex_sdiff_singleton_zero`: a salient cone stays convex when the origin
  is removed.
* `PointedCone.map_comap_eq_of_le_range`: mapping a preimage recovers a cone in the range.
* `PointedCone.comap_eq_iff_of_injective`: for an injective map, a cone in the range and a cone in
  the source correspond under preimage exactly when they correspond under image;
  `PointedCone.comap_span_subtype_eq_iff` is the case of the inclusion of the span of a cone.
* `PointedCone.map_le_map_iff_of_injective`: injective maps reflect cone inclusions.
* `PointedCone.map_comap_span_subtype`: inclusion of the span recovers the original cone.
* `PointedCone.mem_hull_singleton_one`: the cone hull of `1` consists of the nonnegative scalars.
* `PointedCone.salient_hull_singleton`: the cone hull of a single vector is salient.
* `PointedCone.mem_hull_of_convex`: the cone hull of a convex set containing `0` consists of the
  positive multiples of its points; `PointedCone.mem_hull_image_sub_of_convex` is the form based at
  an arbitrary point of the set.
* `PointedCone.apply_nonneg_of_mem_hull`: a linear functional nonnegative on a set is nonnegative
  on its cone hull.
* `PointedCone.apply_pos_of_mem_hull` and `PointedCone.salient_hull_of_forall_pos`: a linear
  functional positive on a set is positive on the nonzero vectors of its cone hull, which is
  therefore salient; `PointedCone.eq_zero_of_add_eq_zero_of_mem_hull` is the additive form.
* `PointedCone.hull_image_le_hull_insert`: the cone hull of the image of a set lies in the cone hull
  of the image of one index together with the image of the other members of the set.
* `PointedCone.finrank_span_coe_eq_zero_iff`: in a finite-dimensional space, a pointed cone
  spans a zero-dimensional subspace exactly when it is the zero cone.
* `PointedCone.finrank_span_coe_hull_singleton`: the cone hull of a nonzero vector spans a line.
* `PointedCone.ne_bot_of_finrank_span_coe_ne_zero`: a pointed cone whose span has nonzero
  dimension is not the zero cone.
* `PointedCone.finrank_span_coe_prod_bot` and `PointedCone.finrank_span_coe_bot_prod`:
  multiplying a pointed cone by the zero cone leaves the dimension of the span of the cone
  unchanged.
* `PointedCone.mapsTo_nsmul_linearMap_id`: multiplication by a natural number carries a pointed
  cone into itself.
* `ConvexCone.mem_hull_image_iff`: the convex cone hull of a subfamily `v '' s` consists of the
  positive combinations of `v` with a nonzero nonnegative weight supported on `s`.
* `PointedCone.map_linearEquiv_mul`: mapping a pointed cone by a product of linear automorphisms
  maps it by each factor in turn; `PointedCone.map_map_linearEquiv_inv` and
  `PointedCone.map_inv_map_linearEquiv` cancel a linear automorphism against its inverse.
* `PointedCone.map_inf_comap_of_comm`: transporting `σ ⊓ g⁻¹(τ)` by `γ` gives
  `γ(σ) ⊓ g⁻¹(γ'(τ))` when `g ∘ γ = γ' ∘ g`.
-/

public section

namespace ConvexCone.Salient

variable {R V V' : Type*} [Semiring R] [PartialOrder R] [AddCommGroup V] [AddCommGroup V']
  [Module R V] [Module R V']

/-- The image of a salient convex cone under an injective linear map is salient. -/
theorem map {C : ConvexCone R V} {g : V →ₗ[R] V'} (hC : C.Salient)
    (hg : Function.Injective g) : (C.map g).Salient := by
  rintro _ ⟨x, hx, rfl⟩ hne ⟨y, hy, hgy⟩
  exact hC x hx (by rintro rfl; simp at hne) (hg (hgy.trans (map_neg g x).symm) ▸ hy)

/-- A product of salient pointed cones is salient. -/
theorem prod [IsOrderedRing R] {σ : PointedCone R V} {τ : PointedCone R V'}
    (hσ : (σ : ConvexCone R V).Salient) (hτ : (τ : ConvexCone R V').Salient) :
    ((σ.prod τ : PointedCone R (V × V')) : ConvexCone R (V × V')).Salient := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩ hne ⟨hnx, hny⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · exact hτ y hy (fun h ↦ hne (by simp [h])) hny
  · exact hσ x hx hx0 hnx

/-- In a salient convex cone over a linearly ordered field, a nonzero element `x` has no negative
multiple in the cone: if `s • x` lies in the cone, then `0 ≤ s`. -/
theorem nonneg_of_smul_mem {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Module 𝕜 V] {C : ConvexCone 𝕜 V} (hC : C.Salient) {x : V} (hx : x ∈ C) (hx₀ : x ≠ 0)
    {s : 𝕜} (hs : s • x ∈ C) : 0 ≤ s := by
  by_contra! hneg
  refine hC _ hs (smul_ne_zero hneg.ne hx₀) ?_
  rw [← neg_smul]
  exact C.smul_mem (neg_pos.2 hneg) hx

/-- In a salient convex cone, if `y - x` and `x - y` both lie in the cone, then `y = x`: the order
defined by the cone is antisymmetric. -/
theorem eq_of_sub_mem_of_sub_mem {C : ConvexCone R V} (hC : C.Salient) {x y : V}
    (h₁ : y - x ∈ C) (h₂ : x - y ∈ C) : y = x := by
  by_contra hne
  exact hC _ h₁ (sub_ne_zero.2 hne) (by rwa [neg_sub])

/-- In a salient convex cone over a linearly ordered field, if `x` is a nonzero element of the
cone and `y - a • x` and `b • x - y` lie in the cone, then `a ≤ b`: the lower constant of a
comparison `a • x ≤ y ≤ b • x` never exceeds the upper one. -/
theorem le_of_sub_mem_of_sub_mem {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Module 𝕜 V] {C : ConvexCone 𝕜 V} (hC : C.Salient) {x y : V} (hx : x ∈ C) (hx₀ : x ≠ 0)
    {a b : 𝕜} (h₁ : y - a • x ∈ C) (h₂ : b • x - y ∈ C) : a ≤ b := by
  have h : (b - a) • x ∈ C := by
    convert C.add_mem h₁ h₂ using 1
    rw [sub_smul]
    abel
  exact sub_nonneg.1 (hC.nonneg_of_smul_mem hx hx₀ h)

/-- Removing the origin from a salient convex cone leaves a convex set. -/
theorem convex_sdiff_singleton_zero [IsDomain R] [Module.IsTorsionFree R V] {C : ConvexCone R V}
    (hC : C.Salient) : Convex R ((C : Set V) \ {0}) := by
  refine convex_iff_forall_pos.2 fun x hx y hy a b ha hb _ ↦
    ⟨C.add_mem (C.smul_mem ha hx.1) (C.smul_mem hb hy.1), fun h ↦ ?_⟩
  refine hC _ (C.smul_mem ha hx.1) (smul_ne_zero ha.ne' hx.2) ?_
  rw [neg_eq_of_add_eq_zero_right h]
  exact C.smul_mem hb hy.1

end ConvexCone.Salient

namespace PointedCone

section Map

variable {R V W : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] {f : V →ₗ[R] W}

/-- Mapping the preimage of a cone recovers it when it lies in the range. -/
theorem map_comap_eq_of_le_range {C : PointedCone R W} (h : (C : Set W) ⊆ LinearMap.range f) :
    (C.comap f).map f = C := by
  -- Cone images and preimages use the restriction to nonnegative scalars,
  -- which has the same range as a set.
  exact Submodule.map_comap_eq_of_le (f := f.restrictScalars (Nonneg R)) (p := C) h

/-- Along an injective linear map, a cone contained in the range has preimage `D` exactly when it is
the image of `D`. -/
theorem comap_eq_iff_of_injective (hf : Function.Injective f) {C : PointedCone R W}
    (h : (C : Set W) ⊆ LinearMap.range f) {D : PointedCone R V} :
    C.comap f = D ↔ C = D.map f := by
  constructor
  · rintro rfl
    exact (map_comap_eq_of_le_range h).symm
  · rintro rfl
    exact SetLike.ext fun x ↦ mem_comap.trans (mem_map.trans hf.mem_set_image)

/-- An injective linear map preserves and reflects inclusion of pointed cones. -/
theorem map_le_map_iff_of_injective (hf : Function.Injective f) {C D : PointedCone R V} :
    C.map f ≤ D.map f ↔ C ≤ D := by
  -- Both cone images are submodule images for the restriction to nonnegative scalars.
  exact Submodule.map_le_map_iff_of_injective (f := f.restrictScalars (Nonneg R)) hf C D

/-- Including a cone from its own span recovers the original cone. -/
@[simp]
theorem map_comap_span_subtype (C : PointedCone R V) :
    (C.comap (Submodule.span R (C : Set V)).subtype).map
      (Submodule.span R (C : Set V)).subtype = C :=
  map_comap_eq_of_le_range fun x hx ↦ ⟨⟨x, Submodule.subset_span hx⟩, rfl⟩

/-- A subcone of `C`, regarded in the span of `C`, is determined by its image in the ambient
space. -/
theorem comap_span_subtype_eq_iff {C D : PointedCone R V} (h : D ≤ C)
    {F : PointedCone R (Submodule.span R (C : Set V))} :
    D.comap (Submodule.span R (C : Set V)).subtype = F ↔
      D = F.map (Submodule.span R (C : Set V)).subtype :=
  comap_eq_iff_of_injective (Submodule.injective_subtype _) fun x hx ↦
    ⟨⟨x, Submodule.subset_span (h hx)⟩, rfl⟩

end Map

section HullOne

variable {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]

/-- The cone hull of `1` in the scalars consists of the nonnegative scalars. -/
@[simp]
theorem mem_hull_singleton_one {x : R} : x ∈ hull R {(1 : R)} ↔ 0 ≤ x := by
  simp [mem_hull_singleton]

end HullOne

section HullSalient

variable {R V : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommGroup V] [Module R V] [NoZeroSMulDivisors R V]

/-- The cone hull of a single vector is salient. -/
theorem salient_hull_singleton (x : V) : (hull R {x} : ConvexCone R V).Salient := by
  rintro y hy hy0 hny
  obtain ⟨r, hr0, rfl⟩ := mem_hull_singleton.1 hy
  obtain ⟨t, ht0, ht⟩ := mem_hull_singleton.1 hny
  have hrt : (r + t) • x = 0 := by rw [add_smul, ht, add_neg_cancel]
  rcases eq_zero_or_eq_zero_of_smul_eq_zero hrt with h | rfl
  · simp [((add_eq_zero_iff_of_nonneg_left hr0 ht0).1 h).1] at hy0
  · simp at hy0

end HullSalient

section HullConvex

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup V]
  [Module 𝕜 V] {s : Set V} {x y : V}

open scoped Pointwise in
/-- The cone hull of a convex set containing `0` is the union of the positive multiples of that
set. The hypothesis `0 ∈ s` cannot be dropped: the cone hull always contains `0`. -/
theorem mem_hull_of_convex (hs : Convex 𝕜 s) (h0 : (0 : V) ∈ s) :
    x ∈ hull 𝕜 s ↔ ∃ r : 𝕜, 0 < r ∧ x ∈ r • s := by
  rw [← ConvexCone.mem_hull_of_convex hs]
  have hpointed : (ConvexCone.hull 𝕜 s).Pointed := ConvexCone.subset_hull h0
  constructor
  · intro hx
    have hle : hull 𝕜 s ≤ (ConvexCone.hull 𝕜 s).toPointedCone hpointed :=
      Submodule.span_le.2 fun y hy ↦
        (ConvexCone.mem_toPointedCone hpointed y).2 (ConvexCone.subset_hull hy)
    exact (ConvexCone.mem_toPointedCone hpointed x).1 (hle hx)
  · intro hx
    have hle : ConvexCone.hull 𝕜 s ≤ (hull 𝕜 s : ConvexCone 𝕜 V) :=
      ConvexCone.hull_min fun _ hy ↦ mem_toConvexCone.2 (subset_hull hy)
    exact mem_toConvexCone.1 (hle hx)

/-- For a convex set `s` and a point `y ∈ s`, the cone hull of the differences `c - y`, `c ∈ s`,
consists of the positive multiples of these differences. The hypothesis `y ∈ s` cannot be dropped:
the cone hull always contains `0`. -/
theorem mem_hull_image_sub_of_convex (hs : Convex 𝕜 s) (hy : y ∈ s) :
    x ∈ hull 𝕜 ((· - y) '' s) ↔ ∃ r : 𝕜, 0 < r ∧ ∃ c ∈ s, r • (c - y) = x := by
  have hconv : Convex 𝕜 ((· - y) '' s) := by
    simpa only [sub_eq_neg_add] using hs.translate (-y)
  simp only [mem_hull_of_convex hconv ⟨y, hy, sub_self y⟩, Set.mem_smul_set,
    Set.exists_mem_image]

end HullConvex

section HullPos

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] {s : Set V}
  {f : Module.Dual R V} {x : V}

section PartialOrder

variable [PartialOrder R] [IsOrderedRing R]

/-- A linear functional that is nonnegative on a set is nonnegative on its cone hull. -/
theorem apply_nonneg_of_mem_hull (hs : ∀ y ∈ s, 0 ≤ f y) (hx : x ∈ hull R s) : 0 ≤ f x := by
  have hf : f ∈ dual (Module.Dual.eval R V) (hull R s) := by
    rw [dual_hull]
    exact fun y hy => hs y hy
  exact hf hx

end PartialOrder

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- If a linear functional is positive on a set, then the only vector of its cone hull on which
the functional vanishes is zero. -/
theorem eq_zero_of_mem_hull_of_apply_eq_zero (hs : ∀ y ∈ s, 0 < f y) (hx : x ∈ hull R s)
    (h : f x = 0) : x = 0 := by
  have hs' : ∀ y ∈ s, 0 ≤ f y := fun y hy => (hs y hy).le
  induction hx using Submodule.span_induction with
  | mem x hx => exact ((hs x hx).ne' h).elim
  | zero => rfl
  | add x y hxs hys hx hy =>
    rw [map_add] at h
    have := (add_eq_zero_iff_of_nonneg_left (apply_nonneg_of_mem_hull hs' hxs)
      (apply_nonneg_of_mem_hull hs' hys)).mp h
    rw [hx this.1, hy this.2, add_zero]
  | smul c x hxs hx =>
    obtain ⟨c, hc⟩ := c
    simp only [Nonneg.mk_smul, map_smul, smul_eq_mul] at h ⊢
    rcases hc.eq_or_lt with rfl | hc
    · simp
    · rw [hx ?_, smul_zero]
      by_contra hne
      exact (mul_pos hc ((apply_nonneg_of_mem_hull hs' hxs).lt_of_ne' hne)).ne' h

/-- If a linear functional is positive on a set, then it is positive on every nonzero vector of
the cone hull of the set. -/
theorem apply_pos_of_mem_hull (hs : ∀ y ∈ s, 0 < f y) (hx : x ∈ hull R s) (hx₀ : x ≠ 0) :
    0 < f x :=
  (apply_nonneg_of_mem_hull (fun y hy => (hs y hy).le) hx).lt_of_ne
    fun h => hx₀ (eq_zero_of_mem_hull_of_apply_eq_zero hs hx h.symm)

end HullPos

section HullPosSalient

variable {R V : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup V] [Module R V] {s : Set V} {f : Module.Dual R V} {x y : V}

/-- If a linear functional is positive on a set, then the cone hull of the set is salient. -/
theorem salient_hull_of_forall_pos (hs : ∀ y ∈ s, 0 < f y) :
    (hull R s : ConvexCone R V).Salient := fun x hx hx₀ hnx => by
  have h₁ := apply_pos_of_mem_hull hs hx hx₀
  have h₂ := apply_pos_of_mem_hull hs hnx (neg_ne_zero.mpr hx₀)
  rw [map_neg] at h₂
  exact (neg_pos.mp h₂).not_gt h₁

/-- If a linear functional is positive on a set, then two vectors of the cone hull of the set that
add up to zero vanish. This is the salience of the hull in additive form. -/
theorem eq_zero_of_add_eq_zero_of_mem_hull (hs : ∀ y ∈ s, 0 < f y) (hx : x ∈ hull R s)
    (hy : y ∈ hull R s) (h : x + y = 0) : x = 0 := by
  by_contra hx₀
  exact salient_hull_of_forall_pos hs x hx hx₀ (neg_eq_of_add_eq_zero_right h ▸ hy)

end HullPosSalient

section HullInsert

variable {ι R V : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommMonoid V] [Module R V]

/-- The cone hull of the image of a set under a family lies in the cone hull of the image of
one index together with the image of the other members of the set. -/
theorem hull_image_le_hull_insert (v : ι → V) (T : Set ι) (i : ι) :
    hull R (v '' T) ≤ hull R (insert (v i) (v '' (T \ {i}))) :=
  Submodule.span_mono (Set.image_insert_eq ▸ Set.image_mono (Set.subset_insert_sdiff_singleton i T))

end HullInsert

section HullSpan

variable {R V : Type*} [DivisionRing R] [PartialOrder R] [IsOrderedRing R]
  [AddCommGroup V] [Module R V]

/-- In a finite-dimensional space, a pointed cone spans a zero-dimensional subspace exactly
when it is the zero cone. -/
theorem finrank_span_coe_eq_zero_iff [FiniteDimensional R V] {C : PointedCone R V} :
    Module.finrank R (Submodule.span R (C : Set V)) = 0 ↔ C = ⊥ := by
  rw [Submodule.finrank_eq_zero, Submodule.span_eq_bot, eq_bot_iff]
  simp only [IsMemLE.le_iff_mem_imp_mem, SetLike.mem_coe, Submodule.mem_bot]

/-- The linear span of the cone hull of a nonzero vector is the line it spans, of dimension one.
Passing from the cone hull to the linear span extends scalars from the nonnegative elements of the
ordered division ring to the ring itself. -/
theorem finrank_span_coe_hull_singleton {x : V} (hx : x ≠ 0) :
    Module.finrank R (Submodule.span R ((hull R {x} : PointedCone R V) : Set V)) = 1 := by
  rw [Submodule.span_span_of_tower (Nonneg R) R, finrank_span_singleton hx]

end HullSpan

section NeBot

variable {R V : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] [Nontrivial R]
  [AddCommMonoid V] [Module R V]

/-- A pointed cone whose linear span has nonzero dimension is not the zero cone. -/
theorem ne_bot_of_finrank_span_coe_ne_zero {C : PointedCone R V}
    (h : Module.finrank R (Submodule.span R (C : Set V)) ≠ 0) : C ≠ ⊥ := by
  rintro rfl
  rw [Submodule.bot_coe, Submodule.span_zero_singleton] at h
  exact h Module.finrank_zero_of_subsingleton

end NeBot

section Prod

variable {R V V' : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommMonoid V] [Module R V] [AddCommMonoid V'] [Module R V']

/-- Multiplying a pointed cone by the zero cone in the second factor leaves the dimension of its
span unchanged. In particular, a ray of the first factor remains one-dimensional in the product. -/
theorem finrank_span_coe_prod_bot (p : PointedCone R V) :
    Module.finrank R (Submodule.span R
        ((p.prod (⊥ : PointedCone R V') : PointedCone R (V × V')) : Set (V × V')))
      = Module.finrank R (Submodule.span R (p : Set V)) := by
  rw [Submodule.prod_coe, Submodule.span_prod_eq R p.zero_mem (Submodule.zero_mem _),
    Submodule.bot_coe, Submodule.span_zero_singleton, ← Submodule.map_inl]
  exact (Submodule.equivMapOfInjective _ LinearMap.inl_injective
    (Submodule.span R (p : Set V))).finrank_eq.symm

/-- Multiplying a pointed cone by the zero cone in the first factor leaves the dimension of its
span unchanged. In particular, a ray of the second factor remains one-dimensional in the product. -/
theorem finrank_span_coe_bot_prod (q : PointedCone R V') :
    Module.finrank R (Submodule.span R
        (((⊥ : PointedCone R V).prod q : PointedCone R (V × V')) : Set (V × V')))
      = Module.finrank R (Submodule.span R (q : Set V')) := by
  rw [Submodule.prod_coe, Submodule.span_prod_eq R (Submodule.zero_mem _) q.zero_mem,
    Submodule.bot_coe, Submodule.span_zero_singleton, ← Submodule.map_inr]
  exact (Submodule.equivMapOfInjective _ LinearMap.inr_injective
    (Submodule.span R (q : Set V'))).finrank_eq.symm

end Prod

section Map

variable {R V V' : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommMonoid V] [Module R V] [AddCommMonoid V'] [Module R V']

/-- Mapping a pointed cone by a product of linear automorphisms maps it by each factor in turn. -/
theorem map_linearEquiv_mul (σ : PointedCone R V) (g h : V ≃ₗ[R] V) :
    σ.map ((g * h : V ≃ₗ[R] V) : V →ₗ[R] V) = (σ.map (h : V →ₗ[R] V)).map (g : V →ₗ[R] V) := by
  rw [LinearEquiv.coe_toLinearMap_mul, Module.End.mul_eq_comp, map_map]

/-- Mapping a pointed cone by `g⁻¹` and then by `g` gives back the cone. -/
@[simp]
theorem map_map_linearEquiv_inv (σ : PointedCone R V) (g : V ≃ₗ[R] V) :
    (σ.map ((g⁻¹ : V ≃ₗ[R] V) : V →ₗ[R] V)).map (g : V →ₗ[R] V) = σ := by
  rw [← map_linearEquiv_mul, mul_inv_cancel, LinearEquiv.coe_toLinearMap_one, map_id]

/-- Mapping a pointed cone by `g` and then by `g⁻¹` gives back the cone. -/
@[simp]
theorem map_inv_map_linearEquiv (σ : PointedCone R V) (g : V ≃ₗ[R] V) :
    (σ.map (g : V →ₗ[R] V)).map ((g⁻¹ : V ≃ₗ[R] V) : V →ₗ[R] V) = σ := by
  rw [← map_linearEquiv_mul, inv_mul_cancel, LinearEquiv.coe_toLinearMap_one, map_id]

/-- Transporting `σ ⊓ g⁻¹(τ)` by a linear automorphism `γ` gives `γ(σ) ⊓ g⁻¹(γ'(τ))` when
`g ∘ γ = γ' ∘ g`. -/
theorem map_inf_comap_of_comm {g : V →ₗ[R] V'} {γ : V ≃ₗ[R] V} {γ' : V' ≃ₗ[R] V'}
    (h : ∀ x, g (γ x) = γ' (g x)) (σ : PointedCone R V) (τ : PointedCone R V') :
    (σ ⊓ τ.comap g).map (γ : V →ₗ[R] V) =
      σ.map (γ : V →ₗ[R] V) ⊓ (τ.map (γ' : V' →ₗ[R] V')).comap g := by
  ext x
  simp only [Submodule.mem_inf, mem_comap, mem_map]
  constructor
  · rintro ⟨y, ⟨hyσ, hyτ⟩, rfl⟩
    exact ⟨⟨y, hyσ, rfl⟩, g y, hyτ, (h y).symm⟩
  · rintro ⟨⟨y, hyσ, rfl⟩, z, hzτ, hz⟩
    rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, h, γ'.injective.eq_iff] at hz
    exact ⟨y, ⟨hyσ, hz ▸ hzτ⟩, rfl⟩

end Map

end PointedCone

namespace LinearMap

variable {R V V' : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommMonoid V] [Module R V] [AddCommMonoid V'] [Module R V']

/-- A linear map sends the zero cone to the zero cone. -/
theorem mapsTo_bot_pointedCone (g : V →ₗ[R] V') :
    Set.MapsTo g (⊥ : PointedCone R V) (⊥ : PointedCone R V') := by
  simp [Set.MapsTo]

end LinearMap

namespace PointedCone

variable {R V : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] [AddCommMonoid V]
  [Module R V]

/-- Multiplication by a natural number carries a pointed cone into itself. -/
theorem mapsTo_nsmul_linearMap_id (q : ℕ) (σ : PointedCone R V) :
    Set.MapsTo (q • LinearMap.id : V →ₗ[R] V) σ σ := fun x hx ↦ by
  simpa using σ.nsmul_mem hx q

end PointedCone

namespace ConvexCone

variable {ι R V : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] [AddCommMonoid V]
  [Module R V]

/-- An element of the convex cone hull of a subfamily `v '' s` is exactly a positive combination
`∑ w(i) • v i` of the family `v`, for a nonzero nonnegative finitely supported weight `w`
supported on `s`. -/
theorem mem_hull_image_iff {v : ι → V} {s : Set ι} {x : V} :
    x ∈ hull R (v '' s) ↔ ∃ w : ι →₀ R, w ≠ 0 ∧ 0 ≤ w ∧ ↑w.support ⊆ s ∧
      x = w.sum fun i r ↦ r • v i := by
  classical
  constructor
  · -- The positive combinations form a convex cone containing `v '' s`.
    let C : ConvexCone R V :=
      { carrier := {x | ∃ w : ι →₀ R, w ≠ 0 ∧ 0 ≤ w ∧ ↑w.support ⊆ s ∧
          x = w.sum fun i r ↦ r • v i}
        smul_mem' := by
          rintro r hr _ ⟨w, hw0, hwpos, hws, rfl⟩
          obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hw0
          refine ⟨r • w, Finsupp.ne_iff.mpr ⟨i, ?_⟩, smul_nonneg hr.le hwpos,
            (Finset.coe_subset.mpr Finsupp.support_smul).trans hws, ?_⟩
          · exact (mul_pos hr ((hwpos i).lt_of_ne' hi)).ne'
          · rw [Finsupp.sum_smul_index' (h := fun i r ↦ r • v i) fun _ ↦ zero_smul R _,
              Finsupp.smul_sum]
            exact Finsupp.sum_congr fun i _ ↦ (smul_assoc r (w i) (v i)).symm
        add_mem' := by
          rintro _ ⟨w, hw0, hwpos, hws, rfl⟩ _ ⟨w', -, hwpos', hws', rfl⟩
          refine ⟨w + w', ?_, add_nonneg hwpos hwpos', ?_, ?_⟩
          · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hw0
            exact Finsupp.ne_iff.mpr ⟨i, (add_pos_of_pos_of_nonneg ((hwpos i).lt_of_ne' hi)
              (hwpos' i)).ne'⟩
          · intro i hi
            rcases Finset.mem_union.mp (Finsupp.support_add hi) with hi | hi
            exacts [hws hi, hws' hi]
          · exact (Finsupp.sum_add_index' (h := fun i r ↦ r • v i) (fun _ ↦ zero_smul R _)
              fun _ _ _ ↦ add_smul _ _ _).symm }
    refine fun hx ↦ (hull_min (C := C) ?_) hx
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨Finsupp.single i 1, by simp, by simp,
      (Finset.coe_subset.mpr Finsupp.support_single_subset).trans (by simpa using hi), by simp⟩
  · rintro ⟨w, hw0, hwpos, hws, rfl⟩
    refine Finset.sum_induction_nonempty _ (· ∈ hull R (v '' s)) (fun _ _ ↦ add_mem)
      (Finsupp.support_nonempty_iff.mpr hw0) fun i hi ↦ ?_
    exact (hull R (v '' s)).smul_mem ((hwpos i).lt_of_ne' (Finsupp.mem_support_iff.mp hi))
      (subset_hull ⟨i, hws hi, rfl⟩)

end ConvexCone
