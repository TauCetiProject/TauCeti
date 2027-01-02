/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.Order.Field.Pi
import TauCeti.Geometry.Convex.LinearProgramming.ConvexCombination
import TauCeti.LinearAlgebra.AffineSpace.AffineMap
import TauCeti.LinearAlgebra.AffineSpace.Independent

/-!
# Lower faces of lifted point sets

Lift the points of a set `A` in a vector space `E` to heights `ω : E → 𝕜`. A finite set `s ⊆ A` is
a *lower face* of the lifted set when an affine function agrees with `ω` on `s` and is strictly
below `ω` at every other point of `A`. The geometric cells of the regular subdivision of
`convexHull 𝕜 A` induced by `ω` are the convex hulls of the lower faces of a finite set `A`.

Heights are *generic* on `A` when they are affine on no affinely dependent finite subset of `A`.
Then every lower face of every subset of `A` is affinely independent. Adding a small multiple of
other heights refines the lower faces, and adding a small multiple of generic heights makes them
affinely independent.

## Main definitions

* `Set.IsLowerFace A ω s`: the finite set `s` is a lower face of `A` for the heights `ω`.
* `Set.IsGenericHeight A ω`: the heights `ω` are affine on no affinely dependent finite subset of
  `A`.

## Main statements

* `Set.isLowerFace_iff_le`: a lower face consists of the points where an affine function below the
  heights on `A` equals them.
* `Set.IsLowerFace.convexHull_inter_convexHull`: the convex hulls of two lower faces meet in the
  convex hull of their intersection.
* `Set.IsLowerFace.of_subset`: a subset of an affinely independent lower face of a finite set is a
  lower face.
* `Set.IsLowerFace.of_sep_eq_zero`: a lower face of the part of a finite set `A` on which an affine
  function that is nonnegative on `A` vanishes is a lower face of `A`.
* `Set.isLowerFace_inter_convexHull_iff`: when a simplex contains finitely many points of `A`, the
  lower faces of the points of `A` in a face of the simplex are the lower faces of the points of `A`
  in the simplex that lie in the face.
* `Set.isLowerFace_sum_mul_sq`: if no point of `A` lies strictly between the hyperplanes
  `f a = l a` and `f a = u a`, and the points of `A` in all the slabs `l a ≤ f a ≤ u a` form a
  finite set `s`, then `s` is a lower face for the heights `∑ a, w a * f a ^ 2` with positive
  weights `w a`.
* `Set.IsLowerFace.const_mul_add`: lower faces remain lower faces when the heights are multiplied by
  a positive constant and an affine function is added.
* `Set.IsLowerFace.image`: lower faces are preserved by maps with an affine left inverse.
* `Set.isLowerFace_image_iff`: the lower faces of the image under an affine map with an affine left
  inverse are the images of the lower faces.
* `Set.Finite.exists_isLowerFace_mem_convexHull`: the convex hulls of the lower faces of a finite
  set cover its convex hull, for any heights.
* `Set.Finite.exists_pos_forall_isLowerFace_subset`: if some lower faces cover the convex hull of
  a finite set, every lower face for heights close enough to the given ones lies in one of them.
* `Set.IsLowerFace.exists_pos_forall_isLowerFace_add_mul`: a lower face of a lower face `B` of `A`,
  for other heights, is a lower face of `A` for the heights of `B` perturbed by a small multiple of
  the other heights.
* `Set.Finite.exists_pos_forall_isLowerFace_add_mul`: under a small perturbation of the heights,
  every lower face lies in an old one, and the affinely independent old lower faces remain.
* `Set.Finite.exists_isGenericHeight`, `Set.IsGenericHeight.finite_setOf_not_add_mul`: every finite
  set over an infinite field has generic heights, and adding a multiple of generic heights makes any
  heights generic, for all but finitely many multiples.
* `Set.Finite.exists_forall_isLowerFace_singleton_and_forall_affineIndependent`: some heights on a
  finite set make every point a lower face and every lower face affinely independent.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, §1.1 for
  regular subdivisions.
* J. A. De Loera, J. Rambau, F. Santos, *Triangulations*, Springer (2010), Chapter 2.
-/

public section

open Finset

namespace Set

section Ring

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {A B : Set E} {ω ω' : E → 𝕜} {s : Finset E}

/-- A finite set `s ⊆ A` is a lower face of `A` for the heights `ω` when some affine function
equals `ω` on `s` and is strictly below `ω` at the other points of `A`. -/
def IsLowerFace (A : Set E) (ω : E → 𝕜) (s : Finset E) : Prop :=
  ↑s ⊆ A ∧ ∃ g : E →ᵃ[𝕜] 𝕜, (∀ x ∈ s, g x = ω x) ∧ ∀ x ∈ A, x ∉ s → g x < ω x

/-- The characterization of lower faces by a supporting affine function. -/
theorem isLowerFace_iff : A.IsLowerFace ω s ↔
    ↑s ⊆ A ∧ ∃ g : E →ᵃ[𝕜] 𝕜, (∀ x ∈ s, g x = ω x) ∧ ∀ x ∈ A, x ∉ s → g x < ω x :=
  Iff.rfl

/-- A finite set `s ⊆ A` is a lower face of `A` exactly when some affine function is at most `ω` on
`A` and equals `ω` at a point of `A` exactly when the point lies in `s`. -/
theorem isLowerFace_iff_le : A.IsLowerFace ω s ↔
    ↑s ⊆ A ∧ ∃ g : E →ᵃ[𝕜] 𝕜, ∀ x ∈ A, g x ≤ ω x ∧ (g x = ω x ↔ x ∈ s) := by
  refine and_congr_right fun hsA => exists_congr fun g => ⟨fun ⟨hg, hlt⟩ x hx => ?_, fun h =>
    ⟨fun x hx => (h x (hsA hx)).2.2 hx, fun x hx hxs => (h x hx).1.lt_of_ne (mt (h x hx).2.1 hxs)⟩⟩
  by_cases hxs : x ∈ s
  · simp [hg x hxs, hxs]
  · simp [(hlt x hx hxs).le, (hlt x hx hxs).ne, hxs]

/-- A lower face of `A` is a subset of `A`. -/
theorem IsLowerFace.subset (h : A.IsLowerFace ω s) : ↑s ⊆ A := h.1

/-- A lower face of `A` contained in a smaller set `B` is a lower face of `B`. -/
theorem IsLowerFace.mono (h : A.IsLowerFace ω s) (hBA : B ⊆ A) (hs : ↑s ⊆ B) :
    B.IsLowerFace ω s := by
  obtain ⟨-, g, hg, hlt⟩ := h
  exact ⟨hs, g, hg, fun x hx => hlt x (hBA hx)⟩

/-- The lower faces of `A` depend only on the heights of the points of `A`. -/
theorem EqOn.isLowerFace_iff (h : EqOn ω ω' A) : A.IsLowerFace ω s ↔ A.IsLowerFace ω' s := by
  have key {ω ω' : E → 𝕜} (h : EqOn ω ω' A) (hs : A.IsLowerFace ω s) : A.IsLowerFace ω' s := by
    obtain ⟨hsA, g, hg, hlt⟩ := hs
    exact ⟨hsA, g, fun x hx => (hg x hx).trans (h (hsA hx)), fun x hx hxs => h hx ▸ hlt x hx hxs⟩
  exact ⟨key h, key h.symm⟩

/-- The image of a lower face under a map `f` with an affine left inverse `r` on `A` is a lower
face of the image of `A`, for the heights carried over by `r`. -/
theorem IsLowerFace.image {F : Type*} [AddCommGroup F] [Module 𝕜 F] [DecidableEq F]
    (h : A.IsLowerFace ω s) {f : E → F} {r : F →ᵃ[𝕜] E} (hr : LeftInvOn r f A) :
    (f '' A).IsLowerFace (ω ∘ r) (s.image f) := by
  obtain ⟨hsA, g, hg, hlt⟩ := h
  refine ⟨by simpa using image_mono hsA, g.comp r, ?_, ?_⟩
  · simp only [Finset.forall_mem_image]
    intro x hx
    simp [hr (hsA hx), hg x hx]
  · rintro _ ⟨x, hx, rfl⟩ hxs
    simpa [hr hx] using hlt x hx fun h => hxs (Finset.mem_image_of_mem f h)

/-- The lower faces of the image of `A` under an affine map with an affine left inverse on `A` are
the images of the lower faces of `A`, for the heights pulled back to `A`. -/
theorem isLowerFace_image_iff {F : Type*} [AddCommGroup F] [Module 𝕜 F] [DecidableEq F]
    (A : Set E) {f : E →ᵃ[𝕜] F} {r : F →ᵃ[𝕜] E} (hr : LeftInvOn r f A) {ω : F → 𝕜} {t : Finset F} :
    (f '' A).IsLowerFace ω t ↔ ∃ s : Finset E, A.IsLowerFace (ω ∘ f) s ∧ s.image f = t := by
  constructor
  · classical
    intro ht
    refine ⟨t.image r, hr.image_image ▸ ht.image hr.rightInvOn_image, Finset.coe_injective ?_⟩
    simpa only [Finset.coe_image] using hr.rightInvOn_image.image_image' ht.subset
  · rintro ⟨s, hs, rfl⟩
    refine (EqOn.isLowerFace_iff ?_).1 (hs.image hr)
    rintro _ ⟨x, hx, rfl⟩
    simp [hr hx]

/-- Heights `ω` are generic on `A` when they agree with an affine function on no affinely dependent
finite subset of `A`. -/
def IsGenericHeight (A : Set E) (ω : E → 𝕜) : Prop :=
  ∀ s : Finset E, ↑s ⊆ A → (∃ g : E →ᵃ[𝕜] 𝕜, ∀ x ∈ s, g x = ω x) →
    AffineIndependent 𝕜 ((↑) : s → E)

omit [PartialOrder 𝕜] in
/-- The characterization of generic heights by affine functions. -/
theorem isGenericHeight_iff : A.IsGenericHeight ω ↔
    ∀ s : Finset E, ↑s ⊆ A → (∃ g : E →ᵃ[𝕜] 𝕜, ∀ x ∈ s, g x = ω x) →
      AffineIndependent 𝕜 ((↑) : s → E) :=
  Iff.rfl

omit [PartialOrder 𝕜] in
/-- Heights generic on `A` are generic on every subset of `A`. -/
theorem IsGenericHeight.mono (h : A.IsGenericHeight ω) (hBA : B ⊆ A) : B.IsGenericHeight ω :=
  fun s hs => h s (hs.trans hBA)

omit [PartialOrder 𝕜] in
/-- Whether heights are generic on `A` depends only on the heights of the points of `A`. -/
theorem EqOn.isGenericHeight_iff (h : EqOn ω ω' A) :
    A.IsGenericHeight ω ↔ A.IsGenericHeight ω' :=
  forall₂_congr fun _ hs => imp_congr_left <| exists_congr fun _ =>
    forall₂_congr fun _ hx => by rw [h (hs hx)]

/-- For generic heights every lower face is affinely independent. -/
theorem IsGenericHeight.affineIndependent (h : A.IsGenericHeight ω) (hs : A.IsLowerFace ω s) :
    AffineIndependent 𝕜 ((↑) : s → E) :=
  h s hs.subset (hs.2.imp fun _ hg => hg.1)

end Ring

/-- Lower faces remain lower faces when the heights are multiplied by a positive constant and an
affine function is added. -/
theorem IsLowerFace.const_mul_add {𝕜 E : Type*} [CommRing 𝕜] [PartialOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] {A : Set E} {ω : E → 𝕜} {s : Finset E}
    (h : A.IsLowerFace ω s) {r : 𝕜} (hr : 0 < r) (f : E →ᵃ[𝕜] 𝕜) :
    A.IsLowerFace (fun x => r * ω x + f x) s := by
  obtain ⟨hsA, g, hg, hlt⟩ := h
  refine ⟨hsA, r • g + f, fun x hx => by simp [hg x hx], fun x hx hxs => ?_⟩
  simpa using mul_lt_mul_of_pos_left (hlt x hx hxs) hr

/-- **Slabs cut out lower faces.** Let `f a` be finitely many affine functions such that no point of
`A` lies strictly between the hyperplanes `f a = l a` and `f a = u a`, where `l a ≤ u a`. If the
points of `A` in all the slabs `l a ≤ f a ≤ u a` form a finite set `s`, then `s` is a lower face of
`A` for the heights `∑ a, w a * f a ^ 2` with positive weights `w a`, which do not depend on `l` and
`u`. -/
theorem isLowerFace_sum_mul_sq {𝕜 E ι : Type*} [CommRing 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [Fintype ι] {A : Set E} {s : Finset E}
    {f : ι → E →ᵃ[𝕜] 𝕜} {w l u : ι → 𝕜} (hw : ∀ a, 0 < w a) (hlu : ∀ a, l a ≤ u a) (hsA : ↑s ⊆ A)
    (hA : ∀ x ∈ A, ∀ a, f a x ≤ l a ∨ u a ≤ f a x)
    (hs : ∀ x ∈ A, x ∈ s ↔ ∀ a, f a x ∈ Icc (l a) (u a)) :
    A.IsLowerFace (fun x => ∑ a, w a * f a x ^ 2) s := by
  -- The parabola `t ^ 2` is at least its secant `(l a + u a) * t - l a * u a` at the values `t` of
  -- `f a` on `A`, with equality on the slab.
  have hsec (x : E) (hx : x ∈ A) (a : ι) : 0 ≤ (f a x - l a) * (f a x - u a) :=
    (sub_mul_sub_nonneg_iff _ (hlu a)).2 (hA x hx a)
  have hmul (x : E) (hx : x ∈ A) (a : ι) : 0 ≤ w a * ((f a x - l a) * (f a x - u a)) :=
    mul_nonneg (hw a).le (hsec x hx a)
  refine isLowerFace_iff_le.2 ⟨hsA,
    ∑ a, w a • ((l a + u a) • f a - AffineMap.const 𝕜 E (l a * u a)), fun x hx => ?_⟩
  have hg : ∑ a, w a * f a x ^ 2 - (∑ a, w a • ((l a + u a) • f a -
      AffineMap.const 𝕜 E (l a * u a))) x = ∑ a, w a * ((f a x - l a) * (f a x - u a)) := by
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
      Pi.smul_apply, AffineMap.const_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  refine ⟨sub_nonneg.1 (hg ▸ Finset.sum_nonneg fun a _ => hmul x hx a), ?_⟩
  rw [eq_comm, ← sub_eq_zero, hg, Finset.sum_eq_zero_iff_of_nonneg fun a _ => hmul x hx a, hs x hx]
  simp only [Finset.mem_univ, true_imp_iff, mul_eq_zero_iff_left (hw _).ne']
  exact forall_congr' fun a =>
    (hsec x hx a).ge_iff_eq'.symm.trans (sub_mul_sub_nonpos_iff _ (hlu a))

section Field

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {A B : Set E} {ω ω₀ : E → 𝕜} {s t : Finset E}

/-- A subset of an affinely independent lower face of a finite set is a lower face. -/
theorem IsLowerFace.of_subset (h : A.IsLowerFace ω s) (hA : A.Finite)
    (hs : AffineIndependent 𝕜 ((↑) : s → E)) (hts : t ⊆ s) : A.IsLowerFace ω t := by
  classical
  obtain ⟨hsA, g, hg, hlt⟩ := h
  -- Tilt `g` by a small multiple of an affine function that is `0` on `t` and `1` on `s \ t`.
  obtain ⟨f, hf⟩ := hs.exists_affineMap_apply_eq fun x => if (x : E) ∈ t then (0 : 𝕜) else 1
  have := hA.to_subtype
  obtain ⟨δ, hδ, hsmall⟩ := TauCeti.exists_pos_forall_mul_lt
    (fun x : {x : A // (x : E) ∉ s} => -f (x : E)) (d := fun x => ω x - g x)
    fun x => sub_pos.2 (hlt x x.val.property x.property)
  obtain ⟨ε, hε, hεδ⟩ := exists_between hδ
  refine ⟨(Finset.coe_subset.2 hts).trans hsA, g - ε • f, fun x hx => ?_, fun x hx hxt => ?_⟩
  · simp [hg x (hts hx), hf ⟨x, hts hx⟩, hx]
  · by_cases hxs : x ∈ s
    · simp [hg x hxs, hf ⟨x, hxs⟩, hxt, hε]
    · have := hsmall ε hε hεδ ⟨⟨x, hx⟩, hxs⟩
      simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith

/-- Let the affine function `f` be nonnegative on a finite set `A`. A lower face of the points of
`A` where `f` vanishes is a lower face of `A`. -/
theorem IsLowerFace.of_sep_eq_zero (hA : A.Finite) {f : E →ᵃ[𝕜] 𝕜} (hf : ∀ x ∈ A, 0 ≤ f x)
    (h : {x ∈ A | f x = 0}.IsLowerFace ω s) : A.IsLowerFace ω s := by
  obtain ⟨hsA, g, hg, hlt⟩ := h
  -- Subtract from `g` a large multiple `ε⁻¹` of `f`.
  have := hA.to_subtype
  obtain ⟨δ, hδ, hsmall⟩ := TauCeti.exists_pos_forall_mul_lt
    (fun x : {x : A // f x ≠ 0} => g x - ω x) (d := fun x => f x)
    fun x => (hf x x.val.property).lt_of_ne' x.property
  obtain ⟨ε, hε, hεδ⟩ := exists_between hδ
  refine ⟨hsA.trans (sep_subset _ _), g - ε⁻¹ • f, fun x hx => ?_, fun x hx hxs => ?_⟩
  · simp [hg x hx, (hsA hx).2]
  · by_cases hfx : f x = 0
    · simpa [hfx] using hlt x ⟨hx, hfx⟩ hxs
    · have := (lt_inv_mul_iff₀ hε).2 (hsmall ε hε hεδ ⟨⟨x, hx⟩, hfx⟩)
      simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith

/-- Let `t` be a face of a simplex `s` that contains finitely many points of `A`. A set of points in
the convex hull of `t` is a lower face of the points of `A` in the convex hull of `t` exactly when
it is a lower face of the points of `A` in the convex hull of `s`. -/
theorem isLowerFace_inter_convexHull_iff (hA : (A ∩ convexHull 𝕜 (s : Set E)).Finite)
    (hs : AffineIndependent 𝕜 ((↑) : s → E)) (hts : t ⊆ s) {r : Finset E}
    (hr : ↑r ⊆ convexHull 𝕜 (t : Set E)) :
    (A ∩ convexHull 𝕜 t).IsLowerFace ω r ↔ (A ∩ convexHull 𝕜 s).IsLowerFace ω r := by
  classical
  have hsub : A ∩ convexHull 𝕜 t ⊆ A ∩ convexHull 𝕜 s :=
    inter_subset_inter_right _ (convexHull_mono (Finset.coe_subset.2 hts))
  refine ⟨fun h => ?_, fun h => h.mono hsub (subset_inter (h.subset.trans inter_subset_left) hr)⟩
  -- The affine function `f` that is `0` on `t` and `1` on `s \ t` vanishes on `s` exactly on `t`.
  obtain ⟨f, hf⟩ := hs.exists_affineMap_apply_eq fun x => if (x : E) ∈ t then (0 : 𝕜) else 1
  have hfs (y : E) (hy : y ∈ s) : f y = if y ∈ t then 0 else 1 := hf ⟨y, hy⟩
  have hf₀ (y : E) (hy : y ∈ s) : 0 ≤ f y := by
    rw [hfs y hy]
    split_ifs <;> simp
  refine .of_sep_eq_zero hA (f := f) (fun x hx => ?_) (h.mono ?_ ?_)
  · exact convexHull_min (t := f ⁻¹' Ici 0) hf₀ ((convex_Ici 0).affine_preimage f) hx.2
  · rintro x ⟨⟨hxA, hxs⟩, hfx⟩
    refine ⟨hxA, ?_⟩
    obtain ⟨w, hw₀, hw, rfl⟩ := Finset.mem_convexHull'.1 hxs
    refine convexHull_mono ?_ (TauCeti.sum_smul_mem_convexHull_of_sum_mul_le hw₀ hw (ω := f)
      (g := 0) (by simpa using hf₀) ?_)
    · rintro y ⟨hy, hfy⟩
      by_contra hyt
      simp [hfs y hy, Finset.mem_coe.not.1 hyt] at hfy
    · simpa [f.map_sum_smul_of_sum_eq_one s _ hw] using hfx.le
  · refine fun x hx => ⟨hsub (h.subset hx), ?_⟩
    refine (convexHull_min (t := f ⁻¹' {0}) (fun y hy => ?_)
      ((convex_singleton 0).affine_preimage f)) (hr hx)
    simp [hfs y (hts hy), Finset.mem_coe.1 hy]

/-- A convex combination of the points of a lower face has the least weighted height among the
convex combinations of points of `A` with the same value. -/
private theorem IsLowerFace.sum_mul_le_sum_mul (hs : A.IsLowerFace ω s) (htA : ↑t ⊆ A)
    {w v : E → 𝕜} (hw : ∑ y ∈ s, w y = 1) (hv₀ : ∀ y ∈ t, 0 ≤ v y) (hv : ∑ y ∈ t, v y = 1)
    (hvw : ∑ y ∈ t, v y • y = ∑ y ∈ s, w y • y) :
    ∑ y ∈ s, w y * ω y ≤ ∑ y ∈ t, v y * ω y := by
  obtain ⟨hsA, g, hg⟩ := isLowerFace_iff_le.1 hs
  calc ∑ y ∈ s, w y * ω y = ∑ y ∈ s, w y * g y :=
        sum_congr rfl fun y hy => by rw [(hg y (hsA hy)).2.2 hy]
    _ = ∑ y ∈ t, v y * g y := by
        simpa [g.map_sum_smul_of_sum_eq_one s _ hw, g.map_sum_smul_of_sum_eq_one t _ hv] using
          congrArg g hvw.symm
    _ ≤ ∑ y ∈ t, v y * ω y :=
        sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hg y (htA hy)).1 (hv₀ y hy)

/-- The convex hulls of two lower faces meet in the convex hull of their intersection. -/
theorem IsLowerFace.convexHull_inter_convexHull (hs : A.IsLowerFace ω s)
    (ht : A.IsLowerFace ω t) :
    convexHull 𝕜 (s : Set E) ∩ convexHull 𝕜 (t : Set E) = convexHull 𝕜 (s ∩ t : Set E) := by
  refine Subset.antisymm ?_ (subset_inter (convexHull_mono inter_subset_left)
    (convexHull_mono inter_subset_right))
  -- The supporting function `f` of `t` lies below `ω` on `A`.
  obtain ⟨htA, f, hf⟩ := isLowerFace_iff_le.1 ht
  rintro x ⟨hxs, hxt⟩
  obtain ⟨w, hw₀, hw, rfl⟩ := Finset.mem_convexHull'.1 hxs
  obtain ⟨v, hv₀, hv, hvx⟩ := Finset.mem_convexHull'.1 hxt
  -- Since `f` equals `ω` on `t`, the least weighted height is at most `f` at the common point.
  have hgap : ∑ y ∈ s, w y * ω y ≤ f (∑ y ∈ s, w y • y) := by
    refine (hs.sum_mul_le_sum_mul htA hw hv₀ hv hvx).trans_eq ?_
    rw [← hvx, f.map_sum_smul_of_sum_eq_one t _ hv]
    exact sum_congr rfl fun y hy => by rw [(hf y (htA hy)).2.2 hy, smul_eq_mul]
  -- Hence the points of `s` of nonzero weight are points where `f` equals `ω`, that is, in `t`.
  refine convexHull_mono ?_ (TauCeti.sum_smul_mem_convexHull_of_sum_mul_le hw₀ hw
    (fun y hy => (hf y (hs.subset hy)).1) hgap)
  exact fun y ⟨hy, hfy⟩ => ⟨hy, (hf y (hs.subset hy)).2.1 hfy⟩

/-- For any heights on a finite set `A` and any point of the convex hull of `A`, some lower face
of `A` contains the point in its convex hull. -/
theorem Finite.exists_isLowerFace_mem_convexHull (hA : A.Finite) (ω : E → 𝕜) {x : E}
    (hx : x ∈ convexHull 𝕜 A) :
    ∃ s : Finset E, A.IsLowerFace ω s ∧ x ∈ convexHull 𝕜 (s : Set E) := by
  classical
  obtain ⟨A, rfl⟩ := hA.exists_finset_coe
  -- Linear programming duality gives an affine function below the heights that agrees with them at
  -- points whose convex hull contains `x`. All the points where it agrees form the lower face.
  obtain ⟨g, hle, hg⟩ := A.exists_affineMap_le_mem_convexHull ω hx
  refine ⟨A.filter fun y => g y = ω y, isLowerFace_iff_le.2 ⟨by exact_mod_cast A.filter_subset _,
    g, fun y hy => ⟨hle y hy, by simp [Finset.mem_coe.1 hy]⟩⟩, by simpa using hg⟩

/-- If no lower face of `A` for `ω₀` contains `s`, then `s` is not a lower face of `A` for small
perturbations of `ω₀`. -/
private theorem Finite.exists_pos_forall_exists_isLowerFace_of_add_mul (hA : A.Finite)
    (ω₀ ω₁ : E → 𝕜) (s : Finset E) : ∃ δ : 𝕜, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ →
      A.IsLowerFace (fun x => ω₀ x + ε * ω₁ x) s → ∃ t, s ⊆ t ∧ A.IsLowerFace ω₀ t := by
  classical
  by_cases h : ∃ t, s ⊆ t ∧ A.IsLowerFace ω₀ t
  · exact ⟨1, one_pos, fun _ _ _ _ => h⟩
  by_cases hsA : ↑s ⊆ A
  swap
  · exact ⟨1, one_pos, fun _ _ _ hs => (hsA hs.subset).elim⟩
  obtain rfl | hs := s.eq_empty_or_nonempty
  · obtain rfl | ⟨a, ha⟩ := A.eq_empty_or_nonempty
    · exact (h ⟨∅, subset_rfl, by simp [IsLowerFace]⟩).elim
    · obtain ⟨r, hr, -⟩ := hA.exists_isLowerFace_mem_convexHull ω₀ (subset_convexHull 𝕜 _ ha)
      exact (h ⟨r, r.empty_subset, hr⟩).elim
  -- A lower face `r` for `ω₀` contains the barycentre of `s` in its convex hull.
  have hcard : 0 < (#s : 𝕜)⁻¹ := by simpa using hs.card_pos
  have hw : ∑ _y ∈ s, (#s : 𝕜)⁻¹ = 1 := by simp [hs.card_ne_zero]
  obtain ⟨r, hr, hxr⟩ := hA.exists_isLowerFace_mem_convexHull ω₀
    (convexHull_mono hsA (Finset.mem_convexHull'.2 ⟨_, fun _ _ => hcard.le, hw, rfl⟩))
  obtain ⟨hrA, g₀, hg₀⟩ := isLowerFace_iff_le.1 hr
  obtain ⟨v, hv₀, hv, hvx⟩ := Finset.mem_convexHull'.1 hxr
  obtain ⟨y, hys, hyr⟩ := Finset.not_subset.1 fun hsr => h ⟨r, hsr, hr⟩
  -- Some point of `s` is not in `r`, so the mean of `ω₀` on `s` is above that on `r`, by a gap
  -- that a small perturbation does not close.
  have hgap : 0 < ∑ y ∈ s, (#s : 𝕜)⁻¹ * (ω₀ y - g₀ y) :=
    sum_pos' (fun y hy => mul_nonneg hcard.le (sub_nonneg.2 (hg₀ y (hsA hy)).1))
      ⟨y, hys, mul_pos hcard (sub_pos.2 ((hg₀ y (hsA hys)).1.lt_of_ne
        (mt (hg₀ y (hsA hys)).2.1 hyr)))⟩
  obtain ⟨δ, hδ, hsmall⟩ := TauCeti.exists_pos_forall_mul_lt
    (fun _ : Unit => ∑ y ∈ r, v y * ω₁ y - ∑ y ∈ s, (#s : 𝕜)⁻¹ * ω₁ y) fun _ => hgap
  refine ⟨δ, hδ, fun ε hε hεδ hsε => ((hsmall ε hε hεδ ()).not_ge ?_).elim⟩
  have h₁ := hsε.sum_mul_le_sum_mul hrA (w := fun _ => (#s : 𝕜)⁻¹) hw hv₀ hv hvx
  have h₂ : ∑ y ∈ s, (#s : 𝕜)⁻¹ * g₀ y = ∑ y ∈ r, v y * ω₀ y := by
    trans ∑ y ∈ r, v y * g₀ y
    · simpa [g₀.map_sum_smul_of_sum_eq_one s _ hw, g₀.map_sum_smul_of_sum_eq_one r _ hv] using
        congrArg g₀ hvx.symm
    · exact sum_congr rfl fun y hy => by rw [(hg₀ y (hrA hy)).2.2 hy]
  simp only [mul_add, sum_add_distrib, mul_sub, sum_sub_distrib, mul_left_comm _ ε,
    ← Finset.mul_sum] at h₁ h₂ ⊢
  linarith

/-- **Lower faces of lower faces.** Let `B` be a lower face of a finite set `A` for the heights
`ω₀`, and `s` a lower face of `B` for the heights `ω₁`. Then `s` is a lower face of `A` for the
heights `ω₀ + ε * ω₁`, for all small enough `ε > 0`. -/
theorem IsLowerFace.exists_pos_forall_isLowerFace_add_mul {B : Finset E} {ω₁ : E → 𝕜}
    (hB : A.IsLowerFace ω₀ B) (hA : A.Finite) (h : (B : Set E).IsLowerFace ω₁ s) :
    ∃ δ : 𝕜, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ → A.IsLowerFace (fun x => ω₀ x + ε * ω₁ x) s := by
  obtain ⟨hBA, g₀, hg₀, hlt₀⟩ := hB
  obtain ⟨hsB, g₁, hg₁, hlt₁⟩ := h
  have := hA.to_subtype
  -- The perturbation must not close the gaps between `g₀` and `ω₀` outside `B`.
  obtain ⟨δ, hδ, hsmall⟩ := TauCeti.exists_pos_forall_mul_lt
    (fun x : {x : A // (x : E) ∉ B} => g₁ x - ω₁ x) (d := fun x => ω₀ x - g₀ x)
    fun x => sub_pos.2 (hlt₀ x x.val.property x.property)
  refine ⟨δ, hδ, fun ε hε hεδ => ⟨hsB.trans hBA, g₀ + ε • g₁, fun x hx => ?_, fun x hx hxs => ?_⟩⟩
  · simp [hg₀ x (hsB hx), hg₁ x hx]
  · simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hxB : x ∈ B
    · rw [hg₀ x hxB]
      linarith [mul_lt_mul_of_pos_left (hlt₁ x hxB hxs) hε]
    · have := hsmall ε hε hεδ ⟨⟨x, hx⟩, hxB⟩
      dsimp only at this
      linarith

/-- An affinely independent lower face of `A` for `ω₀` is a lower face for small perturbations of
`ω₀`. -/
private theorem IsLowerFace.exists_pos_forall_add_mul (h : A.IsLowerFace ω₀ s) (hA : A.Finite)
    (hs : AffineIndependent 𝕜 ((↑) : s → E)) (ω₁ : E → 𝕜) :
    ∃ δ : 𝕜, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ → A.IsLowerFace (fun x => ω₀ x + ε * ω₁ x) s := by
  -- On the affinely independent set `s`, the heights `ω₁` are affine, so `s` is a lower face of
  -- itself.
  obtain ⟨f, hf⟩ := hs.exists_affineMap_apply_eq fun x => ω₁ x
  exact h.exists_pos_forall_isLowerFace_add_mul hA
    ⟨subset_rfl, f, fun x hx => hf ⟨x, hx⟩, fun x hx hxs => (hxs hx).elim⟩

/-- **Small perturbations refine.** Let `A` be finite and perturb the heights `ω₀` by a small
positive multiple of `ω₁`. On every subset `B` of `A`, each lower face for the perturbed heights
lies in a lower face for `ω₀`, and each affinely independent lower face for `ω₀` is a lower face for
the perturbed heights. -/
theorem Finite.exists_pos_forall_isLowerFace_add_mul (hA : A.Finite) (ω₀ ω₁ : E → 𝕜) :
    ∃ δ : 𝕜, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ → ∀ B ⊆ A, ∀ s : Finset E,
      (B.IsLowerFace (fun x => ω₀ x + ε * ω₁ x) s → ∃ t, s ⊆ t ∧ B.IsLowerFace ω₀ t) ∧
      (AffineIndependent 𝕜 ((↑) : s → E) → B.IsLowerFace ω₀ s →
        B.IsLowerFace (fun x => ω₀ x + ε * ω₁ x) s) := by
  have := hA.finite_subsets.to_subtype
  have := hA.toFinset.powerset.finite_toSet.to_subtype
  obtain ⟨δ, hδ, h⟩ := TauCeti.exists_pos_forall_of_forall_exists_pos
    (ι := {B | B ⊆ A} × (hA.toFinset.powerset : Set (Finset E)))
    (p := fun i ε =>
      (i.1.val.IsLowerFace (fun x => ω₀ x + ε * ω₁ x) i.2.val →
        ∃ t, i.2.val ⊆ t ∧ i.1.val.IsLowerFace ω₀ t) ∧
      (AffineIndependent 𝕜 ((↑) : i.2.val → E) → i.1.val.IsLowerFace ω₀ i.2.val →
        i.1.val.IsLowerFace (fun x => ω₀ x + ε * ω₁ x) i.2.val)) fun ⟨⟨B, hBA⟩, ⟨s, _⟩⟩ => by
      obtain ⟨δ₁, hδ₁, h₁⟩ :=
        (hA.subset hBA).exists_pos_forall_exists_isLowerFace_of_add_mul ω₀ ω₁ s
      by_cases hs : AffineIndependent 𝕜 ((↑) : s → E) ∧ B.IsLowerFace ω₀ s
      · obtain ⟨δ₂, hδ₂, h₂⟩ := hs.2.exists_pos_forall_add_mul (hA.subset hBA) hs.1 ω₁
        exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε hεδ =>
          ⟨h₁ ε hε (hεδ.trans_le (min_le_left _ _)),
            fun _ _ => h₂ ε hε (hεδ.trans_le (min_le_right _ _))⟩⟩
      · exact ⟨δ₁, hδ₁, fun ε hε hεδ => ⟨h₁ ε hε hεδ, fun h h' => (hs ⟨h, h'⟩).elim⟩⟩
  refine ⟨δ, hδ, fun ε hε hεδ B hBA s => ?_⟩
  by_cases hsA : ↑s ⊆ A
  · exact h ε hε hεδ (⟨B, hBA⟩, ⟨s, Finset.mem_powerset.2 (hA.subset_toFinset.2 hsA)⟩)
  · exact ⟨fun h => (hsA (h.subset.trans hBA)).elim, fun _ h => (hsA (h.subset.trans hBA)).elim⟩

/-- Every finite set in a vector space over an infinite field has generic heights. -/
theorem Finite.exists_isGenericHeight (𝕜 : Type*) [Field 𝕜] [Infinite 𝕜] [Module 𝕜 E]
    (hA : A.Finite) : ∃ ω : E → 𝕜, A.IsGenericHeight ω := by
  -- Finitely many proper subspaces of the space of all heights do not cover it.
  let D := {s : Finset E // s ∈ hA.toFinset.powerset ∧ ¬ AffineIndependent 𝕜 ((↑) : s → E)}
  have hD : Finite D := (hA.toFinset.powerset.finite_toSet.sep fun s =>
    ¬ AffineIndependent 𝕜 ((↑) : s → E)).to_subtype
  obtain ⟨ω, hω⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun s : D => TauCeti.affineInterpolationSubmodule 𝕜 𝕜 (s.val : Set E)) fun s hs =>
      s.property.2 (TauCeti.affineInterpolationSubmodule_eq_top_iff.1 hs)
  refine ⟨ω, fun s hsA hg => by_contra fun hs => hω ⟨s, ?_, hs⟩
    (TauCeti.mem_affineInterpolationSubmodule.2 hg)⟩
  exact Finset.mem_powerset.2 (hA.subset_toFinset.2 hsA)

/-- On a finite set, adding a multiple `ε * ω` of generic heights `ω` to any heights makes them
generic, for all but finitely many `ε`. -/
theorem IsGenericHeight.finite_setOf_not_add_mul {𝕜 : Type*} [Field 𝕜] [Module 𝕜 E] {ω : E → 𝕜}
    (h : A.IsGenericHeight ω) (hA : A.Finite) (ω₀ : E → 𝕜) :
    {ε : 𝕜 | ¬ A.IsGenericHeight fun x => ω₀ x + ε * ω x}.Finite := by
  -- On each affinely dependent subset at most one multiple is affine.
  refine (hA.toFinset.powerset.finite_toSet.biUnion (t := fun s => {ε : 𝕜 |
    (fun x => ω₀ x + ε * ω x) ∈ TauCeti.affineInterpolationSubmodule 𝕜 𝕜 (s : Set E) ∧
      ¬ AffineIndependent 𝕜 ((↑) : s → E)}) fun s hs => Set.Subsingleton.finite ?_).subset ?_
  · rintro ε ⟨hε, hind⟩ η ⟨hη, -⟩
    by_contra hne
    refine hind (h s (hA.subset_toFinset.1 (Finset.mem_powerset.1 hs))
      (TauCeti.mem_affineInterpolationSubmodule.1
        ((Submodule.smul_mem_iff _ (sub_ne_zero.2 hne)).1 ?_)))
    convert Submodule.sub_mem _ hε hη using 1
    ext x
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  · intro ε hε
    simp only [mem_ofPred_eq, isGenericHeight_iff, not_forall] at hε
    obtain ⟨s, hsA, hg, hind⟩ := hε
    exact Set.mem_biUnion (Finset.mem_powerset.2 (hA.subset_toFinset.2 hsA))
      ⟨TauCeti.mem_affineInterpolationSubmodule.2 hg, hind⟩

/-- **Generic refinement of heights.** Any heights `ω₀` on a finite set `A` can be replaced by
generic heights that refine them: on every subset `B` of `A`, each lower face for the new heights
lies in a lower face for `ω₀`, and each affinely independent lower face for `ω₀` is a lower face for
the new heights. -/
theorem Finite.exists_isGenericHeight_forall_isLowerFace (hA : A.Finite) (ω₀ : E → 𝕜) :
    ∃ ω : E → 𝕜, A.IsGenericHeight ω ∧ ∀ B ⊆ A, ∀ s : Finset E,
      (B.IsLowerFace ω s → ∃ t, s ⊆ t ∧ B.IsLowerFace ω₀ t) ∧
      (AffineIndependent 𝕜 ((↑) : s → E) → B.IsLowerFace ω₀ s → B.IsLowerFace ω s) := by
  obtain ⟨τ, hτ⟩ := hA.exists_isGenericHeight 𝕜
  obtain ⟨δ, hδ, h⟩ := hA.exists_pos_forall_isLowerFace_add_mul ω₀ τ
  obtain ⟨ε, ⟨hε, hεδ⟩, hgen⟩ :=
    (Set.Ioo_infinite hδ).exists_notMem_finite (hτ.finite_setOf_not_add_mul hA ω₀)
  exact ⟨_, not_not.1 hgen, h ε hε hεδ⟩

/-- **Generic heights.** Some heights on a finite set `A` make every point of `A` a lower face, and
make every lower face of `A` affinely independent. -/
theorem Finite.exists_forall_isLowerFace_singleton_and_forall_affineIndependent (𝕜 : Type*)
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Module 𝕜 E] (hA : A.Finite) :
    ∃ ω : E → 𝕜, (∀ a ∈ A, A.IsLowerFace ω {a}) ∧
      ∀ s, A.IsLowerFace ω s → AffineIndependent 𝕜 ((↑) : s → E) := by
  have := hA.to_subtype
  -- For a functional `φ` injective on `A`, the tangents of `φ ^ 2` isolate every point of `A`.
  obtain ⟨φ, hφ⟩ := Module.exists_dual_forall_apply_ne_zero (K := 𝕜)
    (fun p : {p : A × A // p.1 ≠ p.2} => (p.val.2 - p.val.1 : E))
    fun p => sub_ne_zero.2 fun h => p.property (Subtype.ext h.symm)
  obtain ⟨ω, hω, h⟩ := hA.exists_isGenericHeight_forall_isLowerFace fun x => φ x ^ 2
  refine ⟨ω, fun a ha => (h A subset_rfl {a}).2 (affineIndependent_of_subsingleton 𝕜 _)
    ⟨by simpa using ha, (2 * φ a) • φ.toAffineMap - AffineMap.const 𝕜 E (φ a ^ 2), ?_, ?_⟩,
    fun s => hω.affineIndependent⟩
  · simp only [Finset.mem_singleton, forall_eq, FunLike.coe_sub, FunLike.coe_smul,
      Pi.sub_apply, Pi.smul_apply, LinearMap.coe_toAffineMap, AffineMap.const_apply, smul_eq_mul]
    ring
  · intro x hx hxa
    have : 0 < φ (x - a) ^ 2 := by
      have := hφ ⟨(⟨a, ha⟩, ⟨x, hx⟩), fun h =>
        hxa (Finset.mem_singleton.2 (congrArg Subtype.val h).symm)⟩
      positivity
    simp only [map_sub] at this
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
      LinearMap.coe_toAffineMap, AffineMap.const_apply, smul_eq_mul]
    nlinarith

/-- Let `g` be an affine function that equals the heights `ω` on `t ⊆ A`, and let the convex hull
of `t` contain the barycenter of a lower face `s` for heights `ω'` that differ from `ω` by less than
`ε`. Then the mean of `ω - g` over `s` is at most `2 * ε`. -/
private theorem IsLowerFace.sum_sub_le {ω' : E → 𝕜} (hs : A.IsLowerFace ω' s) (hne : s.Nonempty)
    (htA : (t : Set E) ⊆ A) {g : E →ᵃ[𝕜] 𝕜} (hg : ∀ y ∈ t, g y = ω y) {ε : 𝕜}
    (hω' : ∀ a ∈ A, |ω' a - ω a| < ε)
    (hb : ∑ x ∈ s, (#s : 𝕜)⁻¹ • x ∈ convexHull 𝕜 (t : Set E)) :
    ∑ x ∈ s, (ω x - g x) ≤ #s * (2 * ε) := by
  obtain ⟨hsA, f, hf⟩ := isLowerFace_iff_le.1 hs
  have hcard : (0 : 𝕜) < #s := by exact_mod_cast hne.card_pos
  have hw : ∑ _x ∈ s, (#s : 𝕜)⁻¹ = 1 := by simp [hcard.ne']
  obtain ⟨v, hv₀, hv, hvb⟩ := Finset.mem_convexHull'.1 hb
  have hclose (x : E) (hx : x ∈ A) := abs_lt.1 (hω' x hx)
  have key : ∑ x ∈ s, (#s : 𝕜)⁻¹ * ω' x ≤ ∑ x ∈ s, (#s : 𝕜)⁻¹ * g x + ε :=
    calc ∑ x ∈ s, (#s : 𝕜)⁻¹ * ω' x = f (∑ x ∈ s, (#s : 𝕜)⁻¹ • x) := by
          rw [f.map_sum_smul_of_sum_eq_one s _ hw]
          exact sum_congr rfl fun x hx => by rw [(hf x (hsA hx)).2.2 hx, smul_eq_mul]
      _ = ∑ y ∈ t, v y * f y := by
          rw [← hvb, f.map_sum_smul_of_sum_eq_one t _ hv]
          rfl
      _ ≤ ∑ y ∈ t, v y * (g y + ε) := sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
          (by linarith [(hf y (htA hy)).1, (hclose y (htA hy)).2, hg y hy]) (hv₀ y hy)
      _ = g (∑ y ∈ t, v y • y) + ε := by
          rw [g.map_sum_smul_of_sum_eq_one t _ hv]
          simp [mul_add, sum_add_distrib, ← sum_mul, hv]
      _ = ∑ x ∈ s, (#s : 𝕜)⁻¹ * g x + ε := by
          rw [hvb, g.map_sum_smul_of_sum_eq_one s _ hw]
          rfl
  rw [← mul_sum, ← mul_sum, inv_mul_le_iff₀ hcard, mul_add, mul_inv_cancel_left₀ hcard.ne'] at key
  have : ∑ x ∈ s, ω x ≤ ∑ x ∈ s, (ω' x + ε) :=
    sum_le_sum fun x hx => by linarith [(hclose x (hsA hx)).1]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at this
  rw [sum_sub_distrib]
  linarith

/-- **Small perturbations of the heights refine the subdivision.** Let `T` be a set of lower faces
of a finite set `A` whose convex hulls cover the convex hull of `A`. For all heights `ω'` close
enough to `ω` on `A`, every nonempty lower face is contained in a member of `T`. For `ω' = ω`, this
says that `T` contains all maximal lower faces. -/
theorem Finite.exists_pos_forall_isLowerFace_subset (hA : A.Finite) {T : Set (Finset E)}
    (hT : ∀ t ∈ T, A.IsLowerFace ω t)
    (hcov : convexHull 𝕜 A ⊆ ⋃ t ∈ T, convexHull 𝕜 (t : Set E)) :
    ∃ δ > 0, ∀ ω' : E → 𝕜, (∀ a ∈ A, |ω' a - ω a| < δ) → ∀ s : Finset E, s.Nonempty →
      A.IsLowerFace ω' s → ∃ t ∈ T, s ⊆ t := by
  classical
  have hTfin : T.Finite := hA.toFinset.powerset.finite_toSet.subset fun t ht =>
    Finset.mem_coe.2 <| Finset.mem_powerset.2 fun _ hx => hA.mem_toFinset.2 ((hT t ht).subset hx)
  have := hTfin.to_subtype
  have := hA.to_subtype
  choose g hg using fun t : T => (isLowerFace_iff_le.1 (hT t t.property)).2
  -- The perturbation must be small compared with the gaps between `ω` and the functions `g t`.
  obtain ⟨δ, hδ, hsmall⟩ := TauCeti.exists_pos_forall_mul_lt
    (fun _ : {p : T × A // (p.2 : E) ∉ p.1.val} => 2 * (#hA.toFinset : 𝕜))
    (d := fun p => ω p.val.2 - g p.val.1 p.val.2) fun ⟨⟨t, a⟩, hat⟩ =>
      sub_pos.2 ((hg t a a.property).1.lt_of_ne (mt (hg t a a.property).2.1 hat))
  obtain ⟨ε, hε, hεδ⟩ := exists_between hδ
  refine ⟨ε, hε, fun ω' hω' s hs hsl => ?_⟩
  have hcard : (0 : 𝕜) < #s := by exact_mod_cast hs.card_pos
  -- Some `t` in `T` has the barycenter of `s` in its convex hull.
  obtain ⟨t, htT, hbt⟩ := mem_iUnion₂.1 <| hcov <| (convex_convexHull 𝕜 A).sum_mem
    (fun _ _ => (inv_pos.2 hcard).le) (by simp [hcard.ne'])
    fun x hx => subset_convexHull 𝕜 A (hsl.subset hx)
  refine ⟨t, htT, fun a ha => by_contra fun hat => ?_⟩
  have hsum := hsl.sum_sub_le hs (hT t htT).subset
    (fun y hy => (hg ⟨t, htT⟩ y ((hT t htT).subset hy)).2.2 hy) hω' hbt
  have hsingle := single_le_sum (f := fun x => ω x - g ⟨t, htT⟩ x)
    (fun x hx => sub_nonneg.2 (hg ⟨t, htT⟩ x (hsl.subset hx)).1) ha
  have hcle : (#s : 𝕜) ≤ #hA.toFinset :=
    Nat.cast_le.2 (Finset.card_le_card fun x hx => hA.mem_toFinset.2 (hsl.subset hx))
  have := hsmall ε hε hεδ ⟨(⟨t, htT⟩, ⟨a, hsl.subset ha⟩), hat⟩
  dsimp only at this hsingle
  nlinarith

end Field

end Set
