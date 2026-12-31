/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import Mathlib.Geometry.Convex.Hull
import TauCeti.Geometry.Convex.ConvexSpace.AffineMap

/-!
# Convex sets and affine maps in a module, as a convex space

Let `E` be a module whose convex-space structure is given by weighted sums,
`[Convexity.ConvexSpace 𝕜 E] [Convexity.IsModuleConvexSpace 𝕜 E]` (for instance
`Convexity.ConvexSpace.ofModule`). This file compares the notions of Mathlib's convex spaces with
the classical ones of a module.

* A set `s : Set E` is convex in the convex-space sense, `Convexity.IsConvexSet 𝕜 s`, exactly when
  it is convex in the classical sense, `Convex 𝕜 s` (`Convexity.isConvexSet_iff_convex`); the
  forward implication holds over every strictly ordered semiring (`Convexity.IsConvexSet.convex`).
  Hence the two convex hulls of a set are equal (`Convexity.convexHull_eq_convexHull`).
* On a convex `s`, with the convex-space structure `Convexity.ConvexSpace.subtype` of the subtype,
  a map `f : s → F` into a second such module is affine, `Convexity.IsAffineMap 𝕜 f`, exactly when
  `f (a • x + b • y) = a • f x + b • f y` for all `x, y ∈ s` and `a, b ≥ 0` with `a + b = 1`
  (`Convex.isAffineMap_subtype_iff`). The same holds for maps `f : s → t` into a convex
  `t ⊆ F`, the identity being read in `F` (`Convex.isAffineMap_subtype_subtype_iff`).

The second item says that a self-map `T : K → K` of a convex set `K` that preserves two-point
convex combinations in `E`, without being assumed to extend to an affine map of `E`, is the same
thing as an affine self-map of the convex space `K`. This is the notion of affine map used for the
Markov–Kakutani theorem (`IsCompact.exists_forall_isFixedPt_of_commute`) and for affine group
actions on compact convex sets.

The scalars of the converse statements form a linearly ordered division semiring, as for
Mathlib's `Convexity.IsConvexSet.of_convexCombPair_mem`, so that two-point combinations generate
all finite ones (`Convexity.IsAffineMap.of_map_convexCombPair`).
-/

public section

open Convexity

section Semiring

variable {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [ConvexSpace 𝕜 E] [IsModuleConvexSpace 𝕜 E] {s : Set E}

/-- A set that is convex in the convex-space sense is convex. -/
theorem Convexity.IsConvexSet.convex (hs : IsConvexSet 𝕜 s) : Convex 𝕜 s :=
  fun _ hx _ hy a b ha hb hab ↦ by simpa using hs.convexCombPair_mem hx hy ha hb hab

/-- In a convex subset of a module, with the convex-space structure of the subtype, a binary
convex combination is the corresponding combination of the points of the module. -/
@[simp]
theorem Convexity.IsConvexSet.convexCombPair_subtype (hs : IsConvexSet 𝕜 s) (a b : 𝕜)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x y : s) :
    letI : ConvexSpace 𝕜 s := .subtype s hs
    convexCombPair a b ha hb hab x y =
      ⟨a • (x : E) + b • (y : E), hs.convex x.property y.property ha hb hab⟩ :=
  letI : ConvexSpace 𝕜 s := .subtype s hs
  Subtype.ext <| by simp

end Semiring

section DivisionSemiring

variable {𝕜 E F : Type*} [DivisionSemiring 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [ConvexSpace 𝕜 E] [IsModuleConvexSpace 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F] [ConvexSpace 𝕜 F] [IsModuleConvexSpace 𝕜 F] {s : Set E}

/-- Over a linearly ordered division semiring, a convex set is convex in the convex-space
sense. -/
theorem Convex.isConvexSet (hs : Convex 𝕜 s) : IsConvexSet 𝕜 s :=
  .of_convexCombPair_mem fun a b ha hb hab _ hx _ hy ↦ by simpa using hs hx hy ha hb hab

/-- Over a linearly ordered division semiring, a set in a module is convex in the convex-space
sense if and only if it is convex. -/
theorem Convexity.isConvexSet_iff_convex : IsConvexSet 𝕜 s ↔ Convex 𝕜 s :=
  ⟨IsConvexSet.convex, Convex.isConvexSet⟩

variable (𝕜 s) in
/-- Over a linearly ordered division semiring, the convex hull of a set in a module in the
convex-space sense is its convex hull. -/
theorem Convexity.convexHull_eq_convexHull : Convexity.convexHull 𝕜 s = _root_.convexHull 𝕜 s :=
  (Convexity.convexHull_min (_root_.subset_convexHull 𝕜 s)
    (convex_convexHull 𝕜 s).isConvexSet).antisymm
      (_root_.convexHull_min subset_convexHull_self IsConvexSet.convexHull.convex)

/-- A map from a convex set `s` of a module to a module is affine for the convex-space structure
of the subtype `s` if and only if it preserves convex combinations of two points:
`f (a • x + b • y) = a • f x + b • f y` for `x, y ∈ s` and `a, b ≥ 0` with `a + b = 1`. -/
theorem Convex.isAffineMap_subtype_iff (hs : Convex 𝕜 s) {f : s → F} :
    letI : ConvexSpace 𝕜 s := .subtype s hs.isConvexSet
    IsAffineMap 𝕜 f ↔ ∀ (x y : s) (a b : 𝕜) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      f ⟨a • (x : E) + b • (y : E), hs x.property y.property ha hb hab⟩ = a • f x + b • f y := by
  let : ConvexSpace 𝕜 s := .subtype s hs.isConvexSet
  simp only [isAffineMap_iff_map_convexCombPair, IsConvexSet.convexCombPair_subtype,
    convexCombPair_eq_sum]
  exact ⟨fun h x y a b ha hb hab ↦ h a b ha hb hab x y,
    fun h a b ha hb hab x y ↦ h x y a b ha hb hab⟩

/-- A map between convex sets `s ⊆ E` and `t ⊆ F` of modules is affine for the convex-space
structures of the subtypes if and only if it preserves convex combinations of two points, the
identity `f (a • x + b • y) = a • f x + b • f y` being read in `F`. It is not assumed that `f`
extends to an affine map of `E`. -/
theorem Convex.isAffineMap_subtype_subtype_iff {t : Set F} (hs : Convex 𝕜 s)
    (ht : Convex 𝕜 t) {f : s → t} :
    letI : ConvexSpace 𝕜 s := .subtype s hs.isConvexSet
    letI : ConvexSpace 𝕜 t := .subtype t ht.isConvexSet
    IsAffineMap 𝕜 f ↔ ∀ (x y : s) (a b : 𝕜) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      (f ⟨a • (x : E) + b • (y : E), hs x.property y.property ha hb hab⟩ : F) =
        a • (f x : F) + b • (f y : F) := by
  let : ConvexSpace 𝕜 s := .subtype s hs.isConvexSet
  let : ConvexSpace 𝕜 t := .subtype t ht.isConvexSet
  simp only [isAffineMap_iff_map_convexCombPair, IsConvexSet.convexCombPair_subtype,
    Subtype.ext_iff]
  exact ⟨fun h x y a b ha hb hab ↦ h a b ha hb hab x y,
    fun h a b ha hb hab x y ↦ h x y a b ha hb hab⟩

end DivisionSemiring
