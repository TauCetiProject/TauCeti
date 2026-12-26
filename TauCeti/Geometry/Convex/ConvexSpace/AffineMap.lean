/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.AffineMap
public import Mathlib.Geometry.Convex.ConvexSpace.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Geometry.Convex.Set

/-!
# Affine maps between convex spaces

A map `f` between convex spaces is affine, `Convexity.IsAffineMap`, when it preserves all finite
convex combinations. Mathlib deduces that an affine map preserves binary combinations
(`Convexity.IsAffineMap.map_convexCombPair`). When the scalars form a linearly ordered division
semiring the converse holds (`Convexity.IsAffineMap.of_map_convexCombPair`), so affinity can be
checked on two points at a time (`Convexity.isAffineMap_iff_map_convexCombPair`). This is the
analogue for maps of Mathlib's `Convexity.IsConvexSet.of_convexCombPair_mem` for sets.

`Convexity.ConvexSpace.AffineMap.piPrecomp` reindexes a family of convex-space coordinates.
`Convexity.ConvexSpace.AffineMap.finInsertNth` inserts a fixed coordinate. Neither construction
requires vector-space or topological structure.
-/

public section

namespace Convexity

section DivisionSemiring

variable {K X Y : Type*} [DivisionSemiring K] [LinearOrder K] [IsStrictOrderedRing K]
  [ConvexSpace K X] [ConvexSpace K Y] {f : X → Y}

/-- Over a linearly ordered division semiring, a map between convex spaces that preserves binary
convex combinations is affine: it preserves every finite convex combination. -/
lemma IsAffineMap.of_map_convexCombPair
    (hf : ∀ (a b : K) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x y : X),
      f (convexCombPair a b ha hb hab x y) = convexCombPair a b ha hb hab (f x) (f y)) :
    IsAffineMap K f where
  map_sConvexComb w := by
    -- The graph of `f` is convex in `X × Y`, so it contains the combination of the points
    -- `(x, f x)`, whose coordinates are the combinations of the `x` and of the `f x`. This
    -- generalizes the graph argument of `TauCeti.apply_eq_sum_smul_of_affine` from modules to
    -- convex spaces.
    have hgraph : IsConvexSet K (Set.range fun x ↦ (x, f x)) :=
      .of_convexCombPair_mem fun a b ha hb hab _ ⟨x, hx⟩ _ ⟨y, hy⟩ ↦
        ⟨convexCombPair a b ha hb hab x y, by subst hx hy; ext <;> simp [hf]⟩
    obtain ⟨z, hz⟩ := hgraph.iConvexComb_mem (w := w) (f := fun x ↦ (x, f x)) fun x _ ↦ ⟨x, rfl⟩
    simp only [Prod.ext_iff, Prod.fst_iConvexComb, Prod.snd_iConvexComb, iConvexComb_id'] at hz
    rw [sConvexComb_map, ← hz.1, hz.2]

/-- Over a linearly ordered division semiring, a map between convex spaces is affine if and only
if it preserves binary convex combinations. -/
lemma isAffineMap_iff_map_convexCombPair :
    IsAffineMap K f ↔ ∀ (a b : K) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x y : X),
      f (convexCombPair a b ha hb hab x y) = convexCombPair a b ha hb hab (f x) (f y) :=
  ⟨fun hf _ _ ha hb hab ↦ hf.map_convexCombPair ha hb hab, .of_map_convexCombPair⟩

end DivisionSemiring

namespace ConvexSpace.AffineMap

variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R]

/-- Precomposition of a family of convex-space coordinates, as a bundled affine map. -/
def piPrecomp {ι κ : Type*} {X : κ → Type*} [∀ k, ConvexSpace R (X k)] (f : ι → κ) :
    ConvexSpace.AffineMap R (∀ k, X k) (∀ i, X (f i)) where
  toFun x i := x (f i)

/-- Coordinate evaluation of affine precomposition. -/
@[simp]
lemma piPrecomp_apply {ι κ : Type*} {X : κ → Type*} [∀ k, ConvexSpace R (X k)]
    (f : ι → κ) (x : ∀ k, X k) : piPrecomp (R := R) f x = fun i ↦ x (f i) := by
  rfl

/-- Insert a fixed coordinate into a finite family of convex spaces. -/
def finInsertNth {n : ℕ} {X : Fin (n + 1) → Type*} [∀ j, ConvexSpace R (X j)]
    (j : Fin (n + 1)) (a : X j) :
    ConvexSpace.AffineMap R (∀ i, X (j.succAbove i)) (∀ k, X k) where
  toFun := j.insertNth a
  isAffineMap_toFun := by
    rw [isAffineMap_pi_iff]
    intro k
    refine Fin.succAboveCases j ?_ ?_ k
    · simpa using (IsAffineMap.const (R := R) (X := ∀ i, X (j.succAbove i)) a)
    · intro i
      simpa using (Pi.isAffineMap_eval (R := R) (i := i) :
        IsAffineMap R (fun x : ∀ i, X (j.succAbove i) ↦ x i))

/-- Evaluation of affine coordinate insertion. -/
@[simp]
lemma finInsertNth_apply {n : ℕ} {X : Fin (n + 1) → Type*} [∀ j, ConvexSpace R (X j)]
    (j : Fin (n + 1)) (a : X j) (x : ∀ i, X (j.succAbove i)) :
    finInsertNth (R := R) j a x = j.insertNth a x := by
  rfl

end ConvexSpace.AffineMap

end Convexity
