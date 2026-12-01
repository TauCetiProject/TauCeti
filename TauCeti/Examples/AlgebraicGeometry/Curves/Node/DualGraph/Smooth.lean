/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Smooth
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Geometrically.Irreducible

/-!
# The dual graph of the projective line

Over a separably closed field `k`, the projective line `ℙ¹_k` is a smooth prestable curve of
genus zero. Its dual graph has one vertex and no edges, and with `n` markings the log-canonical
degree of that vertex is `n - 2`. So `ℙ¹_k` with no markings has log-canonical degree `-2`, and
its dual graph is stable exactly when it carries at least three markings. These are the degrees
behind the Checks of StableReduction §10.3: the constant map from `ℙ¹` with no markings is not
stable, while the constant map from `(ℙ¹; 0, 1, ∞)` is.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace TauCeti.Examples.DualGraphSmooth

universe u

variable (k : Type u) [Field k] [IsSepClosed k]

/-- The projective line over a field is a prestable curve: it is smooth and proper with
geometrically connected fibres. -/
abbrev projectiveLinePrestable : PrestableFamily (projectiveLine k ↘ Spec (.of k)) :=
  .of_smooth _

attribute [local instance] projectiveLinePrestable

omit [IsSepClosed k] in
/-- The projective line is smooth over `k`. -/
theorem smoothLocus_projectiveLine : (projectiveLine k ↘ Spec (.of k)).smoothLocus = ⊤ := by
  simp [Scheme.Hom.smoothLocus_eq_top]

/-- **The projective line with `n` markings has log-canonical degree `n - 2`.** -/
example {n : ℕ} (p : Fin n → (projectiveLine k ↘ Spec (.of k)).smoothLocus)
    (v : ((projectiveLine k).dualGraph p).Vertex) :
    ((projectiveLine k).dualGraph p).logCanonicalDegree v = n - 2 := by
  rw [Scheme.logCanonicalDegree_dualGraph_of_smoothLocus_eq_top _ p (smoothLocus_projectiveLine k),
    projectiveLine.genus_eq_zero, Fintype.card_fin]
  push_cast
  ring

/-- **The projective line with no markings has log-canonical degree `-2`**, so its dual graph is
not stable. -/
example : ¬ ((projectiveLine k).dualGraph (Fin.elim0 :
    Fin 0 → (projectiveLine k ↘ Spec (.of k)).smoothLocus)).IsStable := by
  rw [Scheme.isStable_dualGraph_iff_of_smoothLocus_eq_top _ _ (smoothLocus_projectiveLine k),
    projectiveLine.genus_eq_zero]
  simp

/-- **The dual graph of the projective line is stable exactly when it carries at least three
markings.** -/
example {n : ℕ} (p : Fin n → (projectiveLine k ↘ Spec (.of k)).smoothLocus) :
    ((projectiveLine k).dualGraph p).IsStable ↔ 3 ≤ n := by
  rw [Scheme.isStable_dualGraph_iff_of_smoothLocus_eq_top _ p (smoothLocus_projectiveLine k),
    projectiveLine.genus_eq_zero, Fintype.card_fin]
  omega

end TauCeti.Examples.DualGraphSmooth
