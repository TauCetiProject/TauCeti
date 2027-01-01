/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LTheory.SplitQuadraticForm.Basic

/-!
# Stable isometry of split quadratic forms

Two nonsingular `X`-simple split `ε`-quadratic forms, of possibly different ranks, are stably
isometric when they become simply isometric after adding hyperbolic forms. This is the relation of
having the same class in the even L-group, by `TauCeti.EvenLGroup.mk_eq_mk_iff`; transitivity and
compatibility with block sums and negation are deduced there from the group structure.

## Main definitions

* `TauCeti.SplitQuadraticForm.IsStablyIsometric`: isometry after adding hyperbolic forms.

## References

* C. T. C. Wall, *Surgery on Compact Manifolds*, second edition (1999), §5.
-/

public section

noncomputable section

namespace TauCeti.SplitQuadraticForm

variable {R : Type*} [Ring R] [StarRing R] {ε : ℤˣ} {X : Decoration R} {r s : ℕ}

/-- Two forms, of possibly different ranks, are **stably isometric** when they become simply
isometric after adding hyperbolic forms. -/
def IsStablyIsometric (F : SplitQuadraticForm R ε X r) (G : SplitQuadraticForm R ε X s) : Prop :=
  ∃ m n : ℕ, IsSimpleIsometric X ε (F.sum (hyperbolic R ε X m)).ψ (G.sum (hyperbolic R ε X n)).ψ

/-- The defining property of `TauCeti.SplitQuadraticForm.IsStablyIsometric`. -/
theorem isStablyIsometric_def {F : SplitQuadraticForm R ε X r}
    {G : SplitQuadraticForm R ε X s} :
    F.IsStablyIsometric G ↔ ∃ m n : ℕ,
      IsSimpleIsometric X ε (F.sum (hyperbolic R ε X m)).ψ (G.sum (hyperbolic R ε X n)).ψ :=
  Iff.rfl

/-- Forms with simply isometric matrices are stably isometric. -/
theorem IsStablyIsometric.of_isSimpleIsometric {F : SplitQuadraticForm R ε X r}
    {G : SplitQuadraticForm R ε X s} (h : IsSimpleIsometric X ε F.ψ G.ψ) :
    F.IsStablyIsometric G :=
  ⟨0, 0, (isSimpleIsometric_sum F _).trans <|
    (h.fromBlocks (.refl _)).trans (isSimpleIsometric_sum G _).symm⟩

/-- Stable isometry is reflexive. -/
@[refl]
theorem IsStablyIsometric.refl (F : SplitQuadraticForm R ε X r) : F.IsStablyIsometric F :=
  .of_isSimpleIsometric (.refl _)

/-- Stable isometry is symmetric. -/
@[symm]
theorem IsStablyIsometric.symm {F : SplitQuadraticForm R ε X r}
    {G : SplitQuadraticForm R ε X s} (h : F.IsStablyIsometric G) : G.IsStablyIsometric F := by
  obtain ⟨m, n, h⟩ := h
  exact ⟨n, m, h.symm⟩

end TauCeti.SplitQuadraticForm
