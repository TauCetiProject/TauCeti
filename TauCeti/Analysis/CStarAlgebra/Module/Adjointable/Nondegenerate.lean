/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable

/-!
# Nondegenerate left actions on Hilbert C⋆-modules

A left action of `B` on a Hilbert `A`-module `F` is a `⋆`-homomorphism
`φ : B →⋆ₙₐ[ℂ] TauCeti.AdjointableMap A F F`; with it, `(F, φ)` is a `B`–`A` correspondence. The
action is *nondegenerate* when the vectors `φ b y` span a dense subspace of `F`. This is the
Hilbert-module counterpart of `NonUnitalStarAlgHom.IsNondegenerate` for representations on a
Hilbert space.

## Main declarations

* `NonUnitalStarAlgHom.IsNondegenerateAction`: the span of the `φ b y` is dense in `F`, with
  `isNondegenerateAction_iff_dense` and `isNondegenerateAction_iff` for the closure form.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 2.
-/

public section

open TauCeti

namespace NonUnitalStarAlgHom

variable {A B F : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A] [StarModule ℂ A]
  [PartialOrder A] [Norm A] [NonUnitalNonAssocSemiring B] [Module ℂ B] [Star B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

/-- A left action `φ` of `B` on a Hilbert `A`-module `F` is *nondegenerate* when the vectors
`φ b y` span a dense subspace of `F`. -/
def IsNondegenerateAction (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F) : Prop :=
  Dense (Submodule.span ℂ (Set.range fun p : B × F => φ p.1 p.2) : Set F)

variable {φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F}

/-- Unfolding lemma: nondegeneracy is density of the span of the vectors `φ b y`. -/
theorem isNondegenerateAction_iff_dense :
    φ.IsNondegenerateAction ↔
      Dense (Submodule.span ℂ (Set.range fun p : B × F => φ p.1 p.2) : Set F) :=
  Iff.rfl

/-- A left action is nondegenerate exactly when the closed span of the vectors `φ b y` is the
whole module. -/
theorem isNondegenerateAction_iff :
    φ.IsNondegenerateAction ↔
      (Submodule.span ℂ (Set.range fun p : B × F => φ p.1 p.2)).topologicalClosure = ⊤ :=
  Submodule.dense_iff_topologicalClosure_eq_top

end NonUnitalStarAlgHom
