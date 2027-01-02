/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Analysis.Complex.Cardinality
public import TauCeti.RepresentationTheory.Smooth.Schur

/-!
# Examples for Schur's lemma for smooth representations

The irreducible smooth complex representations of a commutative group whose open subgroups have
countable index are lines.
-/

public section

namespace Representation

/-- The irreducible smooth complex representations of a commutative group whose open subgroups
have countable index, such as `Fˣ` for a nonarchimedean local field `F`, are lines. -/
example {G V : Type*} [CommGroup G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → Countable (G ⧸ U))
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] [ρ.IsSmooth] : Module.finrank ℂ V = 1 :=
  IsIrreducible.finrank_eq_one_of_isMulCommutative_of_isSmooth ρ hG

end Representation
