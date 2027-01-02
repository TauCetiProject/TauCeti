/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import TauCeti.Analysis.CStarAlgebra.Representation.Irreducible.Basic
public import TauCeti.Analysis.CStarAlgebra.State.Space
import TauCeti.Analysis.CStarAlgebra.GNS.Nondegenerate
import TauCeti.Analysis.CStarAlgebra.GNS.Pure
import TauCeti.Analysis.CStarAlgebra.GNS.State

/-!
# A state is pure exactly when its GNS representation is irreducible

Let `φ` be a state of a possibly nonunital C⋆-algebra `A`. The GNS representation of `φ` is
irreducible exactly when `φ` is pure, that is, an extreme point of the state space
(`TauCeti.isIrreducible_gnsNonUnitalStarAlgHom_iff_mem_extremePoints_stateSpace`, with the two
implications `TauCeti.isIrreducible_gnsNonUnitalStarAlgHom_of_mem_extremePoints_stateSpace` and
`TauCeti.mem_extremePoints_stateSpace_of_isIrreducible_gnsNonUnitalStarAlgHom`).

Both conditions say that the commutant of the representation consists of the scalars: for purity
this is `TauCeti.mem_extremePoints_stateSpace_iff_centralizer`, and for irreducibility it is Schur's
lemma, `NonUnitalStarAlgHom.IsNondegenerate.isIrreducible_iff_centralizer_range`.

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*, II.6.4.8.
-/

public section

open WeakDual
open scoped ComplexOrder

namespace TauCeti

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **A state is pure exactly when its GNS representation is irreducible** (Blackadar II.6.4.8). -/
theorem isIrreducible_gnsNonUnitalStarAlgHom_iff_mem_extremePoints_stateSpace {φ : stateSpace A} :
    (StateSpace.toPositiveLinearMap φ).gnsNonUnitalStarAlgHom.IsIrreducible ↔
      (φ : WeakDual ℂ A) ∈ (stateSpace A).extremePoints ℝ := by
  rw [mem_extremePoints_stateSpace_iff_centralizer,
    (PositiveLinearMap.isNondegenerate_gnsNonUnitalStarAlgHom
      _).isIrreducible_iff_centralizer_range]

/-- **The GNS representation of a pure state is irreducible** (Blackadar II.6.4.8). -/
theorem isIrreducible_gnsNonUnitalStarAlgHom_of_mem_extremePoints_stateSpace {φ : stateSpace A}
    (hφ : (φ : WeakDual ℂ A) ∈ (stateSpace A).extremePoints ℝ) :
    (StateSpace.toPositiveLinearMap φ).gnsNonUnitalStarAlgHom.IsIrreducible :=
  isIrreducible_gnsNonUnitalStarAlgHom_iff_mem_extremePoints_stateSpace.2 hφ

/-- **A state with irreducible GNS representation is pure** (Blackadar II.6.4.8). -/
theorem mem_extremePoints_stateSpace_of_isIrreducible_gnsNonUnitalStarAlgHom {φ : stateSpace A}
    (hφ : (StateSpace.toPositiveLinearMap φ).gnsNonUnitalStarAlgHom.IsIrreducible) :
    (φ : WeakDual ℂ A) ∈ (stateSpace A).extremePoints ℝ :=
  isIrreducible_gnsNonUnitalStarAlgHom_iff_mem_extremePoints_stateSpace.1 hφ

end TauCeti
