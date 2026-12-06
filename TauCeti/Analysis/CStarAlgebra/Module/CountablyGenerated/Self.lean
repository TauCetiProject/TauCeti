/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.StrictlyPositive
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Self
public import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated

/-!
# Countable generation of the right self-module

A C⋆-algebra `A` is a right Hilbert module over itself (`CStarModule Aᵐᵒᵖ A`), and `K_A(A) ≅ A`
through left multiplication (`TauCeti.AdjointableMap.compactOperatorMulOppositeStarAlgEquiv`). So
`A` is countably generated over itself exactly when `A` is σ-unital, that is, has a strictly
positive element.

## Main statements

* `CStarModule.isCountablyGenerated_self_iff`: `A` is countably generated as a right Hilbert
  module over itself if and only if `A` has a strictly positive element.
* `CStarModule.isCountablyGenerated_self`: a unital C⋆-algebra is countably generated over itself.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 5.
-/

public section

open TauCeti TauCeti.AdjointableMap

namespace CStarModule

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Countable generation of the self-module and σ-unitality.** A C⋆-algebra `A` is countably
generated as a right Hilbert module over itself if and only if it is σ-unital, that is, has a
strictly positive element. -/
theorem isCountablyGenerated_self_iff :
    IsCountablyGenerated Aᵐᵒᵖ A ↔ ∃ a : A, CStarAlgebra.IsStrictlyPositive a :=
  isCountablyGenerated_iff_of_starAlgEquiv (compactOperatorMulOppositeStarAlgEquiv A)

/-- A unital C⋆-algebra is countably generated as a right Hilbert module over itself, by `1`. -/
theorem isCountablyGenerated_self {A : Type*} [CStarAlgebra A] : IsCountablyGenerated Aᵐᵒᵖ A :=
  isCountablyGenerated_iff.2 ⟨{1}, Set.countable_singleton 1, Dense.mono
    (fun a _ => Submodule.subset_span ⟨MulOpposite.op a, 1, rfl, by simp⟩) dense_univ⟩

end CStarModule
