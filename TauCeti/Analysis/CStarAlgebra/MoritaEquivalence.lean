/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Imprimitivity.Basic
import TauCeti.Analysis.CStarAlgebra.Module.Imprimitivity.Dual

/-!
# Strong Morita equivalence of C⋆-algebras

Two C⋆-algebras `A` and `B` are *strongly Morita equivalent* when there is an `A`–`B`
imprimitivity bimodule (`TauCeti.ImprimitivityBimodule`). The relation is reflexive, because `A` is
an `A`–`A` imprimitivity bimodule, and symmetric, because the conjugate of an `A`–`B` imprimitivity
bimodule is a `B`–`A` one. Isomorphic C⋆-algebras are strongly Morita equivalent, and a full right
Hilbert `B`-module `E` makes `K_B(E)` strongly Morita equivalent to `B`, under the restrictions on
universes below.

## Universes

For `A : Type u` and `B : Type v` the bimodule is required to live in `Type (max u v)`, the
universe in which the conjugate bimodule lives again. The result on isomorphic algebras `A ≅ B` is
stated for `A : Type u` and `B : Type (max u v)`, and the one on `K_B(E)` for `B : Type v` and
`E : Type (max u v)`, so that `B`, respectively `E`, is a bimodule in the required universe. For
instance, `B = ℂ` allows a Hilbert space `E` in any universe.

## Main declarations

* `TauCeti.StronglyMoritaEquivalent A B`: the relation, with `refl`, `symm` and `comm`.
* `TauCeti.ImprimitivityBimodule.stronglyMoritaEquivalent`: the equivalence given by a bimodule.
* `TauCeti.StronglyMoritaEquivalent.of_starAlgEquiv`: isomorphic algebras are
  equivalent, for `B` in a universe at least the one of `A`.
* `TauCeti.StronglyMoritaEquivalent.compactOperatorIdeal`: `K_B(E)` and `B` are equivalent, for
  a full `E` in a universe at least the one of `B`.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 3.
-/

public section

universe u v

namespace TauCeti

/-- Two C⋆-algebras `A` and `B` are **strongly Morita equivalent** when there is an `A`–`B`
imprimitivity bimodule. -/
def StronglyMoritaEquivalent (A : Type u) (B : Type v) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] : Prop :=
  ∃ (E : Type (max u v)) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : SMul Bᵐᵒᵖ E)
    (_ : CStarModule Bᵐᵒᵖ E) (_ : CompleteSpace E), Nonempty (ImprimitivityBimodule A B E)

/-- Unfolding lemma for strong Morita equivalence. -/
theorem stronglyMoritaEquivalent_iff {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] :
    StronglyMoritaEquivalent A B ↔
      ∃ (E : Type (max u v)) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : SMul Bᵐᵒᵖ E)
        (_ : CStarModule Bᵐᵒᵖ E) (_ : CompleteSpace E), Nonempty (ImprimitivityBimodule A B E) :=
  Iff.rfl

/-- An imprimitivity bimodule gives a strong Morita equivalence. -/
theorem ImprimitivityBimodule.stronglyMoritaEquivalent {A : Type u} {B : Type v}
    {E : Type (max u v)} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E]
    [CStarModule Bᵐᵒᵖ E] [CompleteSpace E] (X : ImprimitivityBimodule A B E) :
    StronglyMoritaEquivalent A B :=
  ⟨E, _, _, _, _, _, ⟨X⟩⟩

namespace StronglyMoritaEquivalent

/-- Strong Morita equivalence is reflexive, through `A` as an `A`–`A` bimodule. -/
protected theorem refl (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : StronglyMoritaEquivalent A A :=
  (ImprimitivityBimodule.refl A).stronglyMoritaEquivalent

/-- Strong Morita equivalence is symmetric, through the conjugate bimodule. -/
protected theorem symm {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (h : StronglyMoritaEquivalent A B) : StronglyMoritaEquivalent B A := by
  obtain ⟨E, _, _, _, _, _, ⟨X⟩⟩ := h
  exact X.dual.stronglyMoritaEquivalent

theorem comm {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] :
    StronglyMoritaEquivalent A B ↔ StronglyMoritaEquivalent B A :=
  ⟨.symm, .symm⟩

/-- Isomorphic C⋆-algebras `A` and `B`, with `B` in a universe at least the one of `A`, are strongly
Morita equivalent. -/
theorem of_starAlgEquiv {A : Type u} {B : Type (max u v)} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (e : A ≃⋆ₐ[ℂ] B) :
    StronglyMoritaEquivalent A B :=
  (ImprimitivityBimodule.ofStarAlgEquiv e).stronglyMoritaEquivalent

/-- The module-compact operators of a full right Hilbert `B`-module, in a universe at least the one
of `B`, are strongly Morita equivalent to `B`. -/
theorem compactOperatorIdeal {B : Type v} {E : Type (max u v)} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [CompleteSpace E] (hE : CStarModule.IsFull Bᵐᵒᵖ E) :
    StronglyMoritaEquivalent (AdjointableMap.compactOperatorIdeal Bᵐᵒᵖ E) B :=
  (ImprimitivityBimodule.compactOperatorIdeal E hE).stronglyMoritaEquivalent

end StronglyMoritaEquivalent

end TauCeti
