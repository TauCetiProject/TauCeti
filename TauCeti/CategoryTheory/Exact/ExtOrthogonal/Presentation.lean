/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.ExtOrthogonal

/-!
# Ext orthogonals via projective and injective presentations

If each object satisfying an object property admits a projective presentation whose kernel
satisfies the property, dimension shifting shows that its degree-one right orthogonal is its
positive right orthogonal. Dually, injective presentations whose cokernels satisfy the property
give the corresponding left orthogonal equality. Both results use presentations only for objects
satisfying the property.

For an example in the category of all `R`-modules, let `R = k[x, y]` over a field `k`, and
let `K = R/(x, y)`. The Koszul resolution gives `Ext¹_R(K, R) = 0` and `Ext²_R(K, R) ≅ k`.
For the property `Ext¹_R(-, R) = 0`, the degree-one right orthogonal contains `R`, while
the positive right orthogonal excludes it. The property `Ext¹_R(K, -) = 0` gives the
corresponding failure of left orthogonality at `K`.

## References

* Maurice Auslander and Idun Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, §3, Lemmas 3.1(a) and 3.2(a) (Artin algebras).
* Henning Krause, *Homological Theory of Representations*, Cambridge University Press, 2021,
  §7.1, p. 214, immediately before Corollary 7.1.15 (dimension shifting for a resolving
  subcategory).
-/

public section

namespace CategoryTheory.ObjectProperty

open Abelian Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (P : ObjectProperty C)

/-- If each object satisfying `P` admits a projective presentation whose kernel satisfies `P`,
its degree-one right orthogonal is its positive right orthogonal. -/
theorem extRightOrthogonal_one_eq_positiveExtRightOrthogonal_of_projectivePresentations
    (hP : ∀ X, P X → ∃ p : ProjectivePresentation X, P (kernel p.f)) :
    P.extRightOrthogonal 1 = P.positiveExtRightOrthogonal := by
  refine P.extRightOrthogonal_one_eq_positiveExtRightOrthogonal_of_exists_epi ?_
  intro n X Y hX e
  obtain ⟨p, hp⟩ := hP X hX
  exact ⟨p.p, p.f, p.epi, hp, Ext.eq_zero_of_projective _⟩

/-- If each object satisfying `P` admits an injective presentation whose cokernel satisfies `P`,
its degree-one left orthogonal is its positive left orthogonal. -/
theorem extLeftOrthogonal_one_eq_positiveExtLeftOrthogonal_of_injectivePresentations
    (hP : ∀ Y, P Y → ∃ p : InjectivePresentation Y, P (cokernel p.f)) :
    P.extLeftOrthogonal 1 = P.positiveExtLeftOrthogonal := by
  refine P.extLeftOrthogonal_one_eq_positiveExtLeftOrthogonal_of_exists_mono ?_
  intro n X Y hY e
  obtain ⟨p, hp⟩ := hP Y hY
  exact ⟨p.J, p.f, p.mono, hp, Ext.eq_zero_of_injective _⟩

end CategoryTheory.ObjectProperty
