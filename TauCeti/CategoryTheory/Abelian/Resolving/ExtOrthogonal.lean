/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.ExtOrthogonal.Presentation
public import TauCeti.CategoryTheory.ObjectProperty.Resolving

/-!
# Ext orthogonals of resolving and coresolving subcategories

In an abelian category with enough projectives, the degree-one right orthogonal of an
Auslander–Reiten resolving subcategory equals its positive right orthogonal. With enough
injectives, the dual equality holds for the left orthogonal of a coresolving subcategory. The
relative theorems in `TauCeti.CategoryTheory.Exact.ExtOrthogonal.Presentation` only require
each object in the subcategory to admit a presentation of the corresponding type whose kernel
or cokernel stays in the subcategory. Auslander and Reiten give the corresponding equalities
for Artin algebras in §3, Lemma 3.2(a) on the right and Lemma 3.1(a) on the left.

The positive left and right orthogonals of any object property satisfy the Auslander–Reiten
resolving and coresolving conditions, respectively. For the two halves of a complete hereditary
cotorsion pair, Krause gives the closure properties in Lemma 7.1.12.

## References

* Maurice Auslander and Idun Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, §3, Lemmas 3.1(a) and 3.2(a).
* Henning Krause, *Homological Theory of Representations*, Cambridge University Press, 2021,
  §7.1, Lemma 7.1.12 and p. 214 (immediately before Corollary 7.1.15).
-/

public section

namespace CategoryTheory.ObjectProperty

open Abelian Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

section

variable {P : ObjectProperty C} {X Y : C}

/-- A resolving property is closed under kernels of epimorphisms between its objects. -/
theorem IsARResolving.prop_kernel [P.IsARResolving] (f : X ⟶ Y) [Epi f]
    (hX : P X) (hY : P Y) : P (kernel f) :=
  IsARResolving.prop_X₁_of_shortExact (TauCeti.kernelSequence_shortExact f) hX hY

/-- The kernel of a projective presentation of an object satisfying a resolving property
also satisfies that property. -/
theorem IsARResolving.prop_kernel_projectivePresentation [P.IsARResolving]
    (p : ProjectivePresentation X) (hX : P X) : P (kernel p.f) :=
  IsARResolving.prop_kernel p.f (IsARResolving.contains_projectives p.p) hX

/-- A coresolving property is closed under cokernels of monomorphisms between its objects. -/
theorem IsARCoresolving.prop_cokernel [P.IsARCoresolving] (f : X ⟶ Y) [Mono f]
    (hX : P X) (hY : P Y) : P (cokernel f) :=
  IsARCoresolving.prop_X₃_of_shortExact (TauCeti.cokernelSequence_shortExact f) hX hY

/-- The cokernel of an injective presentation of an object satisfying a coresolving property
also satisfies that property. -/
theorem IsARCoresolving.prop_cokernel_injectivePresentation [P.IsARCoresolving]
    (p : InjectivePresentation Y) (hY : P Y) : P (cokernel p.f) :=
  IsARCoresolving.prop_cokernel p.f hY (IsARCoresolving.contains_injectives p.J)

end

variable [HasExt.{w} C] (P : ObjectProperty C)

instance : P.positiveExtLeftOrthogonal.IsARResolving where
  contains_projectives X := P.positiveExtLeftOrthogonal_of_projective X
  prop_X₁_of_shortExact hS h₂ h₃ := positiveExtLeftOrthogonal_prop_X₁_of_shortExact hS h₂ h₃

instance : P.positiveExtRightOrthogonal.IsARCoresolving :=
  IsARCoresolving.mk' _ (fun Y ↦ P.positiveExtRightOrthogonal_of_injective Y)
    (fun {_} hS h₁ h₂ ↦ positiveExtRightOrthogonal_prop_X₃_of_shortExact hS h₁ h₂)

/-- For a resolving subcategory in a category with enough projectives, degree-one right
orthogonality is equivalent to right orthogonality in every positive degree
(Krause, §7.1, p. 214, immediately before Corollary 7.1.15). -/
theorem extRightOrthogonal_one_eq_positiveExtRightOrthogonal [P.IsARResolving]
    [EnoughProjectives C] : P.extRightOrthogonal 1 = P.positiveExtRightOrthogonal := by
  refine P.extRightOrthogonal_one_eq_positiveExtRightOrthogonal_of_projectivePresentations
    fun X hX ↦ ?_
  obtain ⟨p⟩ := EnoughProjectives.presentation X
  exact ⟨p, IsARResolving.prop_kernel_projectivePresentation p hX⟩

/-- For a coresolving subcategory in a category with enough injectives, degree-one left
orthogonality is equivalent to left orthogonality in every positive degree, by the dual of the
dimension shifting described in Krause, §7.1, p. 214. -/
theorem extLeftOrthogonal_one_eq_positiveExtLeftOrthogonal [P.IsARCoresolving]
    [EnoughInjectives C] : P.extLeftOrthogonal 1 = P.positiveExtLeftOrthogonal := by
  refine P.extLeftOrthogonal_one_eq_positiveExtLeftOrthogonal_of_injectivePresentations
    fun Y hY ↦ ?_
  obtain ⟨p⟩ := EnoughInjectives.presentation Y
  exact ⟨p, IsARCoresolving.prop_cokernel_injectivePresentation p hY⟩

end CategoryTheory.ObjectProperty
