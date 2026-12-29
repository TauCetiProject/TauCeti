/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Resolving
import TauCeti.CategoryTheory.EssentialImage
import TauCeti.CategoryTheory.Exact.Resolution.Extension
import TauCeti.CategoryTheory.Exact.Resolution.FullSubcategory

/-!
# The subcategories of objects of bounded resolution dimension

Let `E` be an exact category and `P` a property of its objects. The objects with a finite
`P`-resolution of length at most `n` form an increasing sequence of object properties
`TauCeti.ExactStructure.admitsFiniteResolutionOfLengthLE E P n`. It starts with `P` itself, and its
union is the property `TauCeti.ExactStructure.admitsFiniteResolution E P` of having some finite
`P`-resolution. These properties are defined in `TauCeti.CategoryTheory.Exact.Resolution.Basic`.

Suppose that `P` is preresolving. Then every term of the sequence is extension closed, so it is an
exact category with the conflations of `E`, and each term is a resolving subcategory of the next
one, in which every object has a resolution of length at most one by objects of the previous term.
The union is extension closed too, and `P` is a resolving subcategory of it. So a statement about
resolving subcategories that is known for resolutions of length one, and is compatible with
increasing unions, holds in general. This is how Quillen proves his resolution theorem.

## Main results

* `TauCeti.ExactStructure.IsPreresolving.isExtensionClosed_admitsFiniteResolutionOfLengthLE` and
  `TauCeti.ExactStructure.IsPreresolving.isExtensionClosed_admitsFiniteResolution`: the terms of the
  sequence and their union are extension closed.
* `TauCeti.ExactStructure.IsPreresolving.isResolving_admitsFiniteResolutionOfLengthLE` and
  `TauCeti.ExactStructure.IsPreresolving.exists_finiteResolution_length_le_one`: each term is
  resolving in the next one, with resolutions of length at most one.
* `TauCeti.ExactStructure.IsPreresolving.isResolving_inverseImage_ι` and
  `TauCeti.ExactStructure.IsPreresolving.isResolving_essImage_ιOfLE`: a preresolving property is
  resolving in the full subcategory of the objects with finite resolutions.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §4, Corollary 1 of Theorem 3, pp. 109--111.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter V, Section 3.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory CategoryTheory.Limits ZeroObject

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] (E : ExactStructure C) (P : ObjectProperty C)

namespace IsPreresolving

variable [E.IsPreresolving P]

/-- For a preresolving property `P`, the objects of `P`-dimension at most `n` are closed under
extensions. -/
theorem isExtensionClosed_admitsFiniteResolutionOfLengthLE (n : ℕ) :
    E.IsExtensionClosed (E.admitsFiniteResolutionOfLengthLE P n) :=
  ⟨fun hS h₁ h₃ ↦ (E.admitsFiniteResolutionOfLengthLE_iff P).2 <|
    exists_finiteResolution_X₂_length_le hS ((E.admitsFiniteResolutionOfLengthLE_iff P).1 h₁)
      ((E.admitsFiniteResolutionOfLengthLE_iff P).1 h₃)⟩

/-- For a preresolving property `P`, the objects with a finite `P`-resolution are closed under
extensions. -/
theorem isExtensionClosed_admitsFiniteResolution :
    E.IsExtensionClosed (E.admitsFiniteResolution P) :=
  isExtensionClosed_admitsFiniteResolution_of_refinement IsPreresolving.isExtensionClosed
    IsPreresolving.exists_conflation_comp

end IsPreresolving

/-! ### Resolving subcategories of full subcategories -/

variable {E P} in
/-- Let `P` be a property contained in an extension-closed property `Q`. If `P` is closed under
extensions and kernels of deflations between its objects, and if every object of `Q` has a finite
resolution by objects of `P` with syzygies in `Q`, then `P` is resolving in the exact category of
the objects of `Q`. -/
theorem isResolving_inverseImage_ι {Q : ObjectProperty C} [Q.ContainsZero]
    [Q.IsClosedUnderBinaryProducts] (hQ : E.IsExtensionClosed Q) (hPQ : P ≤ Q)
    (hP : E.IsExtensionClosed P)
    (hker : ∀ {S : ShortComplex C}, E.Conflation S → P S.X₂ → P S.X₃ → P S.X₁)
    (hres : (E.fullSubcategory Q hQ).admitsFiniteResolution (P.inverseImage Q.ι) = ⊤) :
    (E.fullSubcategory Q hQ).IsResolving (P.inverseImage Q.ι) := by
  -- The last term of a resolution of a zero object is some object `X` of `P`, so `P` contains the
  -- kernel of the identity of `X`.
  obtain ⟨r⟩ := (admitsFiniteResolution_iff _ _).1
    (hres.ge (0 : Q.FullSubcategory) trivial)
  have h0 : P 0 := hker (E.conflation_zero_id _) r.prop_syzygy_length r.prop_syzygy_length
  have : P.ContainsZero := ⟨0, isZero_zero C, h0⟩
  have := hP.isClosedUnderIsomorphisms
  have := hP.isClosedUnderBinaryProducts
  exact
    { exists_zero := ⟨⟨0, hPQ 0 h0⟩, .of_full_of_faithful_of_isZero Q.ι _ (isZero_zero C), h0⟩
      toIsClosedUnderLimitsOfShape := inferInstance
      isExtensionClosed := hP.inverseImage (E.isConflationExact_ι hQ)
      prop_X₁ hS h₂ h₃ := hker ((E.isConflationExact_ι hQ).map_conflation hS) h₂ h₃
      finiteResolution _ := hres.ge _ trivial }

namespace IsPreresolving

variable [E.IsPreresolving P]

/-- Let `P` be a preresolving property. In the exact category of the objects of `P`-dimension at
most `n + 1`, every object has a resolution of length at most one by objects of `P`-dimension at
most `n`. -/
theorem exists_finiteResolution_length_le_one (n : ℕ)
    (X : (E.admitsFiniteResolutionOfLengthLE P (n + 1)).FullSubcategory) :
    ∃ r : (E.fullSubcategory (E.admitsFiniteResolutionOfLengthLE P (n + 1))
      (isExtensionClosed_admitsFiniteResolutionOfLengthLE E P (n + 1))).FiniteResolution
        ((E.admitsFiniteResolutionOfLengthLE P n).inverseImage
          (E.admitsFiniteResolutionOfLengthLE P (n + 1)).ι) X, r.length ≤ 1 := by
  have : P.IsClosedUnderIsomorphisms := ObjectProperty.isClosedUnderIsomorphisms_of_containsZero P
  obtain ⟨K, Q, i, p, w, hQ, hS, hr⟩ :=
    E.exists_conflation_of_exists_finiteResolution_length_le_succ
      ((E.admitsFiniteResolutionOfLengthLE_iff P).1 X.property)
  have hK : E.admitsFiniteResolutionOfLengthLE P n K :=
    (E.admitsFiniteResolutionOfLengthLE_iff P).2 hr
  let K' : (E.admitsFiniteResolutionOfLengthLE P (n + 1)).FullSubcategory :=
    ⟨K, E.monotone_admitsFiniteResolutionOfLengthLE P n.le_succ K hK⟩
  let Q' : (E.admitsFiniteResolutionOfLengthLE P (n + 1)).FullSubcategory :=
    ⟨Q, E.le_admitsFiniteResolutionOfLengthLE P _ Q hQ⟩
  let i' : K' ⟶ Q' := ObjectProperty.homMk i
  let p' : Q' ⟶ X := ObjectProperty.homMk p
  have w' : i' ≫ p' = 0 := ObjectProperty.hom_ext _ w
  have hK' : ((E.admitsFiniteResolutionOfLengthLE P n).inverseImage
      (E.admitsFiniteResolutionOfLengthLE P (n + 1)).ι) K' := hK
  have hQ' : ((E.admitsFiniteResolutionOfLengthLE P n).inverseImage
      (E.admitsFiniteResolutionOfLengthLE P (n + 1)).ι) Q' :=
    E.le_admitsFiniteResolutionOfLengthLE P n Q hQ
  exact ⟨.step hQ' i' p' w' ((E.fullSubcategory_conflation_iff _ _).2 hS) (.base hK'), by simp⟩

/-- For a preresolving property `P`, the objects of `P`-dimension at most `n` are resolving in the
exact category of the objects of `P`-dimension at most `n + 1`. -/
theorem isResolving_admitsFiniteResolutionOfLengthLE (n : ℕ) :
    (E.fullSubcategory (E.admitsFiniteResolutionOfLengthLE P (n + 1))
      (isExtensionClosed_admitsFiniteResolutionOfLengthLE E P (n + 1))).IsResolving
      ((E.admitsFiniteResolutionOfLengthLE P n).inverseImage
        (E.admitsFiniteResolutionOfLengthLE P (n + 1)).ι) :=
  isResolving_inverseImage_ι _ (E.monotone_admitsFiniteResolutionOfLengthLE P n.le_succ)
    (isExtensionClosed_admitsFiniteResolutionOfLengthLE E P n)
    (fun hS h₂ h₃ ↦ (E.admitsFiniteResolutionOfLengthLE_iff P).2 <|
      exists_finiteResolution_X₁_length_le hS ((E.admitsFiniteResolutionOfLengthLE_iff P).1 h₂)
        ((E.admitsFiniteResolutionOfLengthLE_iff P).1
          (E.monotone_admitsFiniteResolutionOfLengthLE P n.le_succ _ h₃)))
    (eq_top_iff.2 fun X _ ↦
      have ⟨r, _⟩ := exists_finiteResolution_length_le_one E P n X
      (admitsFiniteResolution_iff _ _).2 ⟨r⟩)

/-- **A preresolving property is resolving in the exact category of the objects with finite
resolutions.** The property `Q` of having a finite `P`-resolution is a variable, so that the result
applies to properties that are only provably equal to it. -/
theorem isResolving_inverseImage_ι {Q : ObjectProperty C} [Q.ContainsZero]
    [Q.IsClosedUnderBinaryProducts] (hQ : E.IsExtensionClosed Q)
    (h : E.admitsFiniteResolution P = Q) :
    (E.fullSubcategory Q hQ).IsResolving (P.inverseImage Q.ι) :=
  ExactStructure.isResolving_inverseImage_ι hQ ((E.le_admitsFiniteResolution P).trans h.le)
    IsPreresolving.isExtensionClosed IsPreresolving.prop_X₁
    (eq_top_iff.2 fun X _ ↦ (admitsFiniteResolution_fullSubcategory_iff _ h.le X).2 <|
      h.ge _ X.property)

/-- **A preresolving property `P` is resolving in the exact category of the objects with finite
resolutions**, as the essential image of the inclusion of the objects of `P`. The property `Q` of
having a finite `P`-resolution is a variable, as in `isResolving_inverseImage_ι`. -/
theorem isResolving_essImage_ιOfLE {Q : ObjectProperty C} [Q.ContainsZero]
    [Q.IsClosedUnderBinaryProducts] (hQ : E.IsExtensionClosed Q)
    (h : E.admitsFiniteResolution P = Q) (hle : P ≤ Q) :
    (E.fullSubcategory Q hQ).IsResolving (ObjectProperty.ιOfLE hle).essImage := by
  have : P.IsClosedUnderIsomorphisms := ObjectProperty.isClosedUnderIsomorphisms_of_containsZero P
  rw [ObjectProperty.essImage_ιOfLE_eq_inverseImage]
  exact isResolving_inverseImage_ι E P hQ h

end IsPreresolving

end TauCeti.ExactStructure
