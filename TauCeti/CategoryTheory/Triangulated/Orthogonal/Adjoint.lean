/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
import TauCeti.CategoryTheory.ObjectProperty.Reflective
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Basic
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Decomposition

/-!
# Adjoints of inclusions and orthogonal decompositions

Let `P` be a class of objects of a pretriangulated category, stable under shifts. The right adjoint
of the inclusion of `P` is defined at an object `X` exactly when there is a distinguished triangle
`Y ⟶ X ⟶ Z ⟶ Y⟦1⟧` with `Y` in `P` and `Z` right orthogonal to `P`. The class of such objects `X`
is Mathlib's `CategoryTheory.ObjectProperty.extensionProduct P P.rightOrthogonal`, so the inclusion
of `P` has a right adjoint if and only if this class contains every object.

If it does, `P` is recovered from its right orthogonal up to isomorphism, and the inclusion of the
right orthogonal has a left adjoint. A thick subcategory with these properties is called a
*Bousfield subcategory*. Here `P` needs to be stable under shifts and isomorphisms only. Closure
under extensions and retracts follows, since the left orthogonal of `P.rightOrthogonal` is a thick
subcategory.

Some implications need less. If the inclusion of `P` has a right adjoint, stability under the shift
by `-1` is enough to recover `P`. If every object has such a triangle, stability under the shift by
`1` gives the right adjoint
(`CategoryTheory.ObjectProperty.isLeftAdjoint_ι_of_extensionProduct_eq_top`), and stability under
retracts alone recovers `P`
(`CategoryTheory.ObjectProperty.leftOrthogonal_rightOrthogonal_of_extensionProduct_eq_top`).

The triangle is functorial in `X`, and unique up to unique isomorphism, by
`CategoryTheory.ObjectProperty.existsUnique_triangle_map_of_le_rightOrthogonal` and
`CategoryTheory.ObjectProperty.existsUnique_triangle_iso_of_le_rightOrthogonal`.

No octahedral axiom is used. The dual statements concern the left adjoint of the inclusion and
triangles `Y ⟶ X ⟶ Z ⟶ Y⟦1⟧` with `Y` left orthogonal to `P` and `Z` in `P`.

## Main results

* `CategoryTheory.ObjectProperty.rightAdjointObjIsDefined_ι_eq`: the domain of the partial
  right adjoint of the inclusion.
* `CategoryTheory.ObjectProperty.isLeftAdjoint_ι_iff_extensionProduct_eq_top`: the inclusion has
  a right adjoint if and only if every object has a triangle as above.
* `CategoryTheory.ObjectProperty.isRightAdjoint_ι_rightOrthogonal`: the inclusion of the right
  orthogonal then has a left adjoint.
* `CategoryTheory.ObjectProperty.leftOrthogonal_rightOrthogonal_eq_isoClosure`: recovery of `P`.
* `CategoryTheory.ObjectProperty.isLeftAdjoint_ι_tfae`: the characterizations of Bousfield
  subcategories by adjoints and by triangles.

## References

* P. Balmer, G. Favi, *Generalized tensor idempotents and the telescope conjecture*, Proc. London
  Math. Soc. 102 (2011), Theorem 2.6.
* H. Krause, *Localization theory for triangulated categories*, in *Triangulated categories*, LMS
  Lecture Note Series 375 (2010), Proposition 4.9.1.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (P : ObjectProperty C)

/-! ### Adjoints and triangles -/

section Triangles

variable [P.IsStableUnderShift ℤ]

/-- The partial right adjoint of the inclusion of a shift-stable class `P` is defined at `X` if and
only if there is a distinguished triangle `Y ⟶ X ⟶ Z ⟶ Y⟦1⟧` with `Y` in `P` and `Z` right
orthogonal to `P`. -/
theorem rightAdjointObjIsDefined_ι_eq :
    P.ι.rightAdjointObjIsDefined = P.extensionProduct P.rightOrthogonal := by
  ext X
  rw [rightAdjointObjIsDefined_ι_iff, extensionProduct_iff]
  refine ⟨fun ⟨Y, f, hY, hf⟩ ↦ ?_, fun ⟨Y, Z, f, g, h, hT, hY, hZ⟩ ↦
    ⟨Y, f, hY, (P.rightOrthogonal_obj₃_iff_isColocal hT).1 hZ⟩⟩
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  exact ⟨Y, Z, f, g, h, hT, hY, (P.rightOrthogonal_obj₃_iff_isColocal hT).2 hf⟩

/-- The partial left adjoint of the inclusion of a shift-stable class `P` is defined at `X` if and
only if there is a distinguished triangle `Y ⟶ X ⟶ Z ⟶ Y⟦1⟧` with `Y` left orthogonal to `P` and
`Z` in `P`. -/
theorem leftAdjointObjIsDefined_ι_eq :
    P.ι.leftAdjointObjIsDefined = P.leftOrthogonal.extensionProduct P := by
  ext X
  rw [leftAdjointObjIsDefined_ι_iff, extensionProduct_iff]
  refine ⟨fun ⟨Z, g, hZ, hg⟩ ↦ ?_, fun ⟨Y, Z, f, g, h, hT, hY, hZ⟩ ↦
    ⟨Z, g, hZ, (P.leftOrthogonal_obj₁_iff_isLocal hT).1 hY⟩⟩
  obtain ⟨Y, f, h, hT⟩ := distinguished_cocone_triangle₁ g
  exact ⟨Y, Z, f, g, h, hT, (P.leftOrthogonal_obj₁_iff_isLocal hT).2 hg, hZ⟩

/-- The inclusion of a shift-stable class `P` has a right adjoint if and only if every object `X`
has a distinguished triangle `Y ⟶ X ⟶ Z ⟶ Y⟦1⟧` with `Y` in `P` and `Z` right orthogonal to `P`. -/
theorem isLeftAdjoint_ι_iff_extensionProduct_eq_top :
    P.ι.IsLeftAdjoint ↔ P.extensionProduct P.rightOrthogonal = ⊤ := by
  refine ⟨fun h ↦ ?_, isLeftAdjoint_ι_of_extensionProduct_eq_top⟩
  rwa [← rightAdjointObjIsDefined_ι_eq, ← Functor.isLeftAdjoint_iff_rightAdjointObjIsDefined_eq_top]

/-- The inclusion of a shift-stable class `P` has a left adjoint if and only if every object `X`
has a distinguished triangle `Y ⟶ X ⟶ Z ⟶ Y⟦1⟧` with `Y` left orthogonal to `P` and `Z` in `P`. -/
theorem isRightAdjoint_ι_iff_extensionProduct_eq_top :
    P.ι.IsRightAdjoint ↔ P.leftOrthogonal.extensionProduct P = ⊤ := by
  rw [Functor.isRightAdjoint_iff_leftAdjointObjIsDefined_eq_top,
    leftAdjointObjIsDefined_ι_eq]

/-- If the inclusion of a shift-stable class has a right adjoint, the inclusion of its right
orthogonal has a left adjoint. -/
theorem isRightAdjoint_ι_rightOrthogonal [P.ι.IsLeftAdjoint] :
    P.rightOrthogonal.ι.IsRightAdjoint := by
  rw [isRightAdjoint_ι_iff_extensionProduct_eq_top, eq_top_iff,
    ← P.isLeftAdjoint_ι_iff_extensionProduct_eq_top.1 inferInstance]
  exact monotone_extensionProduct_left _ P.le_leftOrthogonal_rightOrthogonal

/-- If the inclusion of a shift-stable class has a left adjoint, the inclusion of its left
orthogonal has a right adjoint. -/
theorem isLeftAdjoint_ι_leftOrthogonal [P.ι.IsRightAdjoint] :
    P.leftOrthogonal.ι.IsLeftAdjoint := by
  rw [isLeftAdjoint_ι_iff_extensionProduct_eq_top, eq_top_iff,
    ← P.isRightAdjoint_ι_iff_extensionProduct_eq_top.1 inferInstance]
  exact monotone_extensionProduct_right _ P.le_rightOrthogonal_leftOrthogonal

end Triangles

/-! ### Recovery from the orthogonal -/

/-- A class stable under the shift by `-1` whose inclusion has a right adjoint is recovered, up to
isomorphism, from its right orthogonal. -/
theorem leftOrthogonal_rightOrthogonal_eq_isoClosure [P.IsStableUnderShiftBy (-1 : ℤ)]
    [P.ι.IsLeftAdjoint] : P.rightOrthogonal.leftOrthogonal = P.isoClosure := by
  refine le_antisymm (fun X hX ↦ ?_)
    ((isoClosure_le_iff _ _).2 P.le_leftOrthogonal_rightOrthogonal)
  obtain ⟨Y, f, hY, hf⟩ := P.rightAdjointObjIsDefined_ι_iff.1
    (Functor.rightAdjointObjIsDefined_of_adjunction (Adjunction.ofIsLeftAdjoint P.ι) X)
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  -- The morphism `g` vanishes, so `f` has a section `s`, an inverse since `f` is `P`-colocal.
  obtain ⟨s, hs : 𝟙 X = s ≫ f⟩ := Triangle.coyoneda_exact₂ _ hT (𝟙 X)
    (by simpa using hX g (P.rightOrthogonal_obj₃_of_isColocal hT hf))
  exact ⟨Y, hY, ⟨s, f, hs.symm, (hf Y hY).1 (by simp [← hs])⟩⟩

/-- A class stable under the shift by `1` whose inclusion has a left adjoint is recovered, up to
isomorphism, from its left orthogonal. -/
theorem rightOrthogonal_leftOrthogonal_eq_isoClosure [P.IsStableUnderShiftBy (1 : ℤ)]
    [P.ι.IsRightAdjoint] : P.leftOrthogonal.rightOrthogonal = P.isoClosure := by
  refine le_antisymm (fun X hX ↦ ?_)
    ((isoClosure_le_iff _ _).2 P.le_rightOrthogonal_leftOrthogonal)
  obtain ⟨Z, g, hZ, hg⟩ := P.leftAdjointObjIsDefined_ι_iff.1
    (Functor.leftAdjointObjIsDefined_of_adjunction (Adjunction.ofIsRightAdjoint P.ι) X)
  obtain ⟨Y, f, h, hT⟩ := distinguished_cocone_triangle₁ g
  -- The morphism `f` vanishes, so `g` has a retraction `r`, an inverse since `g` is `P`-local.
  obtain ⟨r, hr : 𝟙 X = g ≫ r⟩ := Triangle.yoneda_exact₂ _ hT (𝟙 X)
    (by simpa using hX f (P.leftOrthogonal_obj₁_of_isLocal hT hg))
  exact ⟨Z, hZ, ⟨g, r, hr.symm, (hg Z hZ).1 (by simp [reassoc_of% hr.symm])⟩⟩

/-! ### Characterizations of Bousfield subcategories -/

variable [P.IsStableUnderShift ℤ]

/-- **Characterizations of Bousfield subcategories.** For a class `P` stable under shifts and
isomorphisms, for instance a thick subcategory, the following are equivalent:

1. the inclusion of `P` has a right adjoint;
2. the inclusion of `P.rightOrthogonal` has a left adjoint, and `P` is the left orthogonal of
  `P.rightOrthogonal`;
3. every object `X` has a distinguished triangle `Y ⟶ X ⟶ Z ⟶ Y⟦1⟧` with `Y` in `P` and `Z` right
  orthogonal to `P`. -/
theorem isLeftAdjoint_ι_tfae [P.IsClosedUnderIsomorphisms] :
    List.TFAE [P.ι.IsLeftAdjoint,
      P.rightOrthogonal.ι.IsRightAdjoint ∧ P.rightOrthogonal.leftOrthogonal = P,
      P.extensionProduct P.rightOrthogonal = ⊤] := by
  tfae_have 1 ↔ 3 := P.isLeftAdjoint_ι_iff_extensionProduct_eq_top
  tfae_have 1 → 2 := fun _ ↦ ⟨P.isRightAdjoint_ι_rightOrthogonal, by
    rw [leftOrthogonal_rightOrthogonal_eq_isoClosure, isoClosure_eq_self]⟩
  tfae_have 2 → 3 := fun ⟨h, hP⟩ ↦ by rwa [isRightAdjoint_ι_iff_extensionProduct_eq_top, hP] at h
  tfae_finish

/-- The dual of `CategoryTheory.ObjectProperty.isLeftAdjoint_ι_tfae`. For a class `P` stable under
shifts and isomorphisms, the following are equivalent:

1. the inclusion of `P` has a left adjoint;
2. the inclusion of `P.leftOrthogonal` has a right adjoint, and `P` is the right orthogonal of
  `P.leftOrthogonal`;
3. every object `X` has a distinguished triangle `Y ⟶ X ⟶ Z ⟶ Y⟦1⟧` with `Y` left orthogonal to
  `P` and `Z` in `P`. -/
theorem isRightAdjoint_ι_tfae [P.IsClosedUnderIsomorphisms] :
    List.TFAE [P.ι.IsRightAdjoint,
      P.leftOrthogonal.ι.IsLeftAdjoint ∧ P.leftOrthogonal.rightOrthogonal = P,
      P.leftOrthogonal.extensionProduct P = ⊤] := by
  tfae_have 1 ↔ 3 := P.isRightAdjoint_ι_iff_extensionProduct_eq_top
  tfae_have 1 → 2 := fun _ ↦ ⟨P.isLeftAdjoint_ι_leftOrthogonal, by
    rw [rightOrthogonal_leftOrthogonal_eq_isoClosure, isoClosure_eq_self]⟩
  tfae_have 2 → 3 := fun ⟨h, hP⟩ ↦ by rwa [isLeftAdjoint_ι_iff_extensionProduct_eq_top, hP] at h
  tfae_finish

end CategoryTheory.ObjectProperty
