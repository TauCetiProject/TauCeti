/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.ExtensionClosed
public import TauCeti.CategoryTheory.Exact.Resolution.Basic

/-!
# Restricting finite resolutions to a full subcategory

If every object admitting a finite `P`-resolution lies in an extension-closed additive full
subcategory `Q`, a given resolution restricts to `Q`. Its alternating fold is unchanged when
terms are evaluated by their underlying objects. This supplies the restriction needed for the
graded Cartan resolution theorem, without requiring categorical projectivity.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] {E : ExactStructure C} {P Q : ObjectProperty C}
  [Q.ContainsZero] [Q.IsClosedUnderBinaryProducts] (hQ : E.IsExtensionClosed Q)
  (hPQ : E.admitsFiniteResolution P ≤ Q)

namespace FiniteResolution

/-- Restrict a finite resolution to an induced full subcategory containing every object of finite
`P`-dimension. -/
def restrict : ∀ {X : C} (_r : E.FiniteResolution P X) (hX : Q X),
    (E.fullSubcategory Q hQ).FiniteResolution (P.inverseImage Q.ι) ⟨X, hX⟩
  | X, .base hP, hX => .base ((P.prop_inverseImage_iff Q.ι ⟨X, hX⟩).2 hP)
  | _, .step (K := K) (Q := Y) hY i p w hc r, hX => by
      have hK : Q K := hPQ K ((E.admitsFiniteResolution_iff P).2 ⟨r⟩)
      have hY' : Q Y := hPQ Y (E.le_admitsFiniteResolution P Y hY)
      let i' : (⟨K, hK⟩ : Q.FullSubcategory) ⟶ ⟨Y, hY'⟩ := ObjectProperty.homMk i
      let p' : (⟨Y, hY'⟩ : Q.FullSubcategory) ⟶ ⟨_, hX⟩ := ObjectProperty.homMk p
      have w' : i' ≫ p' = 0 := ObjectProperty.hom_ext _ w
      -- The inclusion sends homMk maps to the original maps definitionally.
      have hmap : (ShortComplex.mk i' p' w').map Q.ι = ShortComplex.mk i p w := by
        rfl
      exact .step ((P.prop_inverseImage_iff Q.ι ⟨Y, hY'⟩).2 hY) i' p' w'
        ((E.fullSubcategory_conflation_iff hQ _).2 (hmap ▸ hc)) (restrict r hK)

@[simp]
theorem restrict_base {X : C} (hP : P X) (hX : Q X) :
    (base (E := E) hP).restrict hQ hPQ hX =
      .base ((P.prop_inverseImage_iff Q.ι ⟨X, hX⟩).2 hP) := (rfl)

@[simp]
theorem restrict_step {K Y X : C} (hY : P Y) (i : K ⟶ Y) (p : Y ⟶ X)
    (w : i ≫ p = 0) (hc : E.Conflation (ShortComplex.mk i p w))
    (r : E.FiniteResolution P K) (hX : Q X) :
    (step hY i p w hc r).restrict hQ hPQ hX =
      let hK := hPQ K ((E.admitsFiniteResolution_iff P).2 ⟨r⟩)
      let hY' := hPQ Y (E.le_admitsFiniteResolution P Y hY)
      let i' : (⟨K, hK⟩ : Q.FullSubcategory) ⟶ ⟨Y, hY'⟩ := ObjectProperty.homMk i
      let p' : (⟨Y, hY'⟩ : Q.FullSubcategory) ⟶ ⟨X, hX⟩ := ObjectProperty.homMk p
      let w' : i' ≫ p' = 0 := ObjectProperty.hom_ext _ w
      .step ((P.prop_inverseImage_iff Q.ι ⟨Y, hY'⟩).2 hY) i' p' w'
        ((E.fullSubcategory_conflation_iff hQ _).2 hc) (r.restrict hQ hPQ hK) := (rfl)

/-- Restriction preserves the length of a finite resolution. -/
@[simp]
theorem length_restrict {X : C} (r : E.FiniteResolution P X) (hX : Q X) :
    (r.restrict hQ hPQ hX).length = r.length := by
  induction r with
  | base hP => simp only [restrict_base, length_base]
  | step hY i p w hc r ih => simp only [restrict_step, length_step, ih]

/-- Restriction preserves the alternating fold when restricted terms are evaluated on their
underlying objects. -/
@[simp]
theorem foldAlternating_restrict {B : Type*} [AddGroup B] (f : ∀ Z : C, P Z → B)
    {X : C} (r : E.FiniteResolution P X) (hX : Q X) :
    (r.restrict hQ hPQ hX).foldAlternating
        (fun Z hZ => f Z.obj (by
          simpa only [ObjectProperty.ι_obj] using ((P.prop_inverseImage_iff _ _).1 hZ))) =
      r.foldAlternating f := by
  induction r with
  | base hX => simp only [restrict, foldAlternating_base]
  | step hY i p w hc r ih =>
      simpa only [restrict, foldAlternating_step] using
        congrArg (f _ hY - ·) (ih _)

end FiniteResolution

include hPQ in
/-- Passing to an induced full subcategory containing every object of finite `P`-dimension does
not change the existence of finite `P`-resolutions. -/
theorem admitsFiniteResolution_fullSubcategory_iff (X : Q.FullSubcategory) :
    (E.fullSubcategory Q hQ).admitsFiniteResolution (P.inverseImage Q.ι) X ↔
      E.admitsFiniteResolution P (Q.ι.obj X) := by
  constructor
  · exact (E.fullSubcategory Q hQ).admitsFiniteResolution_le_inverseImage _
      (E.isConflationExact_ι hQ) le_rfl X
  · intro hX
    obtain ⟨r⟩ := (E.admitsFiniteResolution_iff P).1 hX
    exact ((E.fullSubcategory Q hQ).admitsFiniteResolution_iff _).2
      ⟨r.restrict hQ hPQ X.property⟩

end TauCeti.ExactStructure
