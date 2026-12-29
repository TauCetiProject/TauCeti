/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Localization

import TauCeti.CategoryTheory.MorphismProperty.WeakFactorizationSystem

/-!
# Uniqueness of a model structure

A model structure on a category is determined by its cofibrations together with its weak
equivalences, and also by its cofibrations together with its fibrant objects. The second criterion
is the usual way to recognize a left Bousfield localization, since its cofibrations and its fibrant
objects are known explicitly, but its weak equivalences are not.

## Main results

* `ModelCategory.weakEquivalences_le_of_cofibrations_eq_of_fibrantObjects_ge`: for fixed
  cofibrations, fewer fibrant objects mean more weak equivalences.
* `ModelCategory.weakEquivalences_eq`: equal cofibrations and fibrant objects give equal weak
  equivalences.
* `ModelCategory.rightHomotopyClassEquivOfCofibrationsEq`: the comparison of right homotopy classes
  for two model structures with the same cofibrations.
* `ModelCategory.eq_of_cofibrations_eq_of_weakEquivalences_eq` and
  `ModelCategory.eq_of_cofibrations_eq_of_fibrantObjects_eq`: equality of the model structures.

## References

* A. Joyal, *The theory of quasi-categories and its applications*, Proposition E.1.10.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra

universe v u

variable {C : Type u} [Category.{v} C]

namespace CategoryWithCofibrations

/-- In a category with an initial object, the cofibrant objects depend only on the class of
cofibrations. -/
lemma isCofibrant_iff_of_cofibrations_eq [HasInitial C] (M₁ M₂ : CategoryWithCofibrations C)
    (hcof : (letI := M₁; HomotopicalAlgebra.cofibrations C) =
      (letI := M₂; HomotopicalAlgebra.cofibrations C)) (X : C) :
    (letI := M₁; IsCofibrant X) ↔ (letI := M₂; IsCofibrant X) := by
  let _ := M₁
  rw [isCofibrant_iff]
  let _ := M₂
  rw [isCofibrant_iff, cofibration_iff, cofibration_iff, hcof]

end CategoryWithCofibrations

namespace ModelCategory

/-- If every cofibration of `M₂` is a cofibration of `M₁`, then every trivial fibration of `M₁` is a
trivial fibration of `M₂`. -/
lemma trivialFibrations_le_of_cofibrations_ge (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₂; cofibrations C) ≤ (letI := M₁; cofibrations C)) :
    (letI := M₁; trivialFibrations C) ≤ (letI := M₂; trivialFibrations C) := by
  have h₁ : (letI := M₁; IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C)) := by
    let _ := M₁
    infer_instance
  have h₂ : (letI := M₂; IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C)) := by
    let _ := M₂
    infer_instance
  exact IsWeakFactorizationSystem.right_le_right_of_left_le_left hcof

/-- If every cofibration of `M₂` is a cofibration of `M₁` and `Z` is fibrant in `M₁`, then maps
`X ⟶ Z` that are right homotopic in `M₁` are right homotopic in `M₂`. -/
lemma rightHomotopyRel_of_cofibrations_ge (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₂; cofibrations C) ≤ (letI := M₁; cofibrations C))
    {X Z : C} (hZ : letI := M₁; IsFibrant Z)
    {f g : X ⟶ Z} (h : letI := M₁; RightHomotopyRel f g) :
    letI := M₂; RightHomotopyRel f g := by
  let _ := M₁
  let _ : IsFibrant Z := hZ
  obtain ⟨P, hP, ⟨h⟩⟩ := h.exists_good_pathObject
  let _ : P.IsGood := hP
  -- The projection `P.p₀` is a trivial fibration for `M₁`, hence for `M₂`, and `P.ι` is a section.
  have hp₀ := trivialFibrations_le_of_cofibrations_ge M₁ M₂ hcof _ (mem_trivialFibrations P.p₀)
  have hι : (letI := M₂; WeakEquivalence P.ι) := by
    let _ := M₂
    let _ : WeakEquivalence P.p₀ := ((mem_trivialFibrations_iff P.p₀).1 hp₀).2
    exact weakEquivalence_of_postcomp_of_fac P.ι_p₀
  -- `P` is also a path object for `M₂`; only the proof that `P.ι` is a weak equivalence changes.
  let Q : @PathObject C _ M₂.categoryWithWeakEquivalences Z :=
    @PathObject.mk C _ M₂.categoryWithWeakEquivalences Z
      (@PathObject.toPrepathObject C _ M₁.categoryWithWeakEquivalences Z P) hι
  exact ⟨Q, ⟨{ h := h.h, h₀ := h.h₀, h₁ := h.h₁ }⟩⟩

/-- If two model structures have the same cofibrations and `Z` is fibrant in both, then they have
the same right homotopy classes of maps `X ⟶ Z`. The bijection sends the class of a map to the class
of the same map. -/
def rightHomotopyClassEquivOfCofibrationsEq (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    {X Z : C} (hZ₁ : letI := M₁; IsFibrant Z) (hZ₂ : letI := M₂; IsFibrant Z) :
    (letI := M₁; RightHomotopyClass X Z) ≃ (letI := M₂; RightHomotopyClass X Z) :=
  -- `RightHomotopyClass X Z` is by definition the quotient by the relation `RightHomotopyRel`.
  Quot.congrRight fun _ _ ↦
    ⟨rightHomotopyRel_of_cofibrations_ge M₁ M₂ hcof.ge hZ₁,
      rightHomotopyRel_of_cofibrations_ge M₂ M₁ hcof.le hZ₂⟩

@[simp]
lemma rightHomotopyClassEquivOfCofibrationsEq_mk (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    {X Z : C} (hZ₁ : letI := M₁; IsFibrant Z) (hZ₂ : letI := M₂; IsFibrant Z) (g : X ⟶ Z) :
    rightHomotopyClassEquivOfCofibrationsEq M₁ M₂ hcof hZ₁ hZ₂
        (letI := M₁; RightHomotopyClass.mk g) = (letI := M₂; RightHomotopyClass.mk g) := by
  -- `Quot.congrRight` sends the class of `g` to the class of `g` by definition.
  rfl

@[simp]
lemma rightHomotopyClassEquivOfCofibrationsEq_symm_mk (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    {X Z : C} (hZ₁ : letI := M₁; IsFibrant Z) (hZ₂ : letI := M₂; IsFibrant Z) (g : X ⟶ Z) :
    (rightHomotopyClassEquivOfCofibrationsEq M₁ M₂ hcof hZ₁ hZ₂).symm
        (letI := M₂; RightHomotopyClass.mk g) = (letI := M₁; RightHomotopyClass.mk g) := by
  -- `Quot.congrRight` sends the class of `g` to the class of `g` by definition.
  rfl

/-- The comparison of right homotopy classes for two model structures with the same cofibrations
commutes with precomposition. -/
lemma rightHomotopyClassEquivOfCofibrationsEq_precomp (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    {X Y Z : C} (hZ₁ : letI := M₁; IsFibrant Z) (hZ₂ : letI := M₂; IsFibrant Z) (f : X ⟶ Y)
    (g : letI := M₁; RightHomotopyClass Y Z) :
    rightHomotopyClassEquivOfCofibrationsEq M₁ M₂ hcof hZ₁ hZ₂
        (letI := M₁; g.precomp f) =
      (letI := M₂; RightHomotopyClass.precomp
        (rightHomotopyClassEquivOfCofibrationsEq M₁ M₂ hcof hZ₁ hZ₂ g) f) := by
  obtain ⟨g, rfl⟩ := (letI := M₁; RightHomotopyClass.mk_surjective g)
  simp only [RightHomotopyClass.precomp_mk, rightHomotopyClassEquivOfCofibrationsEq_mk]

/-- Let `M₁` and `M₂` have the same cofibrations, and let `Z` be fibrant in both. Then
precomposition with `f : X ⟶ Y` is bijective on right homotopy classes of maps into `Z` for `M₁`
exactly when it is for `M₂`. -/
private lemma bijective_rightHomotopyClass_precomp_iff_of_cofibrations_eq (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    {X Y Z : C} (hZ₁ : letI := M₁; IsFibrant Z) (hZ₂ : letI := M₂; IsFibrant Z) (f : X ⟶ Y) :
    (letI := M₁; Function.Bijective
      (fun (g : RightHomotopyClass Y Z) => g.precomp f)) ↔
    (letI := M₂; Function.Bijective
      (fun (g : RightHomotopyClass Y Z) => g.precomp f)) := by
  let eY := rightHomotopyClassEquivOfCofibrationsEq (X := Y) M₁ M₂ hcof hZ₁ hZ₂
  let eX := rightHomotopyClassEquivOfCofibrationsEq (X := X) M₁ M₂ hcof hZ₁ hZ₂
  have hfun : (eX ∘ (letI := M₁; fun (g : RightHomotopyClass Y Z) => g.precomp f)) =
      ((letI := M₂; fun (g : RightHomotopyClass Y Z) => g.precomp f) ∘ eY) :=
    funext (rightHomotopyClassEquivOfCofibrationsEq_precomp M₁ M₂ hcof hZ₁ hZ₂ f)
  rw [← Function.Bijective.of_comp_iff' eX.bijective, hfun,
    Function.Bijective.of_comp_iff _ eY.bijective]

/-- Let `M₁` and `M₂` have the same cofibrations, and let every fibrant object of `M₂` be fibrant
in `M₁`. Then a weak equivalence of `M₁` between cofibrant objects is a weak equivalence of `M₂`. -/
private lemma weakEquivalence_of_cofibrations_eq_of_fibrantObjects_ge_of_isCofibrant
    (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    (hfib : (letI := M₂; fibrantObjects C) ≤ (letI := M₁; fibrantObjects C))
    {X Y : C} (hX : letI := M₁; IsCofibrant X) (hY : letI := M₁; IsCofibrant Y)
    (f : X ⟶ Y) (hf : letI := M₁; WeakEquivalence f) :
    letI := M₂; WeakEquivalence f := by
  have hX₂ := (M₁.categoryWithCofibrations.isCofibrant_iff_of_cofibrations_eq
    M₂.categoryWithCofibrations hcof X).1 hX
  have hY₂ := (M₁.categoryWithCofibrations.isCofibrant_iff_of_cofibrations_eq
    M₂.categoryWithCofibrations hcof Y).1 hY
  let _ := M₂
  let _ : IsCofibrant X := hX₂
  let _ : IsCofibrant Y := hY₂
  apply (weakEquivalence_iff_bijective_rightHomotopyClass_precomp f).2
  intro Z hZ₂
  have hZ₁ : (letI := M₁; IsFibrant Z) := hfib Z hZ₂
  have hb₁ : (letI := M₁; Function.Bijective
      (fun (g : RightHomotopyClass Y Z) => g.precomp f)) := by
    let _ := M₁
    let _ : IsCofibrant X := hX
    let _ : IsCofibrant Y := hY
    exact (weakEquivalence_iff_bijective_rightHomotopyClass_precomp f).1 hf Z hZ₁
  exact (bijective_rightHomotopyClass_precomp_iff_of_cofibrations_eq M₁ M₂ hcof
    hZ₁ hZ₂ f).1 hb₁

/-- If `M₁` and `M₂` have the same cofibrations and every fibrant object of `M₂` is fibrant in
`M₁`, then every weak equivalence of `M₁` is a weak equivalence of `M₂`. -/
lemma weakEquivalences_le_of_cofibrations_eq_of_fibrantObjects_ge (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    (hfib : (letI := M₂; fibrantObjects C) ≤ (letI := M₁; fibrantObjects C)) :
    (letI := M₁; weakEquivalences C) ≤ (letI := M₂; weakEquivalences C) := by
  intro X Y f hf
  let _ := M₁
  rw [← weakEquivalence_iff] at hf
  let f₀ := CofibrantObject.HoCat.resolutionMap f
  let pX := CofibrantObject.HoCat.pResolutionObj X
  let pY := CofibrantObject.HoCat.pResolutionObj Y
  have hf₀ : WeakEquivalence f₀ :=
    (CofibrantObject.HoCat.weakEquivalence_resolutionMap_iff f).2 hf
  have hX : IsCofibrant (CofibrantObject.HoCat.resolutionObj X) := inferInstance
  have hY : IsCofibrant (CofibrantObject.HoCat.resolutionObj Y) := inferInstance
  have hfac : f₀ ≫ pY = pX ≫ f := CofibrantObject.HoCat.resolutionMap_fac f
  have hpX₁ : trivialFibrations C pX := mem_trivialFibrations pX
  have hpY₁ : trivialFibrations C pY := mem_trivialFibrations pY
  have hf₀₂ := weakEquivalence_of_cofibrations_eq_of_fibrantObjects_ge_of_isCofibrant
    M₁ M₂ hcof hfib hX hY f₀ hf₀
  have htf := trivialFibrations_le_of_cofibrations_ge M₁ M₂ hcof.ge
  have hpX₂ : (letI := M₂; trivialFibrations C pX) := htf pX hpX₁
  have hpY₂ : (letI := M₂; trivialFibrations C pY) := htf pY hpY₁
  let _ := M₂
  let _ : WeakEquivalence pX := ((mem_trivialFibrations_iff pX).1 hpX₂).2
  let _ : WeakEquivalence pY := ((mem_trivialFibrations_iff pY).1 hpY₂).2
  rw [← weakEquivalence_iff, ← weakEquivalence_precomp_iff pX, ← hfac, weakEquivalence_postcomp_iff]
  exact hf₀₂

/-- Two model structures with the same cofibrations and fibrant objects have the same weak
equivalences. -/
lemma weakEquivalences_eq (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    (hfib : (letI := M₁; fibrantObjects C) = (letI := M₂; fibrantObjects C)) :
    (letI := M₁; weakEquivalences C) = (letI := M₂; weakEquivalences C) :=
  le_antisymm
    (weakEquivalences_le_of_cofibrations_eq_of_fibrantObjects_ge M₁ M₂ hcof hfib.ge)
    (weakEquivalences_le_of_cofibrations_eq_of_fibrantObjects_ge M₂ M₁ hcof.symm hfib.le)

/-- Fibrations are determined by the trivial cofibrations. -/
lemma fibrations_eq (M₁ M₂ : ModelCategory C)
    (htc : (letI := M₁; trivialCofibrations C) = (letI := M₂; trivialCofibrations C)) :
    (letI := M₁; fibrations C) = (letI := M₂; fibrations C) := by
  have h₁ : (letI := M₁; IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C)) := by
    let _ := M₁
    infer_instance
  have h₂ : (letI := M₂; IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C)) := by
    let _ := M₂
    infer_instance
  exact le_antisymm (IsWeakFactorizationSystem.right_le_right_of_left_le_left htc.ge)
    (IsWeakFactorizationSystem.right_le_right_of_left_le_left htc.le)

/-- Two structures of a category with fibrations are equal if they have the same fibrations. -/
private lemma categoryWithFibrations_ext {M₁ M₂ : CategoryWithFibrations C}
    (h : (letI := M₁; fibrations C) = (letI := M₂; fibrations C)) : M₁ = M₂ := by
  cases M₁
  cases M₂
  -- By definition `fibrations C` is the only field of the structure.
  exact congrArg CategoryWithFibrations.mk h

/-- Two structures of a category with cofibrations are equal if they have the same cofibrations. -/
private lemma categoryWithCofibrations_ext {M₁ M₂ : CategoryWithCofibrations C}
    (h : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C)) : M₁ = M₂ := by
  cases M₁
  cases M₂
  -- By definition `cofibrations C` is the only field of the structure.
  exact congrArg CategoryWithCofibrations.mk h

/-- Two structures of a category with weak equivalences are equal if they have the same weak
equivalences. -/
private lemma categoryWithWeakEquivalences_ext {M₁ M₂ : CategoryWithWeakEquivalences C}
    (h : (letI := M₁; weakEquivalences C) = (letI := M₂; weakEquivalences C)) : M₁ = M₂ := by
  cases M₁
  cases M₂
  -- By definition `weakEquivalences C` is the only field of the structure.
  exact congrArg CategoryWithWeakEquivalences.mk h

/-- Two model structures with the same fibrations, cofibrations and weak equivalences are equal. -/
lemma eq_of_fibrations_eq_of_cofibrations_eq_of_weakEquivalences_eq (M₁ M₂ : ModelCategory C)
    (hF : (letI := M₁; fibrations C) = (letI := M₂; fibrations C))
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    (hW : (letI := M₁; weakEquivalences C) = (letI := M₂; weakEquivalences C)) :
    M₁ = M₂ := by
  have hF' := categoryWithFibrations_ext hF
  have hC' := categoryWithCofibrations_ext hcof
  have hW' := categoryWithWeakEquivalences_ext hW
  cases M₁
  cases M₂
  cases hF'
  cases hC'
  cases hW'
  rfl

/-- Two model structures with the same cofibrations and weak equivalences are equal. -/
lemma eq_of_cofibrations_eq_of_weakEquivalences_eq (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    (hW : (letI := M₁; weakEquivalences C) = (letI := M₂; weakEquivalences C)) :
    M₁ = M₂ := by
  refine eq_of_fibrations_eq_of_cofibrations_eq_of_weakEquivalences_eq M₁ M₂
    (fibrations_eq M₁ M₂ ?_) hcof hW
  unfold trivialCofibrations
  rw [hcof, hW]

/-- Two model structures with the same cofibrations and fibrant objects are equal. -/
lemma eq_of_cofibrations_eq_of_fibrantObjects_eq (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    (hfib : (letI := M₁; fibrantObjects C) = (letI := M₂; fibrantObjects C)) :
    M₁ = M₂ :=
  eq_of_cofibrations_eq_of_weakEquivalences_eq M₁ M₂ hcof (weakEquivalences_eq M₁ M₂ hcof hfib)

end ModelCategory

end HomotopicalAlgebra
