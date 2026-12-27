/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Localization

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

/-- Trivial fibrations are determined by the cofibrations. -/
lemma trivialFibrations_eq (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C)) :
    (letI := M₁; trivialFibrations C) = (letI := M₂; trivialFibrations C) := by
  calc
    (letI := M₁; trivialFibrations C) = (letI := M₁; (cofibrations C).rlp) := by
      let _ := M₁
      exact (cofibrations_rlp C).symm
    _ = (letI := M₂; (cofibrations C).rlp) := by rw [hcof]
    _ = (letI := M₂; trivialFibrations C) := by
      let _ := M₂
      exact cofibrations_rlp C

/-- If every trivial fibration of a model structure `M₁` belongs to a class of weak equivalences
`M₂`, and `Z` is fibrant in `M₁`, then maps `X ⟶ Z` that are left homotopic in `M₁` are left
homotopic for `M₂`. -/
lemma leftHomotopyRel_of_trivialFibrations_le (M₁ : ModelCategory C)
    (M₂ : CategoryWithWeakEquivalences C)
    (htf : (letI := M₁.categoryWithWeakEquivalences; trivialFibrations C) ≤
      (letI := M₂; weakEquivalences C))
    {X Z : C} (hZ : letI := M₁; IsFibrant Z) {f g : X ⟶ Z}
    (h : letI := M₁.categoryWithWeakEquivalences; LeftHomotopyRel f g) :
    letI := M₂; LeftHomotopyRel f g := by
  let _ := M₁
  let _ := M₁.categoryWithWeakEquivalences
  let _ : IsFibrant Z := hZ
  obtain ⟨P, hP, ⟨h⟩⟩ := h.exists_very_good_cylinder
  let _ : P.IsVeryGood := hP
  have hπ := htf _ (mem_trivialFibrations P.π)
  have hwe₂ : (letI := M₂; WeakEquivalence P.π) := by
    let _ := M₂
    exact (weakEquivalence_iff P.π).2 hπ
  -- `P` is also a cylinder for `M₂`; only the proof that `P.π` is a weak equivalence changes.
  let Q : @Cylinder C _ M₂ X :=
    @Cylinder.mk C _ M₂ X (@Cylinder.toPrecylinder C _ M₁.categoryWithWeakEquivalences X P) hwe₂
  exact ⟨Q, ⟨{ h := h.h, h₀ := h.h₀, h₁ := h.h₁ }⟩⟩

/-- If two model structures have the same cofibrations, `X` is cofibrant, and `Z` is fibrant in the
first, then maps `X ⟶ Z` that are right homotopic in the first are right homotopic in the second. -/
lemma rightHomotopyRel_of_cofibrations_eq (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    {X Z : C} (hX : letI := M₁; IsCofibrant X) (hZ : letI := M₁; IsFibrant Z)
    {f g : X ⟶ Z} (h : letI := M₁; RightHomotopyRel f g) :
    letI := M₂; RightHomotopyRel f g := by
  have hl : (letI := M₁; LeftHomotopyRel f g) := by
    let _ := M₁
    let _ : IsCofibrant X := hX
    let _ : IsFibrant Z := hZ
    exact h.leftHomotopyRel
  have htf : (letI := M₁; trivialFibrations C) ≤ (letI := M₂; weakEquivalences C) := by
    rw [trivialFibrations_eq M₁ M₂ hcof]
    let _ := M₂
    exact trivialFibrations_sub_weakEquivalences C
  have hl₂ := leftHomotopyRel_of_trivialFibrations_le M₁ M₂.categoryWithWeakEquivalences htf hZ hl
  let _ := M₂
  let _ : IsCofibrant X := (M₁.categoryWithCofibrations.isCofibrant_iff_of_cofibrations_eq
    M₂.categoryWithCofibrations hcof X).1 hX
  exact hl₂.rightHomotopyRel

/-- If two model structures have the same cofibrations, `X` is cofibrant, and `Z` is fibrant in
both, then they have the same right homotopy classes of maps `X ⟶ Z`. The bijection sends the class
of a map to the class of the same map. -/
def rightHomotopyClassEquivOfCofibrationsEq (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    {X Z : C} (hX : letI := M₁; IsCofibrant X)
    (hZ₁ : letI := M₁; IsFibrant Z) (hZ₂ : letI := M₂; IsFibrant Z) :
    (letI := M₁; RightHomotopyClass X Z) ≃ (letI := M₂; RightHomotopyClass X Z) :=
  Quot.congrRight fun _ _ ↦
    ⟨rightHomotopyRel_of_cofibrations_eq M₁ M₂ hcof hX hZ₁,
      rightHomotopyRel_of_cofibrations_eq M₂ M₁ hcof.symm
        ((M₁.categoryWithCofibrations.isCofibrant_iff_of_cofibrations_eq
          M₂.categoryWithCofibrations hcof X).1 hX) hZ₂⟩

@[simp]
lemma rightHomotopyClassEquivOfCofibrationsEq_mk (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    {X Z : C} (hX : letI := M₁; IsCofibrant X)
    (hZ₁ : letI := M₁; IsFibrant Z) (hZ₂ : letI := M₂; IsFibrant Z) (g : X ⟶ Z) :
    rightHomotopyClassEquivOfCofibrationsEq M₁ M₂ hcof hX hZ₁ hZ₂
        (letI := M₁; RightHomotopyClass.mk g) = (letI := M₂; RightHomotopyClass.mk g) := by
  rfl

@[simp]
lemma rightHomotopyClassEquivOfCofibrationsEq_symm_mk (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    {X Z : C} (hX : letI := M₁; IsCofibrant X)
    (hZ₁ : letI := M₁; IsFibrant Z) (hZ₂ : letI := M₂; IsFibrant Z) (g : X ⟶ Z) :
    (rightHomotopyClassEquivOfCofibrationsEq M₁ M₂ hcof hX hZ₁ hZ₂).symm
        (letI := M₂; RightHomotopyClass.mk g) = (letI := M₁; RightHomotopyClass.mk g) := by
  rfl

/-- The comparison of right homotopy classes for two model structures with the same cofibrations
commutes with precomposition by a map between cofibrant objects. -/
lemma rightHomotopyClassEquivOfCofibrationsEq_precomp (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    {X Y Z : C} (hX : letI := M₁; IsCofibrant X) (hY : letI := M₁; IsCofibrant Y)
    (hZ₁ : letI := M₁; IsFibrant Z) (hZ₂ : letI := M₂; IsFibrant Z) (f : X ⟶ Y)
    (g : letI := M₁; RightHomotopyClass Y Z) :
    rightHomotopyClassEquivOfCofibrationsEq M₁ M₂ hcof hX hZ₁ hZ₂
        (letI := M₁; g.precomp f) =
      (letI := M₂; RightHomotopyClass.precomp
        (rightHomotopyClassEquivOfCofibrationsEq M₁ M₂ hcof hY hZ₁ hZ₂ g) f) := by
  obtain ⟨g, rfl⟩ := (letI := M₁; RightHomotopyClass.mk_surjective g)
  simp only [RightHomotopyClass.precomp_mk, rightHomotopyClassEquivOfCofibrationsEq_mk]

/-- Let `M₁` and `M₂` have the same cofibrations, let `X` and `Y` be cofibrant, and let `Z` be
fibrant in both. Then precomposition with `f : X ⟶ Y` is bijective on right homotopy classes of
maps into `Z` for `M₁` exactly when it is for `M₂`. -/
private lemma bijective_rightHomotopyClass_precomp_iff_of_cofibrations_eq (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    {X Y Z : C} (hX : letI := M₁; IsCofibrant X) (hY : letI := M₁; IsCofibrant Y)
    (hZ₁ : letI := M₁; IsFibrant Z) (hZ₂ : letI := M₂; IsFibrant Z) (f : X ⟶ Y) :
    (letI := M₁; Function.Bijective
      (fun (g : RightHomotopyClass Y Z) => g.precomp f)) ↔
    (letI := M₂; Function.Bijective
      (fun (g : RightHomotopyClass Y Z) => g.precomp f)) := by
  let eY := rightHomotopyClassEquivOfCofibrationsEq M₁ M₂ hcof hY hZ₁ hZ₂
  let eX := rightHomotopyClassEquivOfCofibrationsEq M₁ M₂ hcof hX hZ₁ hZ₂
  have hfun : (eX ∘ (letI := M₁; fun (g : RightHomotopyClass Y Z) => g.precomp f)) =
      ((letI := M₂; fun (g : RightHomotopyClass Y Z) => g.precomp f) ∘ eY) :=
    funext (rightHomotopyClassEquivOfCofibrationsEq_precomp M₁ M₂ hcof hX hY hZ₁ hZ₂ f)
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
  exact (bijective_rightHomotopyClass_precomp_iff_of_cofibrations_eq M₁ M₂ hcof hX hY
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
  have htf := trivialFibrations_eq M₁ M₂ hcof
  have hpX₂ : (letI := M₂; trivialFibrations C pX) := by rw [← htf]; exact hpX₁
  have hpY₂ : (letI := M₂; trivialFibrations C pY) := by rw [← htf]; exact hpY₁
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
  calc
    (letI := M₁; fibrations C) = (letI := M₁; (trivialCofibrations C).rlp) := by
      let _ := M₁
      exact (trivialCofibrations_rlp C).symm
    _ = (letI := M₂; (trivialCofibrations C).rlp) := by rw [htc]
    _ = (letI := M₂; fibrations C) := by
      let _ := M₂
      exact trivialCofibrations_rlp C

/-- Two model structures with the same fibrations, cofibrations and weak equivalences are equal. -/
lemma eq_of_fibrations_eq_of_cofibrations_eq_of_weakEquivalences_eq (M₁ M₂ : ModelCategory C)
    (hF : (letI := M₁; fibrations C) = (letI := M₂; fibrations C))
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    (hW : (letI := M₁; weakEquivalences C) = (letI := M₂; weakEquivalences C)) :
    M₁ = M₂ := by
  have hF' : M₁.categoryWithFibrations = M₂.categoryWithFibrations := by
    revert hF
    cases M₁.categoryWithFibrations
    cases M₂.categoryWithFibrations
    intro hF
    congr
  have hC' : M₁.categoryWithCofibrations = M₂.categoryWithCofibrations := by
    revert hcof
    cases M₁.categoryWithCofibrations
    cases M₂.categoryWithCofibrations
    intro hcof
    congr
  have hW' : M₁.categoryWithWeakEquivalences = M₂.categoryWithWeakEquivalences := by
    revert hW
    cases M₁.categoryWithWeakEquivalences
    cases M₂.categoryWithWeakEquivalences
    intro hW
    congr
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
