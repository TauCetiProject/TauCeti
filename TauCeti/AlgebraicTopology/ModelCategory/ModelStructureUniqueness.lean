/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Localization

/-!
# Uniqueness of a model structure

Two model structures on a category with the same cofibrations and the same fibrant objects have
the same weak equivalences, and hence coincide. The proof identifies the trivial fibrations by
lifting, transports very good cylinders, and detects weak equivalences between cofibrant objects
by precomposition on homotopy classes into fibrant objects. The localization criterion and
coyoneda give the converse; cofibrant resolutions reduce arbitrary morphisms to this case.

## Main results

* `ModelCategory.weakEquivalences_eq`: equality of the weak-equivalence properties.
* `ModelCategory.eq_of_cofibrations_eq_of_fibrantObjects_eq`: equality of the model structures.

## References

* A. Joyal, *The theory of quasi-categories and its applications*, Proposition E.1.10.
-/


public section

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra

universe v v' u u'

variable {C : Type u} [Category.{v} C]

/-- Precomposition by a morphism between cofibrant objects is bijective on localization homs
into a fibrant object exactly when it is bijective on right-homotopy classes. -/
lemma bijective_localization_precomp_iff_rightHomotopyClass_precomp [ModelCategory C]
    {H : Type u'} [Category.{v'} H] (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]
    {X Y Z : C} [IsCofibrant X] [IsCofibrant Y] [IsFibrant Z] (f : X ⟶ Y) :
    Function.Bijective (fun (x : L.obj Y ⟶ L.obj Z) => L.map f ≫ x) ↔
      Function.Bijective (fun (g : RightHomotopyClass Y Z) => g.precomp f) := by
  calc
    Function.Bijective (fun (x : L.obj Y ⟶ L.obj Z) => L.map f ≫ x) ↔
        Function.Bijective ((fun (x : L.obj Y ⟶ L.obj Z) => L.map f ≫ x) ∘
          (rightHomotopyClassToHom L : RightHomotopyClass Y Z → _)) :=
      (Function.Bijective.of_comp_iff _ (bijective_rightHomotopyClassToHom L Y Z)).symm
    _ ↔ Function.Bijective ((rightHomotopyClassToHom L : RightHomotopyClass X Z → _) ∘
          (fun (g : RightHomotopyClass Y Z) => g.precomp f)) := by
      have hfun :
          (fun (x : L.obj Y ⟶ L.obj Z) => L.map f ≫ x) ∘
            (rightHomotopyClassToHom L : RightHomotopyClass Y Z → _) =
          (rightHomotopyClassToHom L : RightHomotopyClass X Z → _) ∘
            (fun (g : RightHomotopyClass Y Z) => g.precomp f) := by
        funext g
        obtain ⟨g, rfl⟩ := RightHomotopyClass.mk_surjective g
        simp [Function.comp_apply]
      rw [hfun]
    _ ↔ Function.Bijective (fun (g : RightHomotopyClass Y Z) => g.precomp f) :=
      Function.Bijective.of_comp_iff' (bijective_rightHomotopyClassToHom L X Z) _

/-- A morphism between cofibrant objects is a weak equivalence exactly when precomposition is
bijective on right-homotopy classes into every fibrant object. -/
lemma weakEquivalence_iff_bijective_rightHomotopyClass_precomp [ModelCategory C]
    {X Y : C} [IsCofibrant X] [IsCofibrant Y] (f : X ⟶ Y) :
    WeakEquivalence f ↔ ∀ (Z : C), IsFibrant Z →
      Function.Bijective (fun (g : RightHomotopyClass Y Z) => g.precomp f) := by
  constructor
  · intro hf Z hZ
    let _ : WeakEquivalence f := hf
    let _ : IsFibrant Z := hZ
    exact RightHomotopyClass.precomp_bijective_of_weakEquivalence Z f
  · intro hf
    apply (weakEquivalence_iff_isIso_map (weakEquivalences C).Q f).2
    apply isIso_of_coyoneda_map_bijective
    intro T
    let X₀ := (Localization.Construction.objEquiv (weakEquivalences C)).symm T
    have hT : (weakEquivalences C).Q.obj X₀ = T :=
      Localization.Construction.objEquiv_apply_symm_apply (weakEquivalences C) T
    rw [← hT]
    let Z := FibrantObject.HoCat.resolutionObj X₀
    let i := FibrantObject.HoCat.iResolutionObj X₀
    have hi : IsIso ((weakEquivalences C).Q.map i) := by
      apply Localization.inverts _ (weakEquivalences C)
      rw [← weakEquivalence_iff]
      infer_instance
    let _ : IsIso ((weakEquivalences C).Q.map i) := hi
    have hZ : IsFibrant Z := inferInstance
    let _ : IsFibrant Z := hZ
    have h := (bijective_localization_precomp_iff_rightHomotopyClass_precomp
      (weakEquivalences C).Q f).2 (hf Z hZ)
    change Function.Bijective
      (fun (x : (weakEquivalences C).Q.obj Y ⟶ (weakEquivalences C).Q.obj X₀) =>
        (weakEquivalences C).Q.map f ≫ x)
    constructor
    · intro x y hxy
      rw [← cancel_mono ((weakEquivalences C).Q.map i)]
      apply h.1
      simpa only [Category.assoc] using congrArg
        (fun k => k ≫ (weakEquivalences C).Q.map i) hxy
    · intro x
      obtain ⟨y, hy⟩ := h.2 (x ≫ (weakEquivalences C).Q.map i)
      refine ⟨y ≫ inv ((weakEquivalences C).Q.map i), ?_⟩
      change (weakEquivalences C).Q.map f ≫ y =
        x ≫ (weakEquivalences C).Q.map i at hy
      change (weakEquivalences C).Q.map f ≫
        (y ≫ inv ((weakEquivalences C).Q.map i)) = x
      rw [← Category.assoc, hy]
      simp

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

/-- With fixed cofibrations, a left homotopy into a fibrant object remains a left homotopy in
any other model structure, using a very good cylinder for the first structure. -/
lemma leftHomotopyRel_of_cofibrations_eq (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    {X Z : C} (hZ : letI := M₁; IsFibrant Z) {f g : X ⟶ Z}
    (h : letI := M₁; LeftHomotopyRel f g) :
    letI := M₂; LeftHomotopyRel f g := by
  have htf := trivialFibrations_eq M₁ M₂ hcof
  let _ := M₁
  let _ : IsFibrant Z := hZ
  obtain ⟨P, hP, ⟨h⟩⟩ := h.exists_very_good_cylinder
  let _ : P.IsVeryGood := hP
  have hπ₁ : trivialFibrations C P.π := by
    rw [mem_trivialFibrations_iff]
    exact ⟨inferInstance, inferInstance⟩
  have hπ₂ : (letI := M₂; trivialFibrations C P.π) := by
    rw [← htf]
    exact hπ₁
  have hwe₂ : (letI := M₂; WeakEquivalence P.π) := by
    let _ := M₂
    exact ((mem_trivialFibrations_iff P.π).1 hπ₂).2
  let Q : @Cylinder C _ M₂.categoryWithWeakEquivalences X :=
    @Cylinder.mk C _ M₂.categoryWithWeakEquivalences X
      (@Cylinder.toPrecylinder C _ M₁.categoryWithWeakEquivalences X P) hwe₂
  refine ⟨Q, ⟨{ h := h.h, h₀ := ?_, h₁ := ?_ }⟩⟩
  · exact h.h₀
  · exact h.h₁

/-- Equality of cofibration properties gives equality of the cofibrant-object predicates. -/
lemma isCofibrant_iff (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C)) (X : C) :
    (letI := M₁; IsCofibrant X) ↔ (letI := M₂; IsCofibrant X) := by
  let _ := M₁
  rw [_root_.HomotopicalAlgebra.isCofibrant_iff]
  let _ := M₂
  rw [_root_.HomotopicalAlgebra.isCofibrant_iff]
  rw [cofibration_iff, cofibration_iff, hcof]

/-- Equality of fibrant-object predicates in pointwise form. -/
lemma isFibrant_iff (M₁ M₂ : ModelCategory C)
    (hfib : (letI := M₁; fibrantObjects C) = (letI := M₂; fibrantObjects C)) (X : C) :
    (letI := M₁; IsFibrant X) ↔ (letI := M₂; IsFibrant X) := by
  change (letI := M₁; fibrantObjects C X) ↔ (letI := M₂; fibrantObjects C X)
  rw [hfib]

/-- Right homotopy into a fibrant object from a cofibrant source is independent of a model
structure with the same cofibrations and fibrant objects. -/
lemma rightHomotopyRel_iff (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    (hfib : (letI := M₁; fibrantObjects C) = (letI := M₂; fibrantObjects C))
    {X Z : C} (hX : letI := M₁; IsCofibrant X) (hZ : letI := M₁; IsFibrant Z)
    {f g : X ⟶ Z} :
    (letI := M₁; RightHomotopyRel f g) ↔ (letI := M₂; RightHomotopyRel f g) := by
  have hX₂ : (letI := M₂; IsCofibrant X) := (isCofibrant_iff M₁ M₂ hcof X).1 hX
  have hZ₂ : (letI := M₂; IsFibrant Z) := (isFibrant_iff M₁ M₂ hfib Z).1 hZ
  constructor
  · intro h
    have hl : (letI := M₁; LeftHomotopyRel f g) := by
      let _ := M₁
      let _ : IsCofibrant X := hX
      let _ : IsFibrant Z := hZ
      exact leftHomotopyRel_iff_rightHomotopyRel.2 h
    have hl₂ := leftHomotopyRel_of_cofibrations_eq M₁ M₂ hcof hZ hl
    let _ := M₂
    let _ : IsCofibrant X := hX₂
    let _ : IsFibrant Z := hZ₂
    exact leftHomotopyRel_iff_rightHomotopyRel.1 hl₂
  · intro h
    have hl : (letI := M₂; LeftHomotopyRel f g) := by
      let _ := M₂
      let _ : IsCofibrant X := hX₂
      let _ : IsFibrant Z := hZ₂
      exact leftHomotopyRel_iff_rightHomotopyRel.2 h
    have hl₁ := leftHomotopyRel_of_cofibrations_eq M₂ M₁ hcof.symm hZ₂ hl
    let _ := M₁
    let _ : IsCofibrant X := hX
    let _ : IsFibrant Z := hZ
    exact leftHomotopyRel_iff_rightHomotopyRel.1 hl₁

/-- The precomposition-bijection criterion transfers between the two homotopy-class quotients. -/
lemma bijective_precomp_iff (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    (hfib : (letI := M₁; fibrantObjects C) = (letI := M₂; fibrantObjects C))
    {X Y Z : C} (hX : letI := M₁; IsCofibrant X) (hY : letI := M₁; IsCofibrant Y)
    (hZ : letI := M₁; IsFibrant Z) (f : X ⟶ Y) :
    (letI := M₁; Function.Bijective
      (fun (g : RightHomotopyClass Y Z) => g.precomp f)) ↔
    (letI := M₂; Function.Bijective
      (fun (g : RightHomotopyClass Y Z) => g.precomp f)) := by
  have hYrel : ∀ {a b : Y ⟶ Z},
      (letI := M₁; RightHomotopyRel a b) ↔ (letI := M₂; RightHomotopyRel a b) :=
    fun {_ _} => rightHomotopyRel_iff M₁ M₂ hcof hfib hY hZ
  have hXrel : ∀ {a b : X ⟶ Z},
      (letI := M₁; RightHomotopyRel a b) ↔ (letI := M₂; RightHomotopyRel a b) :=
    fun {_ _} => rightHomotopyRel_iff M₁ M₂ hcof hfib hX hZ
  let e {A : C} (hrel : ∀ {a b : A ⟶ Z},
      (letI := M₁; RightHomotopyRel a b) ↔ (letI := M₂; RightHomotopyRel a b)) :
      (letI := M₁; RightHomotopyClass A Z) ≃ (letI := M₂; RightHomotopyClass A Z) :=
    { toFun := Quot.map id (fun _ _ h => hrel.1 h)
      invFun := Quot.map id (fun _ _ h => hrel.2 h)
      left_inv := by
        intro q
        induction q using Quot.inductionOn
        rfl
      right_inv := by
        intro q
        induction q using Quot.inductionOn
        rfl }
  let eY := e hYrel
  let eX := e hXrel
  have hfun : (eX ∘ (letI := M₁; fun (g : RightHomotopyClass Y Z) => g.precomp f)) =
      ((letI := M₂; fun (g : RightHomotopyClass Y Z) => g.precomp f) ∘ eY) := by
    funext g
    induction g using Quot.inductionOn
    rfl
  calc
    (letI := M₁; Function.Bijective
      (fun (g : RightHomotopyClass Y Z) => g.precomp f)) ↔
        Function.Bijective (eX ∘ (letI := M₁; fun (g : RightHomotopyClass Y Z) =>
          g.precomp f)) := (Function.Bijective.of_comp_iff' eX.bijective _).symm
    _ ↔ Function.Bijective (((letI := M₂; fun (g : RightHomotopyClass Y Z) =>
          g.precomp f)) ∘ eY) := by rw [hfun]
    _ ↔ (letI := M₂; Function.Bijective
      (fun (g : RightHomotopyClass Y Z) => g.precomp f)) :=
      Function.Bijective.of_comp_iff _ eY.bijective


/-- Weak equivalences between cofibrant objects are shared by the two model structures. -/
lemma weakEquivalence_of_isCofibrant (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    (hfib : (letI := M₁; fibrantObjects C) = (letI := M₂; fibrantObjects C))
    {X Y : C} (hX : letI := M₁; IsCofibrant X) (hY : letI := M₁; IsCofibrant Y)
    (f : X ⟶ Y) (hf : letI := M₁; WeakEquivalence f) :
    letI := M₂; WeakEquivalence f := by
  have hX₂ := (isCofibrant_iff M₁ M₂ hcof X).1 hX
  have hY₂ := (isCofibrant_iff M₁ M₂ hcof Y).1 hY
  let _ := M₂
  let _ : IsCofibrant X := hX₂
  let _ : IsCofibrant Y := hY₂
  apply (weakEquivalence_iff_bijective_rightHomotopyClass_precomp f).2
  intro Z hZ₂
  have hZ₁ := (isFibrant_iff M₁ M₂ hfib Z).2 hZ₂
  have hb₁ : (letI := M₁; Function.Bijective
      (fun (g : RightHomotopyClass Y Z) => g.precomp f)) := by
    let _ := M₁
    let _ : IsCofibrant X := hX
    let _ : IsCofibrant Y := hY
    exact (weakEquivalence_iff_bijective_rightHomotopyClass_precomp f).1 hf Z hZ₁
  exact (bijective_precomp_iff M₁ M₂ hcof hfib hX hY hZ₁ f).1 hb₁

/-- Every weak equivalence is shared, by reduction along a cofibrant-resolution square. -/
lemma weakEquivalence_of (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    (hfib : (letI := M₁; fibrantObjects C) = (letI := M₂; fibrantObjects C))
    {X Y : C} (f : X ⟶ Y) (hf : letI := M₁; WeakEquivalence f) :
    letI := M₂; WeakEquivalence f := by
  let _ := M₁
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
  have hf₀₂ := weakEquivalence_of_isCofibrant M₁ M₂ hcof hfib hX hY f₀ hf₀
  have htf := trivialFibrations_eq M₁ M₂ hcof
  have hpX₂ : (letI := M₂; trivialFibrations C pX) := by rw [← htf]; exact hpX₁
  have hpY₂ : (letI := M₂; trivialFibrations C pY) := by rw [← htf]; exact hpY₁
  let _ := M₂
  let _ : WeakEquivalence pX := ((mem_trivialFibrations_iff pX).1 hpX₂).2
  let _ : WeakEquivalence pY := ((mem_trivialFibrations_iff pY).1 hpY₂).2
  rw [← weakEquivalence_precomp_iff pX, ← hfac, weakEquivalence_postcomp_iff]
  exact hf₀₂

/-- Two model structures with the same cofibrations and fibrant objects have the same weak
equivalences. -/
lemma weakEquivalences_eq (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    (hfib : (letI := M₁; fibrantObjects C) = (letI := M₂; fibrantObjects C)) :
    (letI := M₁; weakEquivalences C) = (letI := M₂; weakEquivalences C) := by
  ext X Y f
  constructor
  · intro hf
    have hf₁ : (letI := M₁; WeakEquivalence f) := by
      let _ := M₁
      exact (weakEquivalence_iff f).2 hf
    have hf₂ := weakEquivalence_of M₁ M₂ hcof hfib f hf₁
    let _ := M₂
    exact (weakEquivalence_iff f).1 hf₂
  · intro hf
    have hf₂ : (letI := M₂; WeakEquivalence f) := by
      let _ := M₂
      exact (weakEquivalence_iff f).2 hf
    have hf₁ := weakEquivalence_of M₂ M₁ hcof.symm hfib.symm f hf₂
    let _ := M₁
    exact (weakEquivalence_iff f).1 hf₁

/-- Once weak equivalences and cofibrations agree, the fibration properties also agree. -/
lemma fibrations_eq (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    (hW : (letI := M₁; weakEquivalences C) = (letI := M₂; weakEquivalences C)) :
    (letI := M₁; fibrations C) = (letI := M₂; fibrations C) := by
  have htc : (letI := M₁; trivialCofibrations C) =
      (letI := M₂; trivialCofibrations C) := by
    unfold trivialCofibrations
    rw [hcof, hW]
  calc
    (letI := M₁; fibrations C) = (letI := M₁; (trivialCofibrations C).rlp) := by
      let _ := M₁
      exact (trivialCofibrations_rlp C).symm
    _ = (letI := M₂; (trivialCofibrations C).rlp) := by rw [htc]
    _ = (letI := M₂; fibrations C) := by
      let _ := M₂
      exact trivialCofibrations_rlp C

/-- Two model structures with the same cofibrations and fibrant objects coincide. -/
lemma eq_of_cofibrations_eq_of_fibrantObjects_eq (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    (hfib : (letI := M₁; fibrantObjects C) = (letI := M₂; fibrantObjects C)) :
    M₁ = M₂ := by
  have hW := weakEquivalences_eq M₁ M₂ hcof hfib
  have hF := fibrations_eq M₁ M₂ hcof hW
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


end ModelCategory

end HomotopicalAlgebra
