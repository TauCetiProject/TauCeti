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

* `ModelCategory.weakEquivalences_le_of_cofibrations_ge_of_fibrantObjects_ge`: fewer cofibrations
  and fewer fibrant objects mean more weak equivalences.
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

/-- Let every cofibration of `M₂` be a cofibration of `M₁`, and let every fibrant object of `M₂` be
fibrant in `M₁`. Then a trivial cofibration of `M₁` is a weak equivalence of `M₂`. -/
private lemma weakEquivalence_of_cofibrations_ge_of_fibrantObjects_ge_of_trivialCofibrations
    (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₂; cofibrations C) ≤ (letI := M₁; cofibrations C))
    (hfib : (letI := M₂; fibrantObjects C) ≤ (letI := M₁; fibrantObjects C))
    {A B : C} (i : A ⟶ B) (hi : letI := M₁; trivialCofibrations C i) :
    letI := M₂; WeakEquivalence i := by
  -- Maps from `A` to a fibrant object `Z` of `M₂` extend along `i`, uniquely up to homotopy.
  have hpre {Z : C} (hZ : letI := M₂; IsFibrant Z) :
      letI := M₁; Function.Bijective (fun g : RightHomotopyClass B Z ↦ g.precomp i) := by
    let _ := M₁
    let _ : IsFibrant Z := hfib Z hZ
    let _ : Cofibration i := ((mem_trivialCofibrations_iff i).1 hi).1
    let _ : WeakEquivalence i := ((mem_trivialCofibrations_iff i).1 hi).2
    exact RightHomotopyClass.precomp_bijective_of_cofibration_of_weakEquivalence Z i
  have hext {Z : C} (hZ : letI := M₂; IsFibrant Z) (u : A ⟶ Z) : ∃ r : B ⟶ Z, i ≫ r = u := by
    let _ := M₁
    let _ : IsFibrant Z := hfib Z hZ
    let _ : Cofibration i := ((mem_trivialCofibrations_iff i).1 hi).1
    let _ : WeakEquivalence i := ((mem_trivialCofibrations_iff i).1 hi).2
    have sq : CommSq u i (terminal.from Z) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_left⟩
  have huniq {Z : C} (hZ : letI := M₂; IsFibrant Z) {g g' : B ⟶ Z} (h : i ≫ g = i ≫ g') :
      letI := M₂; RightHomotopyRel g g' := by
    refine rightHomotopyRel_of_cofibrations_ge M₁ M₂ hcof (hfib Z hZ) ?_
    let _ := M₁
    let _ : IsFibrant Z := hfib Z hZ
    exact (RightHomotopyClass.mk_eq_mk_iff g g').1 ((hpre hZ).1 (by simp [h]))
  let _ := M₂
  -- `r` extends the fibrant replacement `A ⟶ A'`, and `r ≫ s` is homotopic to that of `B`. So a
  -- localization `L` inverts `i ≫ r` and `r ≫ s`, hence `r` and `i`.
  let L := (weakEquivalences C).Q
  let s := FibrantObject.HoCat.resolutionMap i
  obtain ⟨r, hr⟩ := hext (Z := FibrantObject.HoCat.resolutionObj A) inferInstance
    (FibrantObject.HoCat.iResolutionObj A)
  have hrs : RightHomotopyRel (r ≫ s) (FibrantObject.HoCat.iResolutionObj B) :=
    huniq inferInstance <| by
      rw [reassoc_of% hr]
      exact FibrantObject.HoCat.resolutionMap_fac i
  have hL {X Y : C} (w : X ⟶ Y) [WeakEquivalence w] : IsIso (L.map w) :=
    Localization.inverts L (weakEquivalences C) w (mem_weakEquivalences w)
  have hir : IsIso (L.map i ≫ L.map r) := by
    rw [← L.map_comp, hr]
    exact hL _
  have hrs' : IsIso (L.map r ≫ L.map s) := by
    rw [← L.map_comp, (RightHomotopyRel.factorsThroughLocalization C hrs).map_eq L]
    exact hL _
  have : Mono (L.map r) := mono_of_mono (L.map r) (L.map s)
  have : IsSplitEpi (L.map r) :=
    .mk' ⟨inv (L.map i ≫ L.map r) ≫ L.map i, by rw [Category.assoc, IsIso.inv_hom_id]⟩
  have : IsIso (L.map r) := isIso_of_mono_of_isSplitEpi _
  exact (weakEquivalence_iff_isIso_map L i).2 (IsIso.of_isIso_comp_right _ (L.map r))

/-- If every cofibration of `M₂` is a cofibration of `M₁` and every fibrant object of `M₂` is
fibrant in `M₁`, then every weak equivalence of `M₁` is a weak equivalence of `M₂`. -/
lemma weakEquivalences_le_of_cofibrations_ge_of_fibrantObjects_ge (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₂; cofibrations C) ≤ (letI := M₁; cofibrations C))
    (hfib : (letI := M₂; fibrantObjects C) ≤ (letI := M₁; fibrantObjects C)) :
    (letI := M₁; weakEquivalences C) ≤ (letI := M₂; weakEquivalences C) := by
  intro X Y f hf
  -- Factor `f` in `M₁` as a trivial cofibration followed by a trivial fibration.
  obtain ⟨Z, i, p, hi, hp, rfl⟩ : ∃ (Z : C) (i : X ⟶ Z) (p : Z ⟶ Y),
      (letI := M₁; trivialCofibrations C i) ∧ (letI := M₁; trivialFibrations C p) ∧ i ≫ p = f := by
    let _ := M₁
    let h := factorizationData (trivialCofibrations C) (fibrations C) f
    have hi : WeakEquivalence h.i := ((mem_trivialCofibrations_iff h.i).1 h.hi).2
    have hfac : WeakEquivalence (h.i ≫ h.p) := by rwa [h.fac, weakEquivalence_iff]
    have hp : WeakEquivalence h.p := (weakEquivalence_precomp_iff h.i h.p).1 hfac
    exact ⟨h.Z, h.i, h.p, h.hi, (mem_trivialFibrations_iff h.p).2 ⟨(fibration_iff _).2 h.hp, hp⟩,
      h.fac⟩
  have hi₂ := weakEquivalence_of_cofibrations_ge_of_fibrantObjects_ge_of_trivialCofibrations
    M₁ M₂ hcof hfib i hi
  have hp₂ := trivialFibrations_le_of_cofibrations_ge M₁ M₂ hcof p hp
  let _ := M₂
  let _ : WeakEquivalence i := hi₂
  let _ : WeakEquivalence p := ((mem_trivialFibrations_iff p).1 hp₂).2
  exact mem_weakEquivalences (i ≫ p)

/-- Two model structures with the same cofibrations and fibrant objects have the same weak
equivalences. -/
lemma weakEquivalences_eq (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    (hfib : (letI := M₁; fibrantObjects C) = (letI := M₂; fibrantObjects C)) :
    (letI := M₁; weakEquivalences C) = (letI := M₂; weakEquivalences C) :=
  le_antisymm
    (weakEquivalences_le_of_cofibrations_ge_of_fibrantObjects_ge M₁ M₂ hcof.ge hfib.ge)
    (weakEquivalences_le_of_cofibrations_ge_of_fibrantObjects_ge M₂ M₁ hcof.le hfib.le)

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
