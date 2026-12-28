/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality

/-!
# Endomorphisms of a cover acting on derived hypercohomology

Let `P : C ⥤ D` be an exact functor between abelian categories, with an object `U` of `C` and an
isomorphism `ε : V ≅ P U`. The motivating case is the inverse image `p⁻¹` of sheaves of
`Λ`-modules along a morphism `p : Y → X`, with `U` and `V` the constant sheaves `Λ_X` and `Λ_Y`.
For a complex `M` in the derived category of `C`, the group
`ShiftedHom ((singleFunctor D 0).obj V) (P' M) n`, where `P'` is the derived functor of `P`,
is the hypercohomology `Hⁿ(Y, p⁻¹ M)`. An endomorphism `a : Y → Y` with `p ∘ a = p` gives an
exact inverse image `A = a⁻¹ : D ⥤ D` and an isomorphism `c : P ⋙ A ≅ P`.

From such a pair `(A, c)` this file builds the induced map
`P.derivedCoverAction ε A c M n : Hⁿ(Y, P' M) →+ Hⁿ(Y, P' M)`, written `a^♮` in de Jong–van der
Put, §3.6. It is the map `x ↦ x.map A'` on shifted morphisms, preceded by the comparison
`V ⟶ A V` transported from `c` through `ε`, and followed by the derived comparison
`P' ⋙ A' ≅ (P ⋙ A)' ≅ P'` induced by `c`. It is the analogue for complexes of
`CategoryTheory.Sheaf.H.coverAction`, which acts on the cohomology of abelian sheaves, and it is
linear over any ring for which `A` is linear.

The map reverses composition: for a second pair `(B, d)`, the composite pair
`(A ⋙ B, P ⋙ A ⋙ B ≅ P ⋙ B ≅ P)` acts by the action of `(B, d)` after that of `(A, c)`.
It is natural in `M` for all shifted morphisms `M ⟶ M'⟦m⟧`, so in particular it commutes with
the connecting morphisms of distinguished triangles.

## Main declarations

* `CategoryTheory.Functor.derivedCoverAction`: the map induced by `(A, c)`.
* `CategoryTheory.Functor.derivedCoverAction_comp_apply`: the composite pair acts by the
  composite map.
* `CategoryTheory.Functor.derivedCoverAction_congr`: isomorphic pairs act in the same way.
* `CategoryTheory.Functor.derivedCoverAction_id`: the identity pair acts by the identity.
* `CategoryTheory.Functor.derivedCoverAction_naturality`: naturality for shifted morphisms of the
  coefficient complex.
* `CategoryTheory.Functor.derivedCoverAction_smul`: linearity over the scalars of `A`.

## References

* A. J. de Jong and M. van der Put, *Étale cohomology of rigid analytic spaces*, Documenta Math.
  1 (1996), §3.6.
-/

public section

open CategoryTheory Limits DerivedCategory

universe w₁ w₂

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory.{w₂} D]
  (P : C ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  {U : C} {V : D} (ε : V ≅ P.obj U)

/-- The map `a^♮` on `Hⁿ(Y, P' M) = ShiftedHom V (P' M) n` induced by an exact functor
`A : D ⥤ D` and an isomorphism `c : P ⋙ A ≅ P`: the image `x.map A'` of a shifted morphism
under the derived functor of `A`, preceded by the comparison `V ⟶ A V` transported from `c`
through `ε`, and followed by the comparison `P' ⋙ A' ≅ (P ⋙ A)' ≅ P'` induced by `c`. -/
noncomputable def derivedCoverAction (A : D ⥤ D) [A.Additive] [PreservesFiniteLimits A]
    [PreservesFiniteColimits A] (c : P ⋙ A ≅ P) (M : DerivedCategory C) (n : ℤ) :
    ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n →+
      ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n where
  toFun x := (singleFunctor D 0).map (ε.hom ≫ c.inv.app U ≫ A.map ε.inv) ≫
    (A.mapDerivedCategorySingleFunctor 0).inv.app V ≫ x.map A.mapDerivedCategory ≫
      ((mapDerivedCategoryCompIso P A).hom.app M ≫
        (NatTrans.mapDerivedCategory c.hom).app M)⟦n⟧'
  map_zero' := by simp
  map_add' x y := by simp

variable (A : D ⥤ D) [A.Additive] [PreservesFiniteLimits A] [PreservesFiniteColimits A]
  (c : P ⋙ A ≅ P)

/-- `a^♮ x` is the image of `x` under the derived functor of `A`, between the two
comparisons. -/
lemma derivedCoverAction_apply (M : DerivedCategory C) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n) :
    P.derivedCoverAction ε A c M n x =
      (singleFunctor D 0).map (ε.hom ≫ c.inv.app U ≫ A.map ε.inv) ≫
        (A.mapDerivedCategorySingleFunctor 0).inv.app V ≫ x.map A.mapDerivedCategory ≫
          ((mapDerivedCategoryCompIso P A).hom.app M ≫
            (NatTrans.mapDerivedCategory c.hom).app M)⟦n⟧' :=
  (rfl)

/-- **The action reverses composition.** The composite pair `(A ⋙ B, P ⋙ A ⋙ B ≅ P)` acts by
the action of `(B, d)` after that of `(A, c)`. -/
lemma derivedCoverAction_comp_apply (B : D ⥤ D) [B.Additive] [PreservesFiniteLimits B]
    [PreservesFiniteColimits B] (d : P ⋙ B ≅ P) (M : DerivedCategory C) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n) :
    P.derivedCoverAction ε (A ⋙ B) ((associator P A B).symm ≪≫ isoWhiskerRight c B ≪≫ d) M n x =
      P.derivedCoverAction ε B d M n (P.derivedCoverAction ε A c M n x) := by
  set e := (associator P A B).symm ≪≫ isoWhiskerRight c B ≪≫ d
  have h₁ := mapDerivedCategoryCompIso_associativity P A B c.hom d.hom (𝟙 _) e.hom
    (by ext; simp [e])
  have h₂ := congr_app h₁ M
  simp only [NatTrans.mapDerivedCategory_id, Category.comp_id, NatTrans.comp_app,
    whiskerRight_app, whiskerLeft_app, associator_hom_app, Category.id_comp, Functor.map_comp,
    Category.assoc] at h₂
  have h₃ : (singleFunctor D 0).map (ε.hom ≫ e.inv.app U ≫ (A ⋙ B).map ε.inv) ≫
      ((A ⋙ B).mapDerivedCategorySingleFunctor 0).inv.app V ≫
        (mapDerivedCategoryCompIso A B).inv.app _ =
      (singleFunctor D 0).map (ε.hom ≫ d.inv.app U ≫ B.map ε.inv) ≫
        (B.mapDerivedCategorySingleFunctor 0).inv.app V ≫
          B.mapDerivedCategory.map ((singleFunctor D 0).map (ε.hom ≫ c.inv.app U ≫ A.map ε.inv) ≫
            (A.mapDerivedCategorySingleFunctor 0).inv.app V) := by
    have := (B.mapDerivedCategorySingleFunctor 0).inv.naturality (ε.hom ≫ c.inv.app U ≫ A.map ε.inv)
    dsimp at this
    rw [mapDerivedCategorySingleFunctor_inv_app_comp_mapDerivedCategoryCompIso_inv_app,
      B.mapDerivedCategory.map_comp, ← reassoc_of% this, ← Functor.map_comp_assoc]
    congr 2
    simp [e]
  rw [derivedCoverAction_apply, derivedCoverAction_apply, derivedCoverAction_apply,
    ← x.map_naturality_1 (mapDerivedCategoryCompIso A B), ShiftedHom.comp_map]
  simp only [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, ShiftedHom.map, Functor.map_comp,
    Category.assoc, commShiftIso_hom_naturality_assoc, Functor.comp_map] at h₃ ⊢
  have h₄ := congr_arg (fun f ↦ f⟦n⟧') h₂
  simp only [Functor.map_comp] at h₄
  rw [reassoc_of% h₃, h₄]

/-- **Isomorphic pairs act in the same way**: transporting `c` along an isomorphism `φ : A ≅ A'`
of exact functors does not change the action. -/
lemma derivedCoverAction_congr {A' : D ⥤ D} [A'.Additive] [PreservesFiniteLimits A']
    [PreservesFiniteColimits A'] (φ : A ≅ A') (c' : P ⋙ A' ≅ P) (M : DerivedCategory C) (n : ℤ) :
    P.derivedCoverAction ε A (isoWhiskerLeft P φ ≪≫ c') M n = P.derivedCoverAction ε A' c' M n := by
  ext x
  have h₁ : (singleFunctor D 0).map (ε.hom ≫ (isoWhiskerLeft P φ ≪≫ c').inv.app U ≫ A.map ε.inv) ≫
      (A.mapDerivedCategorySingleFunctor 0).inv.app V ≫
        (NatIso.mapDerivedCategory φ).hom.app ((singleFunctor D 0).obj V) =
      (singleFunctor D 0).map (ε.hom ≫ c'.inv.app U ≫ A'.map ε.inv) ≫
        (A'.mapDerivedCategorySingleFunctor 0).inv.app V := by
    rw [NatIso.mapDerivedCategory_hom, NatTrans.mapDerivedCategory_app_singleFunctor_obj,
      Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc]
    simp
  have h₂ := congr_app (mapDerivedCategoryCompIso_hom_comp_mapDerivedCategory_whiskerLeft P φ.hom) M
  simp only [NatTrans.comp_app, whiskerLeft_app] at h₂
  rw [derivedCoverAction_apply, derivedCoverAction_apply,
    ← x.map_naturality_2 (NatIso.mapDerivedCategory φ)]
  simp only [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, reassoc_of% h₁, ← Functor.map_comp,
    Category.assoc]
  congr 3
  simp only [Iso.trans_hom, isoWhiskerLeft_hom, NatTrans.mapDerivedCategory_comp,
    NatTrans.comp_app, reassoc_of% h₂, NatIso.mapDerivedCategory_inv, Functor.map_comp]
  rw [← Functor.map_comp_assoc, ← NatTrans.comp_app, ← NatTrans.mapDerivedCategory_comp,
    Iso.inv_hom_id, NatTrans.mapDerivedCategory_id, NatTrans.id_app, Functor.map_id,
    Category.id_comp]

/-- The identity pair acts by the identity. -/
@[simp]
lemma derivedCoverAction_id (M : DerivedCategory C) (n : ℤ) :
    P.derivedCoverAction ε (𝟭 D) (rightUnitor P) M n = AddMonoidHom.id _ := by
  ext x
  have h₁ := congr_app (mapDerivedCategoryCompIso_right_unitality (𝟙 (𝟭 D)) (rightUnitor P).hom
    (by ext; simp)) M
  simp only [NatTrans.mapDerivedCategory_id, Category.id_comp, NatTrans.comp_app, whiskerLeft_app,
    rightUnitor_hom_app] at h₁
  rw [derivedCoverAction_apply, ← x.map_naturality_2 (mapDerivedCategoryIdIso D), h₁]
  simp [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀,
    mapDerivedCategoryIdIso_hom_app_singleFunctor_obj']

/-- The action as a composite of shifted morphisms: `x.map A'` between the comparison
`V ⟶ A V` and the derived comparison `P' ⋙ A' ≅ P'`. -/
lemma derivedCoverAction_apply_eq_comp (M : DerivedCategory C) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n) :
    P.derivedCoverAction ε A c M n x =
      (ShiftedHom.mk₀ (0 : ℤ) rfl ((singleFunctor D 0).map (ε.hom ≫ c.inv.app U ≫ A.map ε.inv) ≫
        (A.mapDerivedCategorySingleFunctor 0).inv.app V)).comp
        ((x.map A.mapDerivedCategory).comp (ShiftedHom.mk₀ (0 : ℤ) rfl
          (((mapDerivedCategoryCompIso P A).hom ≫ NatTrans.mapDerivedCategory c.hom).app M))
          (zero_add n)) (add_zero n) := by
  rw [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, derivedCoverAction_apply, Category.assoc,
    NatTrans.comp_app]

/-- **Naturality in the coefficient complex.** The action commutes with composition by the image
under `P'` of any shifted morphism `f : M ⟶ M'⟦m⟧`, for instance a connecting morphism of a
distinguished triangle. -/
lemma derivedCoverAction_naturality {M M' : DerivedCategory C} {n m n' : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n)
    (f : ShiftedHom M M' m) (h : m + n = n') :
    P.derivedCoverAction ε A c M' n' (x.comp (f.map P.mapDerivedCategory) h) =
      (P.derivedCoverAction ε A c M n x).comp (f.map P.mapDerivedCategory) h := by
  rw [derivedCoverAction_apply_eq_comp, derivedCoverAction_apply_eq_comp, ShiftedHom.map_comp,
    ← ShiftedHom.comp_map, ShiftedHom.comp_assoc _ _ _ h (zero_add m) (by omega),
    f.map_naturality, ← ShiftedHom.comp_assoc _ _ _ (zero_add n) (add_zero m) (by omega),
    ShiftedHom.comp_assoc _ _ _ (add_zero n) h (by omega)]

/-- The action is linear over every ring of scalars for which `A` is linear. -/
lemma derivedCoverAction_smul {R : Type*} [Ring R] [CategoryTheory.Linear R D] [A.Linear R]
    (M : DerivedCategory C) {n : ℤ} (r : R)
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n) :
    P.derivedCoverAction ε A c M n (r • x) = r • P.derivedCoverAction ε A c M n x := by
  simp [derivedCoverAction_apply]

end CategoryTheory.Functor
