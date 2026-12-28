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

The basic construction is the pullback
`H.derivedPullback κ N n : ShiftedHom V N n →+ ShiftedHom V' (H' N) n` along an exact functor
`H : D ⥤ D'` and a comparison `κ : V' ⟶ H V`: the map `x ↦ x.map H'` on shifted morphisms,
preceded by `κ`. It is functorial in `H`, invariant under isomorphisms of functors, natural in `N`
for all shifted morphisms and in the source `V`, and linear over the scalars of `H`.

From a pair `(A, c)` this file builds the induced map
`P.derivedCoverAction ε A c M n : Hⁿ(Y, P' M) →+ Hⁿ(Y, P' M)`, written `a^♮` in de Jong–van der
Put, §3.6. It is the pullback along `A` with the comparison `V ⟶ A V` transported from `c`
through `ε`, followed by the derived comparison `P' ⋙ A' ≅ (P ⋙ A)' ≅ P'` induced by `c`, and
its laws are derived from those of the pullback. It is the analogue for complexes of
`CategoryTheory.Sheaf.H.coverAction`, which acts on the cohomology of abelian sheaves, and it is
linear over any ring for which `A` is linear.

The map reverses composition: for a second pair `(B, d)`, the composite pair
`(A ⋙ B, P ⋙ A ⋙ B ≅ P ⋙ B ≅ P)` acts by the action of `(B, d)` after that of `(A, c)`.
It is natural in `M` for all shifted morphisms `M ⟶ M'⟦m⟧`, so in particular it commutes with
the connecting morphisms of distinguished triangles. It commutes with precomposition by the
endomorphisms of `V` coming from endomorphisms of `U`; for `V = Λ_Y` these are the right
multiplications of `Λ`, so this is its compatibility with the coefficients for every ring `Λ`.

## Main declarations

* `CategoryTheory.Functor.derivedPullback`: the pullback of shifted morphisms along an exact
  functor, with `CategoryTheory.Functor.derivedPullback_comp_apply`,
  `CategoryTheory.Functor.derivedPullback_congr`, `CategoryTheory.Functor.derivedPullback_id`,
  `CategoryTheory.Functor.derivedPullback_naturality`,
  `CategoryTheory.Functor.derivedPullback_singleFunctor_map_comp` and
  `CategoryTheory.Functor.derivedPullback_smul`.
* `CategoryTheory.Functor.derivedCoverAction`: the map induced by `(A, c)`.
* `CategoryTheory.Functor.derivedCoverAction_comp_apply`: the composite pair acts by the
  composite map.
* `CategoryTheory.Functor.derivedCoverAction_congr`: isomorphic pairs act in the same way.
* `CategoryTheory.Functor.derivedCoverAction_id`: the identity pair acts by the identity.
* `CategoryTheory.Functor.derivedCoverAction_naturality`: naturality for shifted morphisms of the
  coefficient complex.
* `CategoryTheory.Functor.derivedCoverAction_singleFunctor_map_comp`: compatibility with the
  endomorphisms of the coefficient object.
* `CategoryTheory.Functor.derivedCoverAction_smul`: linearity over the scalars of `A`.

## References

* A. J. de Jong and M. van der Put, *Étale cohomology of rigid analytic spaces*, Documenta Math.
  1 (1996), §3.6.
-/

public section

open CategoryTheory Limits DerivedCategory

universe w₁ w₂ w₃ w₄

namespace CategoryTheory.Functor

section Pullback

variable {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory.{w₂} D]
  {D' : Type*} [Category* D'] [Abelian D'] [HasDerivedCategory.{w₃} D']
  (H : D ⥤ D') [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  {V : D} {V' : D'} (κ : V' ⟶ H.obj V)

/-- The pullback `Hⁿ(V, N) →+ Hⁿ(V', H' N)` of shifted morphisms along an exact functor
`H : D ⥤ D'` and a comparison `κ : V' ⟶ H V`, where `H'` is the derived functor of `H` and
`Hⁿ(V, N) = ShiftedHom V N n`: the image `x.map H'`, preceded by `κ` and the identification
of `H'` on objects in degree `0` with `H`. -/
noncomputable def derivedPullback (N : DerivedCategory D) (n : ℤ) :
    ShiftedHom ((singleFunctor D 0).obj V) N n →+
      ShiftedHom ((singleFunctor D' 0).obj V') (H.mapDerivedCategory.obj N) n where
  toFun x := (singleFunctor D' 0).map κ ≫ (H.mapDerivedCategorySingleFunctor 0).inv.app V ≫
    x.map H.mapDerivedCategory
  map_zero' := by simp
  map_add' x y := by simp

/-- The pullback of `x` is `x.map H'`, preceded by `κ` and the identification of `H'` on
objects in degree `0`. -/
lemma derivedPullback_apply (N : DerivedCategory D) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) N n) :
    H.derivedPullback κ N n x = (singleFunctor D' 0).map κ ≫
      (H.mapDerivedCategorySingleFunctor 0).inv.app V ≫ x.map H.mapDerivedCategory :=
  (rfl)

/-- **The pullback is functorial.** Pulling back along `H ⋙ K` with the comparison
`κ₂ ≫ K κ₁` is pulling back along `H` and then along `K`, up to the comparison
`H' ⋙ K' ≅ (H ⋙ K)'` of derived functors. -/
lemma derivedPullback_comp_apply {D'' : Type*} [Category* D''] [Abelian D'']
    [HasDerivedCategory.{w₄} D''] (K : D' ⥤ D'') [K.Additive] [PreservesFiniteLimits K]
    [PreservesFiniteColimits K] {V'' : D''} (κ₂ : V'' ⟶ K.obj V') (N : DerivedCategory D)
    {n : ℤ} (x : ShiftedHom ((singleFunctor D 0).obj V) N n) :
    (H ⋙ K).derivedPullback (κ₂ ≫ K.map κ) N n x =
      K.derivedPullback κ₂ (H.mapDerivedCategory.obj N) n (H.derivedPullback κ N n x) ≫
        ((mapDerivedCategoryCompIso H K).hom.app N)⟦n⟧' := by
  have h : (singleFunctor D'' 0).map (κ₂ ≫ K.map κ) ≫
      ((H ⋙ K).mapDerivedCategorySingleFunctor 0).inv.app V ≫
        (mapDerivedCategoryCompIso H K).inv.app _ =
      (singleFunctor D'' 0).map κ₂ ≫ (K.mapDerivedCategorySingleFunctor 0).inv.app V' ≫
        K.mapDerivedCategory.map ((singleFunctor D' 0).map κ ≫
          (H.mapDerivedCategorySingleFunctor 0).inv.app V) := by
    have := (K.mapDerivedCategorySingleFunctor 0).inv.naturality κ
    dsimp at this
    rw [mapDerivedCategorySingleFunctor_inv_app_comp_mapDerivedCategoryCompIso_inv_app,
      K.mapDerivedCategory.map_comp, ← reassoc_of% this, Functor.map_comp_assoc]
  rw [derivedPullback_apply, derivedPullback_apply, derivedPullback_apply,
    ← x.map_naturality_1 (mapDerivedCategoryCompIso H K), ShiftedHom.comp_map]
  simp only [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, ShiftedHom.map, Functor.map_comp,
    Category.assoc] at h ⊢
  rw [reassoc_of% h]

/-- **Isomorphic functors pull back in the same way**, up to the isomorphism of derived functors
induced by `φ : H ≅ H'`. -/
lemma derivedPullback_congr {H' : D ⥤ D'} [H'.Additive] [PreservesFiniteLimits H']
    [PreservesFiniteColimits H'] (φ : H ≅ H') (N : DerivedCategory D) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) N n) :
    H'.derivedPullback (κ ≫ φ.hom.app V) N n x =
      H.derivedPullback κ N n x ≫ ((NatIso.mapDerivedCategory φ).hom.app N)⟦n⟧' := by
  have h : (singleFunctor D' 0).map (κ ≫ φ.hom.app V) ≫
      (H'.mapDerivedCategorySingleFunctor 0).inv.app V ≫
        (NatIso.mapDerivedCategory φ).inv.app ((singleFunctor D 0).obj V) =
      (singleFunctor D' 0).map κ ≫ (H.mapDerivedCategorySingleFunctor 0).inv.app V := by
    rw [NatIso.mapDerivedCategory_inv, NatTrans.mapDerivedCategory_app_singleFunctor_obj,
      Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc]
    simp
  rw [derivedPullback_apply, derivedPullback_apply,
    ← x.map_naturality_1 (NatIso.mapDerivedCategory φ)]
  simp only [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, Category.assoc, reassoc_of% h]

/-- Pulling back along the identity functor with the identity comparison is the identity, up to
the identification `(𝟭 D)' ≅ 𝟭` of the derived functor of the identity. -/
lemma derivedPullback_id (N : DerivedCategory D) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) N n) :
    (𝟭 D).derivedPullback (𝟙 V) N n x = x ≫ ((mapDerivedCategoryIdIso D).inv.app N)⟦n⟧' := by
  rw [derivedPullback_apply, ← x.map_naturality_2 (mapDerivedCategoryIdIso D)]
  simp [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀,
    mapDerivedCategoryIdIso_hom_app_singleFunctor_obj']

/-- **Naturality in the coefficient complex.** The pullback commutes with composition by any
shifted morphism `f : N ⟶ N'⟦m⟧` and its image under `H'`. -/
lemma derivedPullback_naturality {N N' : DerivedCategory D} {n m n' : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) N n) (f : ShiftedHom N N' m) (h : m + n = n') :
    H.derivedPullback κ N' n' (x.comp f h) =
      (H.derivedPullback κ N n x).comp (f.map H.mapDerivedCategory) h := by
  rw [derivedPullback_apply, derivedPullback_apply, ShiftedHom.map_comp]
  simp [ShiftedHom.comp]

/-- **Naturality in the source.** For `g : V₁ ⟶ V` and `g' : V₁' ⟶ V'` intertwining the
comparisons, `κ₁ ≫ H g = g' ≫ κ`, pulling back `g ≫ x` with `κ₁` is `g' ≫` the pullback of `x`
with `κ`, where `g` and `g'` are placed in degree `0`. -/
lemma derivedPullback_singleFunctor_map_comp {V₁ : D} {V₁' : D'} (κ₁ : V₁' ⟶ H.obj V₁)
    (g : V₁ ⟶ V) (g' : V₁' ⟶ V') (hg : κ₁ ≫ H.map g = g' ≫ κ) (N : DerivedCategory D) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) N n) :
    H.derivedPullback κ₁ N n ((singleFunctor D 0).map g ≫ x) =
      (singleFunctor D' 0).map g' ≫ H.derivedPullback κ N n x := by
  have h := (H.mapDerivedCategorySingleFunctor 0).inv.naturality g
  dsimp at h
  rw [derivedPullback_apply, derivedPullback_apply]
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc, ← reassoc_of% h]
  rw [← Functor.map_comp_assoc, hg, Functor.map_comp_assoc]

/-- The pullback is linear over every ring of scalars for which `H` is linear. -/
@[simp]
lemma derivedPullback_smul {R : Type*} [Ring R] [CategoryTheory.Linear R D]
    [CategoryTheory.Linear R D'] [H.Linear R] (N : DerivedCategory D) {n : ℤ} (r : R)
    (x : ShiftedHom ((singleFunctor D 0).obj V) N n) :
    H.derivedPullback κ N n (r • x) = r • H.derivedPullback κ N n x := by
  simp [derivedPullback_apply]

end Pullback

section Action

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory.{w₂} D]
  (P : C ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  {U : C} {V : D} (ε : V ≅ P.obj U)

/-- The map `a^♮` on `Hⁿ(Y, P' M) = ShiftedHom V (P' M) n` induced by an exact functor
`A : D ⥤ D` and an isomorphism `c : P ⋙ A ≅ P`: the pullback along `A`, with the comparison
`V ⟶ A V` transported from `c` through `ε`, followed by the comparison
`P' ⋙ A' ≅ (P ⋙ A)' ≅ P'` induced by `c`. -/
noncomputable def derivedCoverAction (A : D ⥤ D) [A.Additive] [PreservesFiniteLimits A]
    [PreservesFiniteColimits A] (c : P ⋙ A ≅ P) (M : DerivedCategory C) (n : ℤ) :
    ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n →+
      ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n where
  toFun x :=
    A.derivedPullback (ε.hom ≫ c.inv.app U ≫ A.map ε.inv) (P.mapDerivedCategory.obj M) n x ≫
      ((mapDerivedCategoryCompIso P A).hom.app M ≫ (NatTrans.mapDerivedCategory c.hom).app M)⟦n⟧'
  map_zero' := by simp
  map_add' x y := by simp

variable (A : D ⥤ D) [A.Additive] [PreservesFiniteLimits A] [PreservesFiniteColimits A]
  (c : P ⋙ A ≅ P)

/-- `a^♮ x` is the pullback of `x` along `A`, followed by the comparison `P' ⋙ A' ≅ P'`. -/
lemma derivedCoverAction_apply (M : DerivedCategory C) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n) :
    P.derivedCoverAction ε A c M n x =
      A.derivedPullback (ε.hom ≫ c.inv.app U ≫ A.map ε.inv) (P.mapDerivedCategory.obj M) n x ≫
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
  have hκ : ε.hom ≫ e.inv.app U ≫ (A ⋙ B).map ε.inv =
      (ε.hom ≫ d.inv.app U ≫ B.map ε.inv) ≫ B.map (ε.hom ≫ c.inv.app U ≫ A.map ε.inv) := by
    simp [e]
  have h := congr_app (mapDerivedCategoryCompIso_associativity P A B c.hom d.hom (𝟙 _) e.hom
    (by ext; simp [e])) M
  simp only [NatTrans.mapDerivedCategory_id, Category.comp_id, NatTrans.comp_app,
    whiskerRight_app, whiskerLeft_app, associator_hom_app, Category.id_comp] at h
  rw [derivedCoverAction_apply, derivedCoverAction_apply, derivedCoverAction_apply, hκ,
    derivedPullback_comp_apply, ← ShiftedHom.comp_mk₀ (A.derivedPullback _ _ n x) 0 rfl,
    derivedPullback_naturality,
    ShiftedHom.map_mk₀, ShiftedHom.comp_mk₀]
  simp only [Category.assoc, ← Functor.map_comp, h]

/-- **Isomorphic pairs act in the same way**: transporting `c` along an isomorphism `φ : A ≅ A'`
of exact functors does not change the action. -/
lemma derivedCoverAction_congr {A' : D ⥤ D} [A'.Additive] [PreservesFiniteLimits A']
    [PreservesFiniteColimits A'] (φ : A ≅ A') (c' : P ⋙ A' ≅ P) (M : DerivedCategory C) (n : ℤ) :
    P.derivedCoverAction ε A (isoWhiskerLeft P φ ≪≫ c') M n = P.derivedCoverAction ε A' c' M n := by
  ext x
  have hκ : (ε.hom ≫ (isoWhiskerLeft P φ ≪≫ c').inv.app U ≫ A.map ε.inv) ≫ φ.hom.app V =
      ε.hom ≫ c'.inv.app U ≫ A'.map ε.inv := by
    simp
  have h := congr_app (mapDerivedCategoryCompIso_hom_comp_mapDerivedCategory_whiskerLeft P φ.hom) M
  simp only [NatTrans.comp_app, whiskerLeft_app] at h
  rw [derivedCoverAction_apply, derivedCoverAction_apply, ← hκ, derivedPullback_congr]
  simp only [Iso.trans_hom, isoWhiskerLeft_hom, NatTrans.mapDerivedCategory_comp,
    NatTrans.comp_app, NatIso.mapDerivedCategory_hom, reassoc_of% h, Functor.map_comp,
    Category.assoc]

/-- The identity pair acts by the identity. -/
@[simp]
lemma derivedCoverAction_id (M : DerivedCategory C) (n : ℤ) :
    P.derivedCoverAction ε (𝟭 D) (rightUnitor P) M n = AddMonoidHom.id _ := by
  ext x
  have h := congr_app (mapDerivedCategoryCompIso_right_unitality (𝟙 (𝟭 D)) (rightUnitor P).hom
    (by ext; simp)) M
  simp only [NatTrans.mapDerivedCategory_id, Category.id_comp, NatTrans.comp_app, whiskerLeft_app,
    rightUnitor_hom_app] at h
  have hκ : ε.hom ≫ (rightUnitor P).inv.app U ≫ (𝟭 D).map ε.inv = 𝟙 V := by
    simp
  rw [derivedCoverAction_apply, hκ, derivedPullback_id, h]
  simp

/-- The action as a composite of shifted morphisms: the pullback along `A`, followed by the
derived comparison `P' ⋙ A' ≅ P'`. -/
lemma derivedCoverAction_apply_eq_comp (M : DerivedCategory C) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n) :
    P.derivedCoverAction ε A c M n x =
      (A.derivedPullback (ε.hom ≫ c.inv.app U ≫ A.map ε.inv) (P.mapDerivedCategory.obj M) n
        x).comp (ShiftedHom.mk₀ (0 : ℤ) rfl
          (((mapDerivedCategoryCompIso P A).hom ≫ NatTrans.mapDerivedCategory c.hom).app M))
          (zero_add n) := by
  rw [ShiftedHom.comp_mk₀, derivedCoverAction_apply, NatTrans.comp_app]

/-- **Naturality in the coefficient complex.** The action commutes with composition by the image
under `P'` of any shifted morphism `f : M ⟶ M'⟦m⟧`, for instance a connecting morphism of a
distinguished triangle. -/
lemma derivedCoverAction_naturality {M M' : DerivedCategory C} {n m n' : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n)
    (f : ShiftedHom M M' m) (h : m + n = n') :
    P.derivedCoverAction ε A c M' n' (x.comp (f.map P.mapDerivedCategory) h) =
      (P.derivedCoverAction ε A c M n x).comp (f.map P.mapDerivedCategory) h := by
  rw [derivedCoverAction_apply_eq_comp, derivedCoverAction_apply_eq_comp,
    derivedPullback_naturality, ← ShiftedHom.comp_map,
    ShiftedHom.comp_assoc _ _ _ h (zero_add m) (by omega), f.map_naturality,
    ← ShiftedHom.comp_assoc _ _ _ (zero_add n) (add_zero m) (by omega)]

/-- **Compatibility with endomorphisms of the coefficient object.** For an endomorphism `g` of
`U`, the action commutes with precomposition by the endomorphism `ε ≫ P g ≫ ε⁻¹` of `V`, placed
in degree `0`. For `V = Λ_Y`, this is the compatibility with the endomorphisms of the constant
sheaf, the right multiplications of `Λ`, for every ring `Λ`. -/
lemma derivedCoverAction_singleFunctor_map_comp (g : U ⟶ U) (M : DerivedCategory C) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n) :
    P.derivedCoverAction ε A c M n ((singleFunctor D 0).map (ε.hom ≫ P.map g ≫ ε.inv) ≫ x) =
      (singleFunctor D 0).map (ε.hom ≫ P.map g ≫ ε.inv) ≫ P.derivedCoverAction ε A c M n x := by
  have hc := c.inv.naturality g
  dsimp at hc
  rw [derivedCoverAction_apply, derivedCoverAction_apply,
    derivedPullback_singleFunctor_map_comp A (ε.hom ≫ c.inv.app U ≫ A.map ε.inv)
      (ε.hom ≫ c.inv.app U ≫ A.map ε.inv) (ε.hom ≫ P.map g ≫ ε.inv) (ε.hom ≫ P.map g ≫ ε.inv)
      (by simp [reassoc_of% hc]), Category.assoc]

/-- The action is linear over every ring of scalars for which `A` is linear. -/
@[simp]
lemma derivedCoverAction_smul {R : Type*} [Ring R] [CategoryTheory.Linear R D] [A.Linear R]
    (M : DerivedCategory C) {n : ℤ} (r : R)
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n) :
    P.derivedCoverAction ε A c M n (r • x) = r • P.derivedCoverAction ε A c M n x := by
  simp [derivedCoverAction_apply]

end Action

end CategoryTheory.Functor
