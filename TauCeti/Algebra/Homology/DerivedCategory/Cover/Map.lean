/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.MapShiftedHomSingle

/-!
# Morphisms of covers acting on derived hypercohomology

Let `P : C ⥤ D` and `Q : C ⥤ D'` be exact functors between abelian categories, with an object `U`
of `C` and isomorphisms `ε : V ≅ P U` and `εQ : V' ≅ Q U`. The motivating case is a commutative
square `p ∘ h = g ∘ p'` of morphisms of schemes, with `p : Y → X`, `p' : Y' → X'`, `g : X' → X`
and `h : Y' → Y`: then `P = p⁻¹` and `Q = g⁻¹ ⋙ p'⁻¹` are inverse images of sheaves of
`Λ`-modules, `U`, `V` and `V'` are the constant sheaves `Λ_X`, `Λ_Y` and `Λ_{Y'}`, and `h` gives an
exact inverse image `Hf = h⁻¹ : D ⥤ D'` with an isomorphism `e : P ⋙ Hf ≅ Q`.

From such a pair `(Hf, e)` this file builds the induced map
`P.derivedCoverMap ε Q εQ Hf e M n : Hⁿ(Y, P' M) →+ Hⁿ(Y', Q' M)` on the groups
`Hⁿ(Y, P' M) = ShiftedHom ((singleFunctor D 0).obj V) (P' M) n`, where `P'` and `Q'` are the
derived functors. This is the map written `h^♯` in de Jong–van der Put, §3.6: the pullback
`CategoryTheory.Functor.mapShiftedHomSingle` along `Hf`, with the comparison `V' ⟶ Hf V`
transported from `e`, followed by the derived comparison `P' ⋙ Hf' ≅ (P ⋙ Hf)' ≅ Q'` induced by
`e`. The case `Q = P` is the action of an endomorphism of a cover, in
`TauCeti.Algebra.Homology.DerivedCategory.Cover.Action`. The map is the analogue for complexes of
`CategoryTheory.Sheaf.H.coverMap`, which acts on the cohomology of abelian sheaves. No fibre
product is assumed: only the exactness of the functors and the isomorphism `e` are used.

When the target is a composite `Q = G ⋙ K`, as for a square of schemes with `G = g⁻¹` and
`K = p'⁻¹`, the derived functor `(G ⋙ K)'` is identified with `K' ∘ G'` by
`CategoryTheory.Functor.mapDerivedCategoryCompIso`;
`CategoryTheory.Functor.derivedCoverMap_comp_mapDerivedCategoryCompIso_inv` compares the map of a
square at `G' M` with the map at `M` of the square precomposed with `G`.

## Main declarations

* `CategoryTheory.Functor.derivedCoverMap`: the map induced by a square `(Hf, e)`.
* `CategoryTheory.Functor.derivedCoverMap_id`: the identity square acts by the identity.
* `CategoryTheory.Functor.derivedCoverMap_comp_apply`: pasting two squares gives the composite
  map, `(h ∘ h')^♯ = h'^♯ ∘ h^♯`.
* `CategoryTheory.Functor.derivedCoverMap_paste`: the same for squares whose targets are composite
  covers `G ⋙ P'` and `G' ⋙ P''`.
* `CategoryTheory.Functor.derivedCoverMap_congr`: isomorphic top functors give the same map.
* `CategoryTheory.Functor.derivedCoverMap_congr_target`: changing `Q` along an isomorphism.
* `CategoryTheory.Functor.derivedCoverMap_naturality`: naturality for shifted morphisms of the
  coefficient complex, in particular for connecting morphisms of distinguished triangles.
* `CategoryTheory.Functor.derivedCoverMap_singleFunctor_map_comp`: compatibility with morphisms of
  the coefficient object.
* `CategoryTheory.Functor.derivedCoverMap_smul`: linearity over the scalars of `Hf`.
* `CategoryTheory.Functor.derivedCoverMap_comp_mapDerivedCategoryCompIso_inv`: the map at `G' M`
  is the map at `M` of the square precomposed with `G`.

## References

* A. J. de Jong and M. van der Put, *Étale cohomology of rigid analytic spaces*, Documenta Math.
  1 (1996), §3.6.
-/

public section

open CategoryTheory Limits DerivedCategory

universe w₁ w₂ w₃ w₄ w₅ w₆

namespace CategoryTheory.Functor

section Map

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory.{w₂} D]
  {D' : Type*} [Category* D'] [Abelian D'] [HasDerivedCategory.{w₃} D']
  (P : C ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  {U : C} {V : D} (ε : V ≅ P.obj U)
  (Q : C ⥤ D') [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
  {V' : D'} (εQ : V' ≅ Q.obj U)

/-- The map `h^♯ : Hⁿ(Y, P' M) →+ Hⁿ(Y', Q' M)` induced by an exact functor `Hf : D ⥤ D'` and an
isomorphism `e : P ⋙ Hf ≅ Q`, where `Hⁿ(Y, P' M) = ShiftedHom V (P' M) n`: the pullback along
`Hf`, with the comparison `V' ⟶ Hf V` transported from `e` through `ε` and `εQ`, followed by the
comparison `P' ⋙ Hf' ≅ (P ⋙ Hf)' ≅ Q'` induced by `e`. -/
noncomputable def derivedCoverMap (Hf : D ⥤ D') [Hf.Additive] [PreservesFiniteLimits Hf]
    [PreservesFiniteColimits Hf] (e : P ⋙ Hf ≅ Q) (M : DerivedCategory C) (n : ℤ) :
    ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n →+
      ShiftedHom ((singleFunctor D' 0).obj V') (Q.mapDerivedCategory.obj M) n where
  toFun x :=
    Hf.mapShiftedHomSingle (εQ.hom ≫ e.inv.app U ≫ Hf.map ε.inv) (P.mapDerivedCategory.obj M) n
        x ≫
      ((mapDerivedCategoryCompIso P Hf).hom.app M ≫ (NatTrans.mapDerivedCategory e.hom).app M)⟦n⟧'
  map_zero' := by simp
  map_add' x y := by simp

variable (Hf : D ⥤ D') [Hf.Additive] [PreservesFiniteLimits Hf] [PreservesFiniteColimits Hf]
  (e : P ⋙ Hf ≅ Q)

/-- `h^♯ x` is the pullback of `x` along `Hf`, followed by the comparison `P' ⋙ Hf' ≅ Q'`. -/
lemma derivedCoverMap_apply (M : DerivedCategory C) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n) :
    P.derivedCoverMap ε Q εQ Hf e M n x =
      Hf.mapShiftedHomSingle (εQ.hom ≫ e.inv.app U ≫ Hf.map ε.inv) (P.mapDerivedCategory.obj M) n
          x ≫
        ((mapDerivedCategoryCompIso P Hf).hom.app M ≫
          (NatTrans.mapDerivedCategory e.hom).app M)⟦n⟧' :=
  (rfl)

/-- The map as a composite of shifted morphisms: the pullback along `Hf`, followed by the
derived comparison `P' ⋙ Hf' ≅ Q'`. -/
lemma derivedCoverMap_apply_eq_comp (M : DerivedCategory C) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n) :
    P.derivedCoverMap ε Q εQ Hf e M n x =
      (Hf.mapShiftedHomSingle (εQ.hom ≫ e.inv.app U ≫ Hf.map ε.inv) (P.mapDerivedCategory.obj M)
        n x).comp (ShiftedHom.mk₀ (0 : ℤ) rfl
          (((mapDerivedCategoryCompIso P Hf).hom ≫ NatTrans.mapDerivedCategory e.hom).app M))
          (zero_add n) := by
  rw [ShiftedHom.comp_mk₀, derivedCoverMap_apply, NatTrans.comp_app]

/-- **Isomorphic top functors give the same map**: transporting `e` along an isomorphism
`φ : Hf ≅ Hf₂` of exact functors does not change the map. -/
lemma derivedCoverMap_congr {Hf₂ : D ⥤ D'} [Hf₂.Additive] [PreservesFiniteLimits Hf₂]
    [PreservesFiniteColimits Hf₂] (φ : Hf ≅ Hf₂) (e₂ : P ⋙ Hf₂ ≅ Q) (M : DerivedCategory C)
    (n : ℤ) :
    P.derivedCoverMap ε Q εQ Hf (isoWhiskerLeft P φ ≪≫ e₂) M n =
      P.derivedCoverMap ε Q εQ Hf₂ e₂ M n := by
  ext x
  have hκ : (εQ.hom ≫ (isoWhiskerLeft P φ ≪≫ e₂).inv.app U ≫ Hf.map ε.inv) ≫ φ.hom.app V =
      εQ.hom ≫ e₂.inv.app U ≫ Hf₂.map ε.inv := by
    simp
  have h := congr_app (mapDerivedCategoryCompIso_hom_naturality_right P φ.hom) M
  simp only [NatTrans.comp_app, whiskerLeft_app] at h
  rw [derivedCoverMap_apply, derivedCoverMap_apply, ← hκ, mapShiftedHomSingle_congr]
  simp only [Iso.trans_hom, isoWhiskerLeft_hom, NatTrans.mapDerivedCategory_comp,
    NatTrans.comp_app, NatIso.mapDerivedCategory_hom, reassoc_of% h, Functor.map_comp,
    Category.assoc]

/-- **Changing the target cover along an isomorphism**: transporting `e` and `εQ` along an
isomorphism `ψ : Q ≅ Q₂` of exact functors changes the map by the derived comparison `Q' ≅ Q₂'`
induced by `ψ`. -/
lemma derivedCoverMap_congr_target {Q₂ : C ⥤ D'} [Q₂.Additive] [PreservesFiniteLimits Q₂]
    [PreservesFiniteColimits Q₂] (ψ : Q ≅ Q₂) (M : DerivedCategory C) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n) :
    P.derivedCoverMap ε Q₂ (εQ ≪≫ ψ.app U) Hf (e ≪≫ ψ) M n x =
      P.derivedCoverMap ε Q εQ Hf e M n x ≫ ((NatTrans.mapDerivedCategory ψ.hom).app M)⟦n⟧' := by
  have hκ : (εQ ≪≫ ψ.app U).hom ≫ (e ≪≫ ψ).inv.app U ≫ Hf.map ε.inv =
      εQ.hom ≫ e.inv.app U ≫ Hf.map ε.inv := by
    simp
  rw [derivedCoverMap_apply, derivedCoverMap_apply, hκ]
  simp only [Iso.trans_hom, NatTrans.mapDerivedCategory_comp, NatTrans.comp_app,
    Functor.map_comp, Category.assoc]

/-- The identity square acts by the identity. -/
@[simp]
lemma derivedCoverMap_id (M : DerivedCategory C) (n : ℤ) :
    P.derivedCoverMap ε P ε (𝟭 D) (rightUnitor P) M n = AddMonoidHom.id _ := by
  ext x
  have h := congr_app (mapDerivedCategoryCompIso_right_unitality (𝟙 (𝟭 D)) (rightUnitor P).hom
    (by ext; simp)) M
  simp only [NatTrans.mapDerivedCategory_id, Category.id_comp, NatTrans.comp_app, whiskerLeft_app,
    rightUnitor_hom_app] at h
  have hκ : ε.hom ≫ (rightUnitor P).inv.app U ≫ (𝟭 D).map ε.inv = 𝟙 V := by
    simp
  rw [derivedCoverMap_apply, hκ, mapShiftedHomSingle_id, h]
  simp

/-- **Naturality in the coefficient complex.** The map commutes with composition by the images
under `P'` and `Q'` of any shifted morphism `f : M ⟶ M'⟦m⟧`, for instance a connecting morphism
of a distinguished triangle. -/
lemma derivedCoverMap_naturality {M M' : DerivedCategory C} {n m n' : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n)
    (f : ShiftedHom M M' m) (h : m + n = n') :
    P.derivedCoverMap ε Q εQ Hf e M' n' (x.comp (f.map P.mapDerivedCategory) h) =
      (P.derivedCoverMap ε Q εQ Hf e M n x).comp (f.map Q.mapDerivedCategory) h := by
  rw [derivedCoverMap_apply_eq_comp, derivedCoverMap_apply_eq_comp,
    mapShiftedHomSingle_naturality, ← ShiftedHom.comp_map,
    ShiftedHom.comp_assoc _ _ _ h (zero_add m) (by omega), f.map_naturality,
    ← ShiftedHom.comp_assoc _ _ _ (zero_add n) (add_zero m) (by omega)]

/-- **Compatibility with morphisms of the coefficient object.** For a second object `U₂` with
isomorphisms `ε₂ : V₂ ≅ P U₂` and `εQ₂ : V₂' ≅ Q U₂` and a morphism `g : U ⟶ U₂`, the maps commute
with precomposition by the morphisms `V ⟶ V₂` and `V' ⟶ V₂'` induced by `g`, placed in
degree `0`. -/
lemma derivedCoverMap_singleFunctor_map_comp {U₂ : C} {V₂ : D} {V₂' : D'} (ε₂ : V₂ ≅ P.obj U₂)
    (εQ₂ : V₂' ≅ Q.obj U₂) (g : U ⟶ U₂) (M : DerivedCategory C) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V₂) (P.mapDerivedCategory.obj M) n) :
    P.derivedCoverMap ε Q εQ Hf e M n ((singleFunctor D 0).map (ε.hom ≫ P.map g ≫ ε₂.inv) ≫ x) =
      (singleFunctor D' 0).map (εQ.hom ≫ Q.map g ≫ εQ₂.inv) ≫
        P.derivedCoverMap ε₂ Q εQ₂ Hf e M n x := by
  have he := e.inv.naturality g
  dsimp at he
  rw [derivedCoverMap_apply, derivedCoverMap_apply,
    mapShiftedHomSingle_singleFunctor_map_comp Hf (εQ₂.hom ≫ e.inv.app U₂ ≫ Hf.map ε₂.inv)
      (εQ.hom ≫ e.inv.app U ≫ Hf.map ε.inv) (ε.hom ≫ P.map g ≫ ε₂.inv)
      (εQ.hom ≫ Q.map g ≫ εQ₂.inv) (by simp [reassoc_of% he]), Category.assoc]

/-- The map is linear over every ring of scalars for which `Hf` is linear. -/
@[simp]
lemma derivedCoverMap_smul {R : Type*} [Ring R] [CategoryTheory.Linear R D]
    [CategoryTheory.Linear R D'] [Hf.Linear R] (M : DerivedCategory C) {n : ℤ} (r : R)
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n) :
    P.derivedCoverMap ε Q εQ Hf e M n (r • x) = r • P.derivedCoverMap ε Q εQ Hf e M n x := by
  simp [derivedCoverMap_apply]

section Comp

variable {D'' : Type*} [Category* D''] [Abelian D''] [HasDerivedCategory.{w₄} D'']
  (Q' : C ⥤ D'') [Q'.Additive] [PreservesFiniteLimits Q'] [PreservesFiniteColimits Q']
  {V'' : D''} (εQ' : V'' ≅ Q'.obj U)
  (Hf' : D' ⥤ D'') [Hf'.Additive] [PreservesFiniteLimits Hf'] [PreservesFiniteColimits Hf']
  (e' : Q ⋙ Hf' ≅ Q')

/-- **Pasting squares composes the maps**: `(h ∘ h')^♯ = h'^♯ ∘ h^♯`, where the pasted square
`P ⋙ Hf ⋙ Hf' ≅ Q'` is `Hf'` applied to `e : P ⋙ Hf ≅ Q`, followed by `e' : Q ⋙ Hf' ≅ Q'`. -/
lemma derivedCoverMap_comp_apply (M : DerivedCategory C) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n) :
    P.derivedCoverMap ε Q' εQ' (Hf ⋙ Hf')
        ((associator P Hf Hf').symm ≪≫ isoWhiskerRight e Hf' ≪≫ e') M n x =
      Q.derivedCoverMap εQ Q' εQ' Hf' e' M n (P.derivedCoverMap ε Q εQ Hf e M n x) := by
  set e₂ := (associator P Hf Hf').symm ≪≫ isoWhiskerRight e Hf' ≪≫ e'
  have hκ : εQ'.hom ≫ e₂.inv.app U ≫ (Hf ⋙ Hf').map ε.inv =
      (εQ'.hom ≫ e'.inv.app U ≫ Hf'.map εQ.inv) ≫
        Hf'.map (εQ.hom ≫ e.inv.app U ≫ Hf.map ε.inv) := by
    simp [e₂]
  have h := congr_app (mapDerivedCategoryCompIso_associativity P Hf Hf' e.hom e'.hom (𝟙 _)
    e₂.hom (by ext; simp [e₂])) M
  simp only [NatTrans.mapDerivedCategory_id, Category.comp_id, NatTrans.comp_app,
    whiskerRight_app, whiskerLeft_app, associator_hom_app, Category.id_comp] at h
  rw [derivedCoverMap_apply, derivedCoverMap_apply, derivedCoverMap_apply, hκ,
    mapShiftedHomSingle_comp_apply,
    ← ShiftedHom.comp_mk₀ (Hf.mapShiftedHomSingle _ _ n x) 0 rfl,
    mapShiftedHomSingle_naturality, ShiftedHom.map_mk₀, ShiftedHom.comp_mk₀]
  simp only [Category.assoc, ← Functor.map_comp, h]

end Comp

end Map

section CompLeft

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {C' : Type*} [Category* C'] [Abelian C'] [HasDerivedCategory.{w₂} C']
  {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory.{w₃} D]
  {D' : Type*} [Category* D'] [Abelian D'] [HasDerivedCategory.{w₄} D']
  (G : C ⥤ C') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (K : C' ⥤ D) [K.Additive] [PreservesFiniteLimits K] [PreservesFiniteColimits K]
  (L : C' ⥤ D') [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  {U : C} {U' : C'} {V : D} {V' : D'} (εG : U' ≅ G.obj U) (εK : V ≅ K.obj U') (εL : V' ≅ L.obj U')
  (Hf : D ⥤ D') [Hf.Additive] [PreservesFiniteLimits Hf] [PreservesFiniteColimits Hf]
  (e : K ⋙ Hf ≅ L)

/-- **The map of a square on composite covers.** For exact functors `G : C ⥤ C'`, `K : C' ⥤ D` and
`L : C' ⥤ D'`, the map of a square `e : K ⋙ Hf ≅ L` at `G' M` corresponds, under the
identifications `(G ⋙ K)' M ≅ K' (G' M)` and `(G ⋙ L)' M ≅ L' (G' M)` of
`mapDerivedCategoryCompIso`, to the map at `M` of the square `(G ⋙ K) ⋙ Hf ≅ G ⋙ L` induced
by `e`. -/
lemma derivedCoverMap_comp_mapDerivedCategoryCompIso_inv (M : DerivedCategory C) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) ((G ⋙ K).mapDerivedCategory.obj M) n) :
    K.derivedCoverMap εK L εL Hf e (G.mapDerivedCategory.obj M) n
        (x ≫ ((mapDerivedCategoryCompIso G K).inv.app M)⟦n⟧') =
      (G ⋙ K).derivedCoverMap (εK ≪≫ K.mapIso εG) (G ⋙ L) (εL ≪≫ L.mapIso εG) Hf
          (associator G K Hf ≪≫ isoWhiskerLeft G e) M n x ≫
        ((mapDerivedCategoryCompIso G L).inv.app M)⟦n⟧' := by
  have hκ : (εL ≪≫ L.mapIso εG).hom ≫ (associator G K Hf ≪≫ isoWhiskerLeft G e).inv.app U ≫
      Hf.map (εK ≪≫ K.mapIso εG).inv = εL.hom ≫ e.inv.app U' ≫ Hf.map εK.inv := by
    have hnat := e.inv.naturality εG.hom
    dsimp at hnat
    simp only [Iso.trans_hom, mapIso_hom, Iso.trans_inv, isoWhiskerLeft_inv, NatTrans.comp_app,
      whiskerLeft_app, associator_inv_app, Category.id_comp, mapIso_inv, Functor.map_comp,
      Category.assoc, reassoc_of% hnat]
    simp only [← Functor.map_comp_assoc, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id,
      Category.id_comp]
  have h := congr_app (mapDerivedCategoryCompIso_associativity G K Hf (𝟙 _)
    (associator G K Hf ≪≫ isoWhiskerLeft G e).hom e.hom (𝟙 _) (by ext; simp)) M
  simp only [NatTrans.mapDerivedCategory_id, Category.comp_id, NatTrans.comp_app,
    whiskerRight_app, whiskerLeft_app, associator_hom_app, Category.id_comp] at h
  have h' : Hf.mapDerivedCategory.map ((mapDerivedCategoryCompIso G K).inv.app M) ≫
      (mapDerivedCategoryCompIso K Hf).hom.app (G.mapDerivedCategory.obj M) ≫
        (NatTrans.mapDerivedCategory e.hom).app (G.mapDerivedCategory.obj M) =
      ((mapDerivedCategoryCompIso (G ⋙ K) Hf).hom.app M ≫ (NatTrans.mapDerivedCategory
        (associator G K Hf ≪≫ isoWhiskerLeft G e).hom).app M) ≫
          (mapDerivedCategoryCompIso G L).inv.app M := by
    rw [← cancel_epi (Hf.mapDerivedCategory.map ((mapDerivedCategoryCompIso G K).hom.app M)),
      ← Functor.map_comp_assoc, Iso.hom_inv_id_app, Functor.map_id, Category.id_comp,
      Category.assoc, reassoc_of% h, Iso.hom_inv_id_app]
    simp
  rw [derivedCoverMap_apply, derivedCoverMap_apply, hκ,
    ← ShiftedHom.comp_mk₀ x 0 rfl, mapShiftedHomSingle_naturality, ShiftedHom.map_mk₀,
    ShiftedHom.comp_mk₀]
  simp only [Category.assoc, ← Functor.map_comp, h']

end CompLeft

section Paste

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {C' : Type*} [Category* C'] [Abelian C'] [HasDerivedCategory.{w₂} C']
  {C'' : Type*} [Category* C''] [Abelian C''] [HasDerivedCategory.{w₃} C'']
  {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory.{w₄} D]
  {D' : Type*} [Category* D'] [Abelian D'] [HasDerivedCategory.{w₅} D']
  {D'' : Type*} [Category* D''] [Abelian D''] [HasDerivedCategory.{w₆} D'']
  (P : C ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  (P' : C' ⥤ D') [P'.Additive] [PreservesFiniteLimits P'] [PreservesFiniteColimits P']
  (P'' : C'' ⥤ D'') [P''.Additive] [PreservesFiniteLimits P''] [PreservesFiniteColimits P'']
  (G : C ⥤ C') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (G' : C' ⥤ C'') [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
  {G₂ : C ⥤ C''} [G₂.Additive] [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂]
  (Hf : D ⥤ D') [Hf.Additive] [PreservesFiniteLimits Hf] [PreservesFiniteColimits Hf]
  (Hf' : D' ⥤ D'') [Hf'.Additive] [PreservesFiniteLimits Hf'] [PreservesFiniteColimits Hf']
  {U : C} {U' : C'} {V : D} {V' : D'} {V'' : D''} (ε : V ≅ P.obj U) (ε' : V' ≅ P'.obj U')
  (ε'' : V'' ≅ (G' ⋙ P'').obj U') (εG : U' ≅ G.obj U)
  (e : P ⋙ Hf ≅ G ⋙ P') (e' : P' ⋙ Hf' ≅ G' ⋙ P'') (κ : G ⋙ G' ≅ G₂)

/-- **Pasting squares with composite targets composes the maps.** For squares
`e : P ⋙ Hf ≅ G ⋙ P'` and `e' : P' ⋙ Hf' ≅ G' ⋙ P''` and an identification `κ : G ⋙ G' ≅ G₂`, the
map of the pasted square `P ⋙ Hf ⋙ Hf' ≅ G₂ ⋙ P''`, with values in
`Hⁿ(Y'', P''.mapDerivedCategory.obj (G₂.mapDerivedCategory.obj M))`, is the map of `e` followed by
the map of `e'` at `G.mapDerivedCategory.obj M` and by `P''.mapDerivedCategory` of the derived
comparison `G ⋙ G' ≅ G₂` at `M`. Here the functors are written out in full, because `G'` and `P'`
name functors of the square rather than derived functors. -/
lemma derivedCoverMap_paste (M : DerivedCategory C) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n) :
    P.derivedCoverMap ε (G₂ ⋙ P'') ((ε'' ≪≫ (G' ⋙ P'').mapIso εG) ≪≫ P''.mapIso (κ.app U))
          (Hf ⋙ Hf') (((associator P Hf Hf').symm ≪≫ isoWhiskerRight e Hf' ≪≫
            associator G P' Hf' ≪≫ isoWhiskerLeft G e') ≪≫
              (associator G G' P'').symm ≪≫ isoWhiskerRight κ P'') M n x ≫
        ((mapDerivedCategoryCompIso G₂ P'').inv.app M)⟦n⟧' =
      (P'.derivedCoverMap ε' (G' ⋙ P'') ε'' Hf' e' (G.mapDerivedCategory.obj M) n
          (P.derivedCoverMap ε (G ⋙ P') (ε' ≪≫ P'.mapIso εG) Hf e M n x ≫
            ((mapDerivedCategoryCompIso G P').inv.app M)⟦n⟧') ≫
          ((mapDerivedCategoryCompIso G' P'').inv.app (G.mapDerivedCategory.obj M))⟦n⟧') ≫
        (P''.mapDerivedCategory.map ((mapDerivedCategoryCompIso G G').hom.app M ≫
          (NatTrans.mapDerivedCategory κ.hom).app M))⟦n⟧' := by
  let ψ : G ⋙ G' ⋙ P'' ≅ G₂ ⋙ P'' := (associator G G' P'').symm ≪≫ isoWhiskerRight κ P''
  have hψ : P''.mapIso (κ.app U) = ψ.app U := by
    ext
    simp [ψ]
  -- The derived comparisons agree, by associativity of `mapDerivedCategoryCompIso`.
  have h := congr_app (mapDerivedCategoryCompIso_associativity G G' P'' κ.hom (𝟙 _) (𝟙 _) ψ.hom
    (by ext; simp [ψ])) M
  simp only [NatTrans.mapDerivedCategory_id, Category.comp_id, NatTrans.comp_app,
    whiskerRight_app, whiskerLeft_app, associator_hom_app, Category.id_comp] at h
  have hM : (NatTrans.mapDerivedCategory ψ.hom).app M ≫
      (mapDerivedCategoryCompIso G₂ P'').inv.app M =
      (mapDerivedCategoryCompIso G (G' ⋙ P'')).inv.app M ≫
        (mapDerivedCategoryCompIso G' P'').inv.app (G.mapDerivedCategory.obj M) ≫
          P''.mapDerivedCategory.map ((mapDerivedCategoryCompIso G G').hom.app M ≫
            (NatTrans.mapDerivedCategory κ.hom).app M) := by
    rw [← cancel_mono ((mapDerivedCategoryCompIso G₂ P'').hom.app M)]
    simp only [Category.assoc, Iso.inv_hom_id_app, h, Iso.inv_hom_id_app_assoc]
    exact Category.comp_id _
  rw [hψ, derivedCoverMap_comp_mapDerivedCategoryCompIso_inv, ← derivedCoverMap_comp_apply]
  refine (congrArg (· ≫ _) (P.derivedCoverMap_congr_target ε _ _ _ _ ψ M x)).trans ?_
  simp only [Category.assoc, ← Functor.map_comp, hM]

end Paste

end CategoryTheory.Functor
