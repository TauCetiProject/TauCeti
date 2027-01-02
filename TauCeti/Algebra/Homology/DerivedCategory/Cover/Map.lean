/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Cover.Action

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
`e`. The action `CategoryTheory.Functor.derivedCoverAction` of an endomorphism of a cover is the
case `Q = P` (`CategoryTheory.Functor.derivedCoverAction_eq_derivedCoverMap`). It is the analogue
for complexes of `CategoryTheory.Sheaf.H.coverMap`, which acts on the cohomology of abelian
sheaves. No fibre product is assumed: only the exactness of the functors and the isomorphism `e`
are used.

When the target is a composite `Q = G ⋙ K`, as for a square of schemes with `G = g⁻¹` and
`K = p'⁻¹`, the derived functor `(G ⋙ K)'` is identified with `K' ∘ G'` by
`CategoryTheory.Functor.mapDerivedCategoryCompIso`;
`CategoryTheory.Functor.derivedCoverAction_comp_mapDerivedCategoryCompIso_inv` says that the
action of an endomorphism of the cover `K` on `Hⁿ(Y', K' (G' M))` corresponds to its action
through `G ⋙ K` on `Hⁿ(Y', (G ⋙ K)' M)`.

## Main declarations

* `CategoryTheory.Functor.derivedCoverMap`: the map induced by a square `(Hf, e)`.
* `CategoryTheory.Functor.derivedCoverAction_eq_derivedCoverMap`: the action of an endomorphism of
  a cover is the map of the square with `Q = P`.
* `CategoryTheory.Functor.derivedCoverMap_comp_apply`: pasting two squares gives the composite
  map, `(h ∘ h')^♯ = h'^♯ ∘ h^♯`.
* `CategoryTheory.Functor.derivedCoverMap_congr`: isomorphic top functors give the same map.
* `CategoryTheory.Functor.derivedCoverMap_naturality`: naturality for shifted morphisms of the
  coefficient complex, in particular for connecting morphisms of distinguished triangles.
* `CategoryTheory.Functor.derivedCoverMap_smul`: linearity over the scalars of `Hf`.
* `CategoryTheory.Functor.derivedCoverAction_derivedCoverMap`: if `h ∘ a' = a ∘ h` compatibly with
  the coefficient isomorphisms, then `a'^♮ ∘ h^♯ = h^♯ ∘ a^♮`.
* `CategoryTheory.Functor.derivedCoverAction_comp_mapDerivedCategoryCompIso_inv`: the action on
  `Hⁿ(Y', K' (G' M))` is the action through `G ⋙ K`.

## References

* A. J. de Jong and M. van der Put, *Étale cohomology of rigid analytic spaces*, Documenta Math.
  1 (1996), §3.6.
-/

public section

open CategoryTheory Limits DerivedCategory

universe w₁ w₂ w₃ w₄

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

/-- **The action of an endomorphism of a cover is a map of covers**: the action of `(A, c)` is the
map of the square with `Q = P`, `Hf = A` and `e = c`. -/
lemma derivedCoverAction_eq_derivedCoverMap (A : D ⥤ D) [A.Additive] [PreservesFiniteLimits A]
    [PreservesFiniteColimits A] (c : P ⋙ A ≅ P) (M : DerivedCategory C) (n : ℤ) :
    P.derivedCoverAction ε A c M n = P.derivedCoverMap ε P ε A c M n := by
  ext x
  rw [derivedCoverAction_apply, derivedCoverMap_apply]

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

section Intertwine

variable (A : D ⥤ D) [A.Additive] [PreservesFiniteLimits A] [PreservesFiniteColimits A]
  (c : P ⋙ A ≅ P)
  (A' : D' ⥤ D') [A'.Additive] [PreservesFiniteLimits A'] [PreservesFiniteColimits A']
  (c' : Q ⋙ A' ≅ Q)

/-- **Morphisms of covers intertwine the actions.** Let `(A, c)` and `(A', c')` be endomorphisms
of the covers `P` and `Q`, and `φ : A ⋙ Hf ≅ Hf ⋙ A'` a comparison, the inverse image of
`h ∘ a' = a ∘ h`, compatible with `c`, `c'` and `e` (`hφ`). Then `a'^♮ ∘ h^♯ = h^♯ ∘ a^♮` on
`Hⁿ(Y, P' M) →+ Hⁿ(Y', Q' M)`. -/
lemma derivedCoverAction_derivedCoverMap (φ : A ⋙ Hf ≅ Hf ⋙ A')
    (hφ : ∀ F, Hf.map (c.hom.app F) ≫ e.hom.app F =
      φ.hom.app (P.obj F) ≫ A'.map (e.hom.app F) ≫ c'.hom.app F)
    (M : DerivedCategory C) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n) :
    Q.derivedCoverAction εQ A' c' M n (P.derivedCoverMap ε Q εQ Hf e M n x) =
      P.derivedCoverMap ε Q εQ Hf e M n (P.derivedCoverAction ε A c M n x) := by
  have he : (associator P A Hf).symm ≪≫ isoWhiskerRight c Hf ≪≫ e =
      isoWhiskerLeft P φ ≪≫ (associator P Hf A').symm ≪≫ isoWhiskerRight e A' ≪≫ c' := by
    ext F
    simpa using hφ F
  rw [derivedCoverAction_eq_derivedCoverMap, derivedCoverAction_eq_derivedCoverMap,
    ← derivedCoverMap_comp_apply, ← derivedCoverMap_comp_apply, he, derivedCoverMap_congr]

end Intertwine

end Map

section CompLeft

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {C' : Type*} [Category* C'] [Abelian C'] [HasDerivedCategory.{w₂} C']
  {D' : Type*} [Category* D'] [Abelian D'] [HasDerivedCategory.{w₃} D']
  (G : C ⥤ C') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (K : C' ⥤ D') [K.Additive] [PreservesFiniteLimits K] [PreservesFiniteColimits K]
  {U : C} {U' : C'} {V' : D'} (εG : U' ≅ G.obj U) (εK : V' ≅ K.obj U')
  (A' : D' ⥤ D') [A'.Additive] [PreservesFiniteLimits A'] [PreservesFiniteColimits A']
  (c' : K ⋙ A' ≅ K)

/-- **The action on a composite cover.** For exact functors `G : C ⥤ C'` and `K : C' ⥤ D'`,
the action of an endomorphism `(A', c')` of the cover `K` on `Hⁿ(Y', K' (G' M))` corresponds,
under the identification `(G ⋙ K)' M ≅ K' (G' M)` of `mapDerivedCategoryCompIso`, to its action
on `Hⁿ(Y', (G ⋙ K)' M)` as an endomorphism of the cover `G ⋙ K`, with comparison
`(G ⋙ K) ⋙ A' ≅ G ⋙ K` induced by `c'`. -/
lemma derivedCoverAction_comp_mapDerivedCategoryCompIso_inv (M : DerivedCategory C) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D' 0).obj V') ((G ⋙ K).mapDerivedCategory.obj M) n) :
    K.derivedCoverAction εK A' c' (G.mapDerivedCategory.obj M) n
        (x ≫ ((mapDerivedCategoryCompIso G K).inv.app M)⟦n⟧') =
      (G ⋙ K).derivedCoverAction (εK ≪≫ K.mapIso εG) A'
          (associator G K A' ≪≫ isoWhiskerLeft G c') M n x ≫
        ((mapDerivedCategoryCompIso G K).inv.app M)⟦n⟧' := by
  have hκ : (εK ≪≫ K.mapIso εG).hom ≫ (associator G K A' ≪≫ isoWhiskerLeft G c').inv.app U ≫
      A'.map (εK ≪≫ K.mapIso εG).inv = εK.hom ≫ c'.inv.app U' ≫ A'.map εK.inv := by
    have hnat := c'.inv.naturality εG.hom
    dsimp at hnat
    simp only [Iso.trans_hom, mapIso_hom, Iso.trans_inv, isoWhiskerLeft_inv, NatTrans.comp_app,
      whiskerLeft_app, associator_inv_app, Category.id_comp, mapIso_inv, Functor.map_comp,
      Category.assoc, reassoc_of% hnat]
    simp only [← Functor.map_comp_assoc, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id,
      Category.id_comp]
  have h := congr_app (mapDerivedCategoryCompIso_associativity G K A' (𝟙 _)
    (associator G K A' ≪≫ isoWhiskerLeft G c').hom c'.hom (𝟙 _) (by ext; simp)) M
  simp only [NatTrans.mapDerivedCategory_id, Category.comp_id, NatTrans.comp_app,
    whiskerRight_app, whiskerLeft_app, associator_hom_app, Category.id_comp] at h
  have h' : A'.mapDerivedCategory.map ((mapDerivedCategoryCompIso G K).inv.app M) ≫
      (mapDerivedCategoryCompIso K A').hom.app (G.mapDerivedCategory.obj M) ≫
        (NatTrans.mapDerivedCategory c'.hom).app (G.mapDerivedCategory.obj M) =
      ((mapDerivedCategoryCompIso (G ⋙ K) A').hom.app M ≫ (NatTrans.mapDerivedCategory
        (associator G K A' ≪≫ isoWhiskerLeft G c').hom).app M) ≫
          (mapDerivedCategoryCompIso G K).inv.app M := by
    rw [← cancel_epi (A'.mapDerivedCategory.map ((mapDerivedCategoryCompIso G K).hom.app M)),
      ← Functor.map_comp_assoc, Iso.hom_inv_id_app, Functor.map_id, Category.id_comp,
      Category.assoc, reassoc_of% h, Iso.hom_inv_id_app]
    simp
  rw [derivedCoverAction_apply, derivedCoverAction_apply, hκ,
    ← ShiftedHom.comp_mk₀ x 0 rfl, mapShiftedHomSingle_naturality, ShiftedHom.map_mk₀,
    ShiftedHom.comp_mk₀]
  simp only [Category.assoc, ← Functor.map_comp, h']

end CompLeft

end CategoryTheory.Functor
