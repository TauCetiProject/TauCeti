/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Cat

/-!
# Isomorphisms and coherence in Cat

A 2-morphism in `Cat` is invertible if all its components are invertible. The associator and
the left and right unitors of functors in the bicategory of categories are identity natural
transformations. Componentwise identities also imply the modification conditions for
unit-shaped and counit-shaped components, independently of any equivalence construction,
as well as identity, composition, and modification coherence equations. Components respect
heterogeneous equality of cells and points, so changing functor boundaries by equality
leaves components heterogeneously equal. Heterogeneous equality of 2-morphisms over equal
functors is equivalent to heterogeneous equality of their underlying natural transformations
(`Cat.Hom₂.heq_iff_toNatTrans_heq`).

## Main results

* `Cat.Hom₂.isIso_of_isIso_app`: componentwise invertibility of a 2-morphism implies invertibility.
* `NatTrans.toCatHom₂_whiskerLeft` and `NatTrans.toCatHom₂_whiskerRight`: converting functor
  whiskering of natural transformations to bicategory whiskering in `Cat`.
* `Cat.associator_hom`, `Cat.associator_inv`, `Cat.leftUnitor_hom`, `Cat.leftUnitor_inv`,
  `Cat.rightUnitor_hom`, and `Cat.rightUnitor_inv`: the associator and the left and right
  unitors of functors are identities.
* `Cat.whiskerLeft_comp_rightUnitor_hom_comp_leftUnitor_inv`: a componentwise criterion
  for whiskering a counit-shaped 2-morphism across the unitors.
* `Cat.whiskerLeft_comp_eq_rightUnitor_hom_comp_leftUnitor_inv_comp_whiskerRight`: a
  componentwise criterion for whiskering a unit-shaped 2-morphism across the unitors.
* `Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv` and
  `Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators`: componentwise criteria for
  identity and composition coherence.
* `Cat.whiskerLeft_comp_eq_comp_whiskerRight`: a componentwise modification criterion.
* `Cat.whiskerRight_comp_associator_hom_comp_whiskerLeft_eq_associator_hom_comp_whiskerLeft`:
  a componentwise compatibility criterion for whiskering a 2-morphism between composite
  1-morphisms across associators and left-whiskered 2-morphisms.
* `Cat.map_id_map_comp_eqToHom` and `Cat.map_comp_map_comp_eqToHom`: the action on arrows of the
  values of a functor into `Cat` at identities and composites, up to equalities of the endpoints.
-/

public section

universe w v

open CategoryTheory Bicategory

namespace CategoryTheory.Cat

namespace Hom₂

/-- Heterogeneous equality of 2-morphisms in `Cat` over equal source and target functors is
equivalent to heterogeneous equality of their underlying natural transformations. -/
theorem heq_iff_toNatTrans_heq {C D : Cat.{v, w}} {F₁ F₂ G₁ G₂ : C ⟶ D}
    (hF : F₁ = F₂) (hG : G₁ = G₂) {α : F₁ ⟶ G₁} {β : F₂ ⟶ G₂} :
    α ≍ β ↔ α.toNatTrans ≍ β.toNatTrans := by
  subst hF hG
  simp only [heq_eq_eq]
  exact ⟨congrArg Hom₂.toNatTrans, Hom₂.ext⟩

/-- Components respect heterogeneous equality of cells, including equalities of their
endpoint categories and of the points at which they are evaluated. -/
theorem app_heq {C C' D D' : Cat.{v, w}} (hC : C = C') (hD : D = D')
    {F G : C ⟶ D} {F' G' : C' ⟶ D'} (hF : F ≍ F') (hG : G ≍ G')
    {α : F ⟶ G} {β : F' ⟶ G'} (h : α ≍ β) {X : C} {X' : C'} (hX : X ≍ X') :
    α.toNatTrans.app X ≍ β.toNatTrans.app X' := by
  subst hC hD
  cases eq_of_heq hF
  cases eq_of_heq hG
  cases eq_of_heq h
  cases eq_of_heq hX
  rfl

/-- Changing a cell's boundaries by equality does not change its components,
up to heterogeneous equality. -/
theorem eqToHom_comp_app_heq {C D : Cat.{v, w}} {F F' G G' : C ⟶ D}
    (hF : F' = F) (α : F ⟶ G) (hG : G = G') (X : C) :
    (eqToHom hF ≫ α ≫ eqToHom hG).toNatTrans.app X ≍ α.toNatTrans.app X :=
  app_heq rfl rfl (heq_of_eq hF) (heq_of_eq hG.symm)
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)) (X := X) HEq.rfl

end Hom₂

/-- A 2-morphism in `Cat` is invertible if all its components are invertible. -/
lemma Hom₂.isIso_of_isIso_app {C D : Cat.{v, w}} {F G : C ⟶ D} (α : F ⟶ G)
    [∀ X, IsIso (α.toNatTrans.app X)] : IsIso α := by
  have := NatIso.isIso_of_isIso_app α.toNatTrans
  refine ⟨⟨(inv α.toNatTrans).toCatHom₂, ?_, ?_⟩⟩
  · apply Hom₂.ext
    simp
  · apply Hom₂.ext
    simp

/-- Left whiskering a natural transformation corresponds under `toCatHom₂` to left whiskering
in `Cat`. -/
@[simp]
lemma _root_.CategoryTheory.NatTrans.toCatHom₂_whiskerLeft
    {C D E : Type w} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    (F : C ⥤ D) {G H : D ⥤ E} (τ : G ⟶ H) :
    (Functor.whiskerLeft F τ).toCatHom₂ = F.toCatHom ◁ τ.toCatHom₂ :=
  Hom₂.ext (by simp)

/-- Right whiskering a natural transformation corresponds under `toCatHom₂` to right whiskering
in `Cat`. -/
@[simp]
lemma _root_.CategoryTheory.NatTrans.toCatHom₂_whiskerRight
    {C D E : Type w} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    {F G : C ⥤ D} (τ : F ⟶ G) (H : D ⥤ E) :
    (Functor.whiskerRight τ H).toCatHom₂ = τ.toCatHom₂ ▷ H.toCatHom :=
  Hom₂.ext (by simp)

/-- The associator of three composable functors in `Cat` is the identity. -/
@[simp]
lemma associator_hom {B C D E : Cat.{v, w}} (F : B ⟶ C) (G : C ⟶ D) (H : D ⟶ E) :
    (α_ F G H).hom = 𝟙 _ := by
  ext X
  simp

/-- The inverse associator of three composable functors in `Cat` is the identity. -/
@[simp]
lemma associator_inv {B C D E : Cat.{v, w}} (F : B ⟶ C) (G : C ⟶ D) (H : D ⟶ E) :
    (α_ F G H).inv = 𝟙 _ := by
  ext X
  simp

/-- The left unitor of a functor in `Cat` is the identity. -/
@[simp]
lemma leftUnitor_hom {B C : Cat.{v, w}} (F : B ⟶ C) : (λ_ F).hom = 𝟙 _ := by
  ext X
  simp

/-- The inverse left unitor of a functor in `Cat` is the identity. -/
@[simp]
lemma leftUnitor_inv {B C : Cat.{v, w}} (F : B ⟶ C) : (λ_ F).inv = 𝟙 _ := by
  ext X
  simp

/-- The right unitor of a functor in `Cat` is the identity. -/
@[simp]
lemma rightUnitor_hom {B C : Cat.{v, w}} (F : B ⟶ C) : (ρ_ F).hom = 𝟙 _ := by
  ext X
  simp

/-- The inverse right unitor of a functor in `Cat` is the identity. -/
@[simp]
lemma rightUnitor_inv {B C : Cat.{v, w}} (F : B ⟶ C) : (ρ_ F).inv = 𝟙 _ := by
  ext X
  simp

/-- An identity coherence equation in `Cat` follows from its componentwise identity,
without requiring the participating 2-morphisms to be invertible. -/
lemma comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv
    {C D : Cat.{v, w}} {T : C ⟶ C} {U : D ⟶ D} {P : C ⟶ D}
    (m : T ≫ P ⟶ P ≫ U) (iT : T ⟶ 𝟙 C) (iU : U ⟶ 𝟙 D)
    (h : ∀ X, m.toNatTrans.app X ≫ iU.toNatTrans.app (P.toFunctor.obj X) =
      P.toFunctor.map (iT.toNatTrans.app X)) :
    m ≫ P ◁ iU = iT ▷ P ≫ (λ_ P).hom ≫ (ρ_ P).inv := by
  ext X
  simpa using h X

/-- A composition coherence equation in `Cat` follows from its componentwise identity,
without requiring the participating 2-morphisms to be invertible. -/
lemma comp_whiskerLeft_eq_whiskerRight_comp_associators
    {C₁ C₂ C₃ D₁ D₂ D₃ : Cat.{v, w}}
    {T₁₂ : C₁ ⟶ C₂} {T₂₃ : C₂ ⟶ C₃} {T₁₃ : C₁ ⟶ C₃}
    {U₁₂ : D₁ ⟶ D₂} {U₂₃ : D₂ ⟶ D₃} {U₁₃ : D₁ ⟶ D₃}
    {P₁ : C₁ ⟶ D₁} {P₂ : C₂ ⟶ D₂} {P₃ : C₃ ⟶ D₃}
    (m₁₂ : T₁₂ ≫ P₂ ⟶ P₁ ≫ U₁₂) (m₂₃ : T₂₃ ≫ P₃ ⟶ P₂ ≫ U₂₃)
    (m₁₃ : T₁₃ ≫ P₃ ⟶ P₁ ≫ U₁₃) (cT : T₁₃ ⟶ T₁₂ ≫ T₂₃)
    (cU : U₁₃ ⟶ U₁₂ ≫ U₂₃)
    (h : ∀ X, m₁₃.toNatTrans.app X ≫ cU.toNatTrans.app (P₁.toFunctor.obj X) =
      P₃.toFunctor.map (cT.toNatTrans.app X) ≫
        m₂₃.toNatTrans.app (T₁₂.toFunctor.obj X) ≫
          U₂₃.toFunctor.map (m₁₂.toNatTrans.app X)) :
    m₁₃ ≫ P₁ ◁ cU = cT ▷ P₃ ≫ (α_ T₁₂ T₂₃ P₃).hom ≫ T₁₂ ◁ m₂₃ ≫
      (α_ T₁₂ P₂ U₂₃).inv ≫ m₁₂ ▷ U₂₃ ≫ (α_ P₁ U₁₂ U₂₃).hom := by
  ext X
  simpa using h X

/-- A modification naturality equation in `Cat` follows from its componentwise identity,
without requiring the participating 2-morphisms to be invertible. -/
lemma whiskerLeft_comp_eq_comp_whiskerRight {C D E E' : Cat.{v, w}}
    {T : C ⟶ D} {U : E ⟶ E'} {P₁ Q₁ : C ⟶ E} {P₂ Q₂ : D ⟶ E'}
    (α₁ : P₁ ⟶ Q₁) (α₂ : P₂ ⟶ Q₂) (m : T ≫ P₂ ⟶ P₁ ≫ U)
    (n : T ≫ Q₂ ⟶ Q₁ ≫ U)
    (h : ∀ X, α₂.toNatTrans.app (T.toFunctor.obj X) ≫ n.toNatTrans.app X =
      m.toNatTrans.app X ≫ U.toFunctor.map (α₁.toNatTrans.app X)) :
    T ◁ α₂ ≫ n = m ≫ α₁ ▷ U := by
  ext X
  simpa using h X

/-- The modification condition for counit-shaped components in `Cat`, reduced to a
componentwise identity. The 2-morphisms `m` and `n` are the naturality cells of the two
transformations; no adjunction or equivalence assumptions are required. -/
lemma whiskerLeft_comp_rightUnitor_hom_comp_leftUnitor_inv {C D E E' : Cat.{v, w}}
    {T : C ⟶ D} {U : E ⟶ E'} {P : E ⟶ C} {Q : E' ⟶ D}
    {R : C ⟶ E} {S : D ⟶ E'} (m : T ≫ S ⟶ R ≫ U) (n : U ≫ Q ⟶ P ≫ T)
    (ε : R ≫ P ⟶ 𝟙 C) (ε' : S ≫ Q ⟶ 𝟙 D)
    (h : ∀ X, Q.toFunctor.map (m.toNatTrans.app X) ≫
      n.toNatTrans.app (R.toFunctor.obj X) ≫ T.toFunctor.map (ε.toNatTrans.app X) =
      ε'.toNatTrans.app (T.toFunctor.obj X)) :
    T ◁ ε' ≫ ((ρ_ T).hom ≫ (λ_ T).inv) =
      ((α_ T S Q).inv ≫ m ▷ Q ≫ (α_ R U Q).hom ≫
        R ◁ n ≫ (α_ R P T).inv) ≫ ε ▷ T := by
  ext X
  simpa using (h X).symm

/-- The modification condition for unit-shaped components in `Cat`, reduced to a
componentwise identity. The 2-morphisms `m` and `n` are the naturality cells of the two
transformations; no adjunction or equivalence assumptions are required. -/
lemma whiskerLeft_comp_eq_rightUnitor_hom_comp_leftUnitor_inv_comp_whiskerRight
    {C D E E' : Cat.{v, w}}
    {T : C ⟶ D} {U : E ⟶ E'} {P : C ⟶ E} {Q : D ⟶ E'}
    {R : E ⟶ C} {S : E' ⟶ D} (m : T ≫ Q ⟶ P ≫ U) (n : U ≫ S ⟶ R ≫ T)
    (ι : 𝟙 C ⟶ P ≫ R) (ι' : 𝟙 D ⟶ Q ≫ S)
    (h : ∀ X, ι'.toNatTrans.app (T.toFunctor.obj X) ≫
      S.toFunctor.map (m.toNatTrans.app X) ≫ n.toNatTrans.app (P.toFunctor.obj X) =
      T.toFunctor.map (ι.toNatTrans.app X)) :
    T ◁ ι' ≫ ((α_ T Q S).inv ≫ m ▷ S ≫ (α_ P U S).hom ≫
        P ◁ n ≫ (α_ P R T).inv) =
      ((ρ_ T).hom ≫ (λ_ T).inv) ≫ ι ▷ T := by
  ext X
  simpa using h X

/-- Compatibility of a 2-morphism between two composite 1-morphisms in `Cat` with
associators and left-whiskered 2-morphisms follows from its componentwise identity,
without requiring the participating 2-morphisms to be invertible. -/
lemma whiskerRight_comp_associator_hom_comp_whiskerLeft_eq_associator_hom_comp_whiskerLeft
    {C D₁ D₂ D E : Cat.{v, w}}
    {F₁ : C ⟶ D₁} {G₁ : D₁ ⟶ D} {F₂ : C ⟶ D₂} {G₂ : D₂ ⟶ D}
    {H : D ⟶ E} {K₁ : D₁ ⟶ E} {K₂ : D₂ ⟶ E} {K : C ⟶ E}
    (m : F₁ ≫ G₁ ⟶ F₂ ≫ G₂) (β₁ : G₁ ≫ H ⟶ K₁) (α₁ : F₁ ≫ K₁ ⟶ K)
    (β₂ : G₂ ≫ H ⟶ K₂) (α₂ : F₂ ≫ K₂ ⟶ K)
    (h : ∀ X, H.toFunctor.map (m.toNatTrans.app X) ≫
        β₂.toNatTrans.app (F₂.toFunctor.obj X) ≫ α₂.toNatTrans.app X =
      β₁.toNatTrans.app (F₁.toFunctor.obj X) ≫ α₁.toNatTrans.app X) :
    m ▷ H ≫ (α_ F₂ G₂ H).hom ≫ F₂ ◁ β₂ ≫ α₂ =
      (α_ F₁ G₁ H).hom ≫ F₁ ◁ β₁ ≫ α₁ := by
  ext X
  simpa using h X

section Functor

universe v₁ u₁

variable {A : Type u₁} [Category.{v₁} A] (Γ : A ⥤ Cat.{v, w})

/-- The functor `Γ (𝟙 R)` fixes every arrow, up to the equalities of the endpoints. -/
lemma map_id_map_comp_eqToHom {R : A} {p p' : Γ.obj R} (h : (Γ.map (𝟙 R)).toFunctor.obj p = p)
    (h' : (Γ.map (𝟙 R)).toFunctor.obj p' = p') (g : p ⟶ p') :
    (Γ.map (𝟙 R)).toFunctor.map g ≫ eqToHom h' = eqToHom h ≫ g := by
  simp [Functor.congr_hom (congrArg Hom.toFunctor (Γ.map_id R)) g]

/-- If `Γ u` sends `g` to `g'` and `Γ v` sends `g'` to `g''`, up to equalities of the endpoints,
then `Γ (u ≫ v)` sends `g` to `g''`. -/
lemma map_comp_map_comp_eqToHom {R S T : A} (u : R ⟶ S) (v : S ⟶ T) {p p' : Γ.obj R}
    {q q' : Γ.obj S} {r r' : Γ.obj T} {h : (Γ.map u).toFunctor.obj p = q}
    {h' : (Γ.map u).toFunctor.obj p' = q'} {k : (Γ.map v).toFunctor.obj q = r}
    {k' : (Γ.map v).toFunctor.obj q' = r'} {g : p ⟶ p'} {g' : q ⟶ q'} {g'' : r ⟶ r'}
    (hg : (Γ.map u).toFunctor.map g ≫ eqToHom h' = eqToHom h ≫ g')
    (hg' : (Γ.map v).toFunctor.map g' ≫ eqToHom k' = eqToHom k ≫ g'') :
    (Γ.map (u ≫ v)).toFunctor.map g ≫ eqToHom (by simp [h', k']) =
      eqToHom (by simp [h, k]) ≫ g'' := by
  subst h h' k k'
  obtain rfl : _ = g' := by simpa using hg
  obtain rfl : _ = g'' := by simpa using hg'
  simp [Functor.congr_hom (congrArg Hom.toFunctor (Γ.map_comp u v)) g]

end Functor

end CategoryTheory.Cat
