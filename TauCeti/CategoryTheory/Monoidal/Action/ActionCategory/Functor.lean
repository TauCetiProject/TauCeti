/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.ActionCategory.Monoidal

/-!
# Functors to and from Quillen's category `S⁻¹S`

Let `S` be a monoidal category and `S⁻¹S` Quillen's category
(`TauCeti.MonoidalActionCategory.Loc S S`): its objects are the pairs `(a, b)` of objects of `S`,
and a morphism `(a, b) ⟶ (a', b')` is represented by an object `t` of `S` with morphisms
`t ⊗ a ⟶ a'` and `t ⊗ b ⟶ b'`, up to isomorphism of `t`. This file constructs the functors
relating `S⁻¹S` to `S`.

* The inclusion `S ⥤ S⁻¹S`, `s ↦ (s, 𝟙_ S)`, is the section `s ↦ (s, 𝟙_ S)` of `S × S` followed
  by the inclusion `S × S ⥤ S⁻¹S`. It is therefore monoidal when `S` is braided and braided when
  `S` is symmetric.
* The coordinate swap `S⁻¹S ⥤ S⁻¹S`, `(a, b) ↦ (b, a)`, is induced by the swap of `S × S`, and
  is an involution. For braided `S`, every object `x = (a, b)` has a morphism
  `𝟙_ ⟶ x ⊗ swap x = (a ⊗ b, b ⊗ a)`, represented by `t = a ⊗ b`. So `x ⊗ swap x` lies in the
  connected component of the unit: this is the sense in which the swap inverts connected
  components for the tensor product. The morphisms are chosen object by object, and no natural
  transformation from the unit to `x ↦ x ⊗ swap x` is constructed.
* A monoidal functor `F : S ⥤ T` induces `S⁻¹F : S⁻¹S ⥤ T⁻¹T`, `(a, b) ↦ (F a, F b)`, sending
  the morphism represented by `(t, φ)` to the morphism represented by `(F t, μ ≫ F φ)` in each
  factor. It preserves identities and composition up to isomorphisms with identity components.
  When `F` is braided, `S⁻¹F` is monoidal and these isomorphisms are monoidal; when moreover `S`
  and `T` are symmetric, `S⁻¹F` is braided.

## Main definitions

* `TauCeti.MonoidalActionCategory.locInclusion`: the inclusion `S ⥤ S⁻¹S`, `s ↦ (s, 𝟙_ S)`.
* `TauCeti.MonoidalActionCategory.locSwap`: the coordinate swap of `S⁻¹S`.
* `TauCeti.MonoidalActionCategory.toTensorLocSwap`: the morphism `𝟙_ ⟶ x ⊗ swap x`.
* `CategoryTheory.Functor.mapLoc`: the functor `S⁻¹F : S⁻¹S ⥤ T⁻¹T` induced by `F`.
* `CategoryTheory.Functor.mapLocIdIso` and `CategoryTheory.Functor.mapLocCompIso`: the
  isomorphisms `S⁻¹(𝟭 S) ≅ 𝟭 (S⁻¹S)` and `S⁻¹(F ⋙ G) ≅ S⁻¹F ⋙ S⁻¹G`.
* The instances making `S⁻¹F` monoidal for braided `F`, and braided for symmetric `S` and `T`.

## Implementation notes

The functor `S⁻¹F` uses only the monoidal structure of `F`: the unit and the tensorator of `F`
being isomorphisms is what makes it preserve identities and composition. The braiding of `F` is
used only for the monoidal structure of `S⁻¹F`, whose tensorator is the image of the
componentwise tensorator of `F` under the inclusion `T × T ⥤ T⁻¹T`.

## References

* D. Grayson, *Higher algebraic K-theory II (after Daniel Quillen)*, in *Algebraic K-theory
  (Evanston 1976)*, Lecture Notes in Math. 551, Springer, 1976, pp. 217–240.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Grad. Stud. Math. 145, AMS,
  2013, Chapter IV, Definition 4.2, p. IV.37.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti.MonoidalActionCategory

variable {S : Type u₁} [Category.{v₁} S] [MonoidalCategory S]

/-! ### The inclusion `s ↦ (s, 𝟙_ S)` -/

section Inclusion

variable (S) in
/-- The inclusion `S ⥤ S⁻¹S`, `s ↦ (s, 𝟙_ S)`: the section `s ↦ (s, 𝟙_ S)` of `S × S` followed
by the inclusion `S × S ⥤ S⁻¹S`. A morphism `f` goes to the translation by the unit of
`(f, 𝟙 (𝟙_ S))`. -/
@[expose, implicit_reducible]
def locInclusion : S ⥤ Loc S S :=
  Prod.sectL S (𝟙_ S) ⋙ inclusion S (S × S)

/-- The inclusion `S ⥤ S⁻¹S` sends `s` to `(s, 𝟙_ S)`. -/
@[simp]
lemma locInclusion_obj (s : S) : (locInclusion S).obj s = ⟨(s, 𝟙_ S)⟩ :=
  rfl

/-- The inclusion `S ⥤ S⁻¹S` sends `f` to the translation by the unit of `(f, 𝟙 (𝟙_ S))`. -/
lemma locInclusion_map {s t : S} (f : s ⟶ t) :
    (locInclusion S).map f = (inclusion S (S × S)).map (Prod.mkHom f (𝟙 (𝟙_ S))) :=
  rfl

section Braided

variable [BraidedCategory S]

/-- The inclusion `S ⥤ S⁻¹S`, `s ↦ (s, 𝟙_ S)`, is a monoidal functor. -/
instance : (locInclusion S).Monoidal :=
  inferInstanceAs (Prod.sectL S (𝟙_ S) ⋙ inclusion S (S × S)).Monoidal

/-- The unit morphism of the inclusion `S ⥤ S⁻¹S` is the identity. -/
@[simp]
lemma locInclusion_ε : ε (locInclusion S) = 𝟙 _ := by
  simp only [locInclusion, comp_ε, inclusion_ε, Prod.sectL_ε, Category.id_comp]
  exact (inclusion S (S × S)).map_id _

/-- The tensorator `(s, 𝟙_ S) ⊗ (t, 𝟙_ S) ⟶ (s ⊗ t, 𝟙_ S)` of the inclusion `S ⥤ S⁻¹S` is the
translation by the unit of the identity of `s ⊗ t` and the left unitor of `𝟙_ S`. -/
@[simp]
lemma locInclusion_μ (s t : S) :
    μ (locInclusion S) s t =
      (inclusion S (S × S)).map (Prod.mkHom (𝟙 (s ⊗ t)) (λ_ (𝟙_ S)).hom) := by
  simp only [locInclusion, comp_μ, inclusion_μ, Prod.sectL_μ]
  exact Category.id_comp _

end Braided

/-- The inclusion `S ⥤ S⁻¹S`, `s ↦ (s, 𝟙_ S)`, is a braided functor when `S` is symmetric. -/
instance [SymmetricCategory S] : (locInclusion S).Braided :=
  inferInstanceAs (Prod.sectL S (𝟙_ S) ⋙ inclusion S (S × S)).Braided

end Inclusion

/-! ### The coordinate swap -/

section Swap

variable (S) in
/-- The coordinate swap `S⁻¹S ⥤ S⁻¹S`, `(a, b) ↦ (b, a)`, induced by the swap of `S × S`, which
commutes with the diagonal action of `S`. -/
@[expose, implicit_reducible]
def locSwap : Loc S S ⥤ Loc S S :=
  (CategoryTheory.Prod.swap S S).mapMonoidalActionCategory

/-- The coordinate swap sends `(a, b)` to `(b, a)`. -/
@[simp]
lemma locSwap_obj (x : Loc S S) : (locSwap S).obj x = ⟨(x.of.2, x.of.1)⟩ :=
  rfl

/-- The coordinate swap sends the morphism represented by `(t, φ)` to the morphism represented by
`(t, (φ.2, φ.1))`. -/
@[simp]
lemma locSwap_map_homMk {x y : Loc S S} (t : S) (φ : t ⊙ₗ x.of ⟶ y.of) :
    (locSwap S).map (homMk t φ) =
      homMk (x := ⟨(x.of.2, x.of.1)⟩) (y := ⟨(y.of.2, y.of.1)⟩) t (Prod.mkHom φ.2 φ.1) :=
  (Functor.mapMonoidalActionCategory_map_homMk _ t φ).trans
    (congrArg (homMk t) (Category.id_comp _))

/-- The coordinate swap of `S⁻¹S` is an involution: `swap ⋙ swap ≅ 𝟭`, with identity
components. -/
def locSwapCompLocSwapIso : locSwap S ⋙ locSwap S ≅ 𝟭 (Loc S S) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
    induction f using hom_induction with | homMk t φ => ?_
    simp only [Functor.comp_map, locSwap_map_homMk, Iso.refl_hom, Category.comp_id,
      Category.id_comp, Functor.id_map]
    -- `Prod.mkHom φ.1 φ.2` is `φ` by eta for pairs
    rfl

/-- The components of `locSwapCompLocSwapIso` are identities. -/
@[simp]
lemma locSwapCompLocSwapIso_hom_app (x : Loc S S) :
    (locSwapCompLocSwapIso (S := S)).hom.app x = 𝟙 _ :=
  (rfl)

/-- The components of the inverse of `locSwapCompLocSwapIso` are identities. -/
@[simp]
lemma locSwapCompLocSwapIso_inv_app (x : Loc S S) :
    (locSwapCompLocSwapIso (S := S)).inv.app x = 𝟙 _ :=
  (rfl)

variable [BraidedCategory S]

/-- For an object `x = (a, b)` of `S⁻¹S`, the morphism `𝟙_ ⟶ x ⊗ swap x = (a ⊗ b, b ⊗ a)`
represented by `t = a ⊗ b`, with the right unitor `t ⊗ 𝟙_ S ≅ a ⊗ b` in the first factor and the
right unitor followed by the braiding `t ⊗ 𝟙_ S ≅ b ⊗ a` in the second. So `x ⊗ swap x` lies in
the connected component of the unit. These morphisms are chosen object by object; no naturality in
`x` is asserted. -/
def toTensorLocSwap (x : Loc S S) : 𝟙_ (Loc S S) ⟶ x ⊗ (locSwap S).obj x :=
  homMk (x.of.1 ⊗ x.of.2) (Prod.mkHom (ρ_ _).hom ((ρ_ _).hom ≫ (β_ x.of.1 x.of.2).hom))

end Swap

end TauCeti.MonoidalActionCategory

/-! ### The functor `S⁻¹F` -/

namespace CategoryTheory.Functor

open TauCeti TauCeti.MonoidalActionCategory

variable {S : Type u₁} [Category.{v₁} S] [MonoidalCategory S]
  {T : Type u₂} [Category.{v₂} T] [MonoidalCategory T]
  {U : Type u₃} [Category.{v₃} U] [MonoidalCategory U]

/-- A monoidal functor `F : S ⥤ T` induces `S⁻¹F : S⁻¹S ⥤ T⁻¹T`, `(a, b) ↦ (F a, F b)`, sending the
morphism represented by `(t, φ)` to the morphism represented by `(F t, μ ≫ F φ)`, where
`μ : F t ⊗ F a ⟶ F (t ⊗ a)` is the tensorator of `F` in each factor. The inverses of the unit and
of the tensorator of `F` reindex the representatives of identities and composites. -/
@[expose, implicit_reducible, simps obj]
def mapLoc (F : S ⥤ T) [F.Monoidal] : Loc S S ⥤ Loc T T where
  obj x := ⟨(F.prod F).obj x.of⟩
  map {x y} := homLift (fun t φ ↦ homMk (x := ⟨(F.prod F).obj x.of⟩)
      (y := ⟨(F.prod F).obj y.of⟩) (F.obj t)
      (Prod.mkHom (μ F t x.of.1) (μ F t x.of.2) ≫ (F.prod F).map φ))
    fun _ _ e _ ↦ (loc_homMk_eq_homMk_iff _ _).2 ⟨F.mapIso e, by simp, by simp⟩
  map_id x := by
    simp only [id_eq_homMk, homLift_homMk]
    exact (loc_homMk_eq_homMk_iff _ _).2 ⟨(Monoidal.εIso F).symm, by simp, by simp⟩
  map_comp f g := by
    induction f using hom_induction with | homMk s φ => ?_
    induction g using hom_induction with | homMk t ψ => ?_
    simp only [homMk_comp_homMk, homLift_homMk]
    exact ((loc_homMk_eq_homMk_iff _ _).2 ⟨Monoidal.μIso F t s, by simp, by simp⟩).symm

section Functoriality

variable (F : S ⥤ T) [F.Monoidal]

/-- `S⁻¹F` sends the morphism represented by `(t, φ)` to the morphism represented by
`(F t, μ ≫ F φ)`, with the tensorator `μ` of `F` taken in each factor. -/
@[simp]
lemma mapLoc_map_homMk {x y : Loc S S} (t : S) (φ : t ⊙ₗ x.of ⟶ y.of) :
    F.mapLoc.map (homMk t φ) =
      homMk (x := ⟨(F.prod F).obj x.of⟩) (y := ⟨(F.prod F).obj y.of⟩) (F.obj t)
        (Prod.mkHom (μ F t x.of.1) (μ F t x.of.2) ≫ (F.prod F).map φ) :=
  homLift_homMk _ _ t φ

/-- `S⁻¹F` sends the translation by the unit of a morphism `f` of `S × S` to the translation by the
unit of `(F f.1, F f.2)`. -/
@[simp]
lemma mapLoc_map_inclusion_map {x y : S × S} (f : x ⟶ y) :
    F.mapLoc.map ((inclusion S (S × S)).map f) = (inclusion T (T × T)).map ((F.prod F).map f) := by
  rw [inclusion_map, inclusion_map, mapLoc_map_homMk]
  exact (loc_homMk_eq_homMk_iff _ _).2 ⟨(Monoidal.εIso F).symm, by simp, by simp⟩

variable (S) in
/-- `S⁻¹(𝟭 S) ≅ 𝟭 (S⁻¹S)`, with identity components. -/
def mapLocIdIso : (𝟭 S).mapLoc ≅ 𝟭 (Loc S S) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
    induction f using hom_induction with | homMk t φ => ?_
    simp only [mapLoc_map_homMk, Iso.refl_hom, Category.comp_id, Category.id_comp,
      Functor.id_map]
    -- the tensorator of `𝟭 S` is the identity, and `(𝟭 S).prod (𝟭 S)` is the identity on maps
    exact congrArg (homMk t) (Category.id_comp φ)

/-- `S⁻¹(F ⋙ G) ≅ S⁻¹F ⋙ S⁻¹G`, with identity components. -/
def mapLocCompIso (G : T ⥤ U) [G.Monoidal] : (F ⋙ G).mapLoc ≅ F.mapLoc ⋙ G.mapLoc :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
    induction f using hom_induction with | homMk t φ => ?_
    simp only [Functor.comp_map, mapLoc_map_homMk, Iso.refl_hom, Category.comp_id,
      Category.id_comp]
    exact (loc_homMk_eq_homMk_iff _ _).2 ⟨Iso.refl _, by simp, by simp⟩

/-- The components of `mapLocIdIso` are identities. -/
@[simp]
lemma mapLocIdIso_hom_app (x : Loc S S) : (mapLocIdIso S).hom.app x = 𝟙 _ :=
  (rfl)

/-- The components of the inverse of `mapLocIdIso` are identities. -/
@[simp]
lemma mapLocIdIso_inv_app (x : Loc S S) : (mapLocIdIso S).inv.app x = 𝟙 _ :=
  (rfl)

/-- The components of `mapLocCompIso` are identities. -/
@[simp]
lemma mapLocCompIso_hom_app (G : T ⥤ U) [G.Monoidal] (x : Loc S S) :
    (F.mapLocCompIso G).hom.app x = 𝟙 _ :=
  (rfl)

/-- The components of the inverse of `mapLocCompIso` are identities. -/
@[simp]
lemma mapLocCompIso_inv_app (G : T ⥤ U) [G.Monoidal] (x : Loc S S) :
    (F.mapLocCompIso G).inv.app x = 𝟙 _ :=
  (rfl)

end Functoriality

/-! ### The monoidal structure of `S⁻¹F` -/

section Braided

variable [BraidedCategory S] [BraidedCategory T]

/-- The identity in each factor behind the naturality of the tensorator of `S⁻¹F`: for a lax
braided functor `F` and morphisms `φ : t ⊗ a ⟶ a'` and `ψ : t' ⊗ b ⟶ b'`, moving the tensorators
of `F` past `tensorμ` and past `φ ⊗ ψ`. -/
private lemma whiskerRight_μ_comp_whiskerLeft_μ_comp_μ_comp_map_tensorμ (F : S ⥤ T)
    [F.LaxBraided] {t t' a b a' b' : S} (φ : t ⊗ a ⟶ a') (ψ : t' ⊗ b ⟶ b') :
    μ F t t' ▷ (F.obj a ⊗ F.obj b) ≫ F.obj (t ⊗ t') ◁ μ F a b ≫ μ F (t ⊗ t') (a ⊗ b) ≫
        F.map (tensorμ t t' a b) ≫ F.map (φ ⊗ₘ ψ) =
      tensorμ (F.obj t) (F.obj t') (F.obj a) (F.obj b) ≫
        ((μ F t a ≫ F.map φ) ⊗ₘ (μ F t' b ≫ F.map ψ)) ≫ μ F a' b' := by
  rw [← tensorHom_def_assoc, ← tensorμ_comp_μ_tensorHom_μ_comp_μ_assoc, ← μ_natural,
    tensorHom_comp_tensorHom_assoc]

variable (F : S ⥤ T) [F.Braided]

/-- For a braided functor `F`, the functor `S⁻¹F` commutes with the tensor product of morphisms up
to the images under the inclusion `T × T ⥤ T⁻¹T` of the componentwise tensorator of `F`. This is
the naturality, in both variables at once, of the tensorator of `S⁻¹F`. -/
lemma mapLoc_map_tensorHom_comp_inclusion_map_μ {x x' y y' : Loc S S} (f : x ⟶ x')
    (g : y ⟶ y') :
    (F.mapLoc.map f ⊗ₘ F.mapLoc.map g) ≫ (inclusion T (T × T)).map (μ (F.prod F) x'.of y'.of) =
      (inclusion T (T × T)).map (μ (F.prod F) x.of y.of) ≫ F.mapLoc.map (f ⊗ₘ g) := by
  induction f using hom_induction with | homMk t φ => ?_
  induction g using hom_induction with | homMk t' ψ => ?_
  simp only [mapLoc_map_homMk, loc_homMk_tensorHom_homMk, homMk_comp_inclusion_map,
    inclusion_map_comp_homMk]
  refine (loc_homMk_eq_homMk_iff _ _).2 ⟨Monoidal.μIso F t t', ?_, ?_⟩
  · simp only [Monoidal.μIso_hom, Category.assoc, prod_comp, locTensorμ_fst,
      prodMonoidal_tensorHom, prod_actionHomRight, selfLeftAction_actionHomRight,
      Functor.prod_μ_fst, Functor.prod_map, Functor.map_comp]
    exact whiskerRight_μ_comp_whiskerLeft_μ_comp_μ_comp_map_tensorμ F φ.1 ψ.1
  · simp only [Monoidal.μIso_hom, Category.assoc, prod_comp, locTensorμ_snd,
      prodMonoidal_tensorHom, prod_actionHomRight, selfLeftAction_actionHomRight,
      selfLeftAction_actionHomLeft, Functor.prod_μ_snd, Functor.prod_map, Functor.map_comp]
    exact whiskerRight_μ_comp_whiskerLeft_μ_comp_μ_comp_map_tensorμ F φ.2 ψ.2

/-- For a braided functor `F`, the functor `S⁻¹F` is monoidal. Its unit morphism and tensorator
are the images under the inclusion `T × T ⥤ T⁻¹T` of the unit morphism and tensorator of `F`
taken in each factor. -/
instance : F.mapLoc.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (inclusion T (T × T)).mapIso (Monoidal.εIso (F.prod F))
      μIso x y := (inclusion T (T × T)).mapIso (Monoidal.μIso (F.prod F) x.of y.of)
      μIso_hom_natural_left f z := by
        simpa using F.mapLoc_map_tensorHom_comp_inclusion_map_μ f (𝟙 z)
      μIso_hom_natural_right z f := by
        simpa using F.mapLoc_map_tensorHom_comp_inclusion_map_μ (𝟙 z) f
      associativity x y z := by
        simp only [Functor.mapIso_hom, loc_whiskerRight_def, loc_whiskerLeft_def,
          id_eq_inclusion_map, inclusion_map_tensorHom_inclusion_map, loc_associator_hom,
          mapLoc_map_inclusion_map, ← Functor.map_comp]
        exact congrArg _ (by
          rw [tensorHom_id, id_tensorHom]; exact LaxMonoidal.associativity (F.prod F) _ _ _)
      left_unitality x := by
        simp only [Functor.mapIso_hom, loc_whiskerRight_def, id_eq_inclusion_map,
          inclusion_map_tensorHom_inclusion_map, loc_leftUnitor_hom, mapLoc_map_inclusion_map,
          ← Functor.map_comp]
        exact congrArg _ (by rw [tensorHom_id]; exact LaxMonoidal.left_unitality (F.prod F) _)
      right_unitality x := by
        simp only [Functor.mapIso_hom, loc_whiskerLeft_def, id_eq_inclusion_map,
          inclusion_map_tensorHom_inclusion_map, loc_rightUnitor_hom, mapLoc_map_inclusion_map,
          ← Functor.map_comp]
        exact congrArg _ (by rw [id_tensorHom]; exact LaxMonoidal.right_unitality (F.prod F) _) }

/-- The unit morphism of `S⁻¹F` is the image under the inclusion `T × T ⥤ T⁻¹T` of the unit
morphism of `F` taken in each factor. -/
@[simp]
lemma mapLoc_ε : ε F.mapLoc = (inclusion T (T × T)).map (ε (F.prod F)) :=
  (rfl)

/-- The tensorator of `S⁻¹F` is the image under the inclusion `T × T ⥤ T⁻¹T` of the tensorator of
`F` taken in each factor. -/
@[simp]
lemma mapLoc_μ (x y : Loc S S) :
    μ F.mapLoc x y = (inclusion T (T × T)).map (μ (F.prod F) x.of y.of) :=
  (rfl)

/-- The inverse unit morphism of `S⁻¹F` is the image under the inclusion `T × T ⥤ T⁻¹T` of the
inverse unit morphism of `F` taken in each factor. -/
@[simp]
lemma mapLoc_η : η F.mapLoc = (inclusion T (T × T)).map (η (F.prod F)) :=
  (rfl)

/-- The inverse tensorator of `S⁻¹F` is the image under the inclusion `T × T ⥤ T⁻¹T` of the
inverse tensorator of `F` taken in each factor. -/
@[simp]
lemma mapLoc_δ (x y : Loc S S) :
    δ F.mapLoc x y = (inclusion T (T × T)).map (δ (F.prod F) x.of y.of) :=
  (rfl)

/-- The isomorphism `S⁻¹(𝟭 S) ≅ 𝟭 (S⁻¹S)` is monoidal. -/
instance : (mapLocIdIso S).hom.IsMonoidal where
  unit := by
    rw [mapLoc_ε, show ε ((𝟭 S).prod (𝟭 S)) = 𝟙 _ from Prod.hom_ext (by simp) (by simp),
      Functor.map_id, mapLocIdIso_hom_app, Category.comp_id]
    -- the unit morphism of `𝟭 (Loc S S)` is the identity of `𝟙_ (Loc S S) = ⟨(𝟙_ S, 𝟙_ S)⟩`
    rfl
  tensor x y := by
    rw [mapLoc_μ, show μ ((𝟭 S).prod (𝟭 S)) x.of y.of = 𝟙 _ from
      Prod.hom_ext (by simp) (by simp), Functor.map_id]
    simp only [mapLocIdIso_hom_app, Category.comp_id, id_tensorHom_id, LaxMonoidal.id_μ]
    -- `(𝟭 S).mapLoc.obj x ⊗ (𝟭 S).mapLoc.obj y` is `x ⊗ y` by definition
    rfl

/-- The isomorphism `S⁻¹(F ⋙ G) ≅ S⁻¹F ⋙ S⁻¹G` is monoidal. -/
instance [BraidedCategory U] (G : T ⥤ U) [G.Braided] : (F.mapLocCompIso G).hom.IsMonoidal where
  unit := by
    simp only [mapLocCompIso_hom_app, Category.comp_id, comp_ε, mapLoc_ε,
      mapLoc_map_inclusion_map, ← Functor.map_comp]
    exact congrArg _ (Prod.hom_ext (by simp) (by simp))
  tensor x y := by
    simp only [mapLocCompIso_hom_app, Category.comp_id, comp_μ, mapLoc_μ,
      mapLoc_map_inclusion_map, ← Functor.map_comp, id_tensorHom_id, Category.id_comp]
    exact congrArg _ (Prod.hom_ext (by simp) (by simp))

end Braided

/-- For symmetric `S` and `T` and a braided functor `F`, the functor `S⁻¹F` is braided: in each
factor its compatibility with the symmetries is that of `F`. -/
instance [SymmetricCategory S] [SymmetricCategory T] (F : S ⥤ T) [F.Braided] :
    F.mapLoc.Braided where
  braided x y := by
    simp only [mapLoc_μ, loc_braiding_hom, mapLoc_map_inclusion_map, ← Functor.map_comp]
    exact congrArg _ (Prod.hom_ext (LaxBraided.braided (F := F) _ _)
      (LaxBraided.braided (F := F) _ _))

end CategoryTheory.Functor
