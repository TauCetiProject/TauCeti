/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Subfunctor.Equalizer
public import TauCeti.CategoryTheory.Yoneda.Cofan
public import TauCeti.GroupTheory.CrossedCocycle.Functor

/-!
# Crossed cocycles as a corepresentable functor

Let `P` be a functor from a category `C` to groups, and let a monoid `Γ` act on each group `P(X)`
compatibly with the maps of `P`. Suppose that the points of `P` are corepresented by `A`. Then
tuples of points indexed by `Γ` are morphisms out of the coproduct of `Γ` copies of `A`, and the
crossed cocycle identities `c (γ * δ) = c γ * γ (c δ)` say that two morphisms from the coproduct of
`Γ × Γ` copies of `A` agree. So the functor of crossed cocycles is corepresented by a coequalizer of
these two morphisms. No presentation of `Γ` is needed. For `C` the category of commutative algebras
and `P` the points of an affine group, this coequalizer is the coordinate ring of the scheme of
crossed cocycles.

## Main definitions

* `TauCeti.crossedCocycleFunctor.relationLeft`, `TauCeti.crossedCocycleFunctor.relationRight`: the
  two morphisms that express the two sides of the cocycle identity.
* `TauCeti.crossedCocycleFunctor.corepresentableByCofork`: a colimit cofork of these morphisms
  corepresents the functor of crossed cocycles.
* `TauCeti.crossedCocycleFunctor.corepresentableByCoequalizer`: the same for the coequalizer of two
  maps between coproducts.
* `TauCeti.crossedCocycleFunctor.universalCocycle`: the crossed cocycle classified by the identity.
* `TauCeti.crossedCocycleFunctor.coequalizerUniversalCocycle`: the same for the coequalizer.

## Main results

* `TauCeti.crossedCocycleFunctor.universalCocycle_apply`: its value at `γ` is the point classified
  by the `γ`-th injection followed by the cofork map.
* `TauCeti.crossedCocycleFunctor.universalCocycle_map`: the cocycle classified by `f` is the change
  of coefficients of the universal cocycle along `P f`.
* `TauCeti.crossedCocycleFunctor.inj_π_comp_corepresentableByCofork_homEquiv_symm`: the morphism
  classifying a cocycle `z` is the morphism that classifies `z γ` on the `γ`-th copy of `A`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section VIII.3.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u u₁ w

namespace TauCeti.crossedCocycleFunctor

variable {C : Type u} [Category.{v} C] {Γ : Type w} [Monoid Γ] (P : C ⥤ _root_.GrpCat.{u₁})
  (φ : ∀ X, Γ →* MulAut (P.obj X))
  (hφ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (γ : Γ) (n : P.obj X),
    P.map f (φ X γ n) = φ Y γ (P.map f n))
  {A : C} (e : (P ⋙ forget _root_.GrpCat).CorepresentableBy A)
  (c : Cofan fun _ : Γ ↦ A) (d : Cofan fun _ : Γ × Γ ↦ A) (hd : IsColimit d)

/-- The morphism between coproducts of copies of `A` that sends the copy indexed by `(γ, δ)` to
the copy indexed by `γ * δ`. It expresses the left side `x (γ * δ)` of the cocycle identity. -/
def relationLeft : d.pt ⟶ c.pt :=
  Cofan.IsColimit.desc hd fun g ↦ c.inj (g.1 * g.2)

/-- The `(γ, δ)`-th injection followed by `relationLeft` is the injection at `γ * δ`. -/
@[reassoc (attr := simp)]
theorem inj_relationLeft (γ δ : Γ) : d.inj (γ, δ) ≫ relationLeft c d hd = c.inj (γ * δ) :=
  Cofan.IsColimit.fac hd _ _

/-- The morphism between coproducts of copies of `A` that expresses the right side
`x γ * γ (x δ)` of the cocycle identity: on the copy indexed by `(γ, δ)` it classifies the product
of the point at `γ` with the action of `γ` on the point at `δ`. -/
def relationRight : d.pt ⟶ c.pt :=
  Cofan.IsColimit.desc hd fun g ↦ e.homEquiv.symm
    (id (α := P.obj c.pt) (e.homEquiv (c.inj g.1)) * φ c.pt g.1 (e.homEquiv (c.inj g.2)))

/-- The `(γ, δ)`-th injection followed by `relationRight` is the morphism that classifies the
product of the point at `γ` with the action of `γ` on the point at `δ`. -/
@[reassoc (attr := simp)]
theorem inj_relationRight (γ δ : Γ) :
    d.inj (γ, δ) ≫ relationRight P φ e c d hd = e.homEquiv.symm
      (id (α := P.obj c.pt) (e.homEquiv (c.inj γ)) * φ c.pt γ (e.homEquiv (c.inj δ))) :=
  Cofan.IsColimit.fac hd _ _

/-- The `(γ, δ)`-th injection followed by `relationRight` classifies the product of the point at
`γ` with the action of `γ` on the point at `δ`. -/
theorem homEquiv_inj_relationRight (γ δ : Γ) :
    e.homEquiv (d.inj (γ, δ) ≫ relationRight P φ e c d hd) =
      id (α := P.obj c.pt) (e.homEquiv (c.inj γ)) * φ c.pt γ (e.homEquiv (c.inj δ)) := by
  rw [inj_relationRight, Equiv.apply_symm_apply]

/-- The left side `x ↦ (x (γ * δ))` of the cocycle identity, as a natural transformation between
functors of tuples of points. -/
private def lhs : FunctorToTypes.pi (fun _ : Γ ↦ P ⋙ forget _root_.GrpCat) ⟶
    FunctorToTypes.pi (fun _ : Γ × Γ ↦ P ⋙ forget _root_.GrpCat) where
  app _ := ↾fun x (g : Γ × Γ) ↦ x (g.1 * g.2)

/-- The value of `lhs` at `(γ, δ)` is the point at `γ * δ`. -/
@[simp]
private theorem lhs_app_apply (X : C) (x : ∀ _ : Γ, P.obj X) (γ δ : Γ) :
    (lhs P).app X x (γ, δ) = x (γ * δ) :=
  rfl

/-- The right side `x ↦ (x γ * γ (x δ))` of the cocycle identity, as a natural transformation
between functors of tuples of points. -/
private def rhs : FunctorToTypes.pi (fun _ : Γ ↦ P ⋙ forget _root_.GrpCat) ⟶
    FunctorToTypes.pi (fun _ : Γ × Γ ↦ P ⋙ forget _root_.GrpCat) where
  app X := ↾fun x (g : Γ × Γ) ↦ id (α := P.obj X) (x g.1) * φ X g.1 (x g.2)
  naturality X _ f := ConcreteCategory.hom_ext _ _ fun x ↦ funext fun (g : Γ × Γ) ↦
    -- Both sides unfold to the values of `P.map f`, which is a compatible group homomorphism.
    ((map_mul (P.map f).hom (id (α := P.obj X) (x g.1)) (φ X g.1 (x g.2))).trans
      (congrArg _ (hφ f g.1 (x g.2)))).symm

/-- The value of `rhs` at `(γ, δ)` is the point at `γ` times the action of `γ` on the point at
`δ`. -/
@[simp]
private theorem rhs_app_apply (X : C) (x : ∀ _ : Γ, P.obj X) (γ δ : Γ) :
    (rhs P φ hφ).app X x (γ, δ) = id (α := P.obj X) (x γ) * φ X γ (x δ) :=
  rfl

variable (hc : IsColimit c)
  {κ : Cofork (relationLeft c d hd) (relationRight P φ e c d hd)} (hκ : IsColimit κ)

/-- Let the points of `P` be corepresented by `A`, and let `c` and `d` be colimit cofans of `Γ` and
`Γ × Γ` copies of `A`. Then a colimit cofork of `relationLeft` and `relationRight` corepresents the
functor of crossed cocycles of `Γ` with values in `P`. -/
def corepresentableByCofork : (crossedCocycleFunctor P φ hφ).CorepresentableBy κ.pt :=
  let E := Functor.CorepresentableBy.cofan (fun _ ↦ e) c hc
  let E' := Functor.CorepresentableBy.cofan (fun _ ↦ e) d hd
  have hp : E'.homEquiv (relationLeft c d hd) = (lhs P).app c.pt (E.homEquiv (𝟙 c.pt)) :=
    funext fun ⟨γ, δ⟩ ↦ by
      simp only [E, E', Functor.CorepresentableBy.cofan_homEquiv_apply, lhs_app_apply,
        inj_relationLeft, Category.comp_id]
  have hq : E'.homEquiv (relationRight P φ e c d hd) =
      (rhs P φ hφ).app c.pt (E.homEquiv (𝟙 c.pt)) :=
    funext fun ⟨γ, δ⟩ ↦ by
      simp only [E, E', Functor.CorepresentableBy.cofan_homEquiv_apply, rhs_app_apply,
        homEquiv_inj_relationRight, Category.comp_id]
  let K := Functor.CorepresentableBy.equalizerOfIsColimit E E' hp hq hκ
  { homEquiv {B} := K.homEquiv.trans
      { toFun x := (⟨fun γ ↦ x.val γ, fun γ δ ↦
          congrFun ((Subfunctor.mem_equalizer_top_iff _).1 x.property) (γ, δ)⟩ :
            CrossedCocycle (φ B))
        invFun := fun z : CrossedCocycle (φ B) ↦
          ⟨⇑z, (Subfunctor.mem_equalizer_top_iff _).2
            (funext fun (g : Γ × Γ) ↦ CrossedCocycle.apply_mul z g.1 g.2)⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    homEquiv_comp g f := by
      refine Eq.trans ?_ (crossedCocycleFunctor_map_eq_map P φ hφ g _).symm
      refine CrossedCocycle.ext fun γ ↦ ?_
      refine Eq.trans ?_ (CrossedCocycle.map_apply _ _ _ γ).symm
      -- The subfunctor of the equalizer maps tuples entrywise by `P.map g`.
      exact congrFun (congrArg Subtype.val (K.homEquiv_comp g f)) γ }

/-- The cocycle that a morphism `f` classifies takes at `γ` the point classified by the `γ`-th
injection, followed by the cofork map and by `f`. -/
@[simp]
theorem corepresentableByCofork_homEquiv_apply {B : C} (f : κ.pt ⟶ B) (γ : Γ) :
    DFunLike.coe (F := CrossedCocycle (φ B))
        ((corepresentableByCofork P φ hφ e c d hd hc hκ).homEquiv f) γ =
      e.homEquiv (c.inj γ ≫ κ.π ≫ f) := by
  -- The value is the `γ`-th entry of the tuple underlying the point of the equalizer subfunctor.
  refine congrFun ((Functor.CorepresentableBy.equalizerOfIsColimit_homEquiv_coe _ _ _ _ hκ f).trans
    (Functor.CorepresentableBy.cofan_homEquiv_apply _ c hc _)) γ

/-- The morphism that classifies a crossed cocycle `z` sends the `γ`-th injection, followed by
the cofork map, to the morphism that classifies `z γ`. -/
@[reassoc (attr := simp)]
theorem inj_π_comp_corepresentableByCofork_homEquiv_symm {B : C} (z : CrossedCocycle (φ B))
    (γ : Γ) :
    c.inj γ ≫ κ.π ≫ (corepresentableByCofork P φ hφ e c d hd hc hκ).homEquiv.symm z =
      e.homEquiv.symm (z γ) := by
  rw [Equiv.eq_symm_apply]
  -- The points of `crossedCocycleFunctor P φ hφ` at `B` are the crossed cocycles of `φ B`.
  exact (corepresentableByCofork_homEquiv_apply P φ hφ e c d hd hc hκ _ γ).symm.trans
    (congrArg (fun w : CrossedCocycle (φ B) ↦ w γ) (Equiv.apply_symm_apply _ z))

/-- The universal crossed cocycle: the cocycle with values in `P κ.pt` that the identity of the
point of the cofork classifies. -/
def universalCocycle : CrossedCocycle (φ κ.pt) :=
  (corepresentableByCofork P φ hφ e c d hd hc hκ).homEquiv (𝟙 κ.pt)

/-- The identity classifies the universal crossed cocycle. -/
@[simp]
theorem corepresentableByCofork_homEquiv_id :
    (corepresentableByCofork P φ hφ e c d hd hc hκ).homEquiv (𝟙 κ.pt) =
      universalCocycle P φ hφ e c d hd hc hκ :=
  (rfl)

/-- The morphism that classifies the universal crossed cocycle is the identity. -/
@[simp]
theorem corepresentableByCofork_homEquiv_symm_universalCocycle :
    (corepresentableByCofork P φ hφ e c d hd hc hκ).homEquiv.symm
      (universalCocycle P φ hφ e c d hd hc hκ) = 𝟙 κ.pt :=
  Equiv.symm_apply_apply _ _

/-- The universal crossed cocycle takes at `γ` the point classified by the `γ`-th injection
followed by the cofork map. -/
@[simp]
theorem universalCocycle_apply (γ : Γ) :
    universalCocycle P φ hφ e c d hd hc hκ γ = e.homEquiv (c.inj γ ≫ κ.π) := by
  rw [universalCocycle, corepresentableByCofork_homEquiv_apply, Category.comp_id]

/-- The cocycle that a morphism `f` classifies is the change of coefficients of the universal
crossed cocycle along `P f`. -/
theorem universalCocycle_map {B : C} (f : κ.pt ⟶ B) :
    (universalCocycle P φ hφ e c d hd hc hκ).map (P.map f).hom (hφ f) =
      (corepresentableByCofork P φ hφ e c d hd hc hκ).homEquiv f :=
  ((corepresentableByCofork P φ hφ e c d hd hc hκ).homEquiv_eq f).symm

section Coequalizer

variable [HasCoproduct fun _ : Γ ↦ A] [HasCoproduct fun _ : Γ × Γ ↦ A]
  [HasCoequalizer
    (relationLeft (Cofan.mk _ (Sigma.ι fun _ : Γ ↦ A)) _
      (coproductIsCoproduct fun _ : Γ × Γ ↦ A))
    (relationRight P φ e (Cofan.mk _ (Sigma.ι fun _ : Γ ↦ A)) _
      (coproductIsCoproduct fun _ : Γ × Γ ↦ A))]

/-- If the points of `P` are corepresented by `A`, then the crossed cocycles of `Γ` with values in
`P` are corepresented by the coequalizer of the two maps `∐_{Γ × Γ} A ⟶ ∐_Γ A` given by
`relationLeft` and `relationRight`. -/
noncomputable def corepresentableByCoequalizer :
    (crossedCocycleFunctor P φ hφ).CorepresentableBy
      (coequalizer
        (relationLeft (Cofan.mk _ (Sigma.ι fun _ : Γ ↦ A)) _
          (coproductIsCoproduct fun _ : Γ × Γ ↦ A))
        (relationRight P φ e (Cofan.mk _ (Sigma.ι fun _ : Γ ↦ A)) _
          (coproductIsCoproduct fun _ : Γ × Γ ↦ A))) :=
  corepresentableByCofork P φ hφ e _ _ _ (coproductIsCoproduct _)
    (κ := Cofork.ofπ (coequalizer.π _ _) (coequalizer.condition _ _))
    (coequalizerIsCoequalizer _ _)

/-- The cocycle that a morphism `f` out of the coequalizer classifies takes at `γ` the point
classified by `Sigma.ι _ γ`, followed by the coequalizer map and by `f`. -/
@[simp]
theorem corepresentableByCoequalizer_homEquiv_apply {B : C} (f) (γ : Γ) :
    DFunLike.coe (F := CrossedCocycle (φ B))
        ((corepresentableByCoequalizer P φ hφ e).homEquiv (Y := B) f) γ =
      e.homEquiv (Sigma.ι (fun _ : Γ ↦ A) γ ≫ coequalizer.π _ _ ≫ f) :=
  corepresentableByCofork_homEquiv_apply P φ hφ e _ _ _ (coproductIsCoproduct _)
    (κ := Cofork.ofπ (coequalizer.π _ _) (coequalizer.condition _ _))
    (coequalizerIsCoequalizer _ _) f γ

/-- The morphism out of the coequalizer that classifies a crossed cocycle `z` sends `Sigma.ι _ γ`,
followed by the coequalizer map, to the morphism that classifies `z γ`. -/
@[reassoc (attr := simp)]
theorem ι_π_comp_corepresentableByCoequalizer_homEquiv_symm {B : C}
    (z : CrossedCocycle (φ B)) (γ : Γ) :
    Sigma.ι (fun _ : Γ ↦ A) γ ≫ coequalizer.π _ _ ≫
        (corepresentableByCoequalizer P φ hφ e).homEquiv.symm z =
      e.homEquiv.symm (z γ) := by
  rw [Equiv.eq_symm_apply]
  -- The points of `crossedCocycleFunctor P φ hφ` at `B` are the crossed cocycles of `φ B`.
  exact (corepresentableByCoequalizer_homEquiv_apply P φ hφ e _ γ).symm.trans
    (congrArg (fun w : CrossedCocycle (φ B) ↦ w γ) (Equiv.apply_symm_apply _ z))

/-- The universal crossed cocycle with values in `P` at the coequalizer: the cocycle that the
identity classifies. -/
noncomputable def coequalizerUniversalCocycle :
    CrossedCocycle (φ
      (coequalizer
        (relationLeft (Cofan.mk _ (Sigma.ι fun _ : Γ ↦ A)) _
          (coproductIsCoproduct fun _ : Γ × Γ ↦ A))
        (relationRight P φ e (Cofan.mk _ (Sigma.ι fun _ : Γ ↦ A)) _
          (coproductIsCoproduct fun _ : Γ × Γ ↦ A)))) :=
  (corepresentableByCoequalizer P φ hφ e).homEquiv (𝟙 _)

/-- The identity of the coequalizer classifies the universal crossed cocycle. -/
@[simp]
theorem corepresentableByCoequalizer_homEquiv_id :
    (corepresentableByCoequalizer P φ hφ e).homEquiv (𝟙 _) =
      coequalizerUniversalCocycle P φ hφ e :=
  (rfl)

/-- The morphism out of the coequalizer that classifies the universal crossed cocycle is the
identity. -/
@[simp]
theorem corepresentableByCoequalizer_homEquiv_symm_coequalizerUniversalCocycle :
    (corepresentableByCoequalizer P φ hφ e).homEquiv.symm
      (coequalizerUniversalCocycle P φ hφ e) = 𝟙 _ :=
  Equiv.symm_apply_apply _ _

/-- The universal crossed cocycle at the coequalizer takes at `γ` the point classified by
`Sigma.ι _ γ` followed by the coequalizer map. -/
@[simp]
theorem coequalizerUniversalCocycle_apply (γ : Γ) :
    coequalizerUniversalCocycle P φ hφ e γ =
      e.homEquiv (Sigma.ι (fun _ : Γ ↦ A) γ ≫ coequalizer.π _ _) := by
  rw [coequalizerUniversalCocycle, corepresentableByCoequalizer_homEquiv_apply, Category.comp_id]

/-- The cocycle that a morphism `f` out of the coequalizer classifies is the change of coefficients
of the universal crossed cocycle along `P f`. -/
theorem coequalizerUniversalCocycle_map {B : C} (f) :
    (coequalizerUniversalCocycle P φ hφ e).map (P.map f).hom (hφ (Y := B) f) =
      (corepresentableByCoequalizer P φ hφ e).homEquiv f :=
  ((corepresentableByCoequalizer P φ hφ e).homEquiv_eq f).symm

end Coequalizer

end TauCeti.crossedCocycleFunctor
