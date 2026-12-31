/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Yoneda
public import TauCeti.CategoryTheory.Yoneda
public import TauCeti.GroupTheory.CrossedCocycle.Basic

/-!
# The functor of crossed cocycles with values in a group-valued functor

Let `P` be a functor from a category `C` to groups, and let a monoid `Γ` act on each group `P(X)`
by automorphisms `φ_X : Γ →* MulAut (P X)`, compatibly with the maps of `P`:
`P(f) (φ_X γ n) = φ_Y γ (P(f) n)` for `f : X ⟶ Y`. Then `X ↦ CrossedCocycle (φ_X)` is a functor
from `C` to types, acting on a morphism `f` by change of coefficients along `P(f)`. For `C` a
category of algebras and `P` the points of an affine group, this is the functor of points of the
scheme of crossed cocycles.

Restriction along a monoid homomorphism `η : Δ →* Γ` is a natural transformation to the functor of
crossed cocycles for the pulled-back actions `φ_X ∘ η`, with its value on a cocycle as a simp lemma.
If the actions of `Δ` and `Δ'` come from homomorphisms `η` and `η'` to `Γ`, then a homomorphism
`f : Δ →* Δ'` with a proof of `η'.comp f = η` also gives a natural transformation. These natural
transformations can be composed.

## Main definitions

* `TauCeti.crossedCocycleFunctor P φ hφ`: the functor `X ↦ CrossedCocycle (φ X)`.
* `TauCeti.crossedCocycleFunctorComap P φ hφ η`: restriction along `η : Δ →* Γ`, as a natural
  transformation.
* `TauCeti.crossedCocycleFunctor.comapHom E E' f h`: restriction along `f`, as a morphism of the
  corepresenting objects.
* `TauCeti.crossedCocycleFunctor.restrictNatTrans P φ hφ f h`: restriction along a homomorphism
  `f : Δ →* Δ'` over `Γ`, as a natural transformation.

## Main results

* `TauCeti.crossedCocycleFunctor_obj`: the value of the functor at `X` is the type of crossed
  cocycles for `φ X`.
* `TauCeti.crossedCocycleFunctor_map_eq_map`: a morphism `f` acts by the change of coefficients
  along `P f`.
* `TauCeti.crossedCocycleFunctor.homEquiv_comp_apply`: the values of the crossed cocycle that a
  composite classifies, if the functor is corepresentable.
* `CategoryTheory.Functor.CorepresentableBy.homEquiv_symm_comp_eq_iff_forall_map_apply`: the
  comparison of a composite with the morphism that a crossed cocycle classifies.
* `TauCeti.crossedCocycleFunctor.homEquiv_comp_apply_of_homEquiv_apply_eq`: if `t` classifies the
  restriction along `f` of the universal crossed cocycle, then `t ≫ p` classifies the restriction
  of the crossed cocycle of `p`.
* `TauCeti.crossedCocycleFunctorComap_app_apply`: the restriction at `X` sends `c` to `c.comap η`.
* `TauCeti.crossedCocycleFunctor.homEquiv_comapHom_apply`,
  `TauCeti.crossedCocycleFunctor.homEquiv_comapHom_comp`,
  `TauCeti.crossedCocycleFunctor.comapHom_comp_homEquiv_symm` and
  `TauCeti.crossedCocycleFunctor.map_comapHom_homEquiv_id_apply`: precomposition with `comapHom`
  restricts the classified crossed cocycles along `f`.
* `TauCeti.crossedCocycleFunctor.comapHom_id` and
  `TauCeti.crossedCocycleFunctor.comapHom_comp_comapHom`: `comapHom` is functorial in `f`.
* `TauCeti.crossedCocycleFunctor.restrictNatTrans_id` and
  `TauCeti.crossedCocycleFunctor.restrictNatTrans_comp`: restriction over `Γ` is compatible with
  identities and with composition.
* `TauCeti.crossedCocycleFunctor.homOfNatTrans_restrictNatTrans`: the morphism of corepresenting
  objects that `restrictNatTrans` induces is `comapHom`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), §VIII.1 and §VIII.3.
-/

public section

open CategoryTheory

universe v u u₁ w w' w''

namespace TauCeti

variable {C : Type u} [Category.{v} C] {Γ : Type w} [Monoid Γ] (P : C ⥤ _root_.GrpCat.{u₁})
  (φ : ∀ X, Γ →* MulAut (P.obj X))
  (hφ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (γ : Γ) (n : P.obj X),
    P.map f (φ X γ n) = φ Y γ (P.map f n))

/-- The functor `X ↦ CrossedCocycle (φ X)` of crossed cocycles with values in `P`, for actions
`φ X` of `Γ` compatible with the maps of `P`. A morphism `f` acts by change of coefficients along
`P f`. -/
-- The objects must unfold, so that they are seen as types of crossed cocycles.
@[expose] def crossedCocycleFunctor : C ⥤ Type (max w u₁) where
  obj X := CrossedCocycle (φ X)
  map f := ↾fun c ↦ c.map (P.map f).hom (hφ f)
  map_id X := ConcreteCategory.hom_ext _ _ fun (c : CrossedCocycle (φ X)) ↦
    CrossedCocycle.ext fun γ ↦ by
      -- As in `map_comp`, the `have` states the goal without the `↾` wrapper.
      have h : c.map (P.map (𝟙 X)).hom (hφ (𝟙 X)) γ = c γ := by simp
      exact h
  map_comp {X Y Z} f g := ConcreteCategory.hom_ext _ _ fun (c : CrossedCocycle (φ X)) ↦
    CrossedCocycle.ext fun γ ↦ by
      -- The goal is about `(crossedCocycleFunctor ..).map` applied through the `↾` wrapper. The
      -- `have` states it with `CrossedCocycle.map`, to which `exact` is defeq, so that `simp`
      -- can use `map_map` and `P.map_comp`.
      have h : (c.map (P.map (f ≫ g)).hom (hφ (f ≫ g))) γ =
          ((c.map (P.map f).hom (hφ f)).map (P.map g).hom (hφ g)) γ := by
        simp [P.map_comp]
      exact h

/-- The value of the functor of crossed cocycles at `X` is the type of crossed cocycles for
`φ X`. -/
lemma crossedCocycleFunctor_obj (X : C) :
    (crossedCocycleFunctor P φ hφ).obj X = CrossedCocycle (φ X) :=
  (rfl)

/-- A morphism `f` acts on crossed cocycles by change of coefficients along `P f`. -/
@[simp]
lemma crossedCocycleFunctor_map_eq_map {X Y : C} (f : X ⟶ Y) (c : CrossedCocycle (φ X)) :
    (crossedCocycleFunctor P φ hφ).map f c = c.map (P.map f).hom (hφ f) :=
  (rfl)

/-- If `A` corepresents the crossed cocycles, then the crossed cocycle classified by `p ≫ g` has
the values of the crossed cocycle classified by `p`, mapped along `P g`. -/
theorem crossedCocycleFunctor.homEquiv_comp_apply {A S T : C}
    (e : (crossedCocycleFunctor P φ hφ).CorepresentableBy A) (p : A ⟶ S) (g : S ⟶ T) (γ : Γ) :
    DFunLike.coe (F := CrossedCocycle (φ T)) (e.homEquiv (p ≫ g)) γ =
      P.map g (DFunLike.coe (F := CrossedCocycle (φ S)) (e.homEquiv p) γ) :=
  (congrArg (fun c : CrossedCocycle (φ T) ↦ c γ)
    ((e.homEquiv_comp g p).trans (crossedCocycleFunctor_map_eq_map _ _ _ g _))).trans
      (CrossedCocycle.map_apply _ _ _ γ)

variable {P φ hφ} in
/-- Let `p` and `q` classify the crossed cocycles `c` and `d`. Then `p ≫ g = q` if and only if the
values of `d` are the values of `c`, mapped along `P g`. -/
theorem _root_.CategoryTheory.Functor.CorepresentableBy.homEquiv_symm_comp_eq_iff_forall_map_apply
    {A S T : C}
    (e : (crossedCocycleFunctor P φ hφ).CorepresentableBy A) (g : S ⟶ T)
    {c : CrossedCocycle (φ S)} {d : CrossedCocycle (φ T)} :
    (e.homEquiv (Y := S)).symm c ≫ g = (e.homEquiv (Y := T)).symm d ↔
      ∀ γ, P.map g (c γ) = d γ :=
  (Equiv.eq_symm_apply (e.homEquiv (Y := T))).trans <| CrossedCocycle.ext_iff.trans <|
    forall_congr' fun γ ↦ Eq.congr_left <|
      (crossedCocycleFunctor.homEquiv_comp_apply P φ hφ e _ g γ).trans <|
        congrArg (fun c : CrossedCocycle (φ S) ↦ P.map g (c γ)) (e.homEquiv.apply_symm_apply c)

/-- Let `A` and `A'` corepresent the crossed cocycles of `Δ` and of `Δ'` with values in `P`, and let
`f : Δ → Δ'` be a map. Suppose that the crossed cocycle classified by `t : A ⟶ A'` takes at `δ` the
value of the universal crossed cocycle of `Δ'` at `f δ`. Then the same holds for the crossed
cocycles classified by `t ≫ p` and `p`. -/
theorem crossedCocycleFunctor.homEquiv_comp_apply_of_homEquiv_apply_eq
    {Δ : Type w'} [Monoid Δ] {Δ' : Type w''} [Monoid Δ']
    (ψ : ∀ X, Δ →* MulAut (P.obj X))
    (hψ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (δ : Δ) (n : P.obj X), P.map f (ψ X δ n) = ψ Y δ (P.map f n))
    (ψ' : ∀ X, Δ' →* MulAut (P.obj X))
    (hψ' : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (δ : Δ') (n : P.obj X),
      P.map f (ψ' X δ n) = ψ' Y δ (P.map f n))
    {A A' S : C} (e : (crossedCocycleFunctor P ψ hψ).CorepresentableBy A)
    (e' : (crossedCocycleFunctor P ψ' hψ').CorepresentableBy A') {f : Δ → Δ'} {t : A ⟶ A'}
    (ht : ∀ δ, DFunLike.coe (F := CrossedCocycle (ψ A')) (e.homEquiv t) δ =
      DFunLike.coe (F := CrossedCocycle (ψ' A')) (e'.homEquiv (𝟙 A')) (f δ))
    (p : A' ⟶ S) (δ : Δ) :
    DFunLike.coe (F := CrossedCocycle (ψ S)) (e.homEquiv (t ≫ p)) δ =
      DFunLike.coe (F := CrossedCocycle (ψ' S)) (e'.homEquiv p) (f δ) := by
  refine (homEquiv_comp_apply _ _ _ e t p δ).trans ?_
  refine (congrArg (P.map p) (ht δ)).trans ?_
  refine (homEquiv_comp_apply _ _ _ e' (𝟙 A') p (f δ)).symm.trans ?_
  rw [Category.id_comp]

section Comap

variable {Δ : Type w} [Monoid Δ] (η : Δ →* Γ)

/-- Restriction of crossed cocycles along `η : Δ →* Γ`, as a natural transformation from the
functor for `φ` to the functor for the pulled-back actions `φ X ∘ η`. -/
def crossedCocycleFunctorComap :
    crossedCocycleFunctor P φ hφ ⟶
      crossedCocycleFunctor P (fun X ↦ (φ X).comp η) (fun ⦃_ _⦄ f δ n ↦ hφ f (η δ) n) where
  app _ := ↾fun c ↦ c.comap η
  -- The goal is defeq to `CrossedCocycle.comap_map`, through the `↾` wrapper of the hom.
  naturality X _ f := ConcreteCategory.hom_ext _ _ fun (c : CrossedCocycle (φ X)) ↦
    CrossedCocycle.comap_map c η (P.map f).hom (hφ f)

/-- Restriction along `η` sends `c` to `c.comap η`. -/
@[simp]
lemma crossedCocycleFunctorComap_app_apply (X : C) (c : CrossedCocycle (φ X)) :
    (crossedCocycleFunctorComap P φ hφ η).app X c = c.comap η :=
  (rfl)

end Comap

section ComapHom

namespace crossedCocycleFunctor

variable {P φ hφ} {Δ : Type w'} [Monoid Δ] {ψ : ∀ X, Δ →* MulAut (P.obj X)}
  {hψ : ∀ ⦃X Y : C⦄ (g : X ⟶ Y) (δ : Δ) (n : P.obj X), P.map g (ψ X δ n) = ψ Y δ (P.map g n)}
  {D D' : C} (E : (crossedCocycleFunctor P ψ hψ).CorepresentableBy D)
  (E' : (crossedCocycleFunctor P φ hφ).CorepresentableBy D')
  (f : Δ →* Γ) (h : ∀ X, (φ X).comp f = ψ X)

/-- Restriction of crossed cocycles along `f : Δ →* Γ`, as a morphism from the object that
corepresents the crossed cocycles of `Δ` to the object that corepresents those of `Γ`. It classifies
the restriction of the universal crossed cocycle of `Γ`. The groups can be in different universes,
where `crossedCocycleFunctorComap` is not available. -/
def comapHom : D ⟶ D' :=
  (E.homEquiv (Y := D')).symm
    ((E'.homEquiv (𝟙 D') : CrossedCocycle (φ D')).comapOfEq f (h D') : CrossedCocycle (ψ D'))

/-- The morphism `comapHom` classifies the restriction of the universal crossed cocycle. -/
@[simp]
theorem homEquiv_comapHom :
    (E.homEquiv (comapHom E E' f h) : CrossedCocycle (ψ D')) =
      (E'.homEquiv (𝟙 D') : CrossedCocycle (φ D')).comapOfEq f (h D') :=
  (E.homEquiv (Y := D')).apply_symm_apply _

/-- The crossed cocycle that `comapHom` classifies takes at `δ` the value of the universal crossed
cocycle of `Γ` at `f δ`. This is the hypothesis on `t` in
`homEquiv_comp_apply_of_homEquiv_apply_eq`. -/
theorem homEquiv_comapHom_apply (δ : Δ) :
    DFunLike.coe (F := CrossedCocycle (ψ D')) (E.homEquiv (comapHom E E' f h)) δ =
      DFunLike.coe (F := CrossedCocycle (φ D')) (E'.homEquiv (𝟙 D')) (f δ) :=
  (DFunLike.congr_fun (F := CrossedCocycle (ψ D')) (homEquiv_comapHom E E' f h) δ).trans
    (CrossedCocycle.comapOfEq_apply _ f _ δ)

/-- The crossed cocycle that `comapHom ≫ g` classifies is the restriction along `f` of the crossed
cocycle that `g` classifies. -/
@[simp]
theorem homEquiv_comapHom_comp {X : C} (g : D' ⟶ X) :
    (E.homEquiv (comapHom E E' f h ≫ g) : CrossedCocycle (ψ X)) =
      (E'.homEquiv g : CrossedCocycle (φ X)).comapOfEq f (h X) :=
  CrossedCocycle.ext fun δ ↦
    (homEquiv_comp_apply_of_homEquiv_apply_eq P ψ hψ φ hφ E E'
      (homEquiv_comapHom_apply E E' f h) g δ).trans (CrossedCocycle.comapOfEq_apply _ f _ δ).symm

/-- The morphism that classifies a crossed cocycle `c` of `Γ`, after `comapHom`, classifies the
restriction of `c` along `f`. -/
@[reassoc (attr := simp)]
theorem comapHom_comp_homEquiv_symm {X : C} (c : CrossedCocycle (φ X)) :
    comapHom E E' f h ≫ (E'.homEquiv (Y := X)).symm c =
      (E.homEquiv (Y := X)).symm (c.comapOfEq f (h X)) := by
  refine (Equiv.eq_symm_apply (E.homEquiv (Y := X))).mpr
    ((homEquiv_comapHom_comp E E' f h _).trans ?_)
  exact congrArg (fun c : CrossedCocycle (φ X) ↦ c.comapOfEq f (h X))
    ((E'.homEquiv (Y := X)).apply_symm_apply c)

/-- The map of groups that `comapHom` induces sends the value at `δ` of the universal crossed
cocycle of `Δ` to the value at `f δ` of that of `Γ`. -/
@[simp]
theorem map_comapHom_homEquiv_id_apply (δ : Δ) :
    P.map (comapHom E E' f h)
        (DFunLike.coe (F := CrossedCocycle (ψ D)) (E.homEquiv (𝟙 D)) δ) =
      DFunLike.coe (F := CrossedCocycle (φ D')) (E'.homEquiv (𝟙 D')) (f δ) := by
  refine (homEquiv_comp_apply P ψ hψ E (𝟙 D) (comapHom E E' f h) δ).symm.trans ?_
  rw [Category.id_comp]
  exact homEquiv_comapHom_apply E E' f h δ

/-- Restriction along the identity is the identity. -/
@[simp]
theorem comapHom_id :
    comapHom E' E' (MonoidHom.id Γ) (fun X ↦ MonoidHom.comp_id (φ X)) = 𝟙 D' :=
  (Equiv.symm_apply_eq (E'.homEquiv (Y := D'))).mpr (CrossedCocycle.comapOfEq_id _ _)

/-- Restriction along a composite of homomorphisms is the composite of the restrictions. -/
@[reassoc (attr := simp)]
theorem comapHom_comp_comapHom {Θ : Type w''} [Monoid Θ] {χ : ∀ X, Θ →* MulAut (P.obj X)}
    {hχ : ∀ ⦃X Y : C⦄ (g : X ⟶ Y) (θ : Θ) (n : P.obj X), P.map g (χ X θ n) = χ Y θ (P.map g n)}
    {D'' : C} (E'' : (crossedCocycleFunctor P χ hχ).CorepresentableBy D'')
    (f' : Γ →* Θ) (h' : ∀ X, (χ X).comp f' = φ X) :
    comapHom E E' f h ≫ comapHom E' E'' f' h' =
      comapHom E E'' (f'.comp f) (fun X ↦ by rw [← MonoidHom.comp_assoc, h', h]) :=
  (comapHom_comp_homEquiv_symm E E' f h _).trans
    (congrArg (E.homEquiv (Y := D'')).symm (CrossedCocycle.comapOfEq_comapOfEq _ f' _ f _))

end crossedCocycleFunctor

end ComapHom

section Restrict

variable {Δ Δ' Δ'' : Type w'} [Monoid Δ] [Monoid Δ'] [Monoid Δ''] {η : Δ →* Γ} {η' : Δ' →* Γ}
  {η'' : Δ'' →* Γ}

/-- The restriction of crossed cocycles along a homomorphism `f : Δ →* Δ'` over `Γ`, as a natural
transformation. -/
def crossedCocycleFunctor.restrictNatTrans (f : Δ →* Δ') (h : η'.comp f = η) :
    crossedCocycleFunctor P (fun X ↦ (φ X).comp η') (fun _ _ a δ n ↦ hφ a (η' δ) n) ⟶
      crossedCocycleFunctor P (fun X ↦ (φ X).comp η) (fun _ _ a δ n ↦ hφ a (η δ) n) where
  app X := ↾fun c ↦ CrossedCocycle.comapOfEq c f (by rw [MonoidHom.comp_assoc, h])
  -- The goal is defeq to `CrossedCocycle.comapOfEq_map`, through the `↾` wrapper of the hom.
  naturality X _ a := ConcreteCategory.hom_ext _ _ fun (c : CrossedCocycle ((φ X).comp η')) ↦
    c.comapOfEq_map f _ _ (P.map a).hom _

/-- The natural transformation `restrictNatTrans` sends `c` to its restriction along `f`, as a
crossed cocycle for the action through `η`. -/
@[simp]
theorem crossedCocycleFunctor.restrictNatTrans_app_apply (f : Δ →* Δ') (h : η'.comp f = η) (X : C)
    (c : CrossedCocycle ((φ X).comp η')) :
    (restrictNatTrans P φ hφ f h).app X c =
      c.comapOfEq f (by rw [MonoidHom.comp_assoc, h]) :=
  (rfl)

/-- The restriction along the identity is the identity transformation. -/
@[simp]
theorem crossedCocycleFunctor.restrictNatTrans_id :
    restrictNatTrans P φ hφ (MonoidHom.id Δ) (MonoidHom.comp_id η) = 𝟙 _ := by
  refine NatTrans.ext <| funext fun X ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_
  rw [NatTrans.id_app, ConcreteCategory.id_apply]
  exact (restrictNatTrans_app_apply P φ hφ _ _ X c).trans (CrossedCocycle.comapOfEq_id c _)

/-- The restriction along a composite is the composite of the restrictions. -/
theorem crossedCocycleFunctor.restrictNatTrans_comp (f : Δ →* Δ') (h : η'.comp f = η)
    (g : Δ' →* Δ'') (h' : η''.comp g = η') :
    restrictNatTrans P φ hφ (g.comp f) (by rw [← MonoidHom.comp_assoc, h', h]) =
      restrictNatTrans P φ hφ g h' ≫ restrictNatTrans P φ hφ f h := by
  refine NatTrans.ext <| funext fun X ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
  refine (restrictNatTrans_app_apply P φ hφ _ _ X c).trans ?_
  refine (CrossedCocycle.comapOfEq_comapOfEq (β := (φ X).comp η') (β' := (φ X).comp η) c g
    (by rw [MonoidHom.comp_assoc, h']) f (by rw [MonoidHom.comp_assoc, h])).symm.trans (Eq.symm ?_)
  exact (congrArg (fun d ↦ (restrictNatTrans P φ hφ f h).app X d)
    (restrictNatTrans_app_apply P φ hφ g h' X c)).trans
      (restrictNatTrans_app_apply P φ hφ f h X _)

/-- The morphism of corepresenting objects that `restrictNatTrans` induces is `comapHom`. -/
theorem crossedCocycleFunctor.homOfNatTrans_restrictNatTrans {A A' : C}
    (e : (crossedCocycleFunctor P (fun X ↦ (φ X).comp η)
      fun _ _ a δ n ↦ hφ a (η δ) n).CorepresentableBy A)
    (e' : (crossedCocycleFunctor P (fun X ↦ (φ X).comp η')
      fun _ _ a δ n ↦ hφ a (η' δ) n).CorepresentableBy A')
    (f : Δ →* Δ') (h : η'.comp f = η) :
    e'.homOfNatTrans e (restrictNatTrans P φ hφ f h) =
      comapHom e e' f fun _ ↦ by rw [MonoidHom.comp_assoc, h] :=
  e.homEquiv.injective <| (e'.homEquiv_homOfNatTrans e _).trans <|
    (restrictNatTrans_app_apply P φ hφ f h A' _).trans (homEquiv_comapHom e e' f _).symm

end Restrict

end TauCeti
