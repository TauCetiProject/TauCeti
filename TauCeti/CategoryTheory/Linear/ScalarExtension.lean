/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Extension of scalars of a linear category

Let `C` be a `k`-linear category and let `E` be a commutative `k`-algebra. The **extension of
scalars** `LinearScalarExtension k E C` has the objects of `C`, and its morphisms are

`(X ⟶ Y) = E ⊗[k] (X ⟶ Y)`,

with composition `(a ⊗ f) ≫ (b ⊗ g) = (a * b) ⊗ (f ≫ g)`. It is an `E`-linear category. The functor
`LinearScalarExtension.incl k E C`, `f ↦ 1 ⊗ f`, is additive and semilinear along `k → E`, and it is
universal with these properties: an additive functor `F` from `C` to an `E`-linear category with
`F (r f) = r F f` for `r : k` extends to an `E`-linear functor on the extension of scalars, and the
extension is unique up to a unique isomorphism that is compatible with the restriction to `C`.

The semilinearity is stated for the structure map `k → E`, and no `k`-linear structure is chosen on
the target. So the construction applies to an endomorphism of `k`: when `E` is `k` with the algebra
structure of the Frobenius endomorphism, the result is the Frobenius twist of `C`, and functors out
of it are the Frobenius-semilinear functors out of `C`.

Another example is the category of representations `V` of a group scheme with the morphisms
`E ⊗ Hom(V, W)` for the ring `E` of invariant functions on an affine scheme with an action. It maps
to the category of equivariant vector bundles `V ⊗ 𝒪`.

The category `TauCeti.LinearTensor k C (SingleObj E)` has the same morphism modules, but only a
`k`-linear structure, and its objects are pairs.

## Main declarations

* `TauCeti.LinearScalarExtension`: the extension of scalars, with its `Preadditive` and `Linear E`
  instances, the pure tensors `LinearScalarExtension.tmul`, and the induction principle
  `LinearScalarExtension.tmul_induction`.
* `TauCeti.LinearScalarExtension.homEquiv`: the morphism modules.
* `TauCeti.LinearScalarExtension.incl`: the semilinear functor from `C`.
* `TauCeti.LinearScalarExtension.lift`, `TauCeti.LinearScalarExtension.inclCompLiftIso`,
  `TauCeti.LinearScalarExtension.ext` and `TauCeti.LinearScalarExtension.liftUnique`: the universal
  property.

## References

* T. Feng, *Smith theory and cyclic base change functoriality*, Construction 4.17.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §X.1.
-/

@[expose] public section

noncomputable section

open CategoryTheory TensorProduct

universe w w' v₁ v₂ u₁ u₂

namespace TauCeti

/-- The objects of the extension of scalars of the `k`-linear category `C` to the `k`-algebra `E`:
the objects of `C`. The rings only enter through the morphisms. -/
structure LinearScalarExtension (k : Type w) (E : Type w') (C : Type u₁) where
  /-- The underlying object of `C`. -/
  obj : C

namespace LinearScalarExtension

section Category

variable {k : Type w} [CommSemiring k] {E : Type w'} [CommRing E] [Algebra k E]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]

/-- The morphisms `X ⟶ Y` of the extension of scalars: the extension of scalars of the module of
morphisms in `C`. -/
abbrev Hom (X Y : LinearScalarExtension k E C) : Type (max w' v₁) :=
  E ⊗[k] (X.obj ⟶ Y.obj)

/-- Composition in the extension of scalars as an `E`-bilinear map. -/
def compₗ (X Y Z : LinearScalarExtension k E C) : Hom X Y →ₗ[E] Hom Y Z →ₗ[E] Hom X Z :=
  LinearMap.liftBaseChange E
    ((LinearMap.baseChangeHom k E _ _).comp (Linear.comp X.obj Y.obj Z.obj))

private theorem compₗ_tmul {X Y Z : LinearScalarExtension k E C} (a b : E) (f : X.obj ⟶ Y.obj)
    (g : Y.obj ⟶ Z.obj) : compₗ X Y Z (a ⊗ₜ f) (b ⊗ₜ g) = (a * b) ⊗ₜ (f ≫ g) := by
  rw [compₗ, LinearMap.liftBaseChange_tmul, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.baseChangeHom_apply, LinearMap.baseChange_tmul, TensorProduct.smul_tmul',
    smul_eq_mul]
  -- `Linear.comp` is composition, written as a bilinear map
  rfl

instance : Category.{max w' v₁} (LinearScalarExtension k E C) where
  Hom := Hom
  id X := ((1 : E) ⊗ₜ 𝟙 X.obj : Hom X X)
  comp t t' := compₗ _ _ _ t t'
  id_comp {X Y} t := by
    induction t using TensorProduct.inductionOn with
    | tmul a f => rw [compₗ_tmul, one_mul, Category.id_comp]
    | add t t' ht ht' => simp only [map_add, ht, ht']
  comp_id {X Y} t := by
    induction t using TensorProduct.inductionOn with
    | tmul a f => rw [compₗ_tmul, mul_one, Category.comp_id]
    | add t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht']
  assoc {X Y Z T} t t' t'' := by
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | tmul a f =>
      induction t' using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
      | tmul b g =>
        induction t'' using TensorProduct.inductionOn with
        | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | tmul c h =>
          rw [compₗ_tmul, compₗ_tmul, compₗ_tmul, compₗ_tmul, mul_assoc, Category.assoc]

instance (X Y : LinearScalarExtension k E C) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs <| AddCommGroup (Hom X Y)

instance (X Y : LinearScalarExtension k E C) : Module E (X ⟶ Y) :=
  inferInstanceAs <| Module E (Hom X Y)

/-- Composition in the extension of scalars is the bilinear map `compₗ`. -/
theorem comp_def {X Y Z : LinearScalarExtension k E C} (t : X ⟶ Y) (t' : Y ⟶ Z) :
    t ≫ t' = compₗ X Y Z t t' := (rfl)

instance : Preadditive (LinearScalarExtension k E C) where
  add_comp X Y Z t t' t'' := by simp only [comp_def, LinearMap.map_add₂]
  comp_add X Y Z t t' t'' := by simp only [comp_def, map_add]

instance : Linear E (LinearScalarExtension k E C) where
  smul_comp X Y Z r t t' := by simp only [comp_def, LinearMap.map_smul₂]
  comp_smul X Y Z t r t' := by simp only [comp_def, map_smul]

/-- The morphism modules of the extension of scalars are the extensions of scalars of the morphism
modules. -/
def homEquiv (X Y : LinearScalarExtension k E C) :
    (X ⟶ Y) ≃ₗ[E] E ⊗[k] (X.obj ⟶ Y.obj) :=
  LinearEquiv.refl E _

/-- The pure tensor `a ⊗ f : X ⟶ Y` of a scalar `a` and a morphism `f : X ⟶ Y` of `C`. -/
def tmul {X Y : C} (a : E) (f : X ⟶ Y) : (⟨X⟩ : LinearScalarExtension k E C) ⟶ ⟨Y⟩ :=
  a ⊗ₜ f

@[simp]
theorem homEquiv_tmul {X Y : C} (a : E) (f : X ⟶ Y) :
    homEquiv _ _ (tmul (k := k) a f) = a ⊗ₜ f :=
  (rfl)

@[simp]
theorem homEquiv_symm_tmul {X Y : C} (a : E) (f : X ⟶ Y) :
    (homEquiv (k := k) ⟨X⟩ ⟨Y⟩).symm (a ⊗ₜ f) = tmul a f :=
  (rfl)

/-- Pure tensors compose by the product of the scalars and the composite of the morphisms. -/
@[reassoc (attr := simp)]
theorem tmul_comp_tmul {X Y Z : C} (a b : E) (f : X ⟶ Y) (g : Y ⟶ Z) :
    tmul (k := k) a f ≫ tmul b g = tmul (a * b) (f ≫ g) :=
  compₗ_tmul a b f g

/-- The identity of `X` is the pure tensor `1 ⊗ 𝟙 X`. -/
@[simp]
theorem tmul_one_id (X : C) : tmul (k := k) (1 : E) (𝟙 X) = 𝟙 _ :=
  (rfl)

@[simp]
theorem add_tmul {X Y : C} (a b : E) (f : X ⟶ Y) :
    tmul (k := k) (a + b) f = tmul a f + tmul b f :=
  TensorProduct.add_tmul a b f

@[simp]
theorem tmul_add {X Y : C} (a : E) (f g : X ⟶ Y) :
    tmul (k := k) a (f + g) = tmul a f + tmul a g :=
  TensorProduct.tmul_add a f g

/-- A pure tensor is the multiple of `1 ⊗ f` by its scalar. -/
theorem smul_tmul {X Y : C} (a b : E) (f : X ⟶ Y) :
    a • tmul (k := k) b f = tmul (a * b) f :=
  TensorProduct.smul_tmul' a b f

/-- A scalar of `k` acts on the second factor through the structure map `k → E`. -/
@[simp]
theorem tmul_smul {X Y : C} (r : k) (a : E) (f : X ⟶ Y) :
    tmul (k := k) a (r • f) = algebraMap k E r • tmul a f := by
  rw [smul_tmul, ← Algebra.smul_def]
  exact (TensorProduct.smul_tmul r a f).symm

/-- Induction on morphisms of the extension of scalars: a property which holds for pure tensors and
is stable under addition holds for all morphisms. -/
@[elab_as_elim]
theorem tmul_induction {X Y : C} {motive : ((⟨X⟩ : LinearScalarExtension k E C) ⟶ ⟨Y⟩) → Prop}
    (t : (⟨X⟩ : LinearScalarExtension k E C) ⟶ ⟨Y⟩)
    (tmul : ∀ (a : E) (f : X ⟶ Y), motive (tmul a f))
    (add : ∀ t t', motive t → motive t' → motive (t + t')) : motive t :=
  TensorProduct.inductionOn (motive := motive) t tmul add

end Category

section Universal

variable (k : Type w) [CommSemiring k] (E : Type w') [CommRing E] [Algebra k E]
  (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]

/-- The functor from `C` to its extension of scalars, `f ↦ 1 ⊗ f`. -/
def incl : C ⥤ LinearScalarExtension k E C where
  obj X := ⟨X⟩
  map f := tmul 1 f
  map_comp f g := by rw [tmul_comp_tmul, one_mul]

variable {k E C}

@[simp]
theorem incl_obj (X : C) : (incl k E C).obj X = ⟨X⟩ :=
  (rfl)

@[simp]
theorem incl_map {X Y : C} (f : X ⟶ Y) : (incl k E C).map f = tmul 1 f :=
  (rfl)

instance : (incl k E C).Additive where
  map_add := tmul_add _ _ _

/-- The functor to the extension of scalars is semilinear along `k → E`. -/
theorem incl_map_smul {X Y : C} (r : k) (f : X ⟶ Y) :
    (incl k E C).map (r • f) = algebraMap k E r • (incl k E C).map f :=
  tmul_smul r 1 f

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear E D]

section Lift

variable (F : C ⥤ D) [F.Additive]
  (hF : ∀ {X Y : C} (r : k) (f : X ⟶ Y), F.map (r • f) = algebraMap k E r • F.map f)

/-- The action of `lift` on morphisms: the `E`-linear map with `a ⊗ f ↦ a • F f`. -/
def homDesc (X Y : C) : E ⊗[k] (X ⟶ Y) →ₗ[E] (F.obj X ⟶ F.obj Y) :=
  -- `k` acts on the morphisms of `D` through `E`
  letI : Module k (F.obj X ⟶ F.obj Y) := Module.compHom _ (algebraMap k E)
  haveI : IsScalarTower k E (F.obj X ⟶ F.obj Y) :=
    ⟨fun r a g ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  LinearMap.liftBaseChange E { F.mapAddHom with map_smul' := hF }

theorem homDesc_tmul {X Y : C} (a : E) (f : X ⟶ Y) :
    homDesc F hF X Y (a ⊗ₜ f) = a • F.map f :=
  (rfl)

/-- **The extension of a semilinear functor.** An additive functor `F` from `C` to an `E`-linear
category which is semilinear along `k → E` extends to the extension of scalars, with
`a ⊗ f ↦ a • F f`. -/
def lift : LinearScalarExtension k E C ⥤ D where
  obj X := F.obj X.obj
  map {X Y} t := homDesc F hF X.obj Y.obj t
  map_id X := by
    rw [← F.map_id, ← one_smul E (F.map (𝟙 X.obj))]
    exact homDesc_tmul F hF 1 (𝟙 X.obj)
  map_comp {X Y Z} t t' := by
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    obtain ⟨Z⟩ := Z
    induction t using tmul_induction with
    | add t₁ t₂ h₁ h₂ => simp only [Preadditive.add_comp, map_add, h₁, h₂]
    | tmul a f =>
      induction t' using tmul_induction with
      | add t₁ t₂ h₁ h₂ => simp only [Preadditive.comp_add, map_add, h₁, h₂]
      | tmul b g =>
        rw [tmul_comp_tmul]
        simp only [tmul, homDesc_tmul]
        rw [F.map_comp, Linear.smul_comp, Linear.comp_smul, mul_smul]

@[simp]
theorem lift_obj (X : LinearScalarExtension k E C) : (lift F hF).obj X = F.obj X.obj :=
  (rfl)

@[simp]
theorem lift_map_tmul {X Y : C} (a : E) (f : X ⟶ Y) :
    (lift F hF).map (tmul a f) = a • F.map f :=
  (rfl)

instance : (lift F hF).Additive where
  map_add {X Y} t t' := map_add (homDesc F hF X.obj Y.obj) t t'

instance : (lift F hF).Linear E where
  map_smul {X Y} t a := map_smul (homDesc F hF X.obj Y.obj) a t

/-- The extension of `F` restricts to `F`. -/
def inclCompLiftIso : incl k E C ⋙ lift F hF ≅ F :=
  NatIso.ofComponents (fun X ↦ Iso.refl (F.obj X)) fun f ↦ by
    have h : (lift F hF).map (tmul 1 f) = F.map f :=
      (lift_map_tmul F hF 1 f).trans (one_smul E (F.map f))
    exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm)

@[simp]
theorem inclCompLiftIso_hom_app (X : C) : (inclCompLiftIso F hF).hom.app X = 𝟙 _ :=
  (rfl)

@[simp]
theorem inclCompLiftIso_inv_app (X : C) : (inclCompLiftIso F hF).inv.app X = 𝟙 _ :=
  (rfl)

end Lift

variable {G G' : LinearScalarExtension k E C ⥤ D} [G.Additive] [G.Linear E] [G'.Additive]
  [G'.Linear E]

/-- A natural transformation between the restrictions to `C` of two `E`-linear functors is natural
on the extension of scalars. -/
def natTransExt (α : incl k E C ⋙ G ⟶ incl k E C ⋙ G') : G ⟶ G' where
  app X := α.app X.obj
  naturality X Y t := by
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    -- the components of `α` are morphisms between the values of `G` and `G'`
    let αX : G.obj ⟨X⟩ ⟶ G'.obj ⟨X⟩ := α.app X
    let αY : G.obj ⟨Y⟩ ⟶ G'.obj ⟨Y⟩ := α.app Y
    have key : G.map t ≫ αY = αX ≫ G'.map t := by
      induction t using tmul_induction with
      | add t₁ t₂ h₁ h₂ =>
        simp only [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, h₁, h₂]
      | tmul a f =>
        have h : G.map (tmul 1 f) ≫ αY = αX ≫ G'.map (tmul 1 f) := α.naturality f
        rw [← mul_one a, ← smul_tmul, G.map_smul, G'.map_smul, Linear.smul_comp,
          Linear.comp_smul, h]
    exact key

@[simp]
theorem natTransExt_app (α : incl k E C ⋙ G ⟶ incl k E C ⋙ G') (X : LinearScalarExtension k E C) :
    (natTransExt α).app X = α.app X.obj :=
  (rfl)

/-- Two `E`-linear functors on the extension of scalars whose restrictions to `C` are isomorphic are
isomorphic, with the same components. -/
@[simps]
def ext (α : incl k E C ⋙ G ≅ incl k E C ⋙ G') : G ≅ G' where
  hom := natTransExt α.hom
  inv := natTransExt α.inv
  hom_inv_id := NatTrans.ext (funext fun X ↦ α.hom_inv_id_app X.obj)
  inv_hom_id := NatTrans.ext (funext fun X ↦ α.inv_hom_id_app X.obj)

/-- **Uniqueness of the extension**: an `E`-linear functor on the extension of scalars whose
restriction to `C` is isomorphic to `F` is isomorphic to `lift F hF`. -/
def liftUnique (F : C ⥤ D) [F.Additive]
    (hF : ∀ {X Y : C} (r : k) (f : X ⟶ Y), F.map (r • f) = algebraMap k E r • F.map f)
    (α : incl k E C ⋙ G ≅ F) : G ≅ lift F hF :=
  ext (α ≪≫ (inclCompLiftIso F hF).symm)

end Universal

end LinearScalarExtension

end TauCeti
