/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.CategoryTheory.Linear.DeligneProduct.Basic
public import TauCeti.CategoryTheory.Preadditive.SingleObj

/-!
# Extension of scalars of a linear category

Let `C` be a `k`-linear category and let `E` be a commutative `k`-algebra. The **extension of
scalars** `LinearScalarExtension k E C` is the linear tensor product
`TauCeti.LinearTensor k (SingleObj E) C` of `C` with the one-object category of `E`. So it has the
objects of `C`, and its morphisms are

`(X ⟶ Y) = E ⊗[k] (X ⟶ Y)`,

with composition `(a ⊗ f) ≫ (b ⊗ g) = (a * b) ⊗ (f ≫ g)`. It is an `E`-linear category, because
`E` is commutative. The functor
`LinearScalarExtension.incl k E C`, `f ↦ 1 ⊗ f`, is additive and semilinear along `k → E`, and it is
universal with these properties: an additive functor `F` from `C` to an `E`-linear category with
`F (r f) = r F f` for `r : k` extends to an `E`-linear functor on the extension of scalars, and the
extension is unique up to a unique isomorphism that is compatible with the restriction to `C`
(`LinearScalarExtension.ext` and `LinearScalarExtension.natTrans_ext`).

The semilinearity is stated for the structure map `k → E`, and no `k`-linear structure is chosen on
the target. So the construction applies to an endomorphism of `k`: when `E` is `k` with the algebra
structure of the Frobenius endomorphism, the result is the Frobenius twist of `C`, and functors out
of it are the Frobenius-semilinear functors out of `C`.

Another example is the category of representations `V` of a group scheme with the morphisms
`E ⊗ Hom(V, W)` for the ring `E` of invariant functions on an affine scheme with an action. It maps
to the category of equivariant vector bundles `V ⊗ 𝒪`.

## Implementation notes

`LinearScalarExtension k E C` is a type synonym and not an abbreviation. The linear tensor product
has a `k`-linear structure, and for `E = k` with the algebra structure of an endomorphism the
`E`-linear structure is a different one. The lemmas about pure tensors state the ones of
`LinearTensor` for a scalar of `E` in place of a morphism of `SingleObj E`.

## Main declarations

* `TauCeti.LinearScalarExtension`: the extension of scalars, with its `Preadditive` and `Linear E`
  instances, the pure tensors `LinearScalarExtension.tmul`, and the induction principle
  `LinearScalarExtension.tmul_induction`.
* `TauCeti.LinearScalarExtension.homEquiv`: the morphism modules.
* `TauCeti.LinearScalarExtension.incl`: the semilinear functor from `C`.
* `TauCeti.LinearScalarExtension.lift`, `TauCeti.LinearScalarExtension.inclCompLiftIso`,
  `TauCeti.LinearScalarExtension.ext`, `TauCeti.LinearScalarExtension.natTrans_ext` and
  `TauCeti.LinearScalarExtension.liftUnique`: the universal property.
* `TauCeti.LinearScalarExtension.incl_comp_map_smul` and `TauCeti.LinearScalarExtension.isoLift`:
  the converse, an `E`-linear functor restricts to a semilinear one and is its extension.

## References

* T. Feng, *Smith theory and cyclic base change functoriality*, Construction 4.17.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §X.1.
-/

public section

noncomputable section

open CategoryTheory TensorProduct

universe w w' v₁ v₂ u₁ u₂

namespace TauCeti

/-- The extension of scalars of the `k`-linear category `C` to the `k`-algebra `E`: the linear
tensor product of `C` with the one-object category of `E`. -/
@[expose] def LinearScalarExtension (k : Type w) (E : Type w') (C : Type u₁) : Type u₁ :=
  LinearTensor k (SingleObj E) C

namespace LinearScalarExtension

section Category

/-- The object of the extension of scalars that is given by an object of `C`. -/
@[expose] def mk {k : Type w} {E : Type w'} {C : Type u₁} (X : C) : LinearScalarExtension k E C :=
  LinearTensor.mk (SingleObj.star E) X

/-- The underlying object of `C`. -/
@[expose] def obj {k : Type w} {E : Type w'} {C : Type u₁} (X : LinearScalarExtension k E C) : C :=
  LinearTensor.snd X

@[simp]
theorem obj_mk {k : Type w} {E : Type w'} {C : Type u₁} (X : C) :
    (mk X : LinearScalarExtension k E C).obj = X :=
  (rfl)

@[simp]
theorem mk_obj {k : Type w} {E : Type w'} {C : Type u₁} (X : LinearScalarExtension k E C) :
    mk X.obj = X :=
  (rfl)

variable {k : Type w} [CommSemiring k] {E : Type w'} [CommRing E] [Algebra k E]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]

instance : Category.{max w' v₁} (LinearScalarExtension k E C) :=
  inferInstanceAs (Category (LinearTensor k (SingleObj E) C))

instance : Preadditive (LinearScalarExtension k E C) :=
  inferInstanceAs (Preadditive (LinearTensor k (SingleObj E) C))

/-- The pure tensor `a ⊗ f : X ⟶ Y` of a scalar `a` and a morphism `f : X ⟶ Y` of `C`. -/
def tmul {X Y : C} (a : E) (f : X ⟶ Y) : (mk X : LinearScalarExtension k E C) ⟶ mk Y :=
  LinearTensor.tmul (X := SingleObj.star E) (X' := SingleObj.star E) a f

/-- Pure tensors compose by the product of the scalars and the composite of the morphisms. -/
@[reassoc (attr := simp)]
theorem tmul_comp_tmul {X Y Z : C} (a b : E) (f : X ⟶ Y) (g : Y ⟶ Z) :
    tmul (k := k) a f ≫ tmul b g = tmul (a * b) (f ≫ g) :=
  (LinearTensor.tmul_comp_tmul (X := SingleObj.star E) (X' := SingleObj.star E)
    (X'' := SingleObj.star E) a f b g).trans <| by
      rw [SingleObj.comp_as_mul, mul_comm b a, tmul]

/-- The identity of `X` is the pure tensor `1 ⊗ 𝟙 X`. -/
@[simp]
theorem tmul_one_id (X : C) : tmul (k := k) (1 : E) (𝟙 X) = 𝟙 _ :=
  LinearTensor.tmul_id_id (SingleObj.star E) X

@[simp]
theorem add_tmul {X Y : C} (a b : E) (f : X ⟶ Y) :
    tmul (k := k) (a + b) f = tmul a f + tmul b f :=
  LinearTensor.add_tmul (X := SingleObj.star E) (X' := SingleObj.star E) a b f

@[simp]
theorem zero_tmul {X Y : C} (f : X ⟶ Y) : tmul (k := k) (0 : E) f = 0 :=
  LinearTensor.zero_tmul (X := SingleObj.star E) (X' := SingleObj.star E) f

@[simp]
theorem tmul_zero {X Y : C} (a : E) : tmul (k := k) a (0 : X ⟶ Y) = 0 :=
  LinearTensor.tmul_zero (X := SingleObj.star E) (X' := SingleObj.star E) a

@[simp]
theorem tmul_add {X Y : C} (a : E) (f g : X ⟶ Y) :
    tmul (k := k) a (f + g) = tmul a f + tmul a g :=
  LinearTensor.tmul_add (X := SingleObj.star E) (X' := SingleObj.star E) a f g

/-- Induction on morphisms of the extension of scalars: a property which holds for pure tensors and
is stable under addition holds for all morphisms. -/
@[elab_as_elim]
theorem tmul_induction {X Y : C} {motive : ((mk X : LinearScalarExtension k E C) ⟶ mk Y) → Prop}
    (t : (mk X : LinearScalarExtension k E C) ⟶ mk Y)
    (tmul : ∀ (a : E) (f : X ⟶ Y), motive (tmul a f))
    (add : ∀ t t', motive t → motive t' → motive (t + t')) : motive t :=
  LinearTensor.hom_induction_on (motive := motive) t tmul add

instance (X Y : LinearScalarExtension k E C) : Module E (X ⟶ Y) :=
  inferInstanceAs (Module E (E ⊗[k] (X.obj ⟶ Y.obj)))

/-- The morphism modules of the extension of scalars are the extensions of scalars of the morphism
modules. -/
def homEquiv (X Y : LinearScalarExtension k E C) :
    (X ⟶ Y) ≃ₗ[E] E ⊗[k] (X.obj ⟶ Y.obj) :=
  LinearEquiv.refl E _

@[simp]
theorem homEquiv_tmul {X Y : C} (a : E) (f : X ⟶ Y) :
    homEquiv (mk X) (mk Y) (tmul (k := k) a f) = a ⊗ₜ f :=
  (rfl)

@[simp]
theorem homEquiv_symm_tmul {X Y : C} (a : E) (f : X ⟶ Y) :
    (homEquiv (k := k) (mk X) (mk Y)).symm (a ⊗ₜ f) = tmul a f :=
  (rfl)

@[simp]
theorem homEquiv_id (X : LinearScalarExtension k E C) : homEquiv X X (𝟙 X) = (1 : E) ⊗ₜ 𝟙 X.obj :=
  (congrArg (homEquiv X X) (tmul_one_id X.obj).symm).trans (homEquiv_tmul 1 (𝟙 X.obj))

/-- A scalar multiplies the first factor of a pure tensor: `a • (b ⊗ f) = (a * b) ⊗ f`. -/
@[simp]
theorem smul_tmul' {X Y : C} (a b : E) (f : X ⟶ Y) :
    a • tmul (k := k) b f = tmul (a * b) f :=
  -- the action of `E` on the morphisms is the one on the tensor product, see `homEquiv`
  TensorProduct.smul_tmul' a b f

/-- A scalar of `k` acts on the second factor through the structure map `k → E`. -/
@[simp]
theorem tmul_smul {X Y : C} (r : k) (a : E) (f : X ⟶ Y) :
    tmul (k := k) a (r • f) = algebraMap k E r • tmul a f := by
  rw [smul_tmul', ← Algebra.smul_def]
  exact (LinearTensor.tmul_smul (X := SingleObj.star E) (X' := SingleObj.star E) r a f).trans
    (LinearTensor.smul_tmul (X := SingleObj.star E) (X' := SingleObj.star E) r a f).symm

/-- Induction on a pair of composable morphisms: a property which holds for pure tensors and is
stable under addition in each argument holds for all pairs. -/
@[elab_as_elim]
private theorem tmul_induction₂ {X Y Z : C}
    {motive : ((mk X : LinearScalarExtension k E C) ⟶ mk Y) →
      ((mk Y : LinearScalarExtension k E C) ⟶ mk Z) → Prop}
    (t : (mk X : LinearScalarExtension k E C) ⟶ mk Y)
    (t' : (mk Y : LinearScalarExtension k E C) ⟶ mk Z)
    (tmul : ∀ (a : E) (f : X ⟶ Y) (b : E) (g : Y ⟶ Z), motive (tmul a f) (tmul b g))
    (add_left : ∀ t₁ t₂ t', motive t₁ t' → motive t₂ t' → motive (t₁ + t₂) t')
    (add_right : ∀ t t₁ t₂, motive t t₁ → motive t t₂ → motive t (t₁ + t₂)) : motive t t' := by
  induction t using tmul_induction with
  | add t₁ t₂ h₁ h₂ => exact add_left t₁ t₂ t' h₁ h₂
  | tmul a f =>
    induction t' using tmul_induction with
    | add t₁ t₂ h₁ h₂ => exact add_right _ t₁ t₂ h₁ h₂
    | tmul b g => exact tmul a f b g

private theorem smul_comp_mk {X Y Z : C} (r : E) (t : (mk X : LinearScalarExtension k E C) ⟶ mk Y)
    (t' : (mk Y : LinearScalarExtension k E C) ⟶ mk Z) : (r • t) ≫ t' = r • t ≫ t' := by
  induction t, t' using tmul_induction₂ with
  | tmul a f b g => rw [smul_tmul', tmul_comp_tmul, tmul_comp_tmul, smul_tmul', mul_assoc]
  | add_left t₁ t₂ t' h₁ h₂ => simp only [smul_add, Preadditive.add_comp, h₁, h₂]
  | add_right t t₁ t₂ h₁ h₂ => simp only [smul_add, Preadditive.comp_add, h₁, h₂]

private theorem comp_smul_mk {X Y Z : C} (t : (mk X : LinearScalarExtension k E C) ⟶ mk Y) (r : E)
    (t' : (mk Y : LinearScalarExtension k E C) ⟶ mk Z) : t ≫ (r • t') = r • t ≫ t' := by
  induction t, t' using tmul_induction₂ with
  | tmul a f b g => rw [smul_tmul', tmul_comp_tmul, tmul_comp_tmul, smul_tmul', mul_left_comm]
  | add_left t₁ t₂ t' h₁ h₂ => simp only [smul_add, Preadditive.add_comp, h₁, h₂]
  | add_right t t₁ t₂ h₁ h₂ => simp only [smul_add, Preadditive.comp_add, h₁, h₂]

/-- The extension of scalars is linear over `E`, because `E` is commutative. -/
instance : Linear E (LinearScalarExtension k E C) where
  -- an object `X` is `mk X.obj` by definition, see `mk_obj`
  smul_comp X Y Z := by exact smul_comp_mk (X := X.obj) (Y := Y.obj) (Z := Z.obj)
  comp_smul X Y Z := by exact comp_smul_mk (X := X.obj) (Y := Y.obj) (Z := Z.obj)

end Category

section Universal

variable (k : Type w) [CommSemiring k] (E : Type w') [CommRing E] [Algebra k E]
  (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]

/-- The functor from `C` to its extension of scalars, `f ↦ 1 ⊗ f`. -/
@[expose] def incl : C ⥤ LinearScalarExtension k E C where
  obj X := mk X
  map f := tmul 1 f
  map_id X := tmul_one_id X
  map_comp f g := by rw [tmul_comp_tmul, one_mul]

variable {k E C}

@[simp]
theorem incl_obj (X : C) : (incl k E C).obj X = mk X :=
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

omit [F.Additive] in
private theorem map_id_of_tmul
    (φ : ∀ X Y : C, ((mk X : LinearScalarExtension k E C) ⟶ mk Y) →+ (F.obj X ⟶ F.obj Y))
    (hφ : ∀ {X Y : C} (a : E) (f : X ⟶ Y), φ X Y (tmul a f) = a • F.map f) (X : C) :
    φ X X (𝟙 (mk X)) = 𝟙 (F.obj X) := by
  rw [← tmul_one_id, hφ, one_smul, F.map_id]

omit [F.Additive] in
private theorem map_comp_of_tmul
    (φ : ∀ X Y : C, ((mk X : LinearScalarExtension k E C) ⟶ mk Y) →+ (F.obj X ⟶ F.obj Y))
    (hφ : ∀ {X Y : C} (a : E) (f : X ⟶ Y), φ X Y (tmul a f) = a • F.map f) {X Y Z : C}
    (t : (mk X : LinearScalarExtension k E C) ⟶ mk Y)
    (t' : (mk Y : LinearScalarExtension k E C) ⟶ mk Z) :
    φ X Z (t ≫ t') = φ X Y t ≫ φ Y Z t' := by
  induction t, t' using tmul_induction₂ with
  | tmul a f b g =>
    rw [tmul_comp_tmul, hφ, hφ, hφ, F.map_comp]
    rw [Linear.smul_comp, Linear.comp_smul, mul_smul]
  | add_left t₁ t₂ t' h₁ h₂ => simp only [Preadditive.add_comp, map_add, h₁, h₂]
  | add_right t t₁ t₂ h₁ h₂ => simp only [Preadditive.comp_add, map_add, h₁, h₂]

/-- **The extension of a semilinear functor.** An additive functor `F` from `C` to an `E`-linear
category which is semilinear along `k → E` extends to the extension of scalars, with
`a ⊗ f ↦ a • F f`. -/
@[expose] def lift : LinearScalarExtension k E C ⥤ D :=
  let φ (X Y : C) : ((mk X : LinearScalarExtension k E C) ⟶ mk Y) →+ (F.obj X ⟶ F.obj Y) :=
    (TensorProduct.liftAddHom ((AddMonoidHom.compHom' F.mapAddHom).comp (smulAddHom E _))
      -- `show` evaluates the composite of bundled homomorphisms. Their types contain `(mk X).obj`
      -- in place of `X`, so `simp` with the lemmas on the composites makes no progress.
      fun r a f ↦ show (r • a) • F.map f = a • F.map (r • f) by
        rw [hF, Algebra.smul_def, mul_smul, smul_comm]).comp
      (homEquiv (mk X) (mk Y)).toAddMonoidHom
  have hφ {X Y : C} (a : E) (f : X ⟶ Y) : φ X Y (tmul a f) = a • F.map f := by
    -- `homEquiv` is the identity, and `liftAddHom` is computed on pure tensors by definition. The
    -- lemmas `homEquiv_tmul` and `liftAddHom_tmul` do not apply, because `φ` has `F.obj X` in place
    -- of `F.obj (mk X).obj`.
    exact rfl
  -- an object `X` is `mk X.obj` by definition, see `mk_obj`
  { obj X := F.obj X.obj
    map {X Y} t := φ X.obj Y.obj t
    map_id X := by exact map_id_of_tmul F φ hφ X.obj
    map_comp {X Y Z} t t' := by
      exact map_comp_of_tmul F φ hφ (X := X.obj) (Y := Y.obj) (Z := Z.obj) t t' }

@[simp]
theorem lift_obj (X : LinearScalarExtension k E C) : (lift F hF).obj X = F.obj X.obj :=
  (rfl)

@[simp]
theorem lift_map_tmul {X Y : C} (a : E) (f : X ⟶ Y) :
    (lift F hF).map (tmul a f) = a • F.map f :=
  (rfl)

instance : (lift F hF).Additive where
  -- on the morphisms from `X` to `Y`, `lift F hF` is an additive homomorphism by definition
  map_add {_ _} t t' := by exact AddMonoidHom.map_add _ t t'

private theorem lift_map_smul {X Y : C} (t : (mk X : LinearScalarExtension k E C) ⟶ mk Y) (a : E) :
    (lift F hF).map (a • t) = a • (lift F hF).map t := by
  induction t using tmul_induction with
  | add t₁ t₂ h₁ h₂ => simp only [smul_add, Functor.map_add, h₁, h₂]
  | tmul b f =>
    rw [smul_tmul']
    exact (lift_map_tmul F hF (a * b) f).trans <| (mul_smul a b (F.map f)).trans <|
      congrArg (a • ·) (lift_map_tmul F hF b f).symm

instance : (lift F hF).Linear E where
  -- an object `X` is `mk X.obj` by definition, see `mk_obj`
  map_smul {X Y} t a := by exact lift_map_smul F hF (X := X.obj) (Y := Y.obj) t a

/-- The extension of `F` restricts to `F`. -/
def inclCompLiftIso : incl k E C ⋙ lift F hF ≅ F :=
  NatIso.ofComponents (fun X ↦ Iso.refl (F.obj X)) fun f ↦ by
    -- `(incl k E C ⋙ lift F hF).map f` is `(lift F hF).map (tmul 1 f)`, and the components are
    -- identities, both by definition. `simp` does not close the goal, because the objects are
    -- `F.obj (mk X).obj` on one side and `F.obj X` on the other side.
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

/-- The components are the variables `αX` and `αY`, because the types of `α.app X` and `α.app Y`
contain `(incl k E C ⋙ G).obj X`. This object is `G.obj (mk X)` only by definition, and the rewrite
rules for a composite need the same expression on both sides. -/
private theorem naturality_mk (α : incl k E C ⋙ G ⟶ incl k E C ⋙ G') {X Y : C}
    (t : (mk X : LinearScalarExtension k E C) ⟶ mk Y) (αX : G.obj (mk X) ⟶ G'.obj (mk X))
    (αY : G.obj (mk Y) ⟶ G'.obj (mk Y)) (hX : α.app X = αX) (hY : α.app Y = αY) :
    G.map t ≫ αY = αX ≫ G'.map t := by
  induction t using tmul_induction with
  | add t₁ t₂ h₁ h₂ =>
    simp only [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, h₁, h₂]
  | tmul a f =>
    have h : G.map (tmul 1 f) ≫ αY = αX ≫ G'.map (tmul 1 f) := by
      subst hX hY
      exact α.naturality f
    rw [← mul_one a, ← smul_tmul', G.map_smul, G'.map_smul, Linear.smul_comp, Linear.comp_smul, h]

/-- A natural transformation between the restrictions to `C` of two `E`-linear functors is natural
on the extension of scalars. -/
def natTransExt (α : incl k E C ⋙ G ⟶ incl k E C ⋙ G') : G ⟶ G' where
  -- an object `X` is `mk X.obj` by definition, see `mk_obj`
  app X := α.app X.obj
  naturality X Y t := by exact naturality_mk α (X := X.obj) (Y := Y.obj) t _ _ rfl rfl

@[simp]
theorem natTransExt_app (α : incl k E C ⋙ G ⟶ incl k E C ⋙ G')
    (X : LinearScalarExtension k E C) : (natTransExt α).app X = α.app X.obj :=
  (rfl)

omit [Preadditive D] [Linear E D] [G.Additive] [G.Linear E] [G'.Additive] [G'.Linear E] in
/-- A natural transformation between functors on the extension of scalars is determined by its
restriction to `C`. -/
theorem natTrans_ext {β β' : G ⟶ G'}
    (h : Functor.whiskerLeft (incl k E C) β = Functor.whiskerLeft (incl k E C) β') : β = β' :=
  NatTrans.ext (funext fun X ↦ NatTrans.congr_app h X.obj)

@[simp]
theorem whiskerLeft_natTransExt (α : incl k E C ⋙ G ⟶ incl k E C ⋙ G') :
    Functor.whiskerLeft (incl k E C) (natTransExt α) = α :=
  NatTrans.ext (funext fun X ↦ natTransExt_app α (mk X))

@[simp]
theorem natTransExt_whiskerLeft (β : G ⟶ G') :
    natTransExt (Functor.whiskerLeft (incl k E C) β) = β :=
  natTrans_ext (whiskerLeft_natTransExt _)

/-- Two `E`-linear functors on the extension of scalars whose restrictions to `C` are isomorphic are
isomorphic. By `natTrans_ext` this isomorphism is the only one with the given restriction. -/
def ext (α : incl k E C ⋙ G ≅ incl k E C ⋙ G') : G ≅ G' where
  hom := natTransExt α.hom
  inv := natTransExt α.inv
  hom_inv_id := natTrans_ext <| by
    rw [Functor.whiskerLeft_comp, whiskerLeft_natTransExt, whiskerLeft_natTransExt, α.hom_inv_id,
      Functor.whiskerLeft_id']
  inv_hom_id := natTrans_ext <| by
    rw [Functor.whiskerLeft_comp, whiskerLeft_natTransExt, whiskerLeft_natTransExt, α.inv_hom_id,
      Functor.whiskerLeft_id']

@[simp]
theorem ext_hom (α : incl k E C ⋙ G ≅ incl k E C ⋙ G') : (ext α).hom = natTransExt α.hom :=
  (rfl)

@[simp]
theorem ext_inv (α : incl k E C ⋙ G ≅ incl k E C ⋙ G') : (ext α).inv = natTransExt α.inv :=
  (rfl)

/-- The isomorphism `ext α` restricts to `α`. -/
@[simp]
theorem isoWhiskerLeft_ext (α : incl k E C ⋙ G ≅ incl k E C ⋙ G') :
    Functor.isoWhiskerLeft (incl k E C) (ext α) = α :=
  Iso.ext (whiskerLeft_natTransExt α.hom)

omit [G.Additive] in
variable (G) in
/-- The restriction to `C` of an `E`-linear functor on the extension of scalars is semilinear along
`k → E`. This is the converse of the extension `lift`. -/
theorem incl_comp_map_smul {X Y : C} (r : k) (f : X ⟶ Y) :
    (incl k E C ⋙ G).map (r • f) = algebraMap k E r • (incl k E C ⋙ G).map f := by
  rw [Functor.comp_map, incl_map_smul, G.map_smul, Functor.comp_map]

/-- **Uniqueness of the extension**: an `E`-linear functor on the extension of scalars whose
restriction to `C` is isomorphic to `F` is isomorphic to `lift F hF`. -/
def liftUnique (F : C ⥤ D) [F.Additive]
    (hF : ∀ {X Y : C} (r : k) (f : X ⟶ Y), F.map (r • f) = algebraMap k E r • F.map f)
    (α : incl k E C ⋙ G ≅ F) : G ≅ lift F hF :=
  ext (α ≪≫ (inclCompLiftIso F hF).symm)

/-- The isomorphism `liftUnique F hF α` restricts to `α`, followed by the inverse of
`inclCompLiftIso F hF`. -/
@[simp]
theorem isoWhiskerLeft_liftUnique (F : C ⥤ D) [F.Additive]
    (hF : ∀ {X Y : C} (r : k) (f : X ⟶ Y), F.map (r • f) = algebraMap k E r • F.map f)
    (α : incl k E C ⋙ G ≅ F) :
    Functor.isoWhiskerLeft (incl k E C) (liftUnique F hF α) = α ≪≫ (inclCompLiftIso F hF).symm :=
  isoWhiskerLeft_ext _

@[simp]
theorem liftUnique_hom_app (F : C ⥤ D) [F.Additive]
    (hF : ∀ {X Y : C} (r : k) (f : X ⟶ Y), F.map (r • f) = algebraMap k E r • F.map f)
    (α : incl k E C ⋙ G ≅ F) (X : LinearScalarExtension k E C) :
    (liftUnique F hF α).hom.app X = α.hom.app X.obj :=
  -- the second factor is the identity `(inclCompLiftIso F hF).inv.app X.obj`
  Category.comp_id _

@[simp]
theorem liftUnique_inv_app (F : C ⥤ D) [F.Additive]
    (hF : ∀ {X Y : C} (r : k) (f : X ⟶ Y), F.map (r • f) = algebraMap k E r • F.map f)
    (α : incl k E C ⋙ G ≅ F) (X : LinearScalarExtension k E C) :
    (liftUnique F hF α).inv.app X = α.inv.app X.obj :=
  -- the first factor is the identity `(inclCompLiftIso F hF).hom.app X.obj`
  Category.id_comp _

variable (G) in
/-- An `E`-linear functor on the extension of scalars is the extension of its restriction to `C`. -/
def isoLift : G ≅ lift (incl k E C ⋙ G) (incl_comp_map_smul G) :=
  liftUnique _ _ (Iso.refl _)

@[simp]
theorem isoLift_hom_app (X : LinearScalarExtension k E C) : (isoLift G).hom.app X = 𝟙 (G.obj X) :=
  liftUnique_hom_app _ _ (Iso.refl _) X

@[simp]
theorem isoLift_inv_app (X : LinearScalarExtension k E C) : (isoLift G).inv.app X = 𝟙 (G.obj X) :=
  liftUnique_inv_app _ _ (Iso.refl _) X

/-- The isomorphism `isoLift G` restricts to the inverse of `inclCompLiftIso`. -/
@[simp]
theorem isoWhiskerLeft_isoLift :
    Functor.isoWhiskerLeft (incl k E C) (isoLift G) =
      (inclCompLiftIso (incl k E C ⋙ G) (incl_comp_map_smul G)).symm :=
  (isoWhiskerLeft_liftUnique _ _ _).trans (Iso.refl_trans _)

end Universal

end LinearScalarExtension

end TauCeti
