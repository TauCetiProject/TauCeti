/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.DeligneProduct.Basic
public import TauCeti.CategoryTheory.Preadditive.SingleObj
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.CategoryTheory.Linear.Endomorphism
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Extension of scalars of a linear category

Let `C` be a `k`-linear category, let `E` be a commutative ring, and let `φ : k →+* E` be a ring
homomorphism. The **extension of scalars** `LinearScalarExtension φ C` is the linear tensor product
`TauCeti.LinearTensor k (SingleObj E) C` of `C` with the one-object category of `E`, for the algebra
structure of `E` that is given by `φ`. So it has the objects of `C`, and its morphisms are

`(X ⟶ Y) = E ⊗[k] (X ⟶ Y)`,

with composition `(a ⊗ f) ≫ (b ⊗ g) = (a * b) ⊗ (f ≫ g)`. It is an `E`-linear category, because
`E` is commutative. The functor
`LinearScalarExtension.incl φ C`, `f ↦ 1 ⊗ f`, is additive and semilinear along `φ`, and it is
universal with these properties: an additive functor `F` from `C` to an `E`-linear category with
`F (r f) = φ r • F f` for `r : k` extends to an `E`-linear functor on the extension of scalars, and
the extension is unique up to a unique isomorphism that is compatible with the restriction to `C`
(`LinearScalarExtension.ext` and `LinearScalarExtension.natTrans_ext`).

The homomorphism `φ` is a parameter, and no `k`-linear structure is chosen on the target. So the
construction applies to an endomorphism of `k`: for `E = k` and `φ` the Frobenius endomorphism, the
result is the Frobenius twist of `C`. It is linear over `k`, and the `k`-linear functors out of it
are the Frobenius-semilinear functors out of `C`.

Another example is the category of representations `V` of a group scheme with the morphisms
`E ⊗ Hom(V, W)` for the ring `E` of invariant functions on an affine scheme with an action. It maps
to the category of equivariant vector bundles `V ⊗ 𝒪`.

## Implementation notes

`LinearScalarExtension φ C` is a structure with one field. The linear tensor product has a
`k`-linear structure. For `E = k` and an endomorphism `φ`, the `E`-linear structure can differ
from it. We install `φ.toAlgebra` locally wherever needed, including in the `homEquiv` lemmas.
The lemmas about pure tensors state the ones of
`LinearTensor` for a scalar of `E` in place of a morphism of `SingleObj E`.

## Main declarations

* `TauCeti.LinearScalarExtension`: the extension of scalars, with its `Preadditive` and `Linear E`
  instances, the pure tensors `LinearScalarExtension.tmul`, and the induction principle
  `LinearScalarExtension.hom_induction_on`.
* `TauCeti.LinearScalarExtension.homEquiv`: the morphism modules.
* `TauCeti.LinearScalarExtension.incl`: the semilinear functor from `C`. So the extension of
  scalars has finite biproducts when `C` has them.
* `TauCeti.LinearScalarExtension.endAlgEquiv`: the endomorphism algebra of an object is the
  extension of scalars of its endomorphism algebra in `C`.
* `TauCeti.LinearScalarExtension.lift`, `TauCeti.LinearScalarExtension.inclCompLiftIso`,
  `TauCeti.LinearScalarExtension.ext`, `TauCeti.LinearScalarExtension.natTrans_ext` and
  `TauCeti.LinearScalarExtension.liftUnique`: the universal property.
* `TauCeti.LinearScalarExtension.incl_comp_map_smul` and `TauCeti.LinearScalarExtension.isoLift`:
  the converse, an `E`-linear functor restricts to a semilinear one and is its extension.
* `TauCeti.LinearScalarExtension.naturality_of_tmul`: a family of morphisms between additive
  functors on the extension of scalars which is natural on pure tensors is natural.

## References

* T. Feng, *Smith theory and cyclic base change functoriality*, Construction 4.17.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §X.1.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct

universe w w' v₁ v₂ u₁ u₂

namespace TauCeti

/-- The extension of scalars of the `k`-linear category `C` along the ring homomorphism
`φ : k →+* E`. An object is an object of `C`, and the morphisms are `E ⊗[k] (X ⟶ Y)` for the
`k`-module structure of `E` through `φ`. The homomorphism `φ` is a parameter of the type, so the
case `E = k` with `φ` the Frobenius has no conflict with the standard `k`-module structure of
`k`. -/
structure LinearScalarExtension {k : Type w} [CommSemiring k] {E : Type w'} [CommRing E]
    (φ : k →+* E) (C : Type u₁) where
  /-- The object of the extension of scalars that is given by an object of `C`. -/
  mk ::
  /-- The underlying object of `C`. -/
  obj : C

namespace LinearScalarExtension

@[simp]
theorem mk_obj {k : Type w} [CommSemiring k] {E : Type w'} [CommRing E] {φ : k →+* E}
    {C : Type u₁} (X : LinearScalarExtension φ C) : mk X.obj = X :=
  (rfl)

section Category

variable {k : Type w} [CommSemiring k] {E : Type w'} [CommRing E] {φ : k →+* E}
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]

/-- The category is the full subcategory of the linear tensor product of `C` with the one-object
category of `E` on all objects. -/
instance : Category.{max w' v₁} (LinearScalarExtension φ C) :=
  letI := φ.toAlgebra
  { Hom X Y := (LinearTensor.mk (SingleObj.star E) X.obj : LinearTensor k (SingleObj E) C) ⟶
      LinearTensor.mk (SingleObj.star E) Y.obj
    id X := 𝟙 (LinearTensor.mk (SingleObj.star E) X.obj : LinearTensor k (SingleObj E) C)
    comp f g := CategoryStruct.comp (obj := LinearTensor k (SingleObj E) C) f g
    id_comp f := Category.id_comp (obj := LinearTensor k (SingleObj E) C) f
    comp_id f := Category.comp_id (obj := LinearTensor k (SingleObj E) C) f
    assoc f g h := Category.assoc (obj := LinearTensor k (SingleObj E) C) f g h }

instance : Preadditive (LinearScalarExtension φ C) :=
  letI := φ.toAlgebra
  { homGroup X Y := inferInstanceAs (AddCommGroup
      ((LinearTensor.mk (SingleObj.star E) X.obj : LinearTensor k (SingleObj E) C) ⟶
        LinearTensor.mk (SingleObj.star E) Y.obj))
    add_comp _ _ _ f f' g :=
      Preadditive.add_comp (C := LinearTensor k (SingleObj E) C) _ _ _ f f' g
    comp_add _ _ _ f g g' :=
      Preadditive.comp_add (C := LinearTensor k (SingleObj E) C) _ _ _ f g g' }

/-- The pure tensor `a ⊗ f : X ⟶ Y` of a scalar `a` and a morphism `f : X ⟶ Y` of `C`. -/
def tmul {X Y : C} (a : E) (f : X ⟶ Y) : (mk X : LinearScalarExtension φ C) ⟶ mk Y :=
  letI := φ.toAlgebra
  LinearTensor.tmul (X := SingleObj.star E) (X' := SingleObj.star E) a f

/-- The pure tensor `a ⊗ f` is the pure tensor of the linear tensor product
`TauCeti.LinearTensor k (SingleObj E) C` of `a`, as a morphism of `SingleObj E`, and `f`. -/
theorem tmul_def {X Y : C} (a : E) (f : X ⟶ Y) :
    letI := φ.toAlgebra
    tmul (φ := φ) a f = LinearTensor.tmul (X := SingleObj.star E) (X' := SingleObj.star E) a f :=
  (rfl)

/-- Pure tensors compose by the product of the scalars and the composite of the morphisms. -/
@[reassoc (attr := simp)]
theorem tmul_comp_tmul {X Y Z : C} (a b : E) (f : X ⟶ Y) (g : Y ⟶ Z) :
    tmul (φ := φ) a f ≫ tmul b g = tmul (a * b) (f ≫ g) :=
  letI := φ.toAlgebra
  (LinearTensor.tmul_comp_tmul (X := SingleObj.star E) (X' := SingleObj.star E)
    (X'' := SingleObj.star E) a f b g).trans <| by
      rw [SingleObj.comp_as_mul, mul_comm b a, tmul]

/-- The identity of `X` is the pure tensor `1 ⊗ 𝟙 X`. -/
@[simp]
theorem tmul_one_id (X : C) : tmul (φ := φ) (1 : E) (𝟙 X) = 𝟙 _ :=
  letI := φ.toAlgebra
  LinearTensor.tmul_id_id (SingleObj.star E) X

@[simp]
theorem add_tmul {X Y : C} (a b : E) (f : X ⟶ Y) :
    tmul (φ := φ) (a + b) f = tmul a f + tmul b f :=
  letI := φ.toAlgebra
  LinearTensor.add_tmul (X := SingleObj.star E) (X' := SingleObj.star E) a b f

@[simp]
theorem zero_tmul {X Y : C} (f : X ⟶ Y) : tmul (φ := φ) (0 : E) f = 0 :=
  letI := φ.toAlgebra
  LinearTensor.zero_tmul (X := SingleObj.star E) (X' := SingleObj.star E) f

@[simp]
theorem tmul_zero {X Y : C} (a : E) : tmul (φ := φ) a (0 : X ⟶ Y) = 0 :=
  letI := φ.toAlgebra
  LinearTensor.tmul_zero (X := SingleObj.star E) (X' := SingleObj.star E) a

@[simp]
theorem tmul_add {X Y : C} (a : E) (f g : X ⟶ Y) :
    tmul (φ := φ) a (f + g) = tmul a f + tmul a g :=
  letI := φ.toAlgebra
  LinearTensor.tmul_add (X := SingleObj.star E) (X' := SingleObj.star E) a f g

-- In the next four identities, `tmul` is the tensor product constructor and the
-- additive group operations on morphisms are those of the tensor product.
@[simp]
theorem neg_tmul {X Y : C} (a : E) (f : X ⟶ Y) :
    tmul (φ := φ) (-a) f = -tmul a f := by
  let := φ.toAlgebra
  exact TensorProduct.neg_tmul (R := k) a f

@[simp]
theorem tmul_neg {X Y : C} (a : E) (f : X ⟶ Y) :
    tmul (φ := φ) a (-f) = -tmul a f := by
  let := φ.toAlgebra
  exact TensorProduct.tmul_neg (R := k) a f

@[simp]
theorem sub_tmul {X Y : C} (a b : E) (f : X ⟶ Y) :
    tmul (φ := φ) (a - b) f = tmul a f - tmul b f := by
  let := φ.toAlgebra
  exact TensorProduct.sub_tmul (R := k) a b f

@[simp]
theorem tmul_sub {X Y : C} (a : E) (f g : X ⟶ Y) :
    tmul (φ := φ) a (f - g) = tmul a f - tmul a g := by
  let := φ.toAlgebra
  exact TensorProduct.tmul_sub (R := k) a f g

theorem sum_tmul {X Y : C} {ι : Type*} (s : Finset ι) (a : ι → E) (f : X ⟶ Y) :
    tmul (φ := φ) (∑ i ∈ s, a i) f = ∑ i ∈ s, tmul (a i) f :=
  letI := φ.toAlgebra
  LinearTensor.sum_tmul (X := SingleObj.star E) (X' := SingleObj.star E) s a f

theorem tmul_sum {X Y : C} {ι : Type*} (a : E) (s : Finset ι) (f : ι → (X ⟶ Y)) :
    tmul (φ := φ) a (∑ i ∈ s, f i) = ∑ i ∈ s, tmul a (f i) :=
  letI := φ.toAlgebra
  LinearTensor.tmul_sum (X := SingleObj.star E) (X' := SingleObj.star E) s a f

/-- Induction on morphisms of the extension of scalars: a property which holds for pure tensors and
is stable under addition holds for all morphisms. -/
@[elab_as_elim]
theorem hom_induction_on {X Y : C} {motive : ((mk X : LinearScalarExtension φ C) ⟶ mk Y) → Prop}
    (t : (mk X : LinearScalarExtension φ C) ⟶ mk Y)
    (tmul : ∀ (a : E) (f : X ⟶ Y), motive (tmul a f))
    (add : ∀ t t', motive t → motive t' → motive (t + t')) : motive t :=
  letI := φ.toAlgebra
  LinearTensor.hom_induction_on (motive := motive) t tmul add

instance (X Y : LinearScalarExtension φ C) : Module E (X ⟶ Y) :=
  letI := φ.toAlgebra
  inferInstanceAs (Module E (E ⊗[k] (X.obj ⟶ Y.obj)))

/-- The morphism modules of the extension of scalars are the extensions of scalars of the morphism
modules, for the algebra structure of `E` that is given by `φ`. -/
def homEquiv (X Y : LinearScalarExtension φ C) :
    letI := φ.toAlgebra
    (X ⟶ Y) ≃ₗ[E] E ⊗[k] (X.obj ⟶ Y.obj) :=
  letI := φ.toAlgebra
  LinearEquiv.refl E _

@[simp]
theorem homEquiv_tmul {X Y : C} (a : E) (f : X ⟶ Y) :
    letI := φ.toAlgebra
    homEquiv (mk X) (mk Y) (tmul (φ := φ) a f) = a ⊗ₜ f :=
  (rfl)

@[simp]
theorem homEquiv_symm_tmul {X Y : C} (a : E) (f : X ⟶ Y) :
    letI := φ.toAlgebra
    (homEquiv (φ := φ) (mk X) (mk Y)).symm (a ⊗ₜ f) = tmul a f :=
  (rfl)

@[simp]
theorem homEquiv_id (X : LinearScalarExtension φ C) :
    letI := φ.toAlgebra
    homEquiv X X (𝟙 X) = (1 : E) ⊗ₜ 𝟙 X.obj :=
  (congrArg (homEquiv X X) (tmul_one_id X.obj).symm).trans (homEquiv_tmul 1 (𝟙 X.obj))

/-- A scalar multiplies the first factor of a pure tensor: `a • (b ⊗ f) = (a * b) ⊗ f`. This is not
a simp lemma, because `simp` moves scalars out of the pure tensors, see `tmul_smul`. -/
theorem smul_tmul' {X Y : C} (a b : E) (f : X ⟶ Y) :
    a • tmul (φ := φ) b f = tmul (a * b) f :=
  -- the action of `E` on the morphisms is the one on the tensor product, see `homEquiv`
  letI := φ.toAlgebra
  TensorProduct.smul_tmul' a b f

/-- Multiplication of the second factor by `r` equals multiplication of the tensor by `φ r`. -/
@[simp]
theorem tmul_smul {X Y : C} (r : k) (a : E) (f : X ⟶ Y) :
    tmul (φ := φ) a (r • f) = φ r • tmul a f := by
  let := φ.toAlgebra
  rw [smul_tmul']
  -- With `φ.toAlgebra`, the action `r • a` is `φ r * a` and `tmul a f` is `a ⊗ₜ f`.
  exact (TensorProduct.smul_tmul (R := k) r a f).symm

/-- Induction on a pair of composable morphisms: a property which holds for pure tensors and is
stable under addition in each argument holds for all pairs. -/
@[elab_as_elim]
private theorem hom_induction_on₂ {X Y Z : C}
    {motive : ((mk X : LinearScalarExtension φ C) ⟶ mk Y) →
      ((mk Y : LinearScalarExtension φ C) ⟶ mk Z) → Prop}
    (t : (mk X : LinearScalarExtension φ C) ⟶ mk Y)
    (t' : (mk Y : LinearScalarExtension φ C) ⟶ mk Z)
    (tmul : ∀ (a : E) (f : X ⟶ Y) (b : E) (g : Y ⟶ Z), motive (tmul a f) (tmul b g))
    (add_left : ∀ t₁ t₂ t', motive t₁ t' → motive t₂ t' → motive (t₁ + t₂) t')
    (add_right : ∀ t t₁ t₂, motive t t₁ → motive t t₂ → motive t (t₁ + t₂)) : motive t t' := by
  induction t using hom_induction_on with
  | add t₁ t₂ h₁ h₂ => exact add_left t₁ t₂ t' h₁ h₂
  | tmul a f =>
    induction t' using hom_induction_on with
    | add t₁ t₂ h₁ h₂ => exact add_right _ t₁ t₂ h₁ h₂
    | tmul b g => exact tmul a f b g

private theorem smul_comp_mk {X Y Z : C} (r : E) (t : (mk X : LinearScalarExtension φ C) ⟶ mk Y)
    (t' : (mk Y : LinearScalarExtension φ C) ⟶ mk Z) : (r • t) ≫ t' = r • t ≫ t' := by
  induction t, t' using hom_induction_on₂ with
  | tmul a f b g => rw [smul_tmul', tmul_comp_tmul, tmul_comp_tmul, smul_tmul', mul_assoc]
  | add_left t₁ t₂ t' h₁ h₂ => simp only [smul_add, Preadditive.add_comp, h₁, h₂]
  | add_right t t₁ t₂ h₁ h₂ => simp only [smul_add, Preadditive.comp_add, h₁, h₂]

private theorem comp_smul_mk {X Y Z : C} (t : (mk X : LinearScalarExtension φ C) ⟶ mk Y) (r : E)
    (t' : (mk Y : LinearScalarExtension φ C) ⟶ mk Z) : t ≫ (r • t') = r • t ≫ t' := by
  induction t, t' using hom_induction_on₂ with
  | tmul a f b g => rw [smul_tmul', tmul_comp_tmul, tmul_comp_tmul, smul_tmul', mul_left_comm]
  | add_left t₁ t₂ t' h₁ h₂ => simp only [smul_add, Preadditive.add_comp, h₁, h₂]
  | add_right t t₁ t₂ h₁ h₂ => simp only [smul_add, Preadditive.comp_add, h₁, h₂]

/-- The extension of scalars is linear over `E`, because `E` is commutative. -/
instance : Linear E (LinearScalarExtension φ C) where
  -- an object `X` is `mk X.obj` by definition, see `mk_obj`
  smul_comp X Y Z := by exact smul_comp_mk (X := X.obj) (Y := Y.obj) (Z := Z.obj)
  comp_smul X Y Z := by exact comp_smul_mk (X := X.obj) (Y := Y.obj) (Z := Z.obj)

/-- A morphism module of the extension of scalars is finite when the one of `C` is finite. -/
instance (X Y : LinearScalarExtension φ C) [Module.Finite k (X.obj ⟶ Y.obj)] :
    Module.Finite E (X ⟶ Y) :=
  letI := φ.toAlgebra
  -- an object `X` is `mk X.obj` by definition, see `mk_obj`
  Module.Finite.equiv (homEquiv (φ := φ) (mk X.obj) (mk Y.obj)).symm

/-- The linear equivalence that underlies the inverse of `endAlgEquiv`. -/
private def endLinearEquiv (X : C) :
    letI := φ.toAlgebra
    E ⊗[k] End X ≃ₗ[E] End (mk X : LinearScalarExtension φ C) :=
  letI := φ.toAlgebra
  (LinearEquiv.baseChange k E (End X) (X ⟶ X) (End.linearEquiv (R := k))).trans
    ((homEquiv (φ := φ) (mk X) (mk X)).symm.trans (End.linearEquiv (R := E)).symm)

private theorem endLinearEquiv_tmul (X : C) (a : E) (f : End X) :
    letI := φ.toAlgebra
    endLinearEquiv (φ := φ) X (a ⊗ₜ f) = End.of (tmul a f.asHom) := by
  let := φ.toAlgebra
  -- `End.linearEquiv` is the projection `End.asHom`, and its inverse is the constructor `End.of`
  have h : End.linearEquiv (R := k) f = f.asHom := rfl
  have h' (g : (mk X : LinearScalarExtension φ C) ⟶ mk X) :
      (End.linearEquiv (R := E)).symm g = End.of g := rfl
  rw [endLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul, h, homEquiv_symm_tmul, h']

/-- The endomorphism algebra of an object of the extension of scalars is the extension of scalars
of its endomorphism algebra, for the algebra structure of `E` that is given by `φ`. -/
def endAlgEquiv (X : C) :
    letI := φ.toAlgebra
    End (mk X : LinearScalarExtension φ C) ≃ₐ[E] E ⊗[k] End X :=
  letI := φ.toAlgebra
  (Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct (endLinearEquiv (φ := φ) X)
    (fun a b f g ↦ by
      rw [endLinearEquiv_tmul, endLinearEquiv_tmul, endLinearEquiv_tmul, End.mul_asHom,
        mul_comm a b, ← tmul_comp_tmul, End.of_comp])
    (by rw [endLinearEquiv_tmul, End.one_asHom, tmul_one_id, End.of_id])).symm

@[simp]
theorem endAlgEquiv_symm_tmul (X : C) (a : E) (f : End X) :
    letI := φ.toAlgebra
    (endAlgEquiv (φ := φ) X).symm (a ⊗ₜ f) = End.of (tmul a f.asHom) := by
  let := φ.toAlgebra
  rw [endAlgEquiv, AlgEquiv.symm_symm,
    Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct_apply, endLinearEquiv_tmul]

@[simp]
theorem endAlgEquiv_of_tmul (X : C) (a : E) (f : X ⟶ X) :
    letI := φ.toAlgebra
    endAlgEquiv (φ := φ) X (End.of (tmul a f)) = a ⊗ₜ End.of f :=
  letI := φ.toAlgebra
  ((AlgEquiv.symm_apply_eq _).1 (endAlgEquiv_symm_tmul X a (End.of f))).symm

end Category

section Universal

variable {k : Type w} [CommSemiring k] {E : Type w'} [CommRing E] (φ : k →+* E)
  (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]

/-- The functor from `C` to its extension of scalars, `f ↦ 1 ⊗ f`. -/
@[expose] def incl : C ⥤ LinearScalarExtension φ C where
  obj X := mk X
  map f := tmul 1 f
  map_id X := tmul_one_id X
  map_comp f g := by rw [tmul_comp_tmul, one_mul]

variable {φ C}

@[simp]
theorem incl_obj (X : C) : (incl φ C).obj X = mk X :=
  (rfl)

@[simp]
theorem incl_map {X Y : C} (f : X ⟶ Y) : (incl φ C).map f = tmul 1 f :=
  (rfl)

instance : (incl φ C).EssSurj where
  mem_essImage X := ⟨X.obj, ⟨Iso.refl X⟩⟩

instance : (incl φ C).Additive where
  map_add := tmul_add _ _ _

/-- The extension of scalars has finite biproducts when `C` has them: they are those of `C`. -/
instance [HasFiniteBiproducts C] : HasFiniteBiproducts (LinearScalarExtension φ C) :=
  -- an object `X` is `mk X.obj` by definition, see `mk_obj`
  ⟨fun _ ↦ ⟨fun f ↦ (incl φ C).hasBiproduct_of_preserves' fun j ↦ (f j).obj⟩⟩

/-- The functor to the extension of scalars is semilinear along `φ`. -/
theorem incl_map_smul {X Y : C} (r : k) (f : X ⟶ Y) :
    (incl φ C).map (r • f) = φ r • (incl φ C).map f :=
  tmul_smul r 1 f

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear E D]

section Lift

variable (F : C ⥤ D) [F.Additive]
  (hF : ∀ {X Y : C} (r : k) (f : X ⟶ Y), F.map (r • f) = φ r • F.map f)

omit [F.Additive] in
private theorem map_id_of_tmul
    (ψ : ∀ X Y : C, ((mk X : LinearScalarExtension φ C) ⟶ mk Y) →+ (F.obj X ⟶ F.obj Y))
    (hψ : ∀ {X Y : C} (a : E) (f : X ⟶ Y), ψ X Y (tmul a f) = a • F.map f) (X : C) :
    ψ X X (𝟙 (mk X)) = 𝟙 (F.obj X) := by
  rw [← tmul_one_id, hψ, one_smul, F.map_id]

omit [F.Additive] in
private theorem map_comp_of_tmul
    (ψ : ∀ X Y : C, ((mk X : LinearScalarExtension φ C) ⟶ mk Y) →+ (F.obj X ⟶ F.obj Y))
    (hψ : ∀ {X Y : C} (a : E) (f : X ⟶ Y), ψ X Y (tmul a f) = a • F.map f) {X Y Z : C}
    (t : (mk X : LinearScalarExtension φ C) ⟶ mk Y)
    (t' : (mk Y : LinearScalarExtension φ C) ⟶ mk Z) :
    ψ X Z (t ≫ t') = ψ X Y t ≫ ψ Y Z t' := by
  induction t, t' using hom_induction_on₂ with
  | tmul a f b g =>
    rw [tmul_comp_tmul, hψ, hψ, hψ, F.map_comp]
    rw [Linear.smul_comp, Linear.comp_smul, mul_smul]
  | add_left t₁ t₂ t' h₁ h₂ => simp only [Preadditive.add_comp, map_add, h₁, h₂]
  | add_right t t₁ t₂ h₁ h₂ => simp only [Preadditive.comp_add, map_add, h₁, h₂]

/-- The extension of the semilinear map on each morphism module. -/
def liftHom (X Y : C) :
    ((mk X : LinearScalarExtension φ C) ⟶ mk Y) →ₗ[E] (F.obj X ⟶ F.obj Y) :=
  letI := φ.toAlgebra
  let l : (X ⟶ Y) →ₛₗ[(RingHom.id E).comp (algebraMap k E)] (F.obj X ⟶ F.obj Y) :=
    { toFun := F.map
      map_add' := fun _ _ ↦ F.map_add
      map_smul' := fun r f ↦ by
        simpa only [RingHom.comp_apply, RingHom.id_apply, RingHom.algebraMap_toAlgebra]
          using hF r f }
  l.liftBaseChangeSemilinear.comp (homEquiv (mk X) (mk Y)).toLinearMap

/-- The extension of a morphism map sends a pure tensor to the scaled image. -/
@[simp]
theorem liftHom_tmul {X Y : C} (a : E) (f : X ⟶ Y) :
    liftHom F hF X Y (tmul a f) = a • F.map f := by
  let := φ.toAlgebra
  simp only [liftHom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [homEquiv_tmul (φ := φ) a f, LinearMap.liftBaseChangeSemilinear_tmul]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]

/-- **The extension of a semilinear functor.** An additive functor `F` from `C` to an `E`-linear
category which is semilinear along `φ` extends to the extension of scalars, with
`a ⊗ f ↦ a • F f`. -/
@[expose] def lift : LinearScalarExtension φ C ⥤ D :=
  let ψ (X Y : C) := (liftHom F hF X Y).toAddMonoidHom
  -- An object `X` is `mk X.obj` by definition, see `mk_obj`.
  { obj X := F.obj X.obj
    map {X Y} t := ψ X.obj Y.obj t
    map_id X := by exact map_id_of_tmul F ψ (liftHom_tmul F hF) X.obj
    map_comp {X Y Z} t t' := by
      exact map_comp_of_tmul F ψ (liftHom_tmul F hF) (X := X.obj) (Y := Y.obj) (Z := Z.obj) t t' }

@[simp]
theorem lift_obj (X : LinearScalarExtension φ C) : (lift F hF).obj X = F.obj X.obj :=
  (rfl)

@[simp]
theorem lift_map_tmul {X Y : C} (a : E) (f : X ⟶ Y) :
    (lift F hF).map (tmul a f) = a • F.map f :=
  liftHom_tmul F hF a f

instance : (lift F hF).Additive where
  -- on the morphisms from `X` to `Y`, `lift F hF` is an additive homomorphism by definition
  map_add {_ _} t t' := by exact AddMonoidHom.map_add _ t t'

instance : (lift F hF).Linear E where
  -- an object `X` is `mk X.obj` by definition, see `mk_obj`
  map_smul {X Y} t a := by exact (liftHom F hF X.obj Y.obj).map_smul a t

instance [F.EssSurj] : (lift F hF).EssSurj where
  mem_essImage Y := ⟨mk (F.objPreimage Y), ⟨F.objObjPreimageIso Y⟩⟩

/-- The extension of `F` restricts to `F`. -/
def inclCompLiftIso : incl φ C ⋙ lift F hF ≅ F :=
  NatIso.ofComponents (fun X ↦ Iso.refl (F.obj X)) fun f ↦ by
    -- `(incl φ C ⋙ lift F hF).map f` is `(lift F hF).map (tmul 1 f)`, and the components are
    -- identities, both by definition. `simp` does not close the goal, because the objects are
    -- `F.obj (mk X).obj` on one side and `F.obj X` on the other side.
    have h : (lift F hF).map (tmul 1 f) = F.map f :=
      (lift_map_tmul F hF 1 f).trans (one_smul E (F.map f))
    exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm)

@[simp]
theorem inclCompLiftIso_hom_app (X : C) : (inclCompLiftIso F hF).hom.app X = 𝟙 (F.obj X) :=
  (rfl)

@[simp]
theorem inclCompLiftIso_inv_app (X : C) : (inclCompLiftIso F hF).inv.app X = 𝟙 (F.obj X) :=
  (rfl)

end Lift

variable {G G' : LinearScalarExtension φ C ⥤ D} [G.Additive] [G.Linear E] [G'.Additive]
  [G'.Linear E]

/-- Naturality extends to every morphism from `mk X` to `mk Y` after scalar extension. -/
private theorem naturality_mk (α : incl φ C ⋙ G ⟶ incl φ C ⋙ G') {X Y : C}
    (t : (mk X : LinearScalarExtension φ C) ⟶ mk Y) (αX : G.obj (mk X) ⟶ G'.obj (mk X))
    (αY : G.obj (mk Y) ⟶ G'.obj (mk Y)) (hX : α.app X = αX) (hY : α.app Y = αY) :
    G.map t ≫ αY = αX ≫ G'.map t := by
  let := φ.toAlgebra
  -- Use the components at `mk X` and `mk Y` so that composition rewrites match directly.
  let A := (Linear.rightComp E (G.obj (mk X)) αY).comp (G.mapLinearMap E)
  let B := (Linear.leftComp E (G'.obj (mk Y)) αX).comp (G'.mapLinearMap E)
  let e := (homEquiv (φ := φ) (mk X) (mk Y)).symm
  have h : A.comp e.toLinearMap = B.comp e.toLinearMap := by
    apply LinearMap.ext_one_tmul
    intro f
    simp only [A, B, e, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Linear.rightComp_apply, Linear.leftComp_apply, Functor.mapLinearMap_apply]
    rw [homEquiv_symm_tmul (φ := φ) 1 f]
    subst hX hY
    have hf := α.naturality f
    simp only [Functor.comp_map, incl_map] at hf
    -- The additive morphism map of each functor evaluates to its ordinary morphism map.
    exact hf
  have ht := DFunLike.congr_fun h (homEquiv (mk X) (mk Y) t)
  simp only [A, B, e, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, Linear.rightComp_apply, Linear.leftComp_apply,
    Functor.mapLinearMap_apply] at ht
  exact ht

/-- A natural transformation between the restrictions to `C` of two `E`-linear functors is natural
on the extension of scalars. -/
def natTransExt (α : incl φ C ⋙ G ⟶ incl φ C ⋙ G') : G ⟶ G' where
  -- an object `X` is `mk X.obj` by definition, see `mk_obj`
  app X := α.app X.obj
  naturality X Y t := by exact naturality_mk α (X := X.obj) (Y := Y.obj) t _ _ rfl rfl

@[simp]
theorem natTransExt_app (α : incl φ C ⋙ G ⟶ incl φ C ⋙ G')
    (X : LinearScalarExtension φ C) : (natTransExt α).app X = α.app X.obj :=
  (rfl)

omit [Preadditive D] [Linear E D] [G.Additive] [G.Linear E] [G'.Additive] [G'.Linear E] in
/-- A natural transformation between functors on the extension of scalars is determined by its
restriction to `C`. -/
theorem natTrans_ext {β β' : G ⟶ G'}
    (h : Functor.whiskerLeft (incl φ C) β = Functor.whiskerLeft (incl φ C) β') : β = β' :=
  NatTrans.ext (funext fun X ↦ NatTrans.congr_app h X.obj)

@[simp]
theorem whiskerLeft_natTransExt (α : incl φ C ⋙ G ⟶ incl φ C ⋙ G') :
    Functor.whiskerLeft (incl φ C) (natTransExt α) = α :=
  NatTrans.ext (funext fun X ↦ natTransExt_app α (mk X))

@[simp]
theorem natTransExt_whiskerLeft (β : G ⟶ G') :
    natTransExt (Functor.whiskerLeft (incl φ C) β) = β :=
  natTrans_ext (whiskerLeft_natTransExt _)

@[simp]
theorem natTransExt_id : natTransExt (𝟙 (incl φ C ⋙ G)) = 𝟙 G :=
  natTrans_ext (by rw [whiskerLeft_natTransExt, Functor.whiskerLeft_id'])

@[simp]
theorem natTransExt_comp {G'' : LinearScalarExtension φ C ⥤ D} [G''.Additive] [G''.Linear E]
    (α : incl φ C ⋙ G ⟶ incl φ C ⋙ G') (β : incl φ C ⋙ G' ⟶ incl φ C ⋙ G'') :
    natTransExt (α ≫ β) = natTransExt α ≫ natTransExt β :=
  natTrans_ext (by rw [Functor.whiskerLeft_comp, whiskerLeft_natTransExt,
    whiskerLeft_natTransExt, whiskerLeft_natTransExt])

/-- Two `E`-linear functors on the extension of scalars whose restrictions to `C` are isomorphic are
isomorphic. By `natTrans_ext` this isomorphism is the only one with the given restriction. -/
def ext (α : incl φ C ⋙ G ≅ incl φ C ⋙ G') : G ≅ G' where
  hom := natTransExt α.hom
  inv := natTransExt α.inv
  hom_inv_id := by rw [← natTransExt_comp, α.hom_inv_id, natTransExt_id]
  inv_hom_id := by rw [← natTransExt_comp, α.inv_hom_id, natTransExt_id]

@[simp]
theorem ext_hom (α : incl φ C ⋙ G ≅ incl φ C ⋙ G') : (ext α).hom = natTransExt α.hom :=
  (rfl)

@[simp]
theorem ext_inv (α : incl φ C ⋙ G ≅ incl φ C ⋙ G') : (ext α).inv = natTransExt α.inv :=
  (rfl)

/-- The isomorphism `ext α` restricts to `α`. -/
@[simp]
theorem isoWhiskerLeft_ext (α : incl φ C ⋙ G ≅ incl φ C ⋙ G') :
    Functor.isoWhiskerLeft (incl φ C) (ext α) = α :=
  Iso.ext (whiskerLeft_natTransExt α.hom)

@[simp]
theorem ext_isoWhiskerLeft (e : G ≅ G') :
    ext (Functor.isoWhiskerLeft (incl φ C) e) = e :=
  Iso.ext (natTransExt_whiskerLeft e.hom)

@[simp]
theorem ext_refl : ext (Iso.refl (incl φ C ⋙ G)) = Iso.refl G :=
  Iso.ext natTransExt_id

@[simp]
theorem ext_trans {G'' : LinearScalarExtension φ C ⥤ D} [G''.Additive] [G''.Linear E]
    (α : incl φ C ⋙ G ≅ incl φ C ⋙ G') (β : incl φ C ⋙ G' ≅ incl φ C ⋙ G'') :
    ext (α ≪≫ β) = ext α ≪≫ ext β :=
  Iso.ext (natTransExt_comp α.hom β.hom)

@[simp]
theorem ext_symm (α : incl φ C ⋙ G ≅ incl φ C ⋙ G') : (ext α).symm = ext α.symm :=
  Iso.ext (ext_inv α)

omit [G.Additive] in
variable (G) in
/-- The restriction to `C` of an `E`-linear functor on the extension of scalars is semilinear along
`φ`. This is the converse of the extension `lift`. -/
theorem incl_comp_map_smul {X Y : C} (r : k) (f : X ⟶ Y) :
    (incl φ C ⋙ G).map (r • f) = φ r • (incl φ C ⋙ G).map f := by
  rw [Functor.comp_map, incl_map_smul, G.map_smul, Functor.comp_map]

/-- **Uniqueness of the extension**: an `E`-linear functor on the extension of scalars whose
restriction to `C` is isomorphic to `F` is isomorphic to `lift F hF`. -/
def liftUnique (F : C ⥤ D) [F.Additive]
    (hF : ∀ {X Y : C} (r : k) (f : X ⟶ Y), F.map (r • f) = φ r • F.map f)
    (α : incl φ C ⋙ G ≅ F) : G ≅ lift F hF :=
  ext (α ≪≫ (inclCompLiftIso F hF).symm)

/-- The isomorphism `liftUnique F hF α` restricts to `α`, followed by the inverse of
`inclCompLiftIso F hF`. -/
@[simp]
theorem isoWhiskerLeft_liftUnique (F : C ⥤ D) [F.Additive]
    (hF : ∀ {X Y : C} (r : k) (f : X ⟶ Y), F.map (r • f) = φ r • F.map f)
    (α : incl φ C ⋙ G ≅ F) :
    Functor.isoWhiskerLeft (incl φ C) (liftUnique F hF α) = α ≪≫ (inclCompLiftIso F hF).symm :=
  isoWhiskerLeft_ext _

@[simp]
theorem liftUnique_hom_app (F : C ⥤ D) [F.Additive]
    (hF : ∀ {X Y : C} (r : k) (f : X ⟶ Y), F.map (r • f) = φ r • F.map f)
    (α : incl φ C ⋙ G ≅ F) (X : LinearScalarExtension φ C) :
    (liftUnique F hF α).hom.app X = α.hom.app X.obj :=
  -- the second factor is the identity `(inclCompLiftIso F hF).inv.app X.obj`
  Category.comp_id _

@[simp]
theorem liftUnique_inv_app (F : C ⥤ D) [F.Additive]
    (hF : ∀ {X Y : C} (r : k) (f : X ⟶ Y), F.map (r • f) = φ r • F.map f)
    (α : incl φ C ⋙ G ≅ F) (X : LinearScalarExtension φ C) :
    (liftUnique F hF α).inv.app X = α.inv.app X.obj :=
  -- the first factor is the identity `(inclCompLiftIso F hF).hom.app X.obj`
  Category.id_comp _

variable (G) in
/-- An `E`-linear functor on the extension of scalars is the extension of its restriction to `C`. -/
def isoLift : G ≅ lift (incl φ C ⋙ G) (incl_comp_map_smul G) :=
  liftUnique _ _ (Iso.refl _)

@[simp]
theorem isoLift_hom_app (X : LinearScalarExtension φ C) : (isoLift G).hom.app X = 𝟙 (G.obj X) :=
  liftUnique_hom_app _ _ (Iso.refl _) X

@[simp]
theorem isoLift_inv_app (X : LinearScalarExtension φ C) : (isoLift G).inv.app X = 𝟙 (G.obj X) :=
  liftUnique_inv_app _ _ (Iso.refl _) X

/-- The isomorphism `isoLift G` restricts to the inverse of `inclCompLiftIso`. -/
@[simp]
theorem isoWhiskerLeft_isoLift :
    Functor.isoWhiskerLeft (incl φ C) (isoLift G) =
      (inclCompLiftIso (incl φ C ⋙ G) (incl_comp_map_smul G)).symm :=
  (isoWhiskerLeft_liftUnique _ _ _).trans (Iso.refl_trans _)

end Universal

section Naturality

variable {k : Type w} [CommSemiring k] {E : Type w'} [CommRing E] {φ : k →+* E}
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D]

/-- A family of morphisms between two additive functors on the extension of scalars is natural as
soon as it is natural with respect to pure tensors. -/
theorem naturality_of_tmul {F G : LinearScalarExtension φ C ⥤ D} [F.Additive] [G.Additive]
    (α : ∀ X, F.obj X ⟶ G.obj X)
    (h : ∀ {X Y : C} (a : E) (f : X ⟶ Y),
      F.map (tmul (φ := φ) a f) ≫ α (mk Y) = α (mk X) ≫ G.map (tmul a f))
    {X Y : LinearScalarExtension φ C} (t : X ⟶ Y) : F.map t ≫ α Y = α X ≫ G.map t := by
  induction t using hom_induction_on with
  | tmul a f => exact h a f
  | add t t' ht ht' => simp only [F.map_add, G.map_add, Preadditive.add_comp,
      Preadditive.comp_add, ht, ht']

end Naturality

end LinearScalarExtension

end TauCeti
