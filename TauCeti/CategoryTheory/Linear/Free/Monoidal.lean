/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Linear.Free

/-!
# The monoidal structure on the free `R`-linear category

For a commutative ring `R` and a monoidal category `C`, Mathlib's free `R`-linear category
`CategoryTheory.Free R C` (objects those of `C`, morphisms `X ⟶ Y` the finitely supported formal
combinations `(X ⟶ Y) →₀ R`) is a monoidal `R`-linear category. The tensor product of objects is
that of `C`, the tensor product of morphisms is the `R`-bilinear extension of that of `C`,

`(Σᵢ rᵢ fᵢ) ⊗ₘ (Σⱼ sⱼ gⱼ) = Σᵢⱼ (rᵢ sⱼ) (fᵢ ⊗ₘ gⱼ)`,

and the associators and unitors are the images of those of `C` under the embedding
`CategoryTheory.Free.embedding R C`. Each axiom of a monoidal category is linear in every
morphism it involves, so it reduces to embedded morphisms, where it is the image of the same
axiom in `C`.

This is the monoidal linearization from which linear monoidal categories are presented by
generators and relations: such a category is a quotient of `Free R C` for a free monoidal (or
pivotal) category `C` by a tensor ideal. Its universal property is the monoidal refinement of that
of `Free R C`: the embedding is a strict monoidal functor, the `R`-linear extension
`CategoryTheory.Free.lift R F` of a lax (resp. strong) monoidal functor `F : C ⥤ D` into a monoidal
`R`-linear category is lax (resp. strong) monoidal with the structure morphisms of `F`, and the
identifications of Mathlib's universal property are monoidal: `CategoryTheory.Free.embeddingLiftIso`
is a monoidal natural isomorphism, and `CategoryTheory.Free.ext R α` and
`CategoryTheory.Free.liftUnique R F L α` are monoidal whenever `α` is (for lax monoidal functors).
So `Free.lift R F` is, up to monoidal isomorphism, the unique `R`-linear monoidal extension of `F`.

## Main definitions

* `CategoryTheory.Free.tensorHomBilin`: the bilinear extension of the tensor product of morphisms.
* `CategoryTheory.Free.instMonoidalCategory`: the monoidal structure on `Free R C`, which is
  `MonoidalPreadditive` and `MonoidalLinear R`.
* The instance `(Free.embedding R C).Monoidal`, with identity comparison morphisms
  (`CategoryTheory.Free.embedding_ε`, `CategoryTheory.Free.embedding_μ`).
* The instances `(Free.lift R F).LaxMonoidal` and `(Free.lift R F).Monoidal`, with the comparison
  morphisms of `F` (`CategoryTheory.Free.lift_ε`, `CategoryTheory.Free.lift_μ`).

## Main results

* `CategoryTheory.Free.tensorHom_eq_tensorHomBilin`: the tensor product of morphisms is
  `tensorHomBilin`, with the whiskering versions.
* `CategoryTheory.Free.single_tensorHom_single`: the tensor product of two single-term
  combinations, and `CategoryTheory.Free.embedding_map_tensorHom` for embedded morphisms.
* The instance `NatTrans.IsMonoidal (Free.embeddingLiftIso R F).hom`, and, for monoidal `α`, the
  instances `NatTrans.IsMonoidal (Free.ext R α).hom` and
  `NatTrans.IsMonoidal (Free.liftUnique R F L α).hom`.

## Implementation notes

The objects of `Free R C` are those of `C` only through the type synonym `Free R C := C`, which
instance-transparency unification does not unfold. For example, write `E := embedding R C` and let
`f : X ⟶ Y`, `h : Y ⟶ Z`, `g : X' ⟶ Y'` and `k : Y' ⟶ Z'` be morphisms of `C`. The composite
`E.map (f ⊗ₘ g) ≫ (E.map h ⊗ₘ E.map k)` is well-typed, but only because its middle objects
`E.obj (Y ⊗ Y')` and `E.obj Y ⊗ E.obj Y'` agree after unfolding the synonym, so `simp` does not
rewrite it to `E.map ((f ≫ h) ⊗ₘ (g ≫ k))`. The proofs work with a private reducible view
`obj : Free R C → C` and the private map `homOf` sending a morphism `obj X ⟶ obj Y` of `C` to a
morphism `X ⟶ Y` of `Free R C`; every term built from these is well-typed at instance transparency.
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.Free

variable {R : Type*} [CommRing R] {C : Type u} [Category.{v} C]

/-! ### Embedded morphisms between objects of `Free R C` -/

/-- The object of `C` underlying an object of `Free R C`. -/
private abbrev obj (X : Free R C) : C := X

/-- A morphism of `C` between the underlying objects, as a morphism of `Free R C`. -/
private noncomputable def homOf {X Y : Free R C} (f : obj X ⟶ obj Y) : X ⟶ Y :=
  (embedding R C).map f

private theorem homOf_comp {X Y Z : Free R C} (f : obj X ⟶ obj Y) (g : obj Y ⟶ obj Z) :
    homOf (f ≫ g) = homOf f ≫ homOf g :=
  (embedding R C).map_comp f g

private theorem homOf_id (X : Free R C) : homOf (𝟙 (obj X)) = 𝟙 X :=
  (embedding R C).map_id _

/-- `CategoryTheory.Free.hom_induction` for morphisms between objects of `Free R C`, with the
base case stated through `homOf`. -/
private theorem homOf_induction {X Y : Free R C} {P : (X ⟶ Y) → Prop}
    (zero : P 0) (add : ∀ f g, P f → P g → P (f + g)) (smul : ∀ (r : R) f, P f → P (r • f))
    (homOf : ∀ f : obj X ⟶ obj Y, P (homOf f)) (f : X ⟶ Y) : P f :=
  hom_induction (X := obj X) (Y := obj Y) (P := P) zero add smul homOf f

/-! ### The tensor product -/

variable (R C) [MonoidalCategory C]

/-- The `R`-bilinear extension of the tensor product of morphisms of `C` to finitely supported
formal combinations of morphisms: `(Σᵢ rᵢ fᵢ, Σⱼ sⱼ gⱼ) ↦ Σᵢⱼ (rᵢ sⱼ) (fᵢ ⊗ₘ gⱼ)`. It is the
tensor product of morphisms of `Free R C`. -/
noncomputable def tensorHomBilin {X Y X' Y' : C} :
    ((X ⟶ Y) →₀ R) →ₗ[R] ((X' ⟶ Y') →₀ R) →ₗ[R] ((X ⊗ X' ⟶ Y ⊗ Y') →₀ R) :=
  Finsupp.lsum R fun f => LinearMap.smulRight LinearMap.id
    (Finsupp.lmapDomain R R fun g => f ⊗ₘ g)

/-- The tensor product of `Free R C`: that of `C` on objects, the bilinear extension
`tensorHomBilin` on morphisms, and the images of the structure isomorphisms of `C`. -/
noncomputable instance instMonoidalCategoryStruct : MonoidalCategoryStruct (Free R C) where
  tensorObj (X Y : C) := (X ⊗ Y : C)
  whiskerLeft (X : C) _ _ f := tensorHomBilin R C (Finsupp.single (𝟙 X) 1) f
  whiskerRight f (Z : C) := tensorHomBilin R C f (Finsupp.single (𝟙 Z) 1)
  tensorHom f g := tensorHomBilin R C f g
  tensorUnit := (𝟙_ C : C)
  associator (X Y Z : C) := (embedding R C).mapIso (α_ X Y Z)
  leftUnitor (X : C) := (embedding R C).mapIso (λ_ X)
  rightUnitor (X : C) := (embedding R C).mapIso (ρ_ X)

variable {R C}

/-- The tensor product of morphisms of `Free R C` is `tensorHomBilin`. -/
theorem tensorHom_eq_tensorHomBilin {X Y X' Y' : Free R C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    f ⊗ₘ g = tensorHomBilin R C (X := X) (Y := Y) (X' := X') (Y' := Y') f g := (rfl)

/-- The left whiskering of `Free R C` is `tensorHomBilin` with the identity on the left. -/
theorem whiskerLeft_eq_tensorHomBilin (X : Free R C) {Y Z : Free R C} (f : Y ⟶ Z) :
    X ◁ f = tensorHomBilin R C (X := X) (Y := X) (X' := Y) (Y' := Z)
      (Finsupp.single (CategoryStruct.id (obj := C) X) 1) f := (rfl)

/-- The right whiskering of `Free R C` is `tensorHomBilin` with the identity on the right. -/
theorem whiskerRight_eq_tensorHomBilin {X Y : Free R C} (f : X ⟶ Y) (Z : Free R C) :
    f ▷ Z = tensorHomBilin R C (X := X) (Y := Y) (X' := Z) (Y' := Z) f
      (Finsupp.single (CategoryStruct.id (obj := C) Z) 1) := (rfl)

/-- `tensorHomBilin` on two single-term combinations. -/
@[simp]
theorem tensorHomBilin_single_single {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') (r s : R) :
    tensorHomBilin R C (Finsupp.single f r) (Finsupp.single g s) =
      Finsupp.single (f ⊗ₘ g) (r * s) := by
  simp [tensorHomBilin, Finsupp.smul_single]

/-- The tensor product of two single-term combinations of morphisms of `C` in `Free R C`. -/
@[simp]
theorem single_tensorHom_single {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') (r s : R) :
    ((Finsupp.single f r : (X ⟶ Y) →₀ R) ⊗ₘ (Finsupp.single g s : (X' ⟶ Y') →₀ R) :
        (embedding R C).obj X ⊗ (embedding R C).obj X' ⟶
          (embedding R C).obj Y ⊗ (embedding R C).obj Y') =
      (Finsupp.single (f ⊗ₘ g) (r * s) : (X ⊗ X' ⟶ Y ⊗ Y') →₀ R) :=
  tensorHomBilin_single_single f g r s

private theorem homOf_tensorHom {X Y X' Y' : Free R C} (f : obj X ⟶ obj Y)
    (g : obj X' ⟶ obj Y') : homOf (f ⊗ₘ g) = homOf f ⊗ₘ homOf g :=
  -- By definition, `homOf f` is the single-term combination `Finsupp.single f 1` and the tensor
  -- product of `Free R C` is `tensorHomBilin`.
  ((tensorHomBilin_single_single f g 1 1).trans (congrArg (Finsupp.single _) (mul_one 1))).symm

private theorem associator_hom' (X Y Z : Free R C) :
    (α_ X Y Z).hom = homOf (α_ (obj X) (obj Y) (obj Z)).hom := rfl

private theorem leftUnitor_hom' (X : Free R C) : (λ_ X).hom = homOf (λ_ (obj X)).hom := rfl

private theorem rightUnitor_hom' (X : Free R C) : (ρ_ X).hom = homOf (ρ_ (obj X)).hom := rfl

/-! The bilinearity of the tensor product, used to construct the monoidal structure. Once it
exists, these are `MonoidalPreadditive.add_tensor` and its relatives. -/

section Bilinear

variable {X Y X' Y' : Free R C}

private theorem zero_tensorHom' (g : X' ⟶ Y') : (0 : X ⟶ Y) ⊗ₘ g = 0 :=
  (tensorHomBilin R C).map_zero₂ g

private theorem tensorHom_zero' (f : X ⟶ Y) : f ⊗ₘ (0 : X' ⟶ Y') = 0 :=
  (tensorHomBilin R C f).map_zero

private theorem add_tensorHom' (f₁ f₂ : X ⟶ Y) (g : X' ⟶ Y') :
    (f₁ + f₂) ⊗ₘ g = f₁ ⊗ₘ g + f₂ ⊗ₘ g :=
  (tensorHomBilin R C).map_add₂ f₁ f₂ g

private theorem tensorHom_add' (f : X ⟶ Y) (g₁ g₂ : X' ⟶ Y') :
    f ⊗ₘ (g₁ + g₂) = f ⊗ₘ g₁ + f ⊗ₘ g₂ :=
  (tensorHomBilin R C f).map_add g₁ g₂

private theorem smul_tensorHom' (r : R) (f : X ⟶ Y) (g : X' ⟶ Y') :
    (r • f) ⊗ₘ g = r • (f ⊗ₘ g) :=
  (tensorHomBilin R C).map_smul₂ r f g

private theorem tensorHom_smul' (r : R) (f : X ⟶ Y) (g : X' ⟶ Y') :
    f ⊗ₘ (r • g) = r • (f ⊗ₘ g) :=
  (tensorHomBilin R C f).map_smul r g

end Bilinear

/-! Each axiom is linear in each morphism it involves, so `homOf_induction` reduces it to embedded
morphisms, where it is the image under `homOf` of the same axiom in `C`. -/

section Axioms

attribute [local simp] zero_tensorHom' tensorHom_zero' add_tensorHom' tensorHom_add'
  smul_tensorHom' tensorHom_smul'

private theorem id_tensorHom_id' (X Y : Free R C) : 𝟙 X ⊗ₘ 𝟙 Y = 𝟙 (X ⊗ Y) := by
  rw [← homOf_id, ← homOf_id, ← homOf_tensorHom, id_tensorHom_id]
  exact homOf_id (X ⊗ Y)

private theorem tensorHom_comp_tensorHom' {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Free R C} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂) := by
  induction f₁ using homOf_induction with
  | homOf f₁ =>
    induction f₂ using homOf_induction with
    | homOf f₂ =>
      induction g₁ using homOf_induction with
      | homOf g₁ =>
        induction g₂ using homOf_induction with
        | homOf g₂ =>
          simp only [← homOf_tensorHom, ← homOf_comp, tensorHom_comp_tensorHom]
        | _ => simp_all
      | _ => simp_all
    | _ => simp_all
  | _ => simp_all

private theorem associator_naturality' {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Free R C} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (α_ Y₁ Y₂ Y₃).hom = (α_ X₁ X₂ X₃).hom ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) := by
  induction f₁ using homOf_induction with
  | homOf f₁ =>
    induction f₂ using homOf_induction with
    | homOf f₂ =>
      induction f₃ using homOf_induction with
      | homOf f₃ =>
        simp only [associator_hom', ← homOf_tensorHom, ← homOf_comp, associator_naturality]
      | _ => simp_all
    | _ => simp_all
  | _ => simp_all

private theorem leftUnitor_naturality' {X Y : Free R C} (f : X ⟶ Y) :
    (𝟙 (𝟙_ (Free R C)) ⊗ₘ f) ≫ (λ_ Y).hom = (λ_ X).hom ≫ f := by
  induction f using homOf_induction with
  | homOf f =>
    rw [← homOf_id, leftUnitor_hom', leftUnitor_hom', ← homOf_tensorHom, ← homOf_comp,
      ← homOf_comp, id_tensorHom]
    exact congrArg homOf (leftUnitor_naturality f)
  | _ => simp_all

private theorem rightUnitor_naturality' {X Y : Free R C} (f : X ⟶ Y) :
    (f ⊗ₘ 𝟙 (𝟙_ (Free R C))) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f := by
  induction f using homOf_induction with
  | homOf f =>
    rw [← homOf_id, rightUnitor_hom', rightUnitor_hom', ← homOf_tensorHom, ← homOf_comp,
      ← homOf_comp, tensorHom_id]
    exact congrArg homOf (rightUnitor_naturality f)
  | _ => simp_all

private theorem pentagon' (W X Y Z : Free R C) :
    ((α_ W X Y).hom ⊗ₘ 𝟙 Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫ (𝟙 W ⊗ₘ (α_ X Y Z).hom) =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom := by
  simp only [associator_hom', ← homOf_id, ← homOf_tensorHom, ← homOf_comp, tensorHom_id,
    id_tensorHom]
  exact congrArg homOf (pentagon _ _ _ _)

private theorem triangle' (X Y : Free R C) :
    (α_ X (𝟙_ (Free R C)) Y).hom ≫ (𝟙 X ⊗ₘ (λ_ Y).hom) = (ρ_ X).hom ⊗ₘ 𝟙 Y := by
  simp only [associator_hom', leftUnitor_hom', rightUnitor_hom', ← homOf_id, ← homOf_tensorHom,
    ← homOf_comp, tensorHom_id, id_tensorHom]
  exact congrArg homOf (triangle _ _)

end Axioms

variable (R C) in
/-- **The free `R`-linear category on a monoidal category is monoidal**, with the tensor product
of objects of `C` and the bilinear extension of the tensor product of morphisms. -/
noncomputable instance instMonoidalCategory : MonoidalCategory (Free R C) :=
  -- The axioms are passed through `by exact`: the body of an instance is exposed, so it cannot
  -- name the private lemmas above directly, while its proofs can.
  .ofTensorHom (by exact id_tensorHom_id') (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    (by exact tensorHom_comp_tensorHom') (by exact associator_naturality')
    (by exact leftUnitor_naturality') (by exact rightUnitor_naturality') (by exact pentagon')
    (by exact triangle')

/-- The tensor product of `Free R C` is additive in each variable. -/
instance instMonoidalPreadditive : MonoidalPreadditive (Free R C) where
  whiskerLeft_zero := by exact tensorHom_zero' _
  zero_whiskerRight := by exact zero_tensorHom' _
  whiskerLeft_add _ _ := by exact tensorHom_add' _ _ _
  add_whiskerRight _ _ := by exact add_tensorHom' _ _ _

/-- The tensor product of `Free R C` is `R`-bilinear. -/
instance instMonoidalLinear : MonoidalLinear R (Free R C) where
  whiskerLeft_smul _ _ _ r f := by exact tensorHom_smul' r _ f
  smul_whiskerRight r _ _ f _ := by exact smul_tensorHom' r f _

/-- The left whiskering of a single-term combination in `Free R C`. -/
@[simp]
theorem whiskerLeft_single (X : C) {Y Z : C} (f : Y ⟶ Z) (r : R) :
    ((embedding R C).obj X ◁ (Finsupp.single f r : (Y ⟶ Z) →₀ R) :
        (embedding R C).obj X ⊗ (embedding R C).obj Y ⟶
          (embedding R C).obj X ⊗ (embedding R C).obj Z) =
      (Finsupp.single (X ◁ f) r : (X ⊗ Y ⟶ X ⊗ Z) →₀ R) :=
  (tensorHomBilin_single_single (𝟙 X) f 1 r).trans (by rw [id_tensorHom, one_mul])

/-- The right whiskering of a single-term combination in `Free R C`. -/
@[simp]
theorem single_whiskerRight {X Y : C} (f : X ⟶ Y) (r : R) (Z : C) :
    ((Finsupp.single f r : (X ⟶ Y) →₀ R) ▷ (embedding R C).obj Z :
        (embedding R C).obj X ⊗ (embedding R C).obj Z ⟶
          (embedding R C).obj Y ⊗ (embedding R C).obj Z) =
      (Finsupp.single (f ▷ Z) r : (X ⊗ Z ⟶ Y ⊗ Z) →₀ R) :=
  (tensorHomBilin_single_single f (𝟙 Z) r 1).trans (by rw [tensorHom_id, mul_one])

/-! ### The embedding is strict monoidal -/

private theorem homOf_whiskerLeft (X : Free R C) {Y Z : Free R C} (f : obj Y ⟶ obj Z) :
    X ◁ homOf f = homOf (obj X ◁ f) := by
  rw [← id_tensorHom, ← homOf_id, ← homOf_tensorHom, id_tensorHom]

private theorem homOf_whiskerRight {X Y : Free R C} (f : obj X ⟶ obj Y) (Z : Free R C) :
    homOf f ▷ Z = homOf (f ▷ obj Z) := by
  rw [← tensorHom_id, ← homOf_id, ← homOf_tensorHom, tensorHom_id]

/-! The following comparisons are not `@[simp]`: the simp normal form of `(embedding R C).map f` is
the single-term combination `Finsupp.single f 1` (Mathlib's `Free.embedding_map`), on which the
`@[simp]` lemmas `single_tensorHom_single`, `whiskerLeft_single` and `single_whiskerRight` compute
the tensor product and the whiskerings. -/

/-- The embedding sends tensor products of morphisms of `C` to tensor products in `Free R C`. -/
theorem embedding_map_tensorHom {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (embedding R C).map (f ⊗ₘ g) = (embedding R C).map f ⊗ₘ (embedding R C).map g :=
  (homOf_tensorHom (X := (embedding R C).obj X) (X' := (embedding R C).obj X') f g)

/-- The embedding sends left whiskerings in `C` to left whiskerings in `Free R C`. -/
theorem embedding_map_whiskerLeft (X : C) {Y Z : C} (f : Y ⟶ Z) :
    (embedding R C).map (X ◁ f) = (embedding R C).obj X ◁ (embedding R C).map f :=
  (homOf_whiskerLeft ((embedding R C).obj X) (Y := (embedding R C).obj Y) f).symm

/-- The embedding sends right whiskerings in `C` to right whiskerings in `Free R C`. -/
theorem embedding_map_whiskerRight {X Y : C} (f : X ⟶ Y) (Z : C) :
    (embedding R C).map (f ▷ Z) = (embedding R C).map f ▷ (embedding R C).obj Z :=
  (homOf_whiskerRight (X := (embedding R C).obj X) f ((embedding R C).obj Z)).symm

/-- The embedding sends the associator of `C` to the associator of `Free R C`. -/
theorem embedding_map_associator_hom (X Y Z : C) :
    (embedding R C).map (α_ X Y Z).hom =
      (α_ ((embedding R C).obj X) ((embedding R C).obj Y) ((embedding R C).obj Z)).hom := (rfl)

/-- The embedding sends the inverse associator of `C` to that of `Free R C`. -/
theorem embedding_map_associator_inv (X Y Z : C) :
    (embedding R C).map (α_ X Y Z).inv =
      (α_ ((embedding R C).obj X) ((embedding R C).obj Y) ((embedding R C).obj Z)).inv := (rfl)

/-- The embedding sends the left unitor of `C` to the left unitor of `Free R C`. -/
theorem embedding_map_leftUnitor_hom (X : C) :
    (embedding R C).map (λ_ X).hom = (λ_ ((embedding R C).obj X)).hom := (rfl)

/-- The embedding sends the inverse left unitor of `C` to that of `Free R C`. -/
theorem embedding_map_leftUnitor_inv (X : C) :
    (embedding R C).map (λ_ X).inv = (λ_ ((embedding R C).obj X)).inv := (rfl)

/-- The embedding sends the right unitor of `C` to the right unitor of `Free R C`. -/
theorem embedding_map_rightUnitor_hom (X : C) :
    (embedding R C).map (ρ_ X).hom = (ρ_ ((embedding R C).obj X)).hom := (rfl)

/-- The embedding sends the inverse right unitor of `C` to that of `Free R C`. -/
theorem embedding_map_rightUnitor_inv (X : C) :
    (embedding R C).map (ρ_ X).inv = (ρ_ ((embedding R C).obj X)).inv := (rfl)

/-- The embedding of `C` into `Free R C` is a strict monoidal functor: its comparison morphisms are
identities. -/
noncomputable instance instMonoidalEmbedding : (embedding R C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f X' => by
        exact (Category.comp_id _).trans ((homOf_whiskerRight f _).trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun X' f => by
        exact (Category.comp_id _).trans ((homOf_whiskerLeft _ f).trans (Category.id_comp _).symm)
      -- In the remaining fields the comparison morphisms are `(Iso.refl _).hom`, and the images
      -- under `embedding R C` of the associator and unitors of `C` are those of `Free R C`
      -- (`embedding_map_associator_hom` and the unitor versions hold by `rfl`). The goals therefore
      -- agree only by definition with the statements over `Free R C` below, which use `𝟙` and the
      -- structure isomorphisms of `Free R C`; this blocks `simp` on the goals themselves, so each
      -- field is closed by the `simp`-proved restatement.
      associativity := fun X Y Z => by
        exact (by simp : ∀ X Y Z : Free R C, 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ (α_ X Y Z).hom =
          (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 (X ⊗ (Y ⊗ Z))) X Y Z
      left_unitality := fun X => by
        exact (by simp : ∀ X : Free R C,
          (λ_ X).hom = 𝟙 (𝟙_ _) ▷ X ≫ 𝟙 (𝟙_ _ ⊗ X) ≫ (λ_ X).hom) X
      right_unitality := fun X => by
        exact (by simp : ∀ X : Free R C,
          (ρ_ X).hom = X ◁ 𝟙 (𝟙_ _) ≫ 𝟙 (X ⊗ 𝟙_ _) ≫ (ρ_ X).hom) X }

/-- The unit comparison morphism of `embedding R C` is the identity. -/
@[simp]
theorem embedding_ε : Functor.LaxMonoidal.ε (embedding R C) = 𝟙 (𝟙_ (Free R C)) := (rfl)

/-- The tensor comparison morphisms of `embedding R C` are identities. -/
@[simp]
theorem embedding_μ (X Y : C) :
    Functor.LaxMonoidal.μ (embedding R C) X Y =
      𝟙 ((embedding R C).obj X ⊗ (embedding R C).obj Y) := (rfl)

/-- The counit comparison morphism of `embedding R C` is the identity. -/
@[simp]
theorem embedding_η : Functor.OplaxMonoidal.η (embedding R C) = 𝟙 (𝟙_ (Free R C)) := (rfl)

/-- The cotensor comparison morphisms of `embedding R C` are identities. -/
@[simp]
theorem embedding_δ (X Y : C) :
    Functor.OplaxMonoidal.δ (embedding R C) X Y =
      𝟙 ((embedding R C).obj X ⊗ (embedding R C).obj Y) := (rfl)

/-! ### The monoidal universal property -/

section Lift

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear R D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear R D] (F : C ⥤ D)

omit [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear R D] in
private theorem lift_map_homOf {X Y : Free R C} (f : obj X ⟶ obj Y) :
    (lift R F).map (homOf f) = F.map f :=
  (lift_map_single R F f 1).trans (one_smul R _)

section LaxMonoidal

variable [F.LaxMonoidal]

/-- The unit morphism of `lift R F`, typed against the objects of `lift R F`. -/
private noncomputable def liftε : 𝟙_ D ⟶ (lift R F).obj (𝟙_ (Free R C)) :=
  Functor.LaxMonoidal.ε F

/-- The tensorator of `lift R F`, typed against the objects of `lift R F`. -/
private noncomputable def liftμ (X Y : Free R C) :
    (lift R F).obj X ⊗ (lift R F).obj Y ⟶ (lift R F).obj (X ⊗ Y) :=
  Functor.LaxMonoidal.μ F (obj X) (obj Y)

private theorem liftμ_natural_left {X Y : Free R C} (f : X ⟶ Y) (X' : Free R C) :
    (lift R F).map f ▷ (lift R F).obj X' ≫ liftμ F Y X' =
      liftμ F X X' ≫ (lift R F).map (f ▷ X') := by
  induction f using homOf_induction with
  | homOf f =>
    rw [homOf_whiskerRight, lift_map_homOf, lift_map_homOf]
    exact Functor.LaxMonoidal.μ_natural_left F f (obj X')
  | _ => simp_all [-lift_map, Preadditive.add_comp, Preadditive.comp_add]

private theorem liftμ_natural_right {X Y : Free R C} (X' : Free R C) (f : X ⟶ Y) :
    (lift R F).obj X' ◁ (lift R F).map f ≫ liftμ F X' Y =
      liftμ F X' X ≫ (lift R F).map (X' ◁ f) := by
  induction f using homOf_induction with
  | homOf f =>
    rw [homOf_whiskerLeft, lift_map_homOf, lift_map_homOf]
    exact Functor.LaxMonoidal.μ_natural_right F (obj X') f
  | _ => simp_all [-lift_map, Preadditive.add_comp, Preadditive.comp_add]

omit [MonoidalPreadditive D] [MonoidalLinear R D] in
private theorem liftμ_associativity (X Y Z : Free R C) :
    liftμ F X Y ▷ (lift R F).obj Z ≫ liftμ F (X ⊗ Y) Z ≫ (lift R F).map (α_ X Y Z).hom =
      (α_ ((lift R F).obj X) ((lift R F).obj Y) ((lift R F).obj Z)).hom ≫
        (lift R F).obj X ◁ liftμ F Y Z ≫ liftμ F X (Y ⊗ Z) := by
  rw [associator_hom', lift_map_homOf]
  exact Functor.LaxMonoidal.associativity F (obj X) (obj Y) (obj Z)

omit [MonoidalPreadditive D] [MonoidalLinear R D] in
private theorem liftμ_left_unitality (X : Free R C) :
    (λ_ ((lift R F).obj X)).hom =
      liftε F ▷ (lift R F).obj X ≫ liftμ F (𝟙_ (Free R C)) X ≫ (lift R F).map (λ_ X).hom := by
  rw [leftUnitor_hom', lift_map_homOf]
  exact Functor.LaxMonoidal.left_unitality F (obj X)

omit [MonoidalPreadditive D] [MonoidalLinear R D] in
private theorem liftμ_right_unitality (X : Free R C) :
    (ρ_ ((lift R F).obj X)).hom =
      (lift R F).obj X ◁ liftε F ≫ liftμ F X (𝟙_ (Free R C)) ≫ (lift R F).map (ρ_ X).hom := by
  rw [rightUnitor_hom', lift_map_homOf]
  exact Functor.LaxMonoidal.right_unitality F (obj X)

end LaxMonoidal

variable (R) in
/-- **The extension of a lax monoidal functor is lax monoidal.** The `R`-linear extension
`lift R F : Free R C ⥤ D` of a lax monoidal functor `F : C ⥤ D` into a monoidal `R`-linear category
is lax monoidal, with the structure morphisms of `F`. -/
noncomputable instance instLaxMonoidalLift [F.LaxMonoidal] : (lift R F).LaxMonoidal where
  ε := Functor.LaxMonoidal.ε F
  μ (X Y : C) := Functor.LaxMonoidal.μ F X Y
  μ_natural_left f X' := by exact liftμ_natural_left F f X'
  μ_natural_right X' f := by exact liftμ_natural_right F X' f
  associativity X Y Z := by exact liftμ_associativity F X Y Z
  left_unitality X := by exact liftμ_left_unitality F X
  right_unitality X := by exact liftμ_right_unitality F X

/-- The unit comparison morphism of `lift R F` is that of `F`. -/
@[simp]
theorem lift_ε [F.LaxMonoidal] : Functor.LaxMonoidal.ε (lift R F) = Functor.LaxMonoidal.ε F :=
  (rfl)

/-- The tensor comparison morphisms of `lift R F` are those of `F`. -/
@[simp]
theorem lift_μ [F.LaxMonoidal] (X Y : C) :
    Functor.LaxMonoidal.μ (lift R F) X Y = Functor.LaxMonoidal.μ F X Y := (rfl)

variable (R) in
/-- **The extension of a strong monoidal functor is strong monoidal**, with the structure
isomorphisms of `F`. -/
noncomputable instance instMonoidalLift [F.Monoidal] : (lift R F).Monoidal :=
  have : IsIso (Functor.LaxMonoidal.ε (lift R F)) :=
    inferInstanceAs (IsIso (Functor.LaxMonoidal.ε F))
  have (X Y : Free R C) : IsIso (Functor.LaxMonoidal.μ (lift R F) X Y) := by
    exact inferInstanceAs (IsIso (Functor.LaxMonoidal.μ F (obj X) (obj Y)))
  -- Reuse the lax monoidal instance above, so that the two lax structures agree reducibly.
  { Functor.Monoidal.ofLaxMonoidal (lift R F) with toLaxMonoidal := inferInstance }

/-- The counit comparison morphism of `lift R F` is that of `F`. -/
@[simp]
theorem lift_η [F.Monoidal] : Functor.OplaxMonoidal.η (lift R F) = Functor.OplaxMonoidal.η F :=
  (cancel_epi (Functor.LaxMonoidal.ε (lift R F))).1
    ((Functor.Monoidal.ε_η (lift R F)).trans (Functor.Monoidal.ε_η F).symm)

/-- The cotensor comparison morphisms of `lift R F` are those of `F`. -/
@[simp]
theorem lift_δ [F.Monoidal] (X Y : C) :
    Functor.OplaxMonoidal.δ (lift R F) X Y = Functor.OplaxMonoidal.δ F X Y :=
  have : Epi (Functor.LaxMonoidal.μ (lift R F) X Y) :=
    inferInstanceAs (Epi (Functor.LaxMonoidal.μ F X Y))
  (cancel_epi (Functor.LaxMonoidal.μ (lift R F) X Y)).1
    ((Functor.Monoidal.μ_δ (lift R F) X Y).trans (Functor.Monoidal.μ_δ F X Y).symm)

/-- The identification `embeddingLiftIso R F : embedding R C ⋙ lift R F ≅ F` is a monoidal natural
isomorphism. -/
instance isMonoidal_embeddingLiftIso_hom [F.LaxMonoidal] :
    NatTrans.IsMonoidal (embeddingLiftIso R F).hom where
  unit := by
    rw [Functor.LaxMonoidal.comp_ε]
    -- The unit morphism of `embedding R C` and the components of `embeddingLiftIso R F` are
    -- identities, but between objects that agree only by definition (`(embedding R C).obj X` is
    -- `X`, and the tensor products of `Free R C` are those of `C`), which blocks `simp`.
    -- Restate the goal with these identities typed against the objects of `Free R C`.
    change (Functor.LaxMonoidal.ε (lift R F) ≫ (lift R F).map (𝟙 (𝟙_ (Free R C)))) ≫
      𝟙 ((lift R F).obj (𝟙_ (Free R C))) = Functor.LaxMonoidal.ε (lift R F)
    rw [Functor.map_id, Category.comp_id, Category.comp_id]
  tensor X Y := by
    rw [Functor.LaxMonoidal.comp_μ]
    -- As for `unit`, restate the goal with the identities typed against the objects of `Free R C`.
    change (Functor.LaxMonoidal.μ (lift R F) ((embedding R C).obj X) ((embedding R C).obj Y) ≫
        (lift R F).map (𝟙 ((embedding R C).obj X ⊗ (embedding R C).obj Y))) ≫
          𝟙 ((lift R F).obj ((embedding R C).obj X ⊗ (embedding R C).obj Y)) =
      (𝟙 ((lift R F).obj ((embedding R C).obj X)) ⊗ₘ 𝟙 ((lift R F).obj ((embedding R C).obj Y))) ≫
        Functor.LaxMonoidal.μ (lift R F) ((embedding R C).obj X) ((embedding R C).obj Y)
    rw [Functor.map_id, Category.comp_id, Category.comp_id, id_tensorHom_id, Category.id_comp]

omit [Preadditive D] [Linear R D] [MonoidalCategory D] [MonoidalPreadditive D]
  [MonoidalLinear R D] in
private theorem map_ε_embedding (G : Free R C ⥤ D) :
    G.map (Functor.LaxMonoidal.ε (embedding R C)) = 𝟙 (G.obj (𝟙_ (Free R C))) :=
  G.map_id _

omit [Preadditive D] [Linear R D] [MonoidalCategory D] [MonoidalPreadditive D]
  [MonoidalLinear R D] in
private theorem map_μ_embedding (G : Free R C ⥤ D) (X Y : C) :
    G.map (Functor.LaxMonoidal.μ (embedding R C) X Y) =
      𝟙 (G.obj ((embedding R C).obj X ⊗ (embedding R C).obj Y)) :=
  G.map_id _

omit [MonoidalPreadditive D] [MonoidalLinear R D] in
/-- The natural isomorphism `Free.ext R α` between `R`-linear lax monoidal functors out of
`Free R C` is monoidal when `α` is. -/
instance isMonoidal_ext_hom {G H : Free R C ⥤ D} [G.Additive] [G.Linear R] [H.Additive]
    [H.Linear R] [G.LaxMonoidal] [H.LaxMonoidal] (α : embedding R C ⋙ G ≅ embedding R C ⋙ H)
    [NatTrans.IsMonoidal α.hom] : NatTrans.IsMonoidal (ext R α).hom where
  unit := by
    have h := NatTrans.IsMonoidal.unit (τ := α.hom)
    rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, map_ε_embedding,
      map_ε_embedding] at h
    rw [← Category.comp_id (Functor.LaxMonoidal.ε G), ← Category.comp_id (Functor.LaxMonoidal.ε H)]
    -- The components of `ext R α` are those of `α`.
    exact h
  tensor X Y := by
    have h := NatTrans.IsMonoidal.tensor (τ := α.hom) (obj X) (obj Y)
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, map_μ_embedding,
      map_μ_embedding] at h
    rw [← Category.comp_id (Functor.LaxMonoidal.μ G X Y),
      ← Category.comp_id (Functor.LaxMonoidal.μ H X Y)]
    -- The components of `ext R α` are those of `α`.
    exact h

/-- The identification `Free.liftUnique R F L α` of an `R`-linear lax monoidal functor `L` with
`Free.lift R F` is monoidal when `α` is. -/
instance isMonoidal_liftUnique_hom [F.LaxMonoidal] (L : Free R C ⥤ D) [L.Additive] [L.Linear R]
    [L.LaxMonoidal] (α : embedding R C ⋙ L ≅ F) [NatTrans.IsMonoidal α.hom] :
    NatTrans.IsMonoidal (liftUnique R F L α).hom :=
  have : NatTrans.IsMonoidal (α ≪≫ (embeddingLiftIso R F).symm).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (α.hom ≫ (embeddingLiftIso R F).inv))
  inferInstanceAs (NatTrans.IsMonoidal (ext R (α ≪≫ (embeddingLiftIso R F).symm)).hom)

end Lift

end CategoryTheory.Free
