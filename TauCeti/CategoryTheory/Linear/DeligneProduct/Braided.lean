/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.DeligneProduct.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Braided.Prod.Basic
public import TauCeti.CategoryTheory.Monoidal.Envelope.Mat.Braided

/-!
# The braiding on the Deligne tensor product

The linear tensor product of two braided monoidal linear categories is braided componentwise.
Its additive envelope, the finite Deligne product, inherits the existing matrix braiding. The
canonical inclusion of pairs is braided strong monoidal with its existing comparison maps.

## Main declarations

* `TauCeti.LinearTensor.instBraidedCategory` gives the linear tensor product its factorwise
  braiding.
* `TauCeti.DeligneProduct.braiding_hom_apply_swap` and
  `TauCeti.DeligneProduct.braiding_inv_apply_swap` compute the nonzero finite-family entries.
* `TauCeti.DeligneProduct.uncurryBifunctorBraided` makes the canonical pair inclusion braided
  strong monoidal.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, and V. Ostrik, *Tensor Categories*][egno15],
  Definition 8.1.1 and Proposition 8.6.1.
-/

public section

open CategoryTheory MonoidalCategory Preadditive

universe w v₁ v₂ u₁ u₂

namespace TauCeti.LinearTensor

variable {k : Type w} [CommSemiring k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D]

local notation "tensorHomMap" =>
  TensorProduct.map₂ MonoidalCategory.tensorHomLinear MonoidalCategory.tensorHomLinear

omit [BraidedCategory C] [BraidedCategory D] in
/-- Tensoring is additive in the first variable. -/
private theorem add_tensorHom_aux {P Q P' Q' : LinearTensor k C D}
    (f g : P ⟶ Q) (h : P' ⟶ Q') :
    (f + g) ⊗ₘ h = f ⊗ₘ h + g ⊗ₘ h :=
  LinearMap.map_add₂ tensorHomMap f g h

omit [BraidedCategory C] [BraidedCategory D] in
/-- Tensoring is additive in the second variable. -/
private theorem tensorHom_add_aux {P Q P' Q' : LinearTensor k C D}
    (f : P ⟶ Q) (g h : P' ⟶ Q') :
    f ⊗ₘ (g + h) = f ⊗ₘ g + f ⊗ₘ h :=
  map_add (tensorHomMap f) g h

/-- The factorwise braiding isomorphism on the linear tensor product. -/
private def braidingIso (P Q : LinearTensor k C D) : P ⊗ Q ≅ Q ⊗ P :=
  isoMk (β_ P.fst Q.fst) (β_ P.snd Q.snd)

/-- The factorwise braiding is natural for arbitrary morphisms of the linear tensor product. -/
private theorem braidingIso_naturality {P P' Q Q' : LinearTensor k C D}
    (f : P ⟶ P') (g : Q ⟶ Q') :
    (f ⊗ₘ g) ≫ (braidingIso P' Q').hom = (braidingIso P Q).hom ≫ (g ⊗ₘ f) := by
  obtain ⟨_, _⟩ := P
  obtain ⟨_, _⟩ := P'
  obtain ⟨_, _⟩ := Q
  obtain ⟨_, _⟩ := Q'
  induction f using hom_induction_on with
  | add _ _ h₁ h₂ => simp only [add_tensorHom_aux, tensorHom_add_aux, add_comp, comp_add, h₁, h₂]
  | tmul f f' =>
    induction g using hom_induction_on with
    | add _ _ h₁ h₂ => simp only [tensorHom_add_aux, add_tensorHom_aux, add_comp, comp_add, h₁, h₂]
    | tmul g g' =>
      simp only [tmul_tensorHom_tmul, braidingIso, isoMk_hom, tmul_comp_tmul,
        BraidedCategory.braiding_naturality]

/-- The linear tensor product of two braided monoidal linear categories is braided. -/
@[no_expose]
instance instBraidedCategory : BraidedCategory (LinearTensor k C D) where
  braiding := braidingIso
  braiding_naturality_right P _ _ f := by
    rw [← id_tensorHom, ← tensorHom_id]
    exact braidingIso_naturality (𝟙 P) f
  braiding_naturality_left f Q := by
    rw [← id_tensorHom, ← tensorHom_id]
    exact braidingIso_naturality f (𝟙 Q)
  hexagon_forward P Q R := by
    obtain ⟨P₁, P₂⟩ := P
    obtain ⟨Q₁, Q₂⟩ := Q
    obtain ⟨R₁, R₂⟩ := R
    simp only [braidingIso, associator_def, isoMk_hom, tmul_whiskerRight,
      whiskerLeft_tmul, tmul_comp_tmul]
    apply congrArg₂ tmul
    · change (α_ P₁ Q₁ R₁).hom ≫ (β_ P₁ (Q₁ ⊗ R₁)).hom ≫ (α_ Q₁ R₁ P₁).hom =
        ((β_ P₁ Q₁).hom ▷ R₁) ≫ (α_ Q₁ P₁ R₁).hom ≫ Q₁ ◁ (β_ P₁ R₁).hom
      exact BraidedCategory.hexagon_forward P₁ Q₁ R₁
    · change (α_ P₂ Q₂ R₂).hom ≫ (β_ P₂ (Q₂ ⊗ R₂)).hom ≫ (α_ Q₂ R₂ P₂).hom =
        ((β_ P₂ Q₂).hom ▷ R₂) ≫ (α_ Q₂ P₂ R₂).hom ≫ Q₂ ◁ (β_ P₂ R₂).hom
      exact BraidedCategory.hexagon_forward P₂ Q₂ R₂
  hexagon_reverse P Q R := by
    obtain ⟨P₁, P₂⟩ := P
    obtain ⟨Q₁, Q₂⟩ := Q
    obtain ⟨R₁, R₂⟩ := R
    simp only [braidingIso, associator_def, isoMk_hom, isoMk_inv, tmul_whiskerRight,
      whiskerLeft_tmul, tmul_comp_tmul]
    apply congrArg₂ tmul
    · change (α_ P₁ Q₁ R₁).inv ≫ (β_ (P₁ ⊗ Q₁) R₁).hom ≫ (α_ R₁ P₁ Q₁).inv =
        (P₁ ◁ (β_ Q₁ R₁).hom) ≫ (α_ P₁ R₁ Q₁).inv ≫ ((β_ P₁ R₁).hom ▷ Q₁)
      exact BraidedCategory.hexagon_reverse P₁ Q₁ R₁
    · change (α_ P₂ Q₂ R₂).inv ≫ (β_ (P₂ ⊗ Q₂) R₂).hom ≫ (α_ R₂ P₂ Q₂).inv =
        (P₂ ◁ (β_ Q₂ R₂).hom) ≫ (α_ P₂ R₂ Q₂).inv ≫ ((β_ P₂ R₂).hom ▷ Q₂)
      exact BraidedCategory.hexagon_reverse P₂ Q₂ R₂

/-- The braiding on the linear tensor product is the pair of component braidings. -/
theorem braiding_def (P Q : LinearTensor k C D) :
    β_ P Q = isoMk (β_ P.fst Q.fst) (β_ P.snd Q.snd) :=
  (rfl)

/-- The forward braiding on a pair is the pure tensor of the component braidings. -/
theorem braiding_hom (P Q : LinearTensor k C D) :
    (β_ P Q).hom = tmul (β_ P.fst Q.fst).hom (β_ P.snd Q.snd).hom :=
  (rfl)

/-- The inverse braiding on a pair is the pure tensor of the inverse component braidings. -/
theorem braiding_inv (P Q : LinearTensor k C D) :
    (β_ P Q).inv = tmul (β_ P.fst Q.fst).inv (β_ P.snd Q.snd).inv :=
  (rfl)

/-- The two factor objects centralize each other: their double braiding is the identity. -/
@[simp]
theorem factor_braiding_hom_comp (X : C) (Y : D) :
    (β_ (⟨X, 𝟙_ D⟩ : LinearTensor k C D) ⟨𝟙_ C, Y⟩).hom ≫
        (β_ (⟨𝟙_ C, Y⟩ : LinearTensor k C D) ⟨X, 𝟙_ D⟩).hom =
      𝟙 _ := by
  rw [braiding_hom, braiding_hom, tmul_comp_tmul]
  change tmul _ _ = tmul (𝟙 (X ⊗ 𝟙_ C)) (𝟙 (𝟙_ D ⊗ Y))
  congr <;> simp

/-- The canonical functor from pairs to the linear tensor product is braided strong monoidal. -/
instance uncurryBifunctorBraided :
    (Functor.uncurry.obj (bifunctor k C D)).Braided where
  toMonoidal := uncurryBifunctorMonoidal
  braided P Q := by
    simp only [Functor.uncurry_obj_obj, bifunctor_obj_obj, prodMonoidal_tensorObj,
      uncurry_bifunctor_μ, prodBraided_braiding, Iso.prod_hom, Functor.uncurry_obj_map,
      bifunctor_map_app, bifunctor_obj_map, tmul_comp_tmul, Category.comp_id,
      Category.id_comp]
    rw [braiding_hom]

end TauCeti.LinearTensor

namespace TauCeti.DeligneProduct

variable {k : Type w} [CommSemiring k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D]

/-- The nonzero entries of the Deligne-product braiding are the pure tensors of the two
component braidings. -/
@[simp]
theorem braiding_hom_apply_swap (M N : DeligneProduct k C D) (i : M.ι) (j : N.ι) :
    (β_ M N).hom (i, j) (j, i) =
      LinearTensor.tmul (β_ (M.X i).fst (N.X j).fst).hom
        (β_ (M.X i).snd (N.X j).snd).hom := by
  rw [Mat_.braiding_hom_apply_swap, LinearTensor.braiding_hom]

/-- The nonzero entries of the inverse Deligne-product braiding are the pure tensors of the two
inverse component braidings. -/
@[simp]
theorem braiding_inv_apply_swap (M N : DeligneProduct k C D) (i : M.ι) (j : N.ι) :
    (β_ M N).inv (j, i) (i, j) =
      LinearTensor.tmul (β_ (M.X i).fst (N.X j).fst).inv
        (β_ (M.X i).snd (N.X j).snd).inv := by
  rw [Mat_.braiding_inv_apply_swap, LinearTensor.braiding_inv]

/-- The images of the two factors in the Deligne product centralize each other: their explicit
double braiding is the identity. -/
@[simp]
theorem factor_embeddings_braiding_hom_comp (X : C) (Y : D) :
    (β_ (((bifunctor k C D).obj X).obj (𝟙_ D))
        (((bifunctor k C D).obj (𝟙_ C)).obj Y)).hom ≫
        (β_ (((bifunctor k C D).obj (𝟙_ C)).obj Y)
          (((bifunctor k C D).obj X).obj (𝟙_ D))).hom =
      𝟙 _ := by
  ext p q
  rw [Mat_.braiding_hom_comp_apply]
  obtain ⟨⟨⟩, ⟨⟩⟩ := p
  obtain ⟨⟨⟩, ⟨⟩⟩ := q
  rw [Mat_.braiding_hom_apply_swap]
  rw [LinearTensor.braiding_hom, LinearTensor.braiding_hom,
    LinearTensor.tmul_comp_tmul, Mat_.id_apply_self]
  change LinearTensor.tmul
      ((β_ X (𝟙_ C)).hom ≫ (β_ (𝟙_ C) X).hom)
      ((β_ (𝟙_ D) Y).hom ≫ (β_ Y (𝟙_ D)).hom) =
    𝟙 ((⟨X, 𝟙_ D⟩ : LinearTensor k C D) ⊗ ⟨𝟙_ C, Y⟩)
  simpa only [LinearTensor.braiding_hom, LinearTensor.tmul_comp_tmul] using
    LinearTensor.factor_braiding_hom_comp (k := k) X Y

/-- The canonical functor from pairs to the Deligne product is braided strong monoidal. -/
noncomputable instance uncurryBifunctorBraided :
    (Functor.uncurry.obj (bifunctor k C D)).Braided :=
  inferInstanceAs
    ((Functor.uncurry.obj (LinearTensor.bifunctor k C D) ⋙
      Mat_.embedding (LinearTensor k C D)).Braided)

end TauCeti.DeligneProduct
