/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Opposite
public import TauCeti.Algebra.TemperleyLieb.Category.Algebra.Basic
public import TauCeti.Algebra.TemperleyLieb.Category.Pivotal
public import TauCeti.Algebra.TemperleyLieb.Category.Symmetry
public import TauCeti.Combinatorics.PlanarMatching.Reflect
import TauCeti.CategoryTheory.Monoidal.Linear

/-!
# Horizontal reflection as a functor into the monoidal opposite

Horizontal reflection mirrors the diagrams of the linear Temperley–Lieb category
`TauCeti.TLCat R δ` left to right (`TauCeti.TLCat.reflectHom`). It is covariant for composition
and reverses juxtaposition, `reflect (f ⊗ g) = reflect g ⊗ reflect f`. So it is not a monoidal
functor from `TLCat R δ` to itself, but it is one from `TLCat R δ` to its monoidal opposite
`(TLCat R δ)ᴹᵒᵖ`, in which the two tensor factors are exchanged
(`TauCeti.TLCat.reflectFunctor`). Its structure morphisms are the transports along
`n' + n = n + n'`, and it is an equivalence of categories.

The two reflections, the rotation and the rigid structure are compatible. The right dual of a
morphism is its mirror image turned upside down (`TauCeti.TLCat.rightAdjointMate_eq`), so it
commutes with the rotation of the boundary points, each reflection inverting the rotation. The
nested cups and caps are fixed by horizontal reflection and exchanged by vertical reflection.

## Main definitions

* `TauCeti.TLCat.reflectFunctor`: horizontal reflection, a functor
  `TLCat R δ ⥤ (TLCat R δ)ᴹᵒᵖ`, with a strong monoidal structure
  `TauCeti.TLCat.instMonoidalReflectFunctor`.

## Main results

* `TauCeti.TLCat.reflectHom_comp`, `TauCeti.TLCat.reflectHom_tensorHom`: horizontal reflection
  preserves composition and reverses tensor products.
* `TauCeti.TLCat.rightAdjointMate_eq`, `TauCeti.TLCat.rotateHom_rightAdjointMate`: the right dual
  is the composite of the two reflections, and commutes with the rotation.
* `TauCeti.TLAlg.reflectHom_asHom_e`: on `n` strands, horizontal reflection sends the generator
  `e i` to `e i.rev`.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, Definition 2.1.5
  for the reflection turning diagrams upside down, Definition 2.1.6 for the half-turn, and
  Remark 2.3.5 for the lateral reflection.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite

universe u

namespace TauCeti

namespace TLCat

variable {R : Type u} [CommRing R] {δ : R}

/-! ### Composition and tensor products -/

@[simp]
theorem reflectHom_id (n : ℕ) : reflectHom n n (𝟙 (of n : TLCat R δ)) = 𝟙 (of n) := by
  have h := reflectHom_linearize_map (R := R) (δ := δ) n n (𝟙 (TLDiagCat.of n))
  rw [TLDiagCat.diagram_id, TLDiagram.reflect_id, ← TLDiagCat.diagram_id,
    TLDiagCat.Hom.mk_diagram, (linearize R δ).map_id] at h
  exact h

@[simp]
theorem reflectHom_cup : reflectHom 0 2 (cup : (of 0 : TLCat R δ) ⟶ of 2) = cup := by
  rw [cup_eq_diagBasis, reflectHom_diagBasis]
  exact congrArg _ ((PlanarMatching.subsingleton_of_le_two le_rfl).elim _ _)

@[simp]
theorem reflectHom_cap : reflectHom 2 0 (cap : (of 2 : TLCat R δ) ⟶ of 0) = cap := by
  rw [cap_eq_diagBasis, reflectHom_diagBasis]
  exact congrArg _ ((PlanarMatching.subsingleton_of_le_two le_rfl).elim _ _)

/-- **Horizontal reflection preserves composition** of linear Temperley–Lieb morphisms. -/
@[simp]
theorem reflectHom_comp {n m p : ℕ} (f : (of n : TLCat R δ) ⟶ of m)
    (g : (of m : TLCat R δ) ⟶ of p) :
    reflectHom n p (f ≫ g) = reflectHom n m f ≫ reflectHom m p g := by
  induction f using hom_induction with
  | zero => simp only [map_zero, Limits.zero_comp]
  | add f₁ f₂ h₁ h₂ => simp only [map_add, Preadditive.add_comp, h₁, h₂]
  | smul r f hf => simp only [map_smul, Linear.smul_comp, hf]
  | basis x =>
    induction g using hom_induction with
    | zero => simp only [map_zero, Limits.comp_zero]
    | add g₁ g₂ h₁ h₂ => simp only [map_add, Preadditive.comp_add, h₁, h₂]
    | smul r g hg => simp only [map_smul, Linear.comp_smul, hg]
    | basis y =>
      rw [diagBasis_eq_linearize_map, diagBasis_eq_linearize_map, ← Functor.map_comp,
        reflectHom_linearize_map, reflectHom_linearize_map, reflectHom_linearize_map,
        ← Functor.map_comp]
      exact congrArg (linearize R δ).map (TLDiagCat.hom_ext (TLDiagram.reflect_comp _ _))

/-- Horizontal reflection reverses the tensor product of the images of two diagrams. -/
private theorem reflectHom_linearize_map_tensorHom {n m n' m' : ℕ} (f : TLDiagCat.of n ⟶ .of m)
    (g : TLDiagCat.of n' ⟶ .of m') :
    reflectHom (n + n') (m + m') ((linearize R δ).map f ⊗ₘ (linearize R δ).map g) =
      eqToHom (tensorObj_comm (of n) (of n')) ≫
        (reflectHom n' m' ((linearize R δ).map g) ⊗ₘ reflectHom n m ((linearize R δ).map f)) ≫
          eqToHom (tensorObj_comm (of m') (of m)) := by
  have h : (TLDiagCat.Hom.mk (TLDiagram.reflect (n + n') (m + m') (f ⊗ₘ g).diagram) :
      TLDiagCat.of (n + n') ⟶ .of (m + m')) =
      eqToHom (TLDiagCat.ext (Nat.add_comm n n')) ≫
        ((TLDiagCat.Hom.mk (TLDiagram.reflect n' m' g.diagram) : TLDiagCat.of n' ⟶ .of m') ⊗ₘ
          (TLDiagCat.Hom.mk (TLDiagram.reflect n m f.diagram) : TLDiagCat.of n ⟶ .of m)) ≫
          eqToHom (TLDiagCat.ext (Nat.add_comm m' m)) := by
    apply TLDiagCat.hom_ext
    simp [TLDiagram.reflect_tensor]
  have h' := congrArg (linearize R δ).map h
  simp only [Functor.map_comp, eqToHom_map, linearize_map_tensorHom] at h'
  rw [reflectHom_linearize_map, reflectHom_linearize_map, ← linearize_map_tensorHom]
  exact (reflectHom_linearize_map _ _ _).trans h'

/-- **Horizontal reflection reverses tensor products**: `reflect (f ⊗ g) = reflect g ⊗ reflect f`,
up to the transports along `n + n' = n' + n` and `m' + m = m + m'`. -/
theorem reflectHom_tensorHom {n m n' m' : ℕ} (f : (of n : TLCat R δ) ⟶ of m)
    (g : (of n' : TLCat R δ) ⟶ of m') :
    reflectHom (n + n') (m + m') (f ⊗ₘ g) =
      eqToHom (tensorObj_comm (of n) (of n')) ≫ (reflectHom n' m' g ⊗ₘ reflectHom n m f) ≫
        eqToHom (tensorObj_comm (of m') (of m)) := by
  induction f using hom_induction with
  | zero =>
    simp only [map_zero, MonoidalPreadditive.zero_tensor, MonoidalPreadditive.tensor_zero,
      Limits.zero_comp, Limits.comp_zero]
  | add f₁ f₂ h₁ h₂ =>
    simp only [map_add, MonoidalPreadditive.add_tensor, MonoidalPreadditive.tensor_add,
      Preadditive.add_comp, Preadditive.comp_add, ← h₁, ← h₂]
  | smul r f hf =>
    rw [smul_tensorHom, map_smul (reflectHom n m), tensorHom_smul,
      Linear.smul_comp, Linear.comp_smul, ← hf]
    exact map_smul _ _ _
  | basis x =>
    induction g using hom_induction with
    | zero =>
      simp only [map_zero, MonoidalPreadditive.zero_tensor, MonoidalPreadditive.tensor_zero,
        Limits.zero_comp, Limits.comp_zero]
    | add g₁ g₂ h₁ h₂ =>
      simp only [map_add, MonoidalPreadditive.add_tensor, MonoidalPreadditive.tensor_add,
        Preadditive.add_comp, Preadditive.comp_add, ← h₁, ← h₂]
    | smul r g hg =>
      rw [tensorHom_smul, map_smul (reflectHom n' m'), smul_tensorHom,
        Linear.smul_comp, Linear.comp_smul, ← hg]
      exact map_smul _ _ _
    | basis y =>
      rw [diagBasis_eq_linearize_map, diagBasis_eq_linearize_map]
      exact reflectHom_linearize_map_tensorHom _ _

/-! ### The functor into the monoidal opposite -/

/-- **Horizontal reflection as a functor into the monoidal opposite**: the identity on objects,
and `TauCeti.TLCat.reflectHom` on morphisms. -/
@[expose, simps]
noncomputable def reflectFunctor : TLCat R δ ⥤ (TLCat R δ)ᴹᵒᵖ where
  obj X := mop X
  map {X Y} f := (reflectHom X.as Y.as f).mop
  map_id X := by rw [reflectHom_id X.as]; rfl
  map_comp f g := by rw [reflectHom_comp f g]; rfl

/-- Horizontal reflection is an equivalence of categories. -/
instance : (reflectFunctor (R := R) (δ := δ)).IsEquivalence where
  faithful := ⟨fun {X Y} _ _ h => (reflectHom X.as Y.as).injective (Quiver.Hom.mop_inj h)⟩
  full := ⟨fun {X Y} g => ⟨reflectHom X.as Y.as g.unmop,
    congrArg Quiver.Hom.mop (reflectHom_reflectHom X.as Y.as g.unmop)⟩⟩
  essSurj := ⟨fun Y => ⟨unmop Y, ⟨Iso.refl _⟩⟩⟩

/-- Horizontal reflection moves strands added on the right to the left. -/
theorem reflectHom_whiskerRight {X Y : TLCat R δ} (f : X ⟶ Y) (Z : TLCat R δ) :
    reflectHom (X.as + Z.as) (Y.as + Z.as) (f ▷ Z) =
      eqToHom (tensorObj_comm X Z) ≫ Z ◁ reflectHom X.as Y.as f ≫
        eqToHom (tensorObj_comm Z Y) := by
  rw [← tensorHom_id, ← id_tensorHom]
  refine (reflectHom_tensorHom f (𝟙 (of Z.as))).trans ?_
  rw [reflectHom_id]

/-- Horizontal reflection moves strands added on the left to the right. -/
theorem reflectHom_whiskerLeft (Z : TLCat R δ) {X Y : TLCat R δ} (f : X ⟶ Y) :
    reflectHom (Z.as + X.as) (Z.as + Y.as) (Z ◁ f) =
      eqToHom (tensorObj_comm Z X) ≫ reflectHom X.as Y.as f ▷ Z ≫
        eqToHom (tensorObj_comm Y Z) := by
  rw [← tensorHom_id, ← id_tensorHom]
  refine (reflectHom_tensorHom (𝟙 (of Z.as)) f).trans ?_
  rw [reflectHom_id]

/-- Horizontal reflection fixes the transports between equal objects. -/
theorem reflectHom_eqToHom {X Y : TLCat R δ} (h : X = Y) :
    reflectHom X.as Y.as (eqToHom h) = eqToHom h := by
  subst h
  exact reflectHom_id X.as

/-- **Horizontal reflection is a strong monoidal functor into the monoidal opposite.** Its
structure morphisms are the transports along equalities of objects. -/
noncomputable instance instMonoidalReflectFunctor :
    (reflectFunctor (R := R) (δ := δ)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun X Y => Iso.mop (eqToIso (tensorObj_comm Y X))
      μIso_hom_natural_left := fun {X Y} f Z => Quiver.Hom.unmop_inj <| by
        change Z ◁ reflectHom X.as Y.as f ≫ eqToHom (tensorObj_comm Z Y) =
          eqToHom (tensorObj_comm Z X) ≫ reflectHom (X.as + Z.as) (Y.as + Z.as) (f ▷ Z)
        rw [reflectHom_whiskerRight, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      μIso_hom_natural_right := fun {X Y} Z f => Quiver.Hom.unmop_inj <| by
        change reflectHom X.as Y.as f ▷ Z ≫ eqToHom (tensorObj_comm Y Z) =
          eqToHom (tensorObj_comm X Z) ≫ reflectHom (Z.as + X.as) (Z.as + Y.as) (Z ◁ f)
        rw [reflectHom_whiskerLeft, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      associativity := fun X Y Z => Quiver.Hom.unmop_inj <| by
        change Z ◁ eqToHom (tensorObj_comm Y X) ≫ eqToHom (tensorObj_comm Z (X ⊗ Y)) ≫
            reflectHom ((X ⊗ Y) ⊗ Z).as (X ⊗ (Y ⊗ Z)).as (α_ X Y Z).hom =
          (α_ Z Y X).inv ≫ eqToHom (tensorObj_comm Z Y) ▷ X ≫
            eqToHom (tensorObj_comm (Y ⊗ Z) X)
        rw [associator_hom, associator_inv, reflectHom_eqToHom, whiskerLeft_eqToHom,
          eqToHom_whiskerRight]
        simp only [eqToHom_trans]
      left_unitality := fun X => Quiver.Hom.unmop_inj <| by
        change (ρ_ X).hom = X ◁ 𝟙 (𝟙_ (TLCat R δ)) ≫ eqToHom (tensorObj_comm X (𝟙_ _)) ≫
          reflectHom (𝟙_ (TLCat R δ) ⊗ X).as X.as (λ_ X).hom
        rw [rightUnitor_hom, leftUnitor_hom, reflectHom_eqToHom, MonoidalCategory.whiskerLeft_id,
          Category.id_comp, eqToHom_trans]
      right_unitality := fun X => Quiver.Hom.unmop_inj <| by
        change (λ_ X).hom = 𝟙 (𝟙_ (TLCat R δ)) ▷ X ≫ eqToHom (tensorObj_comm (𝟙_ _) X) ≫
          reflectHom (X ⊗ 𝟙_ (TLCat R δ)).as X.as (ρ_ X).hom
        rw [rightUnitor_hom, leftUnitor_hom, reflectHom_eqToHom, MonoidalCategory.id_whiskerRight,
          Category.id_comp, eqToHom_trans] }

open Functor.LaxMonoidal in
/-- The unit comparison of horizontal reflection is the identity. -/
@[simp]
theorem reflectFunctor_ε : ε (reflectFunctor (R := R) (δ := δ)) = 𝟙 _ := (rfl)

open Functor.OplaxMonoidal in
/-- The counit comparison of horizontal reflection is the identity. -/
@[simp]
theorem reflectFunctor_η : η (reflectFunctor (R := R) (δ := δ)) = 𝟙 _ := (rfl)

open Functor.LaxMonoidal in
/-- The tensor comparison of horizontal reflection is the transport along
`Y.as + X.as = X.as + Y.as`. -/
@[simp]
theorem reflectFunctor_μ (X Y : TLCat R δ) :
    μ reflectFunctor X Y = (eqToHom (tensorObj_comm Y X)).mop := (rfl)

/-- The inverse tensor comparison of horizontal reflection is the transport along
`X.as + Y.as = Y.as + X.as`. -/
@[simp]
theorem reflectFunctor_δ (X Y : TLCat R δ) :
    Functor.OplaxMonoidal.δ reflectFunctor X Y =
      (eqToHom (tensorObj_comm X Y)).mop := (rfl)

/-! ### Compatibility with the rigid structure -/

/-- **The right dual of a morphism is its half-turn**: mirror it left to right, then turn it
upside down. -/
theorem rightAdjointMate_eq {n m : ℕ} (f : (of n : TLCat R δ) ⟶ of m) :
    fᘁ = verticalReflectHom n m (reflectHom n m f) := by
  induction f using hom_induction with
  | zero => simp only [rightAdjointMate_zero, map_zero]
  | add f g hf hg => rw [rightAdjointMate_add, hf, hg, map_add, map_add]
  | smul r f hf => rw [rightAdjointMate_smul, hf, map_smul, map_smul]
  | basis x =>
    rw [rightAdjointMate_diagBasis, diagBasis_eq_linearize_map x, reflectHom_linearize_map,
      verticalReflectHom_linearize_map, linearize_map]
    simp

/-- Taking right duals commutes with rotating the boundary points. -/
theorem rotateHom_rightAdjointMate {n m : ℕ} (f : (of n : TLCat R δ) ⟶ of m) :
    rotateHom m n (fᘁ : (of m : TLCat R δ) ⟶ of n) = (rotateHom n m f)ᘁ := by
  rw [rightAdjointMate_eq, rightAdjointMate_eq, reflectHom_rotateHom,
    verticalReflectHom_rotateHom_symm]

/-- Horizontal reflection fixes the coevaluation of an object, `X.as` nested cups. -/
theorem reflectHom_coevaluation (X : TLCat R δ) :
    reflectHom 0 (X.as + X.as) (η_ X X) = η_ X X := by
  rw [coevaluation_eq_diagBasis]
  refine (reflectHom_diagBasis 0 _ _).trans (congrArg _ ?_)
  rw [← PlanarMatching.cast_reflect]
  dsimp only [tensorObj_as]
  rw [PlanarMatching.reflect_nested, pow_zero, Equiv.Perm.one_apply]

/-- Horizontal reflection fixes the evaluation of an object, `X.as` nested caps. -/
theorem reflectHom_evaluation (X : TLCat R δ) :
    reflectHom (X.as + X.as) 0 (ε_ X X) = ε_ X X := by
  rw [evaluation_eq_diagBasis]
  refine (reflectHom_diagBasis _ 0 _).trans (congrArg _ ?_)
  -- Rotating the `X.as + X.as` points by as many steps is a full turn.
  rw [← PlanarMatching.cast_reflect]
  dsimp only [tensorObj_as]
  rw [PlanarMatching.reflect_nested, ← PlanarMatching.cast_rotate_pow,
    PlanarMatching.rotate_pow_self, Equiv.Perm.one_apply]

/-- Vertical reflection turns the coevaluation of an object into its evaluation. -/
theorem verticalReflectHom_coevaluation (X : TLCat R δ) :
    verticalReflectHom 0 (X.as + X.as) (η_ X X) = ε_ X X := by
  rw [coevaluation_eq_diagBasis, evaluation_eq_diagBasis]
  refine (verticalReflectHom_diagBasis 0 _ _).trans (congrArg _ ?_)
  rw [← PlanarMatching.cast_reflect]
  dsimp only [tensorObj_as]
  rw [PlanarMatching.reflect_nested, PlanarMatching.cast_cast]

end TLCat

namespace TLAlg

variable {R : Type u} [CommRing R] {δ : R} {n : ℕ}

/-- **Horizontal reflection reverses the order of the generators**: on `n` strands it sends `e i`
to `e i.rev`, that is `e (n - 2 - i)` for generators numbered from `0`. -/
theorem reflectHom_asHom_e (i : Fin (n - 1)) :
    TLCat.reflectHom n n (e R δ i).asHom = (e R δ i.rev).asHom := by
  rw [asHom_e, asHom_e, TLCat.reflectHom_linearize_map, TLDiagCat.reflect_diagram_e,
    TLDiagCat.Hom.mk_diagram]

end TLAlg

end TauCeti
