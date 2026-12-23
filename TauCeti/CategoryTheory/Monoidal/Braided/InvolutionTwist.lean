/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.CategoryTheory.Monoidal.InvolutionTwist
import TauCeti.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Braidings twisted by a monoidal involution

Let `C` be a braided `R`-linear monoidal category, where `2` is invertible in `R`, and let `z` be a
monoidal involution of its identity functor. Multiplying the braiding by a scalar `u` on the tensor
products of odd parts, those on which `z` acts by `-1`, gives two new braidings.

* For `u = -1` it is a braiding of `C`, the **super braiding**, given by the Koszul sign rule
  (`TauCeti.superBraidedCategory`). It is symmetric when that of `C` is
  (`TauCeti.superSymmetricCategory`).
* For `u ^ 2 = -1` it is a braiding of the twist of `C` by `z`
  (`TauCeti.AssociatorTwist.ofInvolutionBraidedCategory`): the pair of the 3-cocycle
  `(-1) ^ (a * b * c)` and of `u ^ (a * b)` is an abelian 3-cocycle of `ℤ/2`.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, §8.4, for abelian 3-cocycles.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

universe v u w

namespace CategoryTheory.NatTrans

open TauCeti

/-- The braiding commutes with multiplication by a scalar on odd tensor odd. -/
@[reassoc]
theorem braiding_hom_comp_oddScale {C : Type u} [Category.{v} C] [Preadditive C] {R : Type w}
    [CommRing R] [Linear R C] [MonoidalCategory C] [Invertible (2 : R)] [BraidedCategory C]
    {z : 𝟭 C ⟶ 𝟭 C} (s : R) (X Y : C) :
    (β_ X Y).hom ≫ z.oddScale s Y X = z.oddScale s X Y ≫ (β_ X Y).hom := by
  simp only [oddScale_def, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Category.comp_id, BraidedCategory.braiding_naturality]

end CategoryTheory.NatTrans

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C] {R : Type w} [CommRing R] [Linear R C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C] [Invertible (2 : R)]

variable {z : 𝟭 C ⟶ 𝟭 C}

section Braided

variable [BraidedCategory C]

/-- The braiding followed by multiplication by `s` on odd tensor odd. -/
private def scaled (z : 𝟭 C ⟶ 𝟭 C) (s : R) (X Y : C) : X ⊗ Y ⟶ Y ⊗ X :=
  (β_ X Y).hom ≫ z.oddScale s Y X

/-- The endomorphism `1 + t • (p ⊗ p ⊗ p)`. For `t = 0` it is the identity, and for `t = -2` it is
the automorphism by which the associator of the twist is multiplied. -/
private def cocycle (z : 𝟭 C ⟶ 𝟭 C) (t : R) (X Y Z : C) : X ⊗ Y ⊗ Z ⟶ X ⊗ Y ⊗ Z :=
  𝟙 _ + t • (oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z)

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
private theorem scaled_natural (s : R) {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ scaled z s X' Y' = scaled z s X Y ≫ (g ⊗ₘ f) := by
  rw [scaled, scaled, BraidedCategory.braiding_naturality_assoc, NatTrans.tensorHom_comp_oddScale,
    Category.assoc]

private theorem hexagon_forward_left [NatTrans.IsMonoidal z] (s t : R) (X Y Z : C) :
    ((α_ X Y Z).hom ≫ cocycle z t X Y Z) ≫ scaled z s X (Y ⊗ Z) ≫
      (α_ Y Z X).hom ≫ cocycle z t Y Z X =
      ((α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom) ≫ cocycle z t Y Z X ≫
      (𝟙 _ + (s - 1) • ((oddPart R z Y ⊗ₘ 𝟙 Z ⊗ₘ oddPart R z X) +
        (𝟙 Y ⊗ₘ oddPart R z Z ⊗ₘ oddPart R z X) +
        (-2 : R) • (oddPart R z Y ⊗ₘ oddPart R z Z ⊗ₘ oddPart R z X))) ≫
      cocycle z t Y Z X := by
  have e₁ (f : X ⟶ X) (g : Y ⟶ Y) (k : Z ⟶ Z) :
      (f ⊗ₘ g ⊗ₘ k) ≫ (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
        ((β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom) ≫ (g ⊗ₘ k ⊗ₘ f) := by
    rw [BraidedCategory.braiding_naturality_assoc, associator_naturality, Category.assoc]
  have d₁ : cocycle z t X Y Z ≫ (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      ((β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom) ≫ cocycle z t Y Z X := by
    simp only [cocycle, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Category.comp_id, e₁]
  have d₂ : z.oddScale s (Y ⊗ Z) X ≫ (α_ Y Z X).hom = (α_ Y Z X).hom ≫ (𝟙 _ + (s - 1) •
      ((oddPart R z Y ⊗ₘ 𝟙 Z ⊗ₘ oddPart R z X) + (𝟙 Y ⊗ₘ oddPart R z Z ⊗ₘ oddPart R z X) +
        (-2 : R) • (oddPart R z Y ⊗ₘ oddPart R z Z ⊗ₘ oddPart R z X))) := by
    simp only [NatTrans.oddScale_def, oddPart_tensor, MonoidalPreadditive.add_tensor,
      smul_tensorHom, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
      Linear.comp_smul, associator_naturality, Category.id_comp, Category.comp_id]
  simp only [scaled, Category.assoc] at d₁ ⊢
  rw [reassoc_of% d₂, reassoc_of% d₁]

private theorem hexagon_forward_right (s t : R) (X Y Z : C) :
    scaled z s X Y ▷ Z ≫ ((α_ Y X Z).hom ≫ cocycle z t Y X Z) ≫ Y ◁ scaled z s X Z =
      ((β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom) ≫
      (𝟙 _ + (s - 1) • (oddPart R z Y ⊗ₘ 𝟙 Z ⊗ₘ oddPart R z X)) ≫ cocycle z t Y Z X ≫
        (𝟙 _ + (s - 1) • (𝟙 Y ⊗ₘ oddPart R z Z ⊗ₘ oddPart R z X)) := by
  have e₂ (f : X ⟶ X) (g : Y ⟶ Y) :
      (g ⊗ₘ f) ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom =
        ((α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom) ≫ (g ⊗ₘ 𝟙 Z ⊗ₘ f) := by
    simp only [← tensorHom_id, ← id_tensorHom, associator_naturality_assoc, Category.assoc,
      tensorHom_comp_tensorHom, BraidedCategory.braiding_naturality, Category.comp_id,
      Category.id_comp]
  have e₃ (f : X ⟶ X) (g : Y ⟶ Y) (k : Z ⟶ Z) :
      (g ⊗ₘ f ⊗ₘ k) ≫ Y ◁ (β_ X Z).hom = Y ◁ (β_ X Z).hom ≫ (g ⊗ₘ k ⊗ₘ f) := by
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, BraidedCategory.braiding_naturality,
      Category.comp_id, Category.id_comp]
  have d₃ : z.oddScale s Y X ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom =
      ((α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom) ≫
        (𝟙 _ + (s - 1) • (oddPart R z Y ⊗ₘ 𝟙 Z ⊗ₘ oddPart R z X)) := by
    simp only [NatTrans.oddScale_def, MonoidalPreadditive.add_whiskerRight,
      MonoidalLinear.smul_whiskerRight, id_whiskerRight, Preadditive.add_comp,
      Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul, e₂, Category.id_comp,
      Category.comp_id]
  have d₄ : cocycle z t Y X Z ≫ Y ◁ (β_ X Z).hom = Y ◁ (β_ X Z).hom ≫ cocycle z t Y Z X := by
    simp only [cocycle, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Category.comp_id, e₃]
  have d₅ : Y ◁ z.oddScale s Z X =
      𝟙 _ + (s - 1) • (𝟙 Y ⊗ₘ oddPart R z Z ⊗ₘ oddPart R z X) := by
    rw [NatTrans.oddScale_def, MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul,
      whiskerLeft_id, id_tensorHom]
  rw [scaled, scaled, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, d₅]
  simp only [Category.assoc] at d₃ ⊢
  rw [reassoc_of% d₄, reassoc_of% d₃]

private theorem hexagon_forward' [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) {s t : R}
    (h : s ^ 2 = 1 + t) (X Y Z : C) :
    ((α_ X Y Z).hom ≫ cocycle z t X Y Z) ≫ scaled z s X (Y ⊗ Z) ≫
        (α_ Y Z X).hom ≫ cocycle z t Y Z X =
      scaled z s X Y ▷ Z ≫ ((α_ Y X Z).hom ≫ cocycle z t Y X Z) ≫ Y ◁ scaled z s X Z := by
  rw [hexagon_forward_left, hexagon_forward_right, BraidedCategory.hexagon_forward]
  congr 1
  simp only [cocycle, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Category.comp_id, tensorHom_comp_tensorHom,
    oddPart_comp_oddPart R hz, smul_add, smul_smul]
  match_scalars
  all_goals first
    | ring1
    | linear_combination (-(1 + t)) * h

/-- The braiding multiplied by `s` on odd tensor odd, for `s` with inverse `s'`. -/
private def scaledIso (hz : z ≫ z = 𝟙 _) {s s' : R} (h : s * s' = 1) (X Y : C) :
    X ⊗ Y ≅ Y ⊗ X :=
  β_ X Y ≪≫
    { hom := z.oddScale s Y X
      inv := z.oddScale s' Y X
      hom_inv_id := by rw [NatTrans.oddScale_comp_oddScale hz, h, NatTrans.oddScale_one]
      inv_hom_id := by rw [NatTrans.oddScale_comp_oddScale hz, mul_comm, h, NatTrans.oddScale_one] }

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
private theorem scaledIso_hom (hz : z ≫ z = 𝟙 _) {s s' : R} (h : s * s' = 1) (X Y : C) :
    (scaledIso hz h X Y).hom = scaled z s X Y :=
  rfl -- both sides are `(β_ X Y).hom ≫ z.oddScale s Y X` by definition

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- The inverse is the reverse braiding, multiplied by the inverse scalar on odd tensor odd. -/
private theorem scaledIso_inv (hz : z ≫ z = 𝟙 _) {s s' : R} (h : s * s' = 1) (X Y : C) :
    (scaledIso hz h X Y).inv = (letI := reverseBraiding C; scaled z s' Y X) := by
  -- Unfold `scaledIso` and `scaled`; the reverse braiding of `Y` and `X` is `(β_ X Y).symm`.
  change z.oddScale s' Y X ≫ (β_ X Y).inv = (β_ X Y).inv ≫ z.oddScale s' X Y
  rw [Iso.comp_inv_eq, Category.assoc, ← NatTrans.braiding_hom_comp_oddScale, Iso.inv_hom_id_assoc]

omit [BraidedCategory C] in
private theorem cocycle_neg_two [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) (X Y Z : C) :
    cocycle z (-2 : R) X Y Z = ((AssociatorTwist.ofInvolution R z hz).app X Y Z).hom := by
  rw [AssociatorTwist.ofInvolution_app_hom, cocycle]

omit [MonoidalPreadditive C] [MonoidalLinear R C] [BraidedCategory C] in
private theorem cocycle_zero (X Y Z : C) : cocycle z (0 : R) X Y Z = 𝟙 _ := by
  rw [cocycle, zero_smul, add_zero]

private theorem hexagon_forward_neg_one [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) (X Y Z : C) :
    (α_ X Y Z).hom ≫ scaled z (-1 : R) X (Y ⊗ Z) ≫ (α_ Y Z X).hom =
      scaled z (-1 : R) X Y ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ scaled z (-1 : R) X Z := by
  simpa only [cocycle_zero, Category.comp_id] using
    hexagon_forward' (z := z) hz (s := (-1 : R)) (t := 0) (by ring) X Y Z

private theorem hexagon_forward_twist [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) {s : R}
    (hs : s ^ 2 = -1) (X Y Z : C) :
    ((α_ X Y Z).hom ≫ ((AssociatorTwist.ofInvolution R z hz).app X Y Z).hom) ≫
        scaled z s X (Y ⊗ Z) ≫
          (α_ Y Z X).hom ≫ ((AssociatorTwist.ofInvolution R z hz).app Y Z X).hom =
      scaled z s X Y ▷ Z ≫
        ((α_ Y X Z).hom ≫ ((AssociatorTwist.ofInvolution R z hz).app Y X Z).hom) ≫
          Y ◁ scaled z s X Z := by
  simp only [← cocycle_neg_two]
  exact hexagon_forward' hz (by rw [hs]; ring) X Y Z

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
private theorem scaled_natural_left (s : R) {X Y : C} (f : X ⟶ Y) (Z : C) :
    f ▷ Z ≫ scaled z s Y Z = scaled z s X Z ≫ Z ◁ f := by
  simpa only [tensorHom_id, id_tensorHom] using scaled_natural (z := z) s f (𝟙 Z)

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
private theorem scaled_natural_right (s : R) (X : C) {Y Z : C} (f : Y ⟶ Z) :
    X ◁ f ≫ scaled z s X Z = scaled z s X Y ≫ f ▷ X := by
  simpa only [tensorHom_id, id_tensorHom] using scaled_natural (z := z) s (𝟙 X) f

variable (R z) in
/-- **The super braiding**: the braiding of `C` multiplied by `-1` on the tensor product of the odd
parts, for a monoidal involution `z` of the identity functor. -/
@[implicit_reducible]
def superBraidedCategory [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) : BraidedCategory C where
  braiding X Y := scaledIso hz (s := (-1 : R)) (s' := -1) (by ring) X Y
  braiding_naturality_right X _ _ f := by
    simpa only [scaledIso_hom] using scaled_natural_right (-1 : R) X f
  braiding_naturality_left f Z := by
    simpa only [scaledIso_hom] using scaled_natural_left (-1 : R) f Z
  hexagon_forward X Y Z := by
    simpa only [scaledIso_hom] using hexagon_forward_neg_one hz X Y Z
  hexagon_reverse X Y Z := by
    refine BraidedCategory.hexagon_reverse_of_inv (fun X Y => scaledIso hz _ X Y) X Y Z ?_
    simp only [scaledIso_inv]
    exact letI := reverseBraiding C; hexagon_forward_neg_one hz Z X Y

@[simp]
theorem superBraidedCategory_braiding_hom [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) (X Y : C) :
    ((superBraidedCategory R z hz).braiding X Y).hom = (β_ X Y).hom ≫ z.oddScale (-1 : R) Y X :=
  (rfl)

@[simp]
theorem superBraidedCategory_braiding_inv [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) (X Y : C) :
    ((superBraidedCategory R z hz).braiding X Y).inv = z.oddScale (-1 : R) Y X ≫ (β_ X Y).inv :=
  (rfl)

/-- The braiding of `C` multiplied by `s` on odd tensor odd, as an isomorphism in the twist. The
category structure and the tensor product of the twist are those of `C`, so the two identities are
those of `scaledIso`. -/
private def twistIso [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) {s : R} (hs : s ^ 2 = -1)
    (X Y : (AssociatorTwist.ofInvolution R z hz).Twisted) : X ⊗ Y ≅ Y ⊗ X :=
  letI e : ((X : C) ⊗ (Y : C) : C) ≅ (Y : C) ⊗ (X : C) :=
    scaledIso hz (s := s) (s' := -s) (by linear_combination -hs) X Y
  { hom := e.hom
    inv := e.inv
    hom_inv_id := e.hom_inv_id
    inv_hom_id := e.inv_hom_id }

private theorem hexagon_reverse_twist [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) {s : R}
    (hs : s ^ 2 = -1) (X Y Z : (AssociatorTwist.ofInvolution R z hz).Twisted) :
    (α_ X Y Z).inv ≫ (twistIso hz hs (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      X ◁ (twistIso hz hs Y Z).hom ≫ (α_ X Z Y).inv ≫ (twistIso hz hs X Z).hom ▷ Y := by
  refine BraidedCategory.hexagon_reverse_of_inv (twistIso hz hs) X Y Z ?_
  have h (X Y : (AssociatorTwist.ofInvolution R z hz).Twisted) :
      (twistIso hz hs X Y).inv = (letI := reverseBraiding C; scaled (C := C) z (-s) Y X) :=
    scaledIso_inv (C := C) hz _ X Y
  rw [h, h, h]
  -- The two sides are composites in `C`, by `AssociatorTwist.associator_hom`.
  exact letI := reverseBraiding C; hexagon_forward_twist (C := C) hz (by rw [neg_sq, hs]) Z X Y

variable (R z) in
/-- **The braiding of the twist by an involution.** If `s ^ 2 = -1`, then the braiding of `C`
multiplied by `s` on the tensor product of the odd parts is a braiding of the twist of `C` by the
sign `(-1) ^ (a * b * c)`. -/
@[implicit_reducible]
def AssociatorTwist.ofInvolutionBraidedCategory [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) {s : R}
    (hs : s ^ 2 = -1) : BraidedCategory (AssociatorTwist.ofInvolution R z hz).Twisted where
  braiding X Y := twistIso hz hs X Y
  -- The category structure, the tensor product and the whiskerings of the twist are those of `C`,
  -- and its associator is given by `AssociatorTwist.associator_hom` and `associator_inv`. So the
  -- fields are statements about morphisms of `C`.
  braiding_naturality_right X _ _ f := by exact scaled_natural_right (C := C) s X f
  braiding_naturality_left f Z := by exact scaled_natural_left (C := C) s f Z
  hexagon_forward X Y Z := by exact hexagon_forward_twist (C := C) hz hs X Y Z
  hexagon_reverse X Y Z := by exact hexagon_reverse_twist hz hs X Y Z

@[simp]
theorem AssociatorTwist.ofInvolutionBraidedCategory_braiding_hom [NatTrans.IsMonoidal z]
    (hz : z ≫ z = 𝟙 _) {s : R} (hs : s ^ 2 = -1)
    (X Y : (AssociatorTwist.ofInvolution R z hz).Twisted) :
    ((ofInvolutionBraidedCategory R z hz hs).braiding X Y).hom =
      (BraidedCategory.braiding (C := C) X Y).hom ≫ NatTrans.oddScale (C := C) z s Y X :=
  (rfl)

@[simp]
theorem AssociatorTwist.ofInvolutionBraidedCategory_braiding_inv [NatTrans.IsMonoidal z]
    (hz : z ≫ z = 𝟙 _) {s : R} (hs : s ^ 2 = -1)
    (X Y : (AssociatorTwist.ofInvolution R z hz).Twisted) :
    ((ofInvolutionBraidedCategory R z hz hs).braiding X Y).inv =
      NatTrans.oddScale (C := C) z (-s) Y X ≫ (BraidedCategory.braiding (C := C) X Y).inv :=
  (rfl)

end Braided

section Symmetric

variable [SymmetricCategory C]

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- In a symmetric category, the square of the braiding multiplied by `s` on odd tensor odd is
multiplication by `s * s` there. -/
private theorem scaled_comp_scaled (hz : z ≫ z = 𝟙 _) (s : R) (X Y : C) :
    scaled z s X Y ≫ scaled z s Y X = z.oddScale (s * s) X Y := by
  rw [scaled, scaled, NatTrans.braiding_hom_comp_oddScale, Category.assoc,
    SymmetricCategory.symmetry_assoc, NatTrans.oddScale_comp_oddScale hz]

variable (R z) in
/-- The super braiding of a symmetric category is symmetric. -/
@[implicit_reducible]
def superSymmetricCategory [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) : SymmetricCategory C where
  toBraidedCategory := superBraidedCategory R z hz
  symmetry X Y := by
    have h : scaled z (-1 : R) X Y ≫ scaled z (-1 : R) Y X = 𝟙 (X ⊗ Y) := by
      rw [scaled_comp_scaled hz, neg_one_mul, neg_neg, NatTrans.oddScale_one]
    simpa only [superBraidedCategory_braiding_hom, scaled] using h

/-- The braiding of the super symmetric structure is the super braiding. -/
@[simp]
theorem superSymmetricCategory_toBraidedCategory [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) :
    (superSymmetricCategory R z hz).toBraidedCategory = superBraidedCategory R z hz := (rfl)

/-- If `s ^ 2 = -1` and `C` is symmetric, then the square of the braiding of the twist of `C` is
multiplication by `-1` on odd tensor odd, that is `𝟙 - 2 • (p X ⊗ p Y)` for
`p = TauCeti.oddPart R z`. -/
theorem AssociatorTwist.ofInvolutionBraidedCategory_braiding_comp_braiding
    [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) {s : R} (hs : s ^ 2 = -1)
    (X Y : (AssociatorTwist.ofInvolution R z hz).Twisted) :
    ((ofInvolutionBraidedCategory R z hz hs).braiding X Y).hom ≫
      ((ofInvolutionBraidedCategory R z hz hs).braiding Y X).hom =
        NatTrans.oddScale (C := C) z (-1 : R) X Y := by
  have h := scaled_comp_scaled (C := C) hz s X Y
  rw [← sq, hs] at h
  -- The braiding of the twist is a composite in `C`: `ofInvolutionBraidedCategory_braiding_hom`.
  exact h

/-- If `s ^ 2 = -1` and `C` is symmetric, then the square of the braiding of the twist of `C` is
`-1` on the tensor product of two odd objects. So this braiding is not symmetric if `C` has odd
objects `X` and `Y` for which `𝟙 (X ⊗ Y) ≠ -𝟙 (X ⊗ Y)`. -/
theorem AssociatorTwist.ofInvolutionBraidedCategory_braiding_comp_braiding_of_odd
    [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) {s : R} (hs : s ^ 2 = -1)
    {X Y : (AssociatorTwist.ofInvolution R z hz).Twisted} (hX : z.app (X : C) = -𝟙 (X : C))
    (hY : z.app (Y : C) = -𝟙 (Y : C)) :
    ((ofInvolutionBraidedCategory R z hz hs).braiding X Y).hom ≫
      ((ofInvolutionBraidedCategory R z hz hs).braiding Y X).hom = -𝟙 (X ⊗ Y) := by
  rw [ofInvolutionBraidedCategory_braiding_comp_braiding]
  -- The identity of `X ⊗ Y` in the twist is that of `C`.
  exact (NatTrans.oddScale_eq_smul_id_of_odd (C := C) (-1 : R) hX hY).trans (neg_one_smul R _)

end Symmetric

end TauCeti
