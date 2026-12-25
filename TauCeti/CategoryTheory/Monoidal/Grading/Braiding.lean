/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.Algebra.Group.AddChar.Int
public import TauCeti.CategoryTheory.Monoidal.Grading.Projection
public import TauCeti.CategoryTheory.Monoidal.Linear

/-!
# Correcting a braiding by a bicharacter of the degrees

Let `C` be a braided monoidal category graded by a group `Γ`, in the sense of
`TauCeti.MonoidalGrading`, and let `χ` be a bicharacter of `Γ` with values in the scalars. The
**corrected braiding** multiplies the braiding `X ⊗ Y ⟶ Y ⊗ X` by `χ a b` on the tensor product of
the components of degrees `a` and `b`. The bicharacter identities are the two hexagon identities,
so this is again a braiding of the monoidal category `C`. It is a symmetry if the braiding of `C`
is one and `χ a b * χ b a = 1`.

The main case is the sign `(-1) ^ (ε a * ε b)` for a parity `ε : Γ →+ ZMod 2`, which is the Koszul
sign for the grading `G.map ε` by `ZMod 2`. Total cohomology on the Satake category is a monoidal
functor which carries the geometric braiding of the convolution product to the flip of graded
modules with the Koszul sign. After the correction by the parity of the dimension of the support,
the signs cancel and the functor is braided for the flip without sign. This is why the Satake
category is compared with a category of representations with its usual symmetry.
`TauCeti.MonoidalGrading.functorBraidedOfKoszul` is the general form of the cancellation.

Nothing here requires `2` to be invertible: the degrees are recorded by the projections of a
grading, not by an involution. In characteristic `2` the sign is trivial, and with integral
coefficients it is not.

## Main definitions

* `TauCeti.MonoidalGrading.scale`: the endomorphism of `X ⊗ Y` multiplying the components of
  degrees `a` and `b` by a scalar `u a b`.
* `TauCeti.MonoidalGrading.twistedBraiding`: the corrected braiding.
* `TauCeti.MonoidalGrading.braidedCategory`, `TauCeti.MonoidalGrading.symmetricCategory`,
  `TauCeti.MonoidalGrading.koszulSymmetricCategory`: the resulting structures on `C`.
* `TauCeti.MonoidalGrading.functorBraided`, `TauCeti.MonoidalGrading.functorBraidedOfKoszul`:
  a monoidal functor which respects the braidings up to `χ⁻¹`, or up to the Koszul sign, is braided
  for the corrected braiding.

## Main results

* `TauCeti.MonoidalGrading.braidedCategory_braidedCategory`: successive corrections multiply the
  bicharacters.
* `TauCeti.MonoidalGrading.μ_comp_map_twistedBraiding_iff`: a criterion for a lax monoidal functor
  to respect the corrected braiding, on homogeneous components.
* `TauCeti.MonoidalGrading.twistedBraiding_of_homogeneous_zero_left`,
  `TauCeti.MonoidalGrading.twistedBraiding_of_homogeneous_zero_right`,
  `TauCeti.MonoidalGrading.twistedBraiding_koszulBichar_hom_of_homogeneous_one`: the correction by
  the parity changes nothing if one of the two objects is even, and gives a sign if both are odd.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §VI.9
* I. Mirković, K. Vilonen, *Geometric Langlands duality and representations of algebraic groups
  over commutative rings*
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace TauCeti.MonoidalGrading

variable {Γ C R : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]

section Scale

variable [AddMonoid Γ] [Semiring R] [Linear R C] (G : MonoidalGrading Γ C)

/-- The endomorphism of `X ⊗ Y` which multiplies the tensor product of the components of degrees
`a` and `b` by the scalar `u a b`. -/
def scale (u : Γ → Γ → R) (X Y : C) : X ⊗ Y ⟶ X ⊗ Y :=
  (G.proj X).sum fun a p ↦ (G.proj Y).sum fun b q ↦ u a b • (p ⊗ₘ q)

variable [MonoidalPreadditive C]

/-- `scale u` multiplies the tensor product of the components of degrees `a` and `b` by
`u a b`. -/
@[reassoc (attr := simp)]
theorem tensorHom_proj_comp_scale (u : Γ → Γ → R) (X Y : C) (a b : Γ) :
    (G.proj X a ⊗ₘ G.proj Y b) ≫ G.scale u X Y = u a b • (G.proj X a ⊗ₘ G.proj Y b) := by
  rw [scale, Finsupp.sum, Preadditive.comp_sum, Finset.sum_eq_single a]
  · rw [Finsupp.sum, Preadditive.comp_sum, Finset.sum_eq_single b]
    · simp
    · intro b' _ hb
      simp [G.proj_comp_proj_of_ne Y hb.symm]
    · intro hb
      simp [Finsupp.notMem_support_iff.mp hb]
  · intro a' _ ha
    simp [Finsupp.sum, Preadditive.comp_sum, G.proj_comp_proj_of_ne X ha.symm]
  · intro ha
    simp [Finsupp.notMem_support_iff.mp ha]

/-- Multiplying by degree-dependent scalars commutes with tensor products of morphisms. -/
@[reassoc]
theorem tensorHom_comp_scale (u : Γ → Γ → R) {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ G.scale u X' Y' = G.scale u X Y ≫ (f ⊗ₘ g) := by
  refine hom_ext_tensor (G := G) fun a b ↦ ?_
  rw [← tensorHom_proj_naturality_assoc, tensorHom_proj_comp_scale, tensorHom_proj_comp_scale_assoc,
    Linear.comp_smul, Linear.smul_comp, tensorHom_proj_naturality]

/-- Multiplying by the constant `1` does nothing. -/
@[simp]
theorem scale_one (X Y : C) : G.scale (fun _ _ ↦ (1 : R)) X Y = 𝟙 (X ⊗ Y) :=
  hom_ext_tensor (G := G) fun a b ↦ by simp

/-- Successive multiplications multiply the scalars. -/
@[reassoc]
theorem scale_comp_scale (u v : Γ → Γ → R) (X Y : C) :
    G.scale u X Y ≫ G.scale v X Y = G.scale (fun a b ↦ u a b * v a b) X Y :=
  hom_ext_tensor (G := G) fun a b ↦ by simp [smul_smul]

/-- On the tensor product of homogeneous objects of degrees `a` and `b`, `scale u` is the
multiplication by `u a b`. -/
theorem scale_of_homogeneous (u : Γ → Γ → R) {X Y : C} {a b : Γ} (hX : G.homogeneous a X)
    (hY : G.homogeneous b Y) : G.scale u X Y = u a b • 𝟙 (X ⊗ Y) := by
  simpa [hX.proj_eq_id, hY.proj_eq_id] using G.tensorHom_proj_comp_scale u X Y a b

/-- For a grading coarsened along `φ`, the scalar in degrees `a` and `b` is the one in degrees
`φ a` and `φ b`. -/
theorem scale_map {Δ : Type*} [AddMonoid Δ] (φ : Γ →+ Δ) (u : Δ → Δ → R) (X Y : C) :
    (G.map φ).scale u X Y = G.scale (fun a b ↦ u (φ a) (φ b)) X Y := by
  classical
  refine hom_ext_tensor (G := G) fun a b ↦ ?_
  have h : (G.proj X a ⊗ₘ G.proj Y b) = (G.proj X a ⊗ₘ G.proj Y b) ≫
      ((G.map φ).proj X (φ a) ⊗ₘ (G.map φ).proj Y (φ b)) := by
    simp [proj_comp_map_proj]
  rw [tensorHom_proj_comp_scale, h, Category.assoc, tensorHom_proj_comp_scale, Linear.comp_smul]

/-- A graded monoidal functor commutes with the multiplication by degree-dependent scalars. -/
@[reassoc]
theorem μ_comp_map_scale {D : Type*} [Category* D] [Preadditive D] [MonoidalCategory D]
    [MonoidalPreadditive D] [Linear R D] (H : MonoidalGrading Γ D) (F : C ⥤ D) [F.LaxMonoidal]
    [F.Linear R] (hF : ∀ X g, F.map (G.proj X g) = H.proj (F.obj X) g)
    (u : Γ → Γ → R) (X Y : C) :
    μ F X Y ≫ F.map (G.scale u X Y) =
      H.scale u (F.obj X) (F.obj Y) ≫ μ F X Y := by
  refine hom_ext_tensor (G := H) fun a b ↦ ?_
  rw [tensorHom_proj_comp_scale_assoc, ← hF, ← hF, μ_natural_assoc,
    ← F.map_comp, tensorHom_proj_comp_scale, F.map_smul, Linear.comp_smul, Linear.smul_comp,
    μ_natural]

/-- On `X ⊗ (Y ⊗ Z)`, the scalar depends on the sum of the degrees in `Y` and `Z`. -/
@[reassoc (attr := simp)]
theorem tensorHom_proj_tensorHom_proj_comp_scale (u : Γ → Γ → R) (X Y Z : C) (a b c : Γ) :
    (G.proj X a ⊗ₘ (G.proj Y b ⊗ₘ G.proj Z c)) ≫ G.scale u X (Y ⊗ Z) =
      u a (b + c) • (G.proj X a ⊗ₘ (G.proj Y b ⊗ₘ G.proj Z c)) := by
  have h : (G.proj X a ⊗ₘ (G.proj Y b ⊗ₘ G.proj Z c)) =
      (𝟙 X ⊗ₘ (G.proj Y b ⊗ₘ G.proj Z c)) ≫ (G.proj X a ⊗ₘ G.proj (Y ⊗ Z) (b + c)) := by
    simp only [tensorHom_comp_tensorHom, Category.id_comp, tensorHom_proj_comp_proj_add]
  rw [h, Category.assoc, tensorHom_proj_comp_scale, Linear.comp_smul]

/-- On `(X ⊗ Y) ⊗ Z`, the scalar depends on the sum of the degrees in `X` and `Y`. -/
@[reassoc]
theorem tensorHom_tensorHom_proj_comp_scale (u : Γ → Γ → R) (X Y Z : C) (a b c : Γ) :
    ((G.proj X a ⊗ₘ G.proj Y b) ⊗ₘ G.proj Z c) ≫ G.scale u (X ⊗ Y) Z =
      u (a + b) c • ((G.proj X a ⊗ₘ G.proj Y b) ⊗ₘ G.proj Z c) := by
  have h : ((G.proj X a ⊗ₘ G.proj Y b) ⊗ₘ G.proj Z c) =
      ((G.proj X a ⊗ₘ G.proj Y b) ⊗ₘ 𝟙 Z) ≫ (G.proj (X ⊗ Y) (a + b) ⊗ₘ G.proj Z c) := by
    simp only [tensorHom_comp_tensorHom, Category.id_comp, tensorHom_proj_comp_proj_add]
  rw [h, Category.assoc, tensorHom_proj_comp_scale, Linear.comp_smul]

end Scale

section Braiding

variable [AddGroup Γ] [CommSemiring R] [Linear R C] [BraidedCategory C] [MonoidalPreadditive C]
  (G : MonoidalGrading Γ C) (χ : AddChar Γ (AddChar Γ R))

/-- The **corrected braiding**: the braiding of `C` multiplied by `χ a b` on the tensor product of
the components of degrees `a` and `b`, for a bicharacter `χ` of the degrees. -/
def twistedBraiding (X Y : C) : X ⊗ Y ≅ Y ⊗ X :=
  { hom := G.scale (fun a b ↦ χ a b) X Y
    inv := G.scale (fun a b ↦ χ (-a) b) X Y
    hom_inv_id := by
      rw [scale_comp_scale]
      simp [← mul_apply, ← AddChar.map_add_eq_mul]
    inv_hom_id := by
      rw [scale_comp_scale]
      simp [← mul_apply, ← AddChar.map_add_eq_mul] } ≪≫ β_ X Y

theorem twistedBraiding_hom (X Y : C) :
    (G.twistedBraiding χ X Y).hom = G.scale (fun a b ↦ χ a b) X Y ≫ (β_ X Y).hom := (rfl)

theorem twistedBraiding_inv (X Y : C) :
    (G.twistedBraiding χ X Y).inv = (β_ X Y).inv ≫ G.scale (fun a b ↦ χ (-a) b) X Y := (rfl)

/-- The corrected braiding is `χ a b` times the braiding of `C` on the components of degrees `a`
and `b`. -/
@[reassoc (attr := simp)]
theorem tensorHom_proj_comp_twistedBraiding_hom (X Y : C) (a b : Γ) :
    (G.proj X a ⊗ₘ G.proj Y b) ≫ (G.twistedBraiding χ X Y).hom =
      χ a b • (G.proj X a ⊗ₘ G.proj Y b) ≫ (β_ X Y).hom := by
  rw [twistedBraiding_hom, tensorHom_proj_comp_scale_assoc, Linear.smul_comp]

/-- The inverse of the corrected braiding is `χ (-a) b`, the inverse of `χ a b`, times the inverse
braiding of `C` on the components of degrees `b` and `a`. -/
@[reassoc (attr := simp)]
theorem tensorHom_proj_comp_twistedBraiding_inv (X Y : C) (a b : Γ) :
    (G.proj Y b ⊗ₘ G.proj X a) ≫ (G.twistedBraiding χ X Y).inv =
      χ (-a) b • (G.proj Y b ⊗ₘ G.proj X a) ≫ (β_ X Y).inv := by
  rw [twistedBraiding_inv, BraidedCategory.braiding_inv_naturality_assoc,
    tensorHom_proj_comp_scale, Linear.comp_smul, BraidedCategory.braiding_inv_naturality]

/-- The corrected braiding is natural. -/
@[reassoc]
theorem twistedBraiding_naturality {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ (G.twistedBraiding χ X' Y').hom = (G.twistedBraiding χ X Y).hom ≫ (g ⊗ₘ f) := by
  simp only [twistedBraiding_hom, tensorHom_comp_scale_assoc, Category.assoc,
    BraidedCategory.braiding_naturality]

/-- The inverse of the corrected braiding is natural. -/
@[reassoc]
theorem twistedBraiding_inv_naturality {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (g ⊗ₘ f) ≫ (G.twistedBraiding χ X' Y').inv = (G.twistedBraiding χ X Y).inv ≫ (f ⊗ₘ g) := by
  rw [Iso.comp_inv_eq, Category.assoc, twistedBraiding_naturality, Iso.inv_hom_id_assoc]

variable [MonoidalLinear R C]

/-- The corrected braiding of the first two of three factors, on homogeneous components. -/
@[reassoc]
private theorem tensorHom_comp_twistedBraiding_whiskerRight (X Y : C) {Z Z' : C} (h : Z ⟶ Z')
    (a b : Γ) :
    ((G.proj X a ⊗ₘ G.proj Y b) ⊗ₘ h) ≫ (G.twistedBraiding χ X Y).hom ▷ Z' =
      χ a b • ((G.proj X a ⊗ₘ G.proj Y b) ⊗ₘ h) ≫ (β_ X Y).hom ▷ Z' := by
  rw [tensorHom_comp_whiskerRight, tensorHom_comp_whiskerRight,
    tensorHom_proj_comp_twistedBraiding_hom, smul_tensorHom]

/-- The corrected braiding of the last two of three factors, on homogeneous components. -/
@[reassoc]
private theorem tensorHom_comp_whiskerLeft_twistedBraiding (X Y : C) {Z Z' : C} (h : Z ⟶ Z')
    (a b : Γ) :
    (h ⊗ₘ (G.proj X a ⊗ₘ G.proj Y b)) ≫ Z' ◁ (G.twistedBraiding χ X Y).hom =
      χ a b • (h ⊗ₘ (G.proj X a ⊗ₘ G.proj Y b)) ≫ Z' ◁ (β_ X Y).hom := by
  rw [tensorHom_comp_whiskerLeft, tensorHom_comp_whiskerLeft,
    tensorHom_proj_comp_twistedBraiding_hom, tensorHom_smul]

/-- The first hexagon identity for the corrected braiding, from `χ a (b + c) = χ a b * χ a c`. -/
theorem twistedBraiding_hexagon_forward (X Y Z : C) :
    (α_ X Y Z).hom ≫ (G.twistedBraiding χ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      (G.twistedBraiding χ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
        Y ◁ (G.twistedBraiding χ X Z).hom := by
  refine hom_ext_tensor₃ (G := G) fun a b c ↦ ?_
  have h : ((G.proj X a ⊗ₘ G.proj Y b) ⊗ₘ G.proj Z c) ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom =
      (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ (G.proj Y b ⊗ₘ (G.proj X a ⊗ₘ G.proj Z c)) := by
    rw [← associator_naturality, tensorHom_comp_whiskerRight_assoc,
      whiskerRight_comp_tensorHom_assoc, BraidedCategory.braiding_naturality]
  calc
    _ = χ a (b + c) • ((G.proj X a ⊗ₘ G.proj Y b) ⊗ₘ G.proj Z c) ≫
          (α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom := by
      rw [twistedBraiding_hom, associator_naturality_assoc, associator_naturality_assoc,
        Category.assoc, tensorHom_proj_tensorHom_proj_comp_scale_assoc, Linear.smul_comp,
        Linear.comp_smul]
    _ = _ := by
      rw [tensorHom_comp_twistedBraiding_whiskerRight_assoc, Linear.smul_comp, Category.assoc,
        reassoc_of% h, tensorHom_comp_whiskerLeft_twistedBraiding, Linear.comp_smul,
        Linear.comp_smul, ← reassoc_of% h, BraidedCategory.hexagon_forward,
        AddChar.map_add_eq_mul, mul_smul]

/-- The second hexagon identity for the corrected braiding, from `χ (a + b) c = χ a c * χ b c`. -/
theorem twistedBraiding_hexagon_reverse (X Y Z : C) :
    (α_ X Y Z).inv ≫ (G.twistedBraiding χ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      X ◁ (G.twistedBraiding χ Y Z).hom ≫ (α_ X Z Y).inv ≫
        (G.twistedBraiding χ X Z).hom ▷ Y := by
  refine hom_ext_tensor₃' (G := G) fun a b c ↦ ?_
  have h : (G.proj X a ⊗ₘ (G.proj Y b ⊗ₘ G.proj Z c)) ≫ X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv =
      X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ ((G.proj X a ⊗ₘ G.proj Z c) ⊗ₘ G.proj Y b) := by
    rw [← associator_inv_naturality, tensorHom_comp_whiskerLeft_assoc,
      whiskerLeft_comp_tensorHom_assoc, BraidedCategory.braiding_naturality]
  calc
    _ = χ (a + b) c • (G.proj X a ⊗ₘ (G.proj Y b ⊗ₘ G.proj Z c)) ≫
          (α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv := by
      rw [twistedBraiding_hom, associator_inv_naturality_assoc, associator_inv_naturality_assoc,
        Category.assoc, tensorHom_tensorHom_proj_comp_scale_assoc, Linear.smul_comp,
        Linear.comp_smul]
    _ = _ := by
      rw [tensorHom_comp_whiskerLeft_twistedBraiding_assoc, Linear.smul_comp, Category.assoc,
        reassoc_of% h, tensorHom_comp_twistedBraiding_whiskerRight, Linear.comp_smul,
        Linear.comp_smul, ← reassoc_of% h, BraidedCategory.hexagon_reverse,
        AddChar.map_add_eq_mul, mul_apply, mul_comm, mul_smul]

/-- **Correcting a braiding by a bicharacter of the degrees** gives a braiding of the same
monoidal category. It is a definition and not an instance, since `C` is already braided. -/
@[instance_reducible]
def braidedCategory : BraidedCategory C where
  braiding := G.twistedBraiding χ
  braiding_naturality_right X {_ _} f := by
    simpa using G.twistedBraiding_naturality χ (𝟙 X) f
  braiding_naturality_left f Z := by
    simpa using G.twistedBraiding_naturality χ f (𝟙 Z)
  hexagon_forward := G.twistedBraiding_hexagon_forward χ
  hexagon_reverse := G.twistedBraiding_hexagon_reverse χ

/-- The braiding of `G.braidedCategory χ` is the corrected braiding. -/
@[simp]
theorem braidedCategory_braiding (X Y : C) :
    (G.braidedCategory χ).braiding X Y = G.twistedBraiding χ X Y := (rfl)

end Braiding

section BraidingAPI

variable [AddGroup Γ] [CommSemiring R] [Linear R C] [BraidedCategory C] [MonoidalPreadditive C]
  (G : MonoidalGrading Γ C) (χ : AddChar Γ (AddChar Γ R))

/-- On homogeneous objects of degrees `a` and `b`, the corrected braiding is `χ a b` times the
braiding of `C`. -/
theorem twistedBraiding_hom_of_homogeneous {X Y : C} {a b : Γ} (hX : G.homogeneous a X)
    (hY : G.homogeneous b Y) : (G.twistedBraiding χ X Y).hom = χ a b • (β_ X Y).hom := by
  rw [twistedBraiding_hom, G.scale_of_homogeneous _ hX hY, Linear.smul_comp, Category.id_comp]

/-- On homogeneous objects of degrees `a` and `b`, the inverse of the corrected braiding is
`χ (-a) b`, the inverse of `χ a b`, times the inverse braiding of `C`. -/
theorem twistedBraiding_inv_of_homogeneous {X Y : C} {a b : Γ} (hX : G.homogeneous a X)
    (hY : G.homogeneous b Y) : (G.twistedBraiding χ X Y).inv = χ (-a) b • (β_ X Y).inv := by
  rw [twistedBraiding_inv, G.scale_of_homogeneous _ hX hY, Linear.comp_smul, Category.comp_id]

/-- The correction does not change the braiding if the first object has degree `0`. -/
theorem twistedBraiding_of_homogeneous_zero_left {X : C} (hX : G.homogeneous 0 X) (Y : C) :
    G.twistedBraiding χ X Y = β_ X Y := by
  refine Iso.ext (hom_ext_tensor (G := G) fun a b ↦ ?_)
  by_cases ha : a = 0
  · simp [ha]
  · simp [hX.proj_eq_zero (Ne.symm ha), MonoidalPreadditive.zero_tensor]

/-- The correction does not change the braiding if the second object has degree `0`. -/
theorem twistedBraiding_of_homogeneous_zero_right (X : C) {Y : C} (hY : G.homogeneous 0 Y) :
    G.twistedBraiding χ X Y = β_ X Y := by
  refine Iso.ext (hom_ext_tensor (G := G) fun a b ↦ ?_)
  by_cases hb : b = 0
  · simp [hb]
  · simp [hY.proj_eq_zero (Ne.symm hb), MonoidalPreadditive.tensor_zero]

/-- The corrected double braiding is the double braiding of `C` multiplied by `χ a b * χ b a` in
degrees `a` and `b`. -/
@[reassoc]
theorem twistedBraiding_hom_comp_twistedBraiding_hom (X Y : C) :
    (G.twistedBraiding χ X Y).hom ≫ (G.twistedBraiding χ Y X).hom =
      G.scale (fun a b ↦ χ a b * χ b a) X Y ≫ (β_ X Y).hom ≫ (β_ Y X).hom := by
  refine hom_ext_tensor (G := G) fun a b ↦ ?_
  rw [tensorHom_proj_comp_twistedBraiding_hom_assoc, tensorHom_proj_comp_scale_assoc,
    Linear.smul_comp, Linear.smul_comp, Category.assoc, BraidedCategory.braiding_naturality_assoc,
    tensorHom_proj_comp_twistedBraiding_hom, Linear.comp_smul, smul_smul,
    BraidedCategory.braiding_naturality_assoc]

/-- Correcting by the trivial bicharacter does nothing. -/
@[simp]
theorem twistedBraiding_one (X Y : C) :
    G.twistedBraiding (1 : AddChar Γ (AddChar Γ R)) X Y = β_ X Y :=
  Iso.ext (hom_ext_tensor (G := G) fun a b ↦ by simp)

/-- The braiding for a grading coarsened along `φ` multiplies the components of degrees `a` and
`b` by `χ (φ a) (φ b)`. -/
theorem twistedBraiding_map_hom {Λ : Type*} [AddGroup Λ] (φ : Λ →+ Γ) (H : MonoidalGrading Λ C)
    (X Y : C) : ((H.map φ).twistedBraiding χ X Y).hom =
      H.scale (fun a b ↦ χ (φ a) (φ b)) X Y ≫ (β_ X Y).hom := by
  rw [twistedBraiding_hom, scale_map]

variable [MonoidalLinear R C]

/-- Correcting by `χ` and then by `ψ` multiplies the braiding of `C` by the product of the two
scalars. -/
theorem twistedBraiding_braidedCategory (ψ : AddChar Γ (AddChar Γ R)) (X Y : C) :
    (letI := G.braidedCategory χ; G.twistedBraiding ψ X Y) = G.twistedBraiding (ψ * χ) X Y := by
  ext1
  refine (letI := G.braidedCategory χ; G.twistedBraiding_hom ψ X Y).trans ?_
  rw [braidedCategory_braiding, twistedBraiding_hom, twistedBraiding_hom, scale_comp_scale_assoc]
  simp only [mul_apply]

/-- Two successive corrections of a braiding are one correction, by the product of the
bicharacters. -/
theorem braidedCategory_braidedCategory (ψ : AddChar Γ (AddChar Γ R)) :
    (letI := G.braidedCategory χ; G.braidedCategory ψ) = G.braidedCategory (ψ * χ) := by
  unfold braidedCategory
  congr 1
  funext X Y
  exact G.twistedBraiding_braidedCategory χ ψ X Y

omit [BraidedCategory C] in
/-- Correcting by the trivial bicharacter gives back the original braiding. -/
@[simp]
theorem braidedCategory_one [i : BraidedCategory C] :
    G.braidedCategory (1 : AddChar Γ (AddChar Γ R)) = i := by
  rw [braidedCategory]
  congr
  funext X Y
  exact G.twistedBraiding_one X Y

end BraidingAPI

section Symmetric

variable [AddGroup Γ] [CommSemiring R] [Linear R C] [SymmetricCategory C] [MonoidalPreadditive C]
  [MonoidalLinear R C] (G : MonoidalGrading Γ C) (χ : AddChar Γ (AddChar Γ R))

/-- **Correcting a symmetry by a bicharacter with `χ a b * χ b a = 1`** gives a symmetry of the
same monoidal category. It is a definition and not an instance, since `C` is already
symmetric. -/
@[instance_reducible]
def symmetricCategory (hχ : ∀ a b, χ a b * χ b a = 1) : SymmetricCategory C :=
  @SymmetricCategory.mk C _ _ (G.braidedCategory χ) fun X Y ↦ by
    simp [twistedBraiding_hom_comp_twistedBraiding_hom, hχ]

/-- The braiding of `G.symmetricCategory χ hχ` is the corrected braiding. -/
@[simp]
theorem symmetricCategory_toBraidedCategory (hχ : ∀ a b, χ a b * χ b a = 1) :
    (G.symmetricCategory χ hχ).toBraidedCategory = G.braidedCategory χ := (rfl)

end Symmetric

section Functor

variable [AddGroup Γ] [CommSemiring R] [Linear R C] [BraidedCategory C] [MonoidalPreadditive C]
  (G : MonoidalGrading Γ C) (χ : AddChar Γ (AddChar Γ R))
  {D : Type*} [Category* D] [Preadditive D] [MonoidalCategory D] [Linear R D] (F : C ⥤ D)
  [F.Linear R]

/-- The image of the corrected braiding under a lax monoidal functor is `χ a b` times the image of
the braiding of `C` on the images of the components of degrees `a` and `b`. -/
@[reassoc]
theorem tensorHom_map_proj_comp_μ_comp_map_twistedBraiding [F.LaxMonoidal] (X Y : C) (a b : Γ) :
    (F.map (G.proj X a) ⊗ₘ F.map (G.proj Y b)) ≫ μ F X Y ≫ F.map (G.twistedBraiding χ X Y).hom =
      χ a b • (F.map (G.proj X a) ⊗ₘ F.map (G.proj Y b)) ≫ μ F X Y ≫ F.map (β_ X Y).hom := by
  rw [μ_natural_assoc, ← F.map_comp, tensorHom_proj_comp_twistedBraiding_hom, F.map_smul,
    Linear.comp_smul, F.map_comp, μ_natural_assoc]

variable [BraidedCategory D] [MonoidalPreadditive D]

/-- A graded lax braided functor carries the corrected braiding of `C` to the corrected braiding
of `D`. -/
@[reassoc]
theorem μ_comp_map_twistedBraiding [F.LaxBraided] (H : MonoidalGrading Γ D)
    (hF : ∀ X g, F.map (G.proj X g) = H.proj (F.obj X) g) (X Y : C) :
    μ F X Y ≫ F.map (G.twistedBraiding χ X Y).hom =
      (H.twistedBraiding χ (F.obj X) (F.obj Y)).hom ≫ μ F Y X := by
  rw [twistedBraiding_hom, twistedBraiding_hom, F.map_comp, G.μ_comp_map_scale_assoc H F hF,
    Functor.LaxBraided.braided, Category.assoc]

/-- A graded braided functor remains braided when the braidings of its source and target are
corrected by the same bicharacter. -/
@[instance_reducible]
def functorBraidedOfGraded [MonoidalLinear R C] [MonoidalLinear R D] [F.Braided]
    (H : MonoidalGrading Γ D) (hF : ∀ X g, F.map (G.proj X g) = H.proj (F.obj X) g) :
    @Functor.Braided C _ _ (G.braidedCategory χ) D _ _ (H.braidedCategory χ) F :=
  @Functor.Braided.mk C _ _ (G.braidedCategory χ) D _ _ (H.braidedCategory χ) F _
    fun X Y ↦ by simpa using G.μ_comp_map_twistedBraiding χ F H hF X Y

variable [F.Additive]

/-- **A lax monoidal functor carries the corrected braiding to the braiding of the target** if and
only if, on homogeneous components of degrees `a` and `b`, `χ a b` times the image of the original
braiding is the braiding of the target. -/
theorem μ_comp_map_twistedBraiding_iff [F.LaxMonoidal] (X Y : C) :
    μ F X Y ≫ F.map (G.twistedBraiding χ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X ↔
      ∀ a b, χ a b • (F.map (G.proj X a) ⊗ₘ F.map (G.proj Y b)) ≫ μ F X Y ≫ F.map (β_ X Y).hom =
        (F.map (G.proj X a) ⊗ₘ F.map (G.proj Y b)) ≫ (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X := by
  simp_rw [← tensorHom_map_proj_comp_μ_comp_map_twistedBraiding]
  exact ⟨fun h a b ↦ by rw [h], hom_ext_map_tensor (G := G) F⟩

variable [MonoidalLinear R C]

/-- **A monoidal functor which is braided up to the inverse of `χ` becomes braided after the
correction.** Suppose that `F` carries the braiding of `C` to the braiding of `D` up to a factor
`u a b` on homogeneous components of degrees `a` and `b`. If `χ a b * u a b = 1`, then `F` is a
braided functor for the braiding of `C` corrected by `χ`. -/
@[instance_reducible]
def functorBraided [F.Monoidal] (u : Γ → Γ → R) (hu : ∀ a b, χ a b * u a b = 1)
    (h : ∀ X Y a b, (F.map (G.proj X a) ⊗ₘ F.map (G.proj Y b)) ≫ μ F X Y ≫ F.map (β_ X Y).hom =
      u a b • (F.map (G.proj X a) ⊗ₘ F.map (G.proj Y b)) ≫
        (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X) :
    @Functor.Braided C _ _ (G.braidedCategory χ) D _ _ _ F :=
  @Functor.Braided.mk C _ _ (G.braidedCategory χ) D _ _ _ F _ fun X Y ↦ by
    rw [braidedCategory_braiding, μ_comp_map_twistedBraiding_iff]
    exact fun a b ↦ by rw [h, smul_smul, hu, one_smul]

end Functor

section Koszul

/-! ### The Koszul sign -/

variable (R) [CommRing R] [Linear R C] [MonoidalPreadditive C]

variable {ι : Type*} [CommRing ι] [Module ι (Additive ℤˣ)] (G : MonoidalGrading ι C)

/-- The braiding corrected by the Koszul sign is the negative of the original one on two objects of
degree `1`. In a grading by the parity `ZMod 2` these are the odd objects. -/
theorem twistedBraiding_koszulBichar_hom_of_homogeneous_one [BraidedCategory C] {X Y : C}
    (hX : G.homogeneous 1 X) (hY : G.homogeneous 1 Y) :
    (G.twistedBraiding (koszulBichar R) X Y).hom = -(β_ X Y).hom := by
  rw [twistedBraiding_hom_of_homogeneous _ _ hX hY]
  simp

variable [MonoidalLinear R C]

/-- **Correcting a symmetry by the Koszul sign** `(-1) ^ (a * b)` gives a symmetry. It is a
definition and not an instance, since `C` is already symmetric. -/
@[instance_reducible]
def koszulSymmetricCategory [SymmetricCategory C] : SymmetricCategory C :=
  G.symmetricCategory (koszulBichar R) fun a b ↦ by
    rw [koszulBichar_comm R b a, koszulBichar_apply_mul_self]

/-- The braiding of `G.koszulSymmetricCategory R` is the braiding corrected by the Koszul sign. -/
theorem koszulSymmetricCategory_toBraidedCategory [SymmetricCategory C] :
    (G.koszulSymmetricCategory R).toBraidedCategory = G.braidedCategory (koszulBichar R) := (rfl)

/-- Correcting a braiding twice by the Koszul sign gives back the original braiding. -/
theorem braidedCategory_koszulBichar_koszulBichar [i : BraidedCategory C] :
    (letI := G.braidedCategory (koszulBichar R); G.braidedCategory (koszulBichar R)) = i := by
  rw [braidedCategory_braidedCategory, koszulBichar_mul_self, braidedCategory_one]

/-- **The correction cancels the Koszul sign.** Suppose that a monoidal functor `F` carries the
braiding of `C` to the braiding of `D` up to the sign `(-1) ^ (a * b)` on homogeneous components of
degrees `a` and `b`. For instance, the functor forgetting the grading does this, from finitely
supported graded modules with the Koszul-signed braiding to modules with the flip. Then `F` is a
braided functor for the braiding of `C` corrected by the same sign. -/
@[instance_reducible]
def functorBraidedOfKoszul [BraidedCategory C] {D : Type*} [Category* D] [Preadditive D]
    [MonoidalCategory D] [BraidedCategory D] [MonoidalPreadditive D] [Linear R D] (F : C ⥤ D)
    [F.Additive] [F.Linear R] [F.Monoidal]
    (h : ∀ X Y a b, (F.map (G.proj X a) ⊗ₘ F.map (G.proj Y b)) ≫ μ F X Y ≫ F.map (β_ X Y).hom =
      koszulBichar R a b • (F.map (G.proj X a) ⊗ₘ F.map (G.proj Y b)) ≫
        (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X) :
    @Functor.Braided C _ _ (G.braidedCategory (koszulBichar R)) D _ _ _ F :=
  G.functorBraided (koszulBichar R) F (fun a b ↦ koszulBichar R a b)
    (koszulBichar_apply_mul_self R) h

end Koszul

end TauCeti.MonoidalGrading
