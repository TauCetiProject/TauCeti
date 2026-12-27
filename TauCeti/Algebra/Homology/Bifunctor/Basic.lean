/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Wentao Li
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Bifunctor

/-!
# Functoriality of bifunctor totalizations

Basic functoriality and zero-preservation laws for Mathlib's bifunctor totalization
`HomologicalComplex.mapBifunctorMap` and `CategoryTheory.Functor.map₂HomologicalComplex`.

Fixing a left complex needs totalizations only for that complex and the right arguments.
`CategoryTheory.Functor.mapBifunctorLeft` and `CategoryTheory.Functor.mapBifunctorLeftMap` package
this fixed-left functoriality using Mathlib's pairwise totalization. When all totalizations exist,
`mapBifunctorLeft` agrees with the left component of Mathlib's totalized bifunctor
`map₂HomologicalComplex`, which preserves zero morphisms in both variables.

For integer cochain complexes, `CategoryTheory.Functor.mapBifunctor_succ_hom_ext` tests equality
on a shifted diagonal.

The column of index `i₁` of the double complex `F(K₁^{i₁}, K₂^{i₂})` is the complex `F(K₁^{i₁}, K₂)`
(`CategoryTheory.Functor.mapBifunctorHomologicalComplex_obj_obj_X`), and it vanishes when `K₁^{i₁}`
does (`CategoryTheory.Functor.isZero_mapBifunctorHomologicalComplex_obj_obj_X`).

All constructions use Joël Riou's Mathlib bifunctor totalization in
`Mathlib.Algebra.Homology.Bifunctor` and `Mathlib.Algebra.Homology.TotalComplex`.
-/

public section
noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.Functor

section Columns

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [HasZeroMorphisms D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms] [∀ X₁, (F.obj X₁).PreservesZeroMorphisms]
  {I₁ I₂ : Type*} {c₁ : ComplexShape I₁} (c₂ : ComplexShape I₂) {K₁ : HomologicalComplex C₁ c₁}
  (K₂ : HomologicalComplex C₂ c₂)

/-- The column of index `i₁` of the double complex `F(K₁^{i₁}, K₂^{i₂})` is the complex
`F(K₁^{i₁}, K₂)`. -/
theorem mapBifunctorHomologicalComplex_obj_obj_X (i₁ : I₁) :
    (((F.mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂).X i₁ =
      ((F.obj (K₁.X i₁)).mapHomologicalComplex c₂).obj K₂ :=
  rfl

/-- The column of index `i₁` of the double complex `F(K₁^{i₁}, K₂^{i₂})`, which is the complex
`F(K₁^{i₁}, K₂)`, vanishes when `K₁^{i₁}` does. -/
theorem isZero_mapBifunctorHomologicalComplex_obj_obj_X {i₁ : I₁} (h : IsZero (K₁.X i₁)) :
    IsZero ((((F.mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂).X i₁) := by
  rw [IsZero.iff_id_eq_zero]
  ext i₂
  -- `F(K₁^{i₁}, -)` is zero, as `F` sends the zero endomorphism `𝟙 (K₁.X i₁)` to its identity.
  dsimp
  rw [← NatTrans.id_app, ← F.map_id, h.eq_of_src (𝟙 _) 0, F.map_zero, zero_app]

end Columns

end CategoryTheory.Functor

variable {C₁ C₂ D I₁ I₂ J : Type*} [Category* C₁] [Category* C₂] [Category* D]
  {c₁ : ComplexShape I₁} [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms] [∀ X₁, (F.obj X₁).PreservesZeroMorphisms]

namespace HomologicalComplex

variable {c₂ : ComplexShape I₂} (c : ComplexShape J) [DecidableEq J] [TotalComplexShape c₁ c₂ c]

/-- `mapBifunctorMap` sends the pair of identities to the identity. -/
@[simp]
lemma mapBifunctorMap_id (K₁ : HomologicalComplex C₁ c₁) (K₂ : HomologicalComplex C₂ c₂)
    [HasMapBifunctor K₁ K₂ F c] :
    mapBifunctorMap (𝟙 K₁) (𝟙 K₂) F c = 𝟙 _ := by
  ext
  simp

/-- `mapBifunctorMap` is compatible with composition in both variables simultaneously. -/
@[reassoc]
lemma mapBifunctorMap_comp {K₁ L₁ M₁ : HomologicalComplex C₁ c₁}
    {K₂ L₂ M₂ : HomologicalComplex C₂ c₂} [HasMapBifunctor K₁ K₂ F c]
    [HasMapBifunctor L₁ L₂ F c] [HasMapBifunctor M₁ M₂ F c]
    (f₁ : K₁ ⟶ L₁) (g₁ : L₁ ⟶ M₁) (f₂ : K₂ ⟶ L₂) (g₂ : L₂ ⟶ M₂) :
    mapBifunctorMap (f₁ ≫ g₁) (f₂ ≫ g₂) F c =
      mapBifunctorMap f₁ f₂ F c ≫ mapBifunctorMap g₁ g₂ F c := by
  ext
  simp [NatTrans.naturality_assoc]

/-- Totalization sends a zero morphism in the left argument to zero. -/
@[simp]
theorem mapBifunctorMap_zero_left (K L : HomologicalComplex C₁ c₁)
    {N N' : HomologicalComplex C₂ c₂} (g : N ⟶ N')
    [HasMapBifunctor K N F c] [HasMapBifunctor L N' F c] :
    mapBifunctorMap (0 : K ⟶ L) g F c = 0 := by
  ext
  simp

/-- Totalization sends a zero morphism in the right argument to zero. -/
@[simp]
theorem mapBifunctorMap_zero_right {K L : HomologicalComplex C₁ c₁} (f : K ⟶ L)
    (N N' : HomologicalComplex C₂ c₂)
    [HasMapBifunctor K N F c] [HasMapBifunctor L N' F c] :
    mapBifunctorMap f (0 : N ⟶ N') F c = 0 := by
  ext
  simp

end HomologicalComplex

namespace CategoryTheory.Functor

open HomologicalComplex

/-- Maps out of degree `n + 1` of a bifunctor totalization of cochain complexes
agree if they agree on the summands of bidegree `(p, q + 1)` for `p + q = n`. -/
lemma mapBifunctor_succ_hom_ext
    (P : CochainComplex C₁ ℤ) (K : CochainComplex C₂ ℤ)
    [HasMapBifunctor P K F (.up ℤ)] (n : ℤ)
    {Y : D} {u v : (mapBifunctor P K F (.up ℤ)).X (n + 1) ⟶ Y}
    (h : ∀ (p q : ℤ) (_ : p + q = n),
      ιMapBifunctor P K F (.up ℤ) p (q + 1) (n + 1) (by dsimp; omega) ≫ u =
      ιMapBifunctor P K F (.up ℤ) p (q + 1) (n + 1) (by dsimp; omega) ≫ v) : u = v := by
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q hpq ↦ ?_
  obtain ⟨q, rfl⟩ : ∃ i, q = i + 1 := ⟨q - 1, by omega⟩
  dsimp only [ComplexShape.π_def] at hpq
  exact h p q (by omega)

variable (c₂ : ComplexShape I₂) (c : ComplexShape J) [DecidableEq J] [TotalComplexShape c₁ c₂ c]

/-- Totalization against a fixed left complex, requiring only its own totalizations. -/
-- The structural abbreviation keeps its object assignment equal to mapBifunctor, so its
-- morphisms have the existing pairwise totalization-map types without object transports.
abbrev mapBifunctorLeft (K : HomologicalComplex C₁ c₁)
    [∀ N : HomologicalComplex C₂ c₂, HasMapBifunctor K N F c] :
    HomologicalComplex C₂ c₂ ⥤ HomologicalComplex D c where
  obj N := mapBifunctor K N F c
  map g := mapBifunctorMap (𝟙 K) g F c
  map_id N := mapBifunctorMap_id F c K N
  map_comp f g := by
    simp [← mapBifunctorMap_comp]

/-- The object of a fixed-left totalization is the corresponding pairwise total complex. -/
@[simp]
theorem mapBifunctorLeft_obj (K : HomologicalComplex C₁ c₁)
    [∀ N : HomologicalComplex C₂ c₂, HasMapBifunctor K N F c]
    (N : HomologicalComplex C₂ c₂) :
    (F.mapBifunctorLeft c₂ c K).obj N = mapBifunctor K N F c := (rfl)

/-- Maps of a fixed-left totalization use the identity on the left complex. -/
@[simp]
theorem mapBifunctorLeft_map (K : HomologicalComplex C₁ c₁)
    [∀ N : HomologicalComplex C₂ c₂, HasMapBifunctor K N F c]
    {N N' : HomologicalComplex C₂ c₂} (g : N ⟶ N') :
    (F.mapBifunctorLeft c₂ c K).map g = mapBifunctorMap (𝟙 K) g F c := (rfl)

/-- The fixed-left totalization preserves zero morphisms in its right argument. -/
instance mapBifunctorLeft_preservesZeroMorphisms (K : HomologicalComplex C₁ c₁)
    [∀ N : HomologicalComplex C₂ c₂, HasMapBifunctor K N F c] :
    (F.mapBifunctorLeft c₂ c K).PreservesZeroMorphisms where
  map_zero N N' := by simp

/-- A map of the chosen left complexes induces a natural map of their totalizations. -/
def mapBifunctorLeftMap {K L : HomologicalComplex C₁ c₁} (f : K ⟶ L)
    [∀ N : HomologicalComplex C₂ c₂, HasMapBifunctor K N F c]
    [∀ N : HomologicalComplex C₂ c₂, HasMapBifunctor L N F c] :
    F.mapBifunctorLeft c₂ c K ⟶ F.mapBifunctorLeft c₂ c L where
  app N := mapBifunctorMap f (𝟙 N) F c
  naturality N N' g := by
    simp [← mapBifunctorMap_comp]

/-- The component of a map between fixed-left totalizations is the pairwise totalization map. -/
@[simp]
theorem mapBifunctorLeftMap_app {K L : HomologicalComplex C₁ c₁} (f : K ⟶ L)
    [∀ N : HomologicalComplex C₂ c₂, HasMapBifunctor K N F c]
    [∀ N : HomologicalComplex C₂ c₂, HasMapBifunctor L N F c]
    (N : HomologicalComplex C₂ c₂) :
    (F.mapBifunctorLeftMap c₂ c f).app N = mapBifunctorMap f (𝟙 N) F c := (rfl)

/-- The identity left map induces the identity natural transformation. -/
@[simp]
theorem mapBifunctorLeftMap_id (K : HomologicalComplex C₁ c₁)
    [∀ N : HomologicalComplex C₂ c₂, HasMapBifunctor K N F c] :
    F.mapBifunctorLeftMap c₂ c (𝟙 K) = 𝟙 _ := by
  ext N
  simp

/-- Maps between fixed-left totalizations preserve composition in the left argument. -/
@[reassoc]
theorem mapBifunctorLeftMap_comp {K L M : HomologicalComplex C₁ c₁}
    [∀ N : HomologicalComplex C₂ c₂, HasMapBifunctor K N F c]
    [∀ N : HomologicalComplex C₂ c₂, HasMapBifunctor L N F c]
    [∀ N : HomologicalComplex C₂ c₂, HasMapBifunctor M N F c]
    (f : K ⟶ L) (g : L ⟶ M) :
    F.mapBifunctorLeftMap c₂ c (f ≫ g) =
      F.mapBifunctorLeftMap c₂ c f ≫ F.mapBifunctorLeftMap c₂ c g := by
  ext N
  simp [← mapBifunctorMap_comp]

/-- A zero left map induces the zero natural transformation. -/
@[simp]
theorem mapBifunctorLeftMap_zero (K L : HomologicalComplex C₁ c₁)
    [∀ N : HomologicalComplex C₂ c₂, HasMapBifunctor K N F c]
    [∀ N : HomologicalComplex C₂ c₂, HasMapBifunctor L N F c] :
    F.mapBifunctorLeftMap c₂ c (0 : K ⟶ L) = 0 := by
  ext N
  simp

variable [∀ (K : HomologicalComplex C₁ c₁) (N : HomologicalComplex C₂ c₂),
  HasMapBifunctor K N F c]

/-- The fixed-left construction agrees with the corresponding component of the full bifunctor. -/
@[simp]
theorem mapBifunctorLeft_eq_map₂HomologicalComplex_obj (K : HomologicalComplex C₁ c₁) :
    F.mapBifunctorLeft c₂ c K = (F.map₂HomologicalComplex c₁ c₂ c).obj K := (rfl)

/-- The full totalized bifunctor preserves zero morphisms in its left argument.
In particular this supplies zero preservation for `F.map₂CochainComplex`. -/
instance map₂HomologicalComplex_preservesZeroMorphisms :
    (F.map₂HomologicalComplex c₁ c₂ c).PreservesZeroMorphisms where
  map_zero K L := by
    ext N
    simp

/-- The full totalized bifunctor preserves zero morphisms in its right argument.
In particular this supplies zero preservation for `F.map₂CochainComplex.obj K` and
`(F.map₂HomologicalComplex c₁ c₂ c).flip`. -/
instance map₂HomologicalComplex_obj_preservesZeroMorphisms (K : HomologicalComplex C₁ c₁) :
    ((F.map₂HomologicalComplex c₁ c₂ c).obj K).PreservesZeroMorphisms where
  map_zero N N' := by simp

end CategoryTheory.Functor
