/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import TauCeti.CategoryTheory.Preadditive.OrthogonalDecomposition.Basic
public import Mathlib.Data.Finsupp.Basic

/-!
# Gradings of a monoidal category by projections

Let `C` be a preadditive monoidal category and `Γ` an additive monoid. A **grading** of `C` by `Γ`
is a natural way to decompose the identity of every object into finitely many projections, one for
each degree, so that the tensor product adds degrees and the tensor unit has degree `0`:
`TauCeti.MonoidalGrading Γ C` consists of a finitely supported family of endomorphisms
`proj X g : X ⟶ X` for every object `X`, natural in `X`, orthogonal, and with sum `𝟙 X`. The images
of the projections, which are the homogeneous components of `X`, need not exist as objects of `C`.
If idempotents split in `C`, they do exist, and `C` is the direct sum of the full subcategories of
homogeneous objects (`TauCeti.MonoidalGrading.isOrthogonalDecomposition_homogeneous`).

The typical example is a category of sheaves on a space whose connected components are indexed by
`Γ`, each sheaf being supported on finitely many components, with a convolution product that adds
the indices and a unit supported on the component of index `0`. For the Satake category of a
reductive group `G` the index group is `π₁(G)`. A homomorphism `φ : Γ →+ Δ` coarsens a grading by
`Γ` to a grading by `Δ` (`TauCeti.MonoidalGrading.map`). In the example, the parity
`π₁(G) →+ ZMod 2` of the dimension of the support gives the even and odd summands of a sheaf.

## Main definitions

* `TauCeti.MonoidalGrading Γ C`: gradings of the monoidal category `C` by `Γ`.
* `TauCeti.MonoidalGrading.homogeneous G g`: the objects of degree `g`.
* `TauCeti.MonoidalGrading.map G φ`: the grading by `Δ` obtained along `φ : Γ →+ Δ`.

## Main results

* `TauCeti.MonoidalGrading.hom_ext`, `TauCeti.MonoidalGrading.hom_ext_tensor`,
  `TauCeti.MonoidalGrading.hom_ext_tensor₃`: morphisms out of an object, or out of a tensor
  product of two or three objects, are determined on homogeneous components.
* `TauCeti.MonoidalGrading.homogeneous_tensor`: the tensor product adds degrees.
* `TauCeti.MonoidalGrading.eq_zero_of_homogeneous`: there are no nonzero morphisms between
  homogeneous objects of different degrees.
* `TauCeti.MonoidalGrading.isOrthogonalDecomposition_homogeneous`: if idempotents split, `C` is
  the direct sum of its subcategories of homogeneous objects.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace TauCeti

/-- A **grading** of a preadditive monoidal category `C` by an additive monoid `Γ`: every object
`X` carries a finitely supported family of orthogonal projections `proj X g` with sum `𝟙 X`, natural
in `X`, such that the tensor product adds degrees and the unit has degree `0`. The images of the
projections, the homogeneous components of `X`, need not exist as objects of `C`. -/
@[ext]
structure MonoidalGrading (Γ : Type*) [AddMonoid Γ] (C : Type*) [Category* C] [Preadditive C]
    [MonoidalCategory C] where
  /-- The endomorphism of `X` which projects onto degree `g`. -/
  proj (X : C) : Γ →₀ (X ⟶ X)
  /-- Every morphism preserves degrees. -/
  proj_naturality {X Y : C} (f : X ⟶ Y) (g : Γ) : f ≫ proj Y g = proj X g ≫ f
  /-- The projections onto components of different degrees are orthogonal. -/
  proj_comp_proj_of_ne (X : C) {g h : Γ} (hgh : g ≠ h) : proj X g ≫ proj X h = 0
  /-- The projections of an object sum to its identity. -/
  sum_proj (X : C) : ((proj X).sum fun _ p ↦ p) = 𝟙 X
  /-- The tensor product of components of degrees `g` and `h` has degree `g + h`. -/
  tensorHom_proj_comp_proj_add (X Y : C) (g h : Γ) :
    (proj X g ⊗ₘ proj Y h) ≫ proj (X ⊗ Y) (g + h) = proj X g ⊗ₘ proj Y h
  /-- The tensor unit has degree `0`. -/
  proj_unit_zero : proj (𝟙_ C) 0 = 𝟙 (𝟙_ C)

namespace MonoidalGrading

variable {Γ : Type*} [AddMonoid Γ] {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
  (G : MonoidalGrading Γ C)

attribute [reassoc] proj_naturality
attribute [reassoc (attr := simp)] tensorHom_proj_comp_proj_add
attribute [simp] proj_unit_zero

section Projections

/-- The projections onto homogeneous components are idempotent. -/
@[reassoc (attr := simp)]
theorem proj_comp_proj (X : C) (g : Γ) : G.proj X g ≫ G.proj X g = G.proj X g := by
  have h := G.proj X g ≫= G.sum_proj X
  rw [Finsupp.sum, Preadditive.comp_sum, Category.comp_id] at h
  rwa [Finset.sum_eq_single g (fun b _ hb ↦ G.proj_comp_proj_of_ne X hb.symm)
    (fun hg ↦ by rw [Finsupp.notMem_support_iff.mp hg, comp_zero])] at h

variable {G} in
/-- Morphisms out of an object are determined by their restrictions to its homogeneous
components. -/
theorem hom_ext {X Y : C} {f f' : X ⟶ Y} (h : ∀ g, G.proj X g ≫ f = G.proj X g ≫ f') :
    f = f' := by
  rw [← Category.id_comp f, ← Category.id_comp f', ← G.sum_proj X, Finsupp.sum,
    Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun g _ ↦ h g

variable {G} in
/-- Morphisms out of a tensor product `F X ⊗ F Y`, for an additive functor `F`, are determined by
their restrictions to the tensor products of the images of the homogeneous components of `X` and
`Y`. -/
theorem hom_ext_map_tensor {D : Type*} [Category* D] [Preadditive D] [MonoidalCategory D]
    [MonoidalPreadditive D] (F : C ⥤ D) [F.Additive] {X Y : C} {Z : D}
    {f f' : F.obj X ⊗ F.obj Y ⟶ Z}
    (h : ∀ a b, (F.map (G.proj X a) ⊗ₘ F.map (G.proj Y b)) ≫ f =
      (F.map (G.proj X a) ⊗ₘ F.map (G.proj Y b)) ≫ f') : f = f' := by
  rw [← Category.id_comp f, ← Category.id_comp f', ← id_tensorHom_id, ← F.map_id, ← F.map_id,
    ← G.sum_proj X, ← G.sum_proj Y, Finsupp.sum, Finsupp.sum]
  simp only [F.map_sum, sum_tensor, tensor_sum, Preadditive.sum_comp, h]

/-- The tensor products of projections are natural. -/
@[reassoc]
theorem tensorHom_proj_naturality {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') (a b : Γ) :
    (f ⊗ₘ g) ≫ (G.proj X' a ⊗ₘ G.proj Y' b) = (G.proj X a ⊗ₘ G.proj Y b) ≫ (f ⊗ₘ g) := by
  simp only [tensorHom_comp_tensorHom, G.proj_naturality]

variable [MonoidalPreadditive C]

variable {G} in
/-- Morphisms out of a tensor product `X ⊗ Y` are determined by their restrictions to the tensor
products of the homogeneous components of `X` and `Y`. -/
theorem hom_ext_tensor {X Y Z : C} {f f' : X ⊗ Y ⟶ Z}
    (h : ∀ a b, (G.proj X a ⊗ₘ G.proj Y b) ≫ f = (G.proj X a ⊗ₘ G.proj Y b) ≫ f') : f = f' :=
  hom_ext_map_tensor (G := G) (𝟭 C) (by simpa using h)

variable {G} in
/-- Morphisms out of a tensor product `(X ⊗ Y) ⊗ Z` are determined by their restrictions to the
tensor products of the homogeneous components of `X`, `Y` and `Z`. -/
theorem hom_ext_tensor₃ {X Y Z W : C} {f f' : (X ⊗ Y) ⊗ Z ⟶ W}
    (h : ∀ a b c, ((G.proj X a ⊗ₘ G.proj Y b) ⊗ₘ G.proj Z c) ≫ f =
      ((G.proj X a ⊗ₘ G.proj Y b) ⊗ₘ G.proj Z c) ≫ f') : f = f' := by
  rw [← Category.id_comp f, ← Category.id_comp f', ← id_tensorHom_id, ← id_tensorHom_id,
    ← G.sum_proj X, ← G.sum_proj Y, ← G.sum_proj Z, Finsupp.sum, Finsupp.sum, Finsupp.sum]
  simp only [sum_tensor, tensor_sum, Preadditive.sum_comp, h]

variable {G} in
/-- Morphisms out of a tensor product `X ⊗ (Y ⊗ Z)` are determined by their restrictions to the
tensor products of the homogeneous components of `X`, `Y` and `Z`. -/
theorem hom_ext_tensor₃' {X Y Z W : C} {f f' : X ⊗ (Y ⊗ Z) ⟶ W}
    (h : ∀ a b c, (G.proj X a ⊗ₘ (G.proj Y b ⊗ₘ G.proj Z c)) ≫ f =
      (G.proj X a ⊗ₘ (G.proj Y b ⊗ₘ G.proj Z c)) ≫ f') : f = f' := by
  rw [← cancel_epi (α_ X Y Z).hom]
  refine hom_ext_tensor₃ (G := G) fun a b c ↦ ?_
  rw [associator_naturality_assoc, associator_naturality_assoc, h]

end Projections

section Homogeneous

/-- The objects which are homogeneous of degree `g`: those whose component of degree `g` is the
whole object. A zero object is homogeneous of every degree. -/
def homogeneous (g : Γ) : ObjectProperty C := fun X ↦ G.proj X g = 𝟙 X

variable {G}

theorem homogeneous_iff {g : Γ} {X : C} : G.homogeneous g X ↔ G.proj X g = 𝟙 X := Iff.rfl

/-- On a homogeneous object the projection onto its own degree is the identity. -/
theorem homogeneous.proj_eq_id {g : Γ} {X : C} (h : G.homogeneous g X) : G.proj X g = 𝟙 X :=
  homogeneous_iff.mp h

/-- On a homogeneous object the projections onto the other degrees vanish. -/
theorem homogeneous.proj_eq_zero {g h : Γ} {X : C} (hX : G.homogeneous g X) (hgh : g ≠ h) :
    G.proj X h = 0 := by
  rw [← Category.id_comp (G.proj X h), ← hX.proj_eq_id, G.proj_comp_proj_of_ne X hgh]

/-- There are no nonzero morphisms between homogeneous objects of different degrees. -/
theorem eq_zero_of_homogeneous {g h : Γ} {X Y : C} (hX : G.homogeneous g X)
    (hY : G.homogeneous h Y) (hgh : g ≠ h) (f : X ⟶ Y) : f = 0 := by
  rw [← Category.comp_id f, ← hY.proj_eq_id, G.proj_naturality, hX.proj_eq_zero hgh, zero_comp]

/-- A summand on which the projection of degree `g` acts as the identity is homogeneous. -/
theorem homogeneous_of_split {g : Γ} {X Y : C} (i : Y ⟶ X) (r : X ⟶ Y) (hir : i ≫ r = 𝟙 Y)
    (h : i ≫ G.proj X g = i) : G.homogeneous g Y := by
  rw [homogeneous_iff, ← Category.comp_id (G.proj Y g), ← hir, ← G.proj_naturality_assoc,
    reassoc_of% h]

/-- Retracts of homogeneous objects are homogeneous of the same degree. -/
instance (g : Γ) : (G.homogeneous g).IsStableUnderRetracts where
  of_retract r hY := homogeneous_of_split r.i r.r r.retract (by
    rw [homogeneous.proj_eq_id hY, Category.comp_id])

variable (G)

/-- The tensor unit is homogeneous of degree `0`. -/
theorem homogeneous_unit : G.homogeneous 0 (𝟙_ C) :=
  homogeneous_iff.mpr G.proj_unit_zero

variable {G}

/-- The tensor product of homogeneous objects of degrees `g` and `h` has degree `g + h`. -/
theorem homogeneous_tensor {g h : Γ} {X Y : C} (hX : G.homogeneous g X) (hY : G.homogeneous h Y) :
    G.homogeneous (g + h) (X ⊗ Y) := by
  rw [homogeneous_iff]
  simpa [hX.proj_eq_id, hY.proj_eq_id] using G.tensorHom_proj_comp_proj_add X Y g h

variable (G) in
/-- **A graded category in which idempotents split is the direct sum of its subcategories of
homogeneous objects**: every object is the direct sum of finitely many homogeneous objects of
different degrees, and there are no nonzero morphisms between different degrees. -/
theorem isOrthogonalDecomposition_homogeneous [IsIdempotentComplete C] :
    IsOrthogonalDecomposition fun g ↦ (G.homogeneous g).ι where
  full _ := inferInstance
  faithful _ := inferInstance
  hom_eq_zero {_ _} hst {X Y} f := eq_zero_of_homogeneous X.property Y.property hst f
  exists_sum_eq_id X := by
    choose Y i r hir hri using fun g ↦
      IsIdempotentComplete.idempotents_split X (G.proj X g) (G.proj_comp_proj X g)
    have hY (g : Γ) : G.homogeneous g (Y g) := homogeneous_of_split (i g) (r g) (hir g) (by
      rw [← hri, reassoc_of% (hir g)])
    refine ⟨fun g ↦ ⟨Y g, hY g⟩, i, r, (G.proj X).support, hir, ?_⟩
    simp only [hri]
    exact G.sum_proj X

end Homogeneous

section Map

variable {Δ : Type*} [AddMonoid Δ] (φ : Γ →+ Δ)

/-- The projection of degree `g` is part of the coarsened projection of degree `φ g`, and is
orthogonal to the other coarsened projections. -/
private theorem proj_comp_mapDomain [DecidableEq Δ] (X : C) (g : Γ) (d : Δ) :
    G.proj X g ≫ (G.proj X).mapDomain φ d = if φ g = d then G.proj X g else 0 := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Preadditive.comp_sum,
    Finset.sum_eq_single g]
  · simp [Finsupp.single_apply, comp_ite, eq_comm]
  · intro h _ hhg
    simp [Finsupp.single_apply, comp_ite, G.proj_comp_proj_of_ne X hhg.symm]
  · intro hg
    simp [Finsupp.notMem_support_iff.mp hg]

variable [MonoidalPreadditive C]

/-- **Coarsening a grading** along a homomorphism `φ : Γ →+ Δ`: the component of degree `d` for
the new grading is the sum of the components of degrees `g` with `φ g = d`. -/
def map : MonoidalGrading Δ C where
  proj X := (G.proj X).mapDomain φ
  proj_naturality {X Y} f d := by
    classical
    refine hom_ext (G := G) fun g ↦ ?_
    rw [← G.proj_naturality_assoc, proj_comp_mapDomain, ← Category.assoc, proj_comp_mapDomain,
      comp_ite, ite_comp, G.proj_naturality, comp_zero, zero_comp]
  proj_comp_proj_of_ne X d e hde := by
    classical
    refine hom_ext (G := G) fun g ↦ ?_
    rw [← Category.assoc, proj_comp_mapDomain, comp_zero, ite_comp, proj_comp_mapDomain, zero_comp]
    split_ifs with h h'
    · exact absurd (h.symm.trans h') hde
    · rfl
    · rfl
  sum_proj X := by
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), G.sum_proj]
  tensorHom_proj_comp_proj_add X Y d e := by
    classical
    refine hom_ext_tensor (G := G) fun a b ↦ ?_
    rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, proj_comp_mapDomain,
      proj_comp_mapDomain]
    split_ifs with ha hb
    · rw [← G.tensorHom_proj_comp_proj_add, Category.assoc, proj_comp_mapDomain,
        ite_eq_left (by rw [map_add, ha, hb])]
    all_goals simp
  proj_unit_zero := by
    classical
    refine hom_ext (G := G) fun g ↦ ?_
    rw [proj_comp_mapDomain, Category.comp_id]
    split_ifs with h
    · rfl
    · rw [G.homogeneous_unit.proj_eq_zero fun h0 ↦ h (by rw [← h0, map_zero])]

/-- The projections of a coarsened grading are the pushforwards of the original projections. -/
theorem map_proj (X : C) : (G.map φ).proj X = (G.proj X).mapDomain φ := (rfl)

/-- A homogeneous component of degree `g` lies in the coarsened component of degree `φ g`, and
meets no other one. -/
@[reassoc]
theorem proj_comp_map_proj [DecidableEq Δ] (X : C) (g : Γ) (d : Δ) :
    G.proj X g ≫ (G.map φ).proj X d = if φ g = d then G.proj X g else 0 :=
  G.proj_comp_mapDomain φ X g d

variable {G} in
/-- An object which is homogeneous of degree `g` is homogeneous of degree `φ g` for the coarsened
grading. -/
theorem homogeneous.map {g : Γ} {X : C} (hX : G.homogeneous g X) :
    (G.map φ).homogeneous (φ g) X := by
  classical
  rw [homogeneous_iff]
  simpa [hX.proj_eq_id] using G.proj_comp_map_proj φ X g (φ g)

/-- Coarsening along the identity does nothing. -/
@[simp]
theorem map_id : G.map (.id Γ) = G := by
  ext1
  funext X
  rw [map_proj, AddMonoidHom.coe_id, Finsupp.mapDomain_id]

/-- Coarsening in two steps is coarsening along the composite. -/
theorem map_map {Λ : Type*} [AddMonoid Λ] (ψ : Δ →+ Λ) : (G.map φ).map ψ = G.map (ψ.comp φ) := by
  ext1
  funext X
  rw [map_proj, map_proj, map_proj, AddMonoidHom.coe_comp, Finsupp.mapDomain_comp]

end Map

end MonoidalGrading

end TauCeti
