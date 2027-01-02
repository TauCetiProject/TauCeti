/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Basic
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Basic lemmas on short complexes and `3 × 3` diagrams

A commutative `3 × 3` diagram is recorded as a short complex of short complexes
`D : ShortComplex (ShortComplex C)`: its objects `D.X₁`, `D.X₂`, `D.X₃` are the rows, and its
columns are `D.map ShortComplex.π₁`, `D.map ShortComplex.π₂` and `D.map ShortComplex.π₃`.

This file identifies the columns explicitly. The column `D.map ShortComplex.πᵢ` is the short
complex `ShortComplex.mk D.f.τᵢ D.g.τᵢ _` (`CategoryTheory.ShortComplex.map_π₁_eq`,
`CategoryTheory.ShortComplex.map_π₂_eq`, `CategoryTheory.ShortComplex.map_π₃_eq`). In the
opposite diagram `ShortComplex.mk (ShortComplex.opMap D.g) (ShortComplex.opMap D.f) _`, whose rows
are `D.X₃.op`, `D.X₂.op`, `D.X₁.op`, the `i`-th column is `(D.map ShortComplex.π₄₋ᵢ).op`
(`CategoryTheory.ShortComplex.opMap_map_π₁`, `CategoryTheory.ShortComplex.opMap_map_π₂`,
`CategoryTheory.ShortComplex.opMap_map_π₃`).

It also records that a morphism of short complexes `φ : S ⟶ S'` maps `kernelSubobject S.g` into
`kernelSubobject S'.g` (`CategoryTheory.ShortComplex.exists_kernelSubobject_le`) and
`imageSubobject S.f` into `imageSubobject S'.f`
(`CategoryTheory.ShortComplex.exists_imageSubobject_le`). If `S.f` is a kernel of `S.g`, then `φ.τ₁`
is an isomorphism as soon as `φ.τ₂` is one and `S'.f` and `φ.τ₃` are monomorphisms
(`CategoryTheory.ShortComplex.isIso_τ₁_of_isLimit`).

A morphism `φ : S₁ ⟶ S₂` is determined by `φ.τ₂` if `S₁.g` is an epimorphism and `S₂.f` a
monomorphism (`CategoryTheory.ShortComplex.hom_ext_of_τ₂`), and it is an epimorphism if `φ.τ₁`,
`φ.τ₂` and `S₂.g` are (`CategoryTheory.ShortComplex.epi_of_epi_τ₁_of_epi_τ₂`).

Finally, `CategoryTheory.ShortComplex.transportX₂` replaces the middle term of a short complex
along an isomorphism `e : S.X₂ ≅ X`, and `CategoryTheory.ShortComplex.transportX₂Iso` is the
isomorphism from `S` to the result, along which exactness and splittings are transported. The
components of `eqToHom h` for `h : S₁ = S₂` are `eqToHom`s
(`CategoryTheory.ShortComplex.eqToHom_τ₁`, `eqToHom_τ₂`, `eqToHom_τ₃`).

## References

* https://github.com/TauCetiProject/TauCeti/pull/52087 (weiwensangsang):
  `eqToHom_τ₁`, `eqToHom_τ₂` and `eqToHom_τ₃` are adapted from it.
-/

public section

namespace CategoryTheory.ShortComplex

open Limits

section ThreeByThree

variable {C : Type*} [Category* C] [HasZeroMorphisms C] (D : ShortComplex (ShortComplex C))

/-- The left column of a `3 × 3` diagram `D` is the short complex `D.f.τ₁`, `D.g.τ₁`. -/
theorem map_π₁_eq : D.map π₁ = mk D.f.τ₁ D.g.τ₁ (by simp [← comp_τ₁]) :=
  (rfl)

/-- The middle column of a `3 × 3` diagram `D` is the short complex `D.f.τ₂`, `D.g.τ₂`. -/
theorem map_π₂_eq : D.map π₂ = mk D.f.τ₂ D.g.τ₂ (by simp [← comp_τ₂]) :=
  (rfl)

/-- The right column of a `3 × 3` diagram `D` is the short complex `D.f.τ₃`, `D.g.τ₃`. -/
theorem map_π₃_eq : D.map π₃ = mk D.f.τ₃ D.g.τ₃ (by simp [← comp_τ₃]) :=
  (rfl)

/-- The left column of the opposite of a `3 × 3` diagram `D` is the opposite of its right
column. -/
theorem opMap_map_π₁ (w : opMap D.g ≫ opMap D.f = 0) : (mk _ _ w).map π₁ = (D.map π₃).op :=
  (rfl)

/-- The middle column of the opposite of a `3 × 3` diagram `D` is the opposite of its middle
column. -/
theorem opMap_map_π₂ (w : opMap D.g ≫ opMap D.f = 0) : (mk _ _ w).map π₂ = (D.map π₂).op :=
  (rfl)

/-- The right column of the opposite of a `3 × 3` diagram `D` is the opposite of its left
column. -/
theorem opMap_map_π₃ (w : opMap D.g ≫ opMap D.f = 0) : (mk _ _ w).map π₃ = (D.map π₁).op :=
  (rfl)

end ThreeByThree

/-- A morphism `φ : S ⟶ S'` maps `kernelSubobject S.g` into `kernelSubobject S'.g`. -/
lemma exists_kernelSubobject_le {C : Type*} [Category* C] [HasZeroMorphisms C] [HasImages C]
    {S S' : ShortComplex C} (φ : S ⟶ S') [HasKernel S.g] [HasKernel S'.g] :
    (Subobject.exists φ.τ₂).obj (kernelSubobject S.g) ≤ kernelSubobject S'.g :=
  Subobject.exists_le_of_comm φ.τ₂ (kernelSubobjectMap (Arrow.homMk φ.τ₂ φ.τ₃ φ.comm₂₃))
    (kernelSubobjectMap_arrow _)

/-- A morphism `φ : S ⟶ S'` maps `imageSubobject S.f` into `imageSubobject S'.f`. -/
lemma exists_imageSubobject_le {C : Type*} [Category* C] [HasZeroMorphisms C] [HasImages C]
    {S S' : ShortComplex C} (φ : S ⟶ S')
    [HasImageMap (Arrow.homMk (f := Arrow.mk S.f) (g := Arrow.mk S'.f) φ.τ₁ φ.τ₂ φ.comm₁₂)] :
    (Subobject.exists φ.τ₂).obj (imageSubobject S.f) ≤ imageSubobject S'.f :=
  Subobject.exists_le_of_comm φ.τ₂
    (imageSubobjectMap (Arrow.homMk (f := Arrow.mk S.f) (g := Arrow.mk S'.f) φ.τ₁ φ.τ₂ φ.comm₁₂))
    (imageSubobjectMap_arrow _)

/-- A morphism `φ : S ⟶ S'` of short complexes, where `S.f` is a kernel of `S.g` and `S'.f` is a
monomorphism, is an isomorphism on the first terms if it is one on the second terms and a
monomorphism on the third. -/
theorem isIso_τ₁_of_isLimit {C : Type*} [Category* C] [HasZeroMorphisms C] {S S' : ShortComplex C}
    (φ : S ⟶ S') (hS : IsLimit (KernelFork.ofι S.f S.zero)) [Mono S'.f] [IsIso φ.τ₂]
    [Mono φ.τ₃] : IsIso φ.τ₁ := by
  have : Mono S.f := mono_of_isLimit_fork hS
  obtain ⟨l, hl⟩ : { l : S'.X₁ ⟶ S.X₁ // l ≫ S.f = S'.f ≫ inv φ.τ₂ } :=
    KernelFork.IsLimit.lift' hS (S'.f ≫ inv φ.τ₂) (by
      rw [← cancel_mono φ.τ₃]
      simp [← φ.comm₂₃])
  refine ⟨l, ?_, ?_⟩
  · rw [← cancel_mono S.f]
    simp [hl, φ.comm₁₂_assoc]
  · rw [← cancel_mono S'.f]
    simp [φ.comm₁₂, reassoc_of% hl]

section Hom

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {S₁ S₂ : ShortComplex C}

/-- Two morphisms of short complexes `S₁ ⟶ S₂` with the same middle component are equal if `S₁.g` is
an epimorphism and `S₂.f` is a monomorphism, for example if both short complexes are short exact. -/
lemma hom_ext_of_τ₂ [Epi S₁.g] [Mono S₂.f] {φ ψ : S₁ ⟶ S₂} (h : φ.τ₂ = ψ.τ₂) : φ = ψ := by
  refine hom_ext _ _ ?_ h ?_
  · rw [← cancel_mono S₂.f, φ.comm₁₂, ψ.comm₁₂, h]
  · rw [← cancel_epi S₁.g, ← φ.comm₂₃, ← ψ.comm₂₃, h]

/-- A morphism of short complexes `φ : S₁ ⟶ S₂` is an epimorphism if its first two components and
`S₂.g` are epimorphisms. -/
lemma epi_of_epi_τ₁_of_epi_τ₂ (φ : S₁ ⟶ S₂) [Epi φ.τ₁] [Epi φ.τ₂] [Epi S₂.g] : Epi φ where
  left_cancellation a b h := by
    have h₂ : a.τ₂ = b.τ₂ := by
      rw [← cancel_epi φ.τ₂, ← comp_τ₂, ← comp_τ₂, h]
    refine hom_ext _ _ ?_ h₂ ?_
    · rw [← cancel_epi φ.τ₁, ← comp_τ₁, ← comp_τ₁, h]
    · rw [← cancel_epi S₂.g, ← a.comm₂₃, ← b.comm₂₃, h₂]

end Hom

section TransportX₂

variable {C : Type*} [Category* C] [HasZeroMorphisms C] (S : ShortComplex C) {X : C}

/-- The short complex `S.X₁ ⟶ X ⟶ S.X₃` obtained from `S` by replacing its middle term along an
isomorphism `e : S.X₂ ≅ X`: its maps are `S.f ≫ e.hom` and `e.inv ≫ S.g`. -/
@[expose, simps]
def transportX₂ (e : S.X₂ ≅ X) : ShortComplex C :=
  mk (S.f ≫ e.hom) (e.inv ≫ S.g) (by simp)

/-- A short complex is isomorphic to the one obtained by replacing its middle term along an
isomorphism `e`, through the identity on the outer terms and `e` on the middle term. Exactness and
splittings move along it, by `CategoryTheory.ShortComplex.shortExact_of_iso` and
`CategoryTheory.ShortComplex.Splitting.ofIso`. -/
@[expose, simps!]
def transportX₂Iso (e : S.X₂ ≅ X) : S ≅ S.transportX₂ e :=
  isoMk (Iso.refl _) e (Iso.refl _) (Category.id_comp _)
    ((e.hom_inv_id_assoc _).trans (Category.comp_id _).symm)

end TransportX₂

section EqToHom

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {S₁ S₂ : ShortComplex C}

/-- The `X₁` component of an `eqToHom` morphism of short complexes is `eqToHom`. -/
@[simp]
theorem eqToHom_τ₁ (h : S₁ = S₂) :
    (eqToHom h).τ₁ = eqToHom (congrArg ShortComplex.X₁ h) := by
  subst h; simp

/-- The `X₂` component of an `eqToHom` morphism of short complexes is `eqToHom`. -/
@[simp]
theorem eqToHom_τ₂ (h : S₁ = S₂) :
    (eqToHom h).τ₂ = eqToHom (congrArg ShortComplex.X₂ h) := by
  subst h; simp

/-- The `X₃` component of an `eqToHom` morphism of short complexes is `eqToHom`. -/
@[simp]
theorem eqToHom_τ₃ (h : S₁ = S₂) :
    (eqToHom h).τ₃ = eqToHom (congrArg ShortComplex.X₃ h) := by
  subst h; simp

end EqToHom

end CategoryTheory.ShortComplex
