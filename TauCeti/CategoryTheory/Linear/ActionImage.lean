/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import TauCeti.CategoryTheory.Linear.Endomorphism
import TauCeti.Algebra.Algebra.Hom

/-!
# Descent to images of algebra actions

Suppose an epimorphism intertwines the action of `A` on `X` with that of `B` on `Y`
along an algebra map `σ : A →ₐ[R] B`. Then every relation among the operators on `X`
holds among their images on `Y`. The resulting `AlgHom.rangeMapOfEpi` takes values in
the full image of the action of `B`, even when only some of its operators come from `A`.
Intertwining and uniqueness can both be checked on algebra generators.

For example, the projection onto an equivariant direct summand gives such an epimorphism.
This is the algebraic step in passing from the Satake map to a map of Hecke images in
Allen et al., *Potential automorphy over CM fields*, §2.4.1, equation (2.4.7).
-/

public section

open CategoryTheory

namespace AlgHom

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
  [Algebra R A] [Algebra R B]
  {C : Type*} [Category* C] [Preadditive C] [Linear R C] {X Y : C}

/-- An intertwining equation on a set of operators extends to the algebra they generate.
The comparison morphism need not be epic. -/
theorem intertwines_of_mem_adjoin
    (a : A →ₐ[R] CategoryTheory.End X) (b : A →ₐ[R] CategoryTheory.End Y) (p : X ⟶ Y)
    {s : Set A} (h : ∀ x ∈ s, (a x).asHom ≫ p = p ≫ (b x).asHom)
    {x : A} (hx : x ∈ Algebra.adjoin R s) :
    (a x).asHom ≫ p = p ≫ (b x).asHom := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r => simp
  | add x y _ _ hx hy => simp [Preadditive.add_comp, Preadditive.comp_add, hx, hy]
  | mul x y _ _ hx hy =>
    simp only [map_mul, CategoryTheory.End.mul_asHom, Category.assoc, hx, ← Category.assoc _ p, hy]

variable (a : A →ₐ[R] CategoryTheory.End X) (b : B →ₐ[R] CategoryTheory.End Y) (σ : A →ₐ[R] B)
  (p : X ⟶ Y) [Epi p]

/-- Descend an algebra map to the images of two actions along an intertwining epimorphism. -/
noncomputable def rangeMapOfEpi (h : ∀ x, (a x).asHom ≫ p = p ≫ (b (σ x)).asHom) :
    a.range →ₐ[R] b.range :=
  a.rangeRestrict.descend a.rangeRestrict_surjective (b.rangeRestrict.comp σ) fun x y hxy ↦ by
    have he : a x = a y := congrArg Subtype.val hxy
    apply Subtype.ext
    apply CategoryTheory.End.ext
    apply (cancel_epi p).mp
    calc
      p ≫ (b (σ x)).asHom = (a x).asHom ≫ p := (h x).symm
      _ = (a y).asHom ≫ p := by rw [he]
      _ = p ≫ (b (σ y)).asHom := h y

variable (h : ∀ x, (a x).asHom ≫ p = p ≫ (b (σ x)).asHom)

/-- The descended map takes each operator to the action of its image. -/
@[simp]
theorem rangeMapOfEpi_apply (x : A) :
    a.rangeMapOfEpi b σ p h (a.rangeRestrict x) = b.rangeRestrict (σ x) := by
  rw [rangeMapOfEpi, descend_apply, comp_apply]

/-- Every operator in the source image intertwines with its descended operator. -/
@[reassoc]
theorem rangeMapOfEpi_comm (u : a.range) :
    u.val.asHom ≫ p = p ≫ (a.rangeMapOfEpi b σ p h u).val.asHom := by
  obtain ⟨x, rfl⟩ := a.rangeRestrict_surjective u
  rw [rangeMapOfEpi_apply]
  exact h x

/-- Agreement on generators of the source operator image determines the descended map,
independently of the epimorphism used to construct it. -/
theorem rangeMapOfEpi_unique {s : Set A} (hs : Algebra.adjoin R (a.rangeRestrict '' s) = ⊤)
    (f : a.range →ₐ[R] b.range) (hf : ∀ x ∈ s, f (a.rangeRestrict x) = b.rangeRestrict (σ x)) :
    f = a.rangeMapOfEpi b σ p h := by
  apply ext_of_adjoin_eq_top hs
  rintro _ ⟨x, hx, rfl⟩
  rw [hf x hx, rangeMapOfEpi_apply]

/-- The descended operator vanishes precisely when the original operator has zero
composite with the projection. -/
theorem rangeMapOfEpi_eq_zero_iff (u : a.range) :
    a.rangeMapOfEpi b σ p h u = 0 ↔ u.val.asHom ≫ p = 0 := by
  rw [rangeMapOfEpi_comm a b σ p h, Limits.comp_eq_zero_iff_of_epi p,
    ← Subalgebra.coe_eq_zero, CategoryTheory.End.ext_iff, CategoryTheory.End.zero_asHom]

/-- The square with the two surjections onto the action images commutes. -/
@[simp]
theorem rangeMapOfEpi_comp_rangeRestrict :
    (a.rangeMapOfEpi b σ p h).comp a.rangeRestrict = b.rangeRestrict.comp σ :=
  AlgHom.ext (a.rangeMapOfEpi_apply b σ p h)

/-- The image inside the target operator algebra is exactly the image of the
restricted action. In particular this need not exhaust the target operator algebra. -/
theorem rangeMapOfEpi_range :
    (a.rangeMapOfEpi b σ p h).range = (b.rangeRestrict.comp σ).range := by
  rw [← rangeMapOfEpi_comp_rangeRestrict a b σ p h, range_comp,
    (range_eq_top _).mpr a.rangeRestrict_surjective, Algebra.map_top]

/-- Descent in two stages agrees with descent along the composite epimorphism, as when
a boundary comparison is followed by projection onto a direct summand. -/
theorem rangeMapOfEpi_comp {D : Type*} [Semiring D] [Algebra R D] {Z : C}
    (c : D →ₐ[R] CategoryTheory.End Z) (τ : B →ₐ[R] D) (q : Y ⟶ Z) [Epi q]
    (k : ∀ y, (b y).asHom ≫ q = q ≫ (c (τ y)).asHom) :
    (b.rangeMapOfEpi c τ q k).comp (a.rangeMapOfEpi b σ p h) =
      a.rangeMapOfEpi c (τ.comp σ) (p ≫ q) (fun x ↦ by
        simp only [Category.assoc, comp_apply, reassoc_of% (h x), k]) := by
  apply AlgHom.ext
  exact a.rangeRestrict_surjective.forall.mpr fun x ↦ by simp

end AlgHom
