/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.CategoryTheory.Endomorphism
public import TauCeti.CategoryTheory.Functor.RingEquivEnd
import Mathlib.RingTheory.SimpleRing.Basic

/-!
# The constructor `End.of` and the algebraic structure of `End X`

Mathlib describes the monoid, additive group and module structures on `CategoryTheory.End X`
through the projection `End.asHom`. This file records the same compatibilities for the
constructor `End.of : (X ⟶ X) → End X`: it sends `𝟙 X` to `1`, a composite `f ≫ g` to the product
`End.of g * End.of f`, and sums, differences, negatives, zero and scalar multiples to the
corresponding operations in `End X`. As `simp` lemmas they push `End.of` inside expressions built
from morphisms `X ⟶ X`, so that algebra maps out of `End X` can then be applied termwise. We also
compute the structure map of an `R`-linear category, `(algebraMap R (End X) r).asHom = r • 𝟙 X`.
When that structure map is surjective, every endomorphism is a scalar multiple of the identity
(`CategoryTheory.End.exists_smul_id_eq_of_surjective`). Over a field the structure map is then
bijective unless the object is zero (`CategoryTheory.End.bijective_algebraMap_iff`), and an
idempotent endomorphism is `0` or the identity
(`CategoryTheory.End.idempotent_eq_zero_or_id_of_surjective`).

The native precomposition action of `(End X)ᵐᵒᵖ` on `X ⟶ Y` respects the ground
scalar tower.

When a scalar multiple `r • 𝟙` of the identity is invertible, its inverse commutes with every
morphism (`CategoryTheory.Linear.comp_inv_smul_id`), and an `R`-linear functor keeps it
invertible (`CategoryTheory.Functor.isIso_smul_id_obj`), as does passing to a cokernel
(`CategoryTheory.Limits.CokernelCofork.IsColimit.isIso_smul_id_pt`). For `r` a natural number or
an integer these apply in every preadditive category, through Mathlib's `ℕ`- and `ℤ`-linear
structures.
An endomorphism with a scalar multiple equal to the identity is invertible
(`CategoryTheory.Linear.isIso_of_smul_eq_id`); in particular so is `n • 𝟙` for a natural number
`n` that is a unit of the ground semiring (`CategoryTheory.Linear.isIso_nsmul_id`). The scalars that
act on an object as isomorphisms are closed under products
(`CategoryTheory.Linear.isIso_smul_id_of_mem_closure`).

An additive linear functor induces an algebra homomorphism on endomorphisms,
`Functor.mapEndAlgHom`, which has the same underlying function as Mathlib's monoid homomorphism
`Functor.mapEnd` (`CategoryTheory.Functor.coe_mapEndAlgHom`); so, like it, it is injective,
surjective or bijective exactly when the functor is so on the object's endomorphisms (for instance,
injective when the functor is faithful). For a fully faithful functor it is an isomorphism,
`Functor.FullyFaithful.algEquivEnd`.
-/

public section

namespace CategoryTheory.End

universe w v u

section CategoryStruct

variable {C : Type u} [CategoryStruct.{v} C] {X : C}

/-- `End.of` sends the identity to `1`. -/
@[simp]
theorem of_id : End.of (𝟙 X) = 1 :=
  rfl

/-- `End.of` sends a composite to the product in the opposite order, since multiplication in
`End X` agrees with function composition. -/
@[simp]
theorem of_comp (f g : X ⟶ X) : End.of (f ≫ g) = End.of g * End.of f :=
  rfl

end CategoryStruct

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] {X : C}

/-- `End.of` sends the zero morphism to `0`. -/
@[simp]
theorem of_zero : (End.of 0 : End X) = 0 := by
  ext; simp

/-- `End.of` is additive. -/
@[simp]
theorem of_add (f g : X ⟶ X) : End.of (f + g) = End.of f + End.of g := by
  ext; simp

/-- `End.of` commutes with negation. -/
@[simp]
theorem of_neg (f : X ⟶ X) : End.of (-f) = -End.of f := by
  ext; simp

/-- `End.of` commutes with subtraction. -/
@[simp]
theorem of_sub (f g : X ⟶ X) : End.of (f - g) = End.of f - End.of g := by
  ext; simp

/-- `End.of` commutes with scalar multiplication in an `R`-linear category. -/
@[simp]
theorem of_smul {R : Type w} [Semiring R] [Linear R C] (r : R) (f : X ⟶ X) :
    End.of (r • f) = r • End.of f := by
  ext; simp

/-- The structure map `R → End X` of an `R`-linear category sends `r` to `r • 𝟙 X`. -/
@[simp]
theorem algebraMap_asHom {R : Type w} [CommSemiring R] [Linear R C] (r : R) :
    (algebraMap R (End X) r).asHom = r • 𝟙 X := by
  rw [Algebra.algebraMap_eq_smul_one, smul_asHom, one_asHom]

/-- A scalar maps to a unit precisely when it acts invertibly on the object. -/
theorem isUnit_algebraMap_iff_isIso {R : Type w} [CommSemiring R] [Linear R C] (r : R) :
    IsUnit (algebraMap R (End X) r) ↔ IsIso (r • 𝟙 X) := by
  rw [isUnit_iff_isIso, algebraMap_asHom]

/-- If the structure map `R → End X` is surjective, every endomorphism of `X` is a scalar
multiple `r • 𝟙 X` of the identity. -/
theorem exists_smul_id_eq_of_surjective {R : Type w} [CommSemiring R] [Linear R C]
    (h : Function.Surjective (algebraMap R (End X))) (f : X ⟶ X) : ∃ r : R, r • 𝟙 X = f := by
  obtain ⟨r, hr⟩ := h (End.of f)
  exact ⟨r, by rw [← algebraMap_asHom, hr]⟩

/-- Over a field, if the structure map `k → End X` is surjective, then an idempotent endomorphism
of `X` is `0` or the identity. -/
theorem idempotent_eq_zero_or_id_of_surjective {k : Type w} [Field k] [Linear k C]
    (h : Function.Surjective (algebraMap k (End X))) {p : X ⟶ X} (hp : p ≫ p = p) :
    p = 0 ∨ p = 𝟙 X := by
  obtain ⟨c, rfl⟩ := exists_smul_id_eq_of_surjective h p
  obtain rfl | hc := eq_or_ne c 0
  · exact .inl (zero_smul k _)
  · refine .inr ?_
    have h : (c * c) • 𝟙 X = c • 𝟙 X := by simpa [smul_smul] using hp
    simpa [smul_smul, hc] using congrArg (c⁻¹ • ·) h

/-- Over a field, the structure map `k → End X` is bijective exactly when it is surjective and `X`
is not a zero object. -/
theorem bijective_algebraMap_iff {k : Type w} [Field k] [Linear k C] :
    Function.Bijective (algebraMap k (End X)) ↔
      Function.Surjective (algebraMap k (End X)) ∧ ¬ Limits.IsZero X := by
  refine ⟨fun h ↦ ⟨h.2, fun hX ↦ one_ne_zero (h.1 (a₁ := 1) (a₂ := 0) ?_)⟩, fun ⟨h, hX⟩ ↦ ⟨?_, h⟩⟩
  · exact End.ext (hX.eq_of_src _ _)
  · have := TauCeti.nontrivial_end_of_not_isZero hX
    exact (algebraMap k (End X)).injective

/-- The native precomposition action on morphisms respects ground-semiring scalars. -/
instance hom_isScalarTower_opEnd {R : Type w} [Semiring R] [Linear R C] (Y : C) :
    IsScalarTower R (End X)ᵐᵒᵖ (X ⟶ Y) where
  smul_assoc r d f := by simp [End.smul_left]

end Preadditive

end CategoryTheory.End

namespace CategoryTheory

variable {C : Type*} [Category C] [Preadditive C]

/-- If all endomorphisms of `X` are scalar, every morphism from `X` to an isomorphic object is
a scalar multiple of the chosen isomorphism. -/
theorem Iso.exists_smul_hom_eq_of_surjective {R : Type*} [CommSemiring R] [Linear R C]
    {X Y : C} (i : X ≅ Y) (hX : Function.Surjective (algebraMap R (End X))) (f : X ⟶ Y) :
    ∃ r : R, r • i.hom = f := by
  obtain ⟨r, hr⟩ := End.exists_smul_id_eq_of_surjective hX (f ≫ i.inv)
  exact ⟨r, by simpa only [Linear.smul_comp, Category.id_comp, Category.assoc, i.inv_hom_id,
    Category.comp_id] using congrArg (· ≫ i.hom) hr⟩

/-- If all endomorphisms of `Y` are scalar, every morphism from an isomorphic object `X` to `Y`
is a unique scalar multiple of the chosen isomorphism: `a ↦ a • i.hom` is bijective. -/
theorem Iso.bijective_smul_hom {R : Type*} [CommSemiring R] [Linear R C] {X Y : C} (i : X ≅ Y)
    (hY : Function.Bijective (algebraMap R (End Y))) :
    Function.Bijective fun a : R ↦ a • i.hom := by
  -- `a ↦ a • 𝟙 Y ↦ i.hom ≫ a • 𝟙 Y` composes three bijections.
  convert (Linear.homCongr R i.symm (Iso.refl Y)).bijective.comp
    ((End.linearEquiv (R := R)).bijective.comp hY) using 1
  ext a
  simp [Linear.homCongr_apply, End.algebraMap_asHom]

variable {R : Type*} [Semiring R] [CategoryTheory.Linear R C]

/-- The inverse of multiplication by a scalar `r` commutes with every morphism. -/
lemma Linear.comp_inv_smul_id {X Y : C} (f : X ⟶ Y) (r : R) [IsIso (r • 𝟙 X)]
    [IsIso (r • 𝟙 Y)] : f ≫ inv (r • 𝟙 Y) = inv (r • 𝟙 X) ≫ f := by
  rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
  simp

/-- An endomorphism with a scalar multiple equal to the identity is invertible. -/
lemma Linear.isIso_of_smul_eq_id {X : C} {t : X ⟶ X} {c : R} (h : c • t = 𝟙 X) : IsIso t :=
  ⟨c • 𝟙 X, by rw [Linear.comp_smul, Category.comp_id, h],
    by rw [Linear.smul_comp, Category.id_comp, h]⟩

/-- Multiplication by a natural number `n` is invertible on every object when `n` is a unit of the
ground semiring. -/
lemma Linear.isIso_nsmul_id {X : C} {n : ℕ} (h : IsUnit (n : R)) : IsIso (n • 𝟙 X) := by
  obtain ⟨u, hu⟩ := h
  refine Linear.isIso_of_smul_eq_id (c := (↑u⁻¹ : R)) ?_
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, ← hu, Units.inv_mul, one_smul]

/-- If multiplication by each scalar in `S` is invertible on `X`, then multiplication by each
product of elements of `S` is invertible on `X`. -/
lemma Linear.isIso_smul_id_of_mem_closure {X : C} {S : Set R} (h : ∀ s ∈ S, IsIso (s • 𝟙 X))
    {r : R} (hr : r ∈ Submonoid.closure S) : IsIso (r • 𝟙 X) := by
  induction hr using Submonoid.closure_induction with
  | mem s hs => exact h s hs
  | one => rw [one_smul]; infer_instance
  | mul a b _ _ ha hb =>
    have : (a * b) • 𝟙 X = (b • 𝟙 X) ≫ (a • 𝟙 X) := by
      rw [Linear.comp_smul, Category.comp_id, smul_smul]
    rw [this]
    infer_instance

/-- If multiplication by a scalar `r` is invertible on `X`, then it is invertible on the image of
`X` under any `R`-linear functor. -/
lemma Functor.isIso_smul_id_obj {D : Type*} [Category D] [Preadditive D]
    [CategoryTheory.Linear R D] (F : C ⥤ D) [F.Linear R] (r : R) (X : C) [IsIso (r • 𝟙 X)] :
    IsIso (r • 𝟙 (F.obj X)) := by
  rw [← F.map_id, ← F.map_smul]
  infer_instance

/-- If multiplication by a scalar `r` is invertible on the source and on the target of `f`, then it
is invertible on every cokernel of `f`. -/
lemma Limits.CokernelCofork.IsColimit.isIso_smul_id_pt {X Y : C} {f : X ⟶ Y}
    {c : Limits.CokernelCofork f} (hc : Limits.IsColimit c) (r : R) [IsIso (r • 𝟙 X)]
    [IsIso (r • 𝟙 Y)] : IsIso (r • 𝟙 c.pt) := by
  -- Multiplication by `r` on the arrow `f` induces multiplication by `r` on the cokernel.
  let e := Limits.CokernelCofork.mapIsoOfIsColimit hc hc
    (Arrow.isoMk (asIso (r • 𝟙 X)) (asIso (r • 𝟙 Y)) (by simp))
  have he : e.hom = r • 𝟙 c.pt := Limits.Cofork.IsColimit.hom_ext hc (by simp [e])
  rw [← he]
  infer_instance

end CategoryTheory

namespace CategoryTheory.Functor

universe w v v' u u'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  [Preadditive C] [Preadditive D] (F : C ⥤ D) (R : Type w) [CommSemiring R]
  [CategoryTheory.Linear R C] [CategoryTheory.Linear R D] [F.Additive] [F.Linear R]

/-- An additive linear functor induces an algebra homomorphism on endomorphisms. -/
def mapEndAlgHom (X : C) : End X →ₐ[R] End (F.obj X) where
  __ := F.mapEnd X
  map_zero' := by ext; simp
  map_add' f g := by ext; simp
  commutes' r := by ext; simp

/-- The induced algebra homomorphism acts by the functor on underlying endomorphisms. -/
@[simp]
theorem mapEndAlgHom_asHom (X : C) (f : End X) :
    (F.mapEndAlgHom R X f).asHom = F.map f.asHom :=
  (rfl)

/-- The induced algebra homomorphism has the same underlying function as the monoid homomorphism
`Functor.mapEnd`. -/
theorem coe_mapEndAlgHom (X : C) : ⇑(F.mapEndAlgHom R X) = F.mapEnd X :=
  (rfl)

/-- The induced algebra homomorphism on `End X` is injective exactly when the functor is injective
on the endomorphisms of `X`, as it is for a faithful functor. -/
@[simp]
theorem mapEndAlgHom_injective_iff (X : C) :
    Function.Injective (F.mapEndAlgHom R X) ↔
      Function.Injective (F.map : (X ⟶ X) → (F.obj X ⟶ F.obj X)) := by
  rw [coe_mapEndAlgHom]
  exact F.mapEnd_injective_iff X

/-- The induced algebra homomorphism on `End X` is surjective exactly when the functor is
surjective on the endomorphisms of `X`, as it is for a full functor. -/
@[simp]
theorem mapEndAlgHom_surjective_iff (X : C) :
    Function.Surjective (F.mapEndAlgHom R X) ↔
      Function.Surjective (F.map : (X ⟶ X) → (F.obj X ⟶ F.obj X)) := by
  rw [coe_mapEndAlgHom]
  exact F.mapEnd_surjective_iff X

/-- The induced algebra homomorphism on `End X` is bijective exactly when the functor is bijective
on the endomorphisms of `X`. -/
@[simp]
theorem mapEndAlgHom_bijective_iff (X : C) :
    Function.Bijective (F.mapEndAlgHom R X) ↔
      Function.Bijective (F.map : (X ⟶ X) → (F.obj X ⟶ F.obj X)) := by
  rw [coe_mapEndAlgHom]
  exact F.mapEnd_bijective_iff X

variable {F} (hF : F.FullyFaithful)

/-- A fully faithful additive linear functor induces an isomorphism of endomorphism algebras: the
algebra version of `CategoryTheory.Functor.FullyFaithful.ringEquivEnd`. -/
noncomputable def FullyFaithful.algEquivEnd (X : C) : End X ≃ₐ[R] End (F.obj X) :=
  AlgEquiv.ofCommutes (hF.ringEquivEnd X) fun r ↦ End.ext <|
    (hF.ringEquivEnd_apply_asHom X _).trans (congrArg End.asHom ((F.mapEndAlgHom R X).commutes r))

/-- The isomorphism `FullyFaithful.algEquivEnd` acts by the functor on underlying
endomorphisms. -/
@[simp]
theorem FullyFaithful.algEquivEnd_apply_asHom (X : C) (f : End X) :
    (hF.algEquivEnd R X f).asHom = F.map f.asHom :=
  hF.ringEquivEnd_apply_asHom X f

/-- The inverse of `FullyFaithful.algEquivEnd` acts by the preimage under the functor on
underlying endomorphisms. -/
@[simp]
theorem FullyFaithful.algEquivEnd_symm_apply_asHom (X : C) (f : End (F.obj X)) :
    ((hF.algEquivEnd R X).symm f).asHom = hF.preimage f.asHom :=
  hF.ringEquivEnd_symm_apply_asHom X f

end CategoryTheory.Functor
