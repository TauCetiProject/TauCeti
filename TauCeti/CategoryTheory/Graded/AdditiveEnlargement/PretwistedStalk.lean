/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Graded.AdditiveEnlargement.Filtration
import TauCeti.Algebra.DirectSum.Submodule

/-!
# Pretwisted stalks and triangularity

A pretwisted stalk (pretwisted module) is a multiplicity family with a degree-one endomorphism.
We formalize condition (TM1) of Koenig–Külshammer–Ovsienko, *Quasi-hereditary algebras,
exact Borel subalgebras, A-infinity-categories and boxes*, §5.2, arXiv:1305.2315.
The Maurer–Cartan equation (TM2) is separate. Only a graded linear quiver is needed here.

A twist is triangular if its tensor components are spanned by terms with filtration-lowering
coefficients for one common filtration. This says there exists a suitable presentation.
An arbitrary presentation may contain cancelling terms that do not lower the filtration.
When the original morphism modules are projective, this is equivalent
to vanishing after restriction to each step and projection modulo the preceding step.
Thus the test that the induced twists on successive quotients vanish is independent of
presentations, as in Lemma 5.2 of the same paper.
-/

public section

open scoped TensorProduct

namespace TauCeti.GradedLinearQuiver

universe u v w z

noncomputable section

variable {R : Type w} [CommRing R] {C : Type u} [GradedLinearQuiver.{u, v, w} R C]

open AdditiveEnlargement

/-- A pretwisted stalk on a graded linear quiver, also called a pretwisted module.
The twist has degree one in the unsuspended convention. -/
@[ext]
structure PretwistedStalk (R : Type w) [CommRing R] (C : Type u)
    [GradedLinearQuiver.{u, v, w} R C] where
  /-- The underlying family of multiplicities. -/
  obj : AdditiveEnlargement.{u, w, z} R C
  /-- The twisting endomorphism. -/
  twist : homModule (R := R) obj obj
  /-- The twist is homogeneous of degree one. -/
  twist_mem_piece_one : twist ∈ (grading (R := R) obj obj).piece 1

namespace PretwistedStalk

variable (P : PretwistedStalk.{u, v, w, z} R C)

/-- Triangularity witnessed by a specified filtration. -/
def IsTriangularWith {N : ℕ} (F : Filtration P.obj N) : Prop :=
  ∀ i j, projection P.obj P.obj i j P.twist ∈ F.loweringComponent i j

/-- Condition (TM1). The filtration is a witness, not part of the stalk. -/
def IsTriangular : Prop :=
  ∃ (N : ℕ) (F : Filtration P.obj N), P.IsTriangularWith F

/-- A fixed filtration works precisely when every twist component lowers it. -/
theorem isTriangularWith_iff {N : ℕ} (F : Filtration P.obj N) :
    P.IsTriangularWith F ↔ ∀ i j, projection P.obj P.obj i j P.twist ∈
      F.loweringComponent i j := Iff.rfl

/-- Triangularity admits a common finite filtration on all multiplicities. -/
theorem isTriangular_iff :
    P.IsTriangular ↔ ∃ (N : ℕ) (F : Filtration P.obj N), P.IsTriangularWith F := Iff.rfl

/-- Triangularity for a fixed filtration can equivalently be tested on a single span of
included elementary tensors. This gives a common presentation for all filtration steps. -/
theorem isTriangularWith_iff_mem_span {N : ℕ} (F : Filtration P.obj N) :
    P.IsTriangularWith F ↔ P.twist ∈ Submodule.span R
      {t | ∃ (i j : C) (f : P.obj.obj i →ₗ[R] P.obj.obj j), f ∈ F.lowering i j ∧
        ∃ a : homModule (R := R) i j, inclusion P.obj P.obj i j (f ⊗ₜ[R] a) = t} := by
  classical
  calc
    _ ↔ P.twist ∈ DirectSum.piSubmodule (M := Component P.obj P.obj)
        (fun p ↦ F.loweringComponent p.1 p.2) := by
      rw [P.isTriangularWith_iff, DirectSum.mem_piSubmodule_iff]
      simp only [projection_eq_component, Prod.forall, DirectSum.apply_eq_component R]
    _ ↔ _ := by
      rw [DirectSum.piSubmodule_eq_iSup_map_lof]
      simp only [inclusion_eq_lof]
      apply Iff.of_eq
      congr 1
      refine le_antisymm (iSup_le ?_) (Submodule.span_le.mpr ?_)
      · rintro ⟨i, j⟩
        refine Submodule.map_le_iff_le_comap.mpr (F.loweringComponent_le_iff.mpr ?_)
        intro f hf a
        exact Submodule.subset_span ⟨i, j, f, hf, a, rfl⟩
      · rintro _ ⟨i, j, f, hf, a, rfl⟩
        exact Submodule.mem_iSup_of_mem (i, j)
          (Submodule.mem_map_of_mem (F.tmul_mem_loweringComponent hf a))

/-- For projective Hom-modules, (TM1) for a given filtration says precisely that every
component, restricted to any step, vanishes modulo the preceding step. -/
theorem isTriangularWith_iff_evalMod_eq_zero
    [∀ i j : C, Module.Projective R (homModule (R := R) i j)] {N : ℕ} (F : Filtration P.obj N) :
    P.IsTriangularWith F ↔ ∀ i j p, ∀ x ∈ F.step (p + 1) i,
      F.evalMod i j p x (projection P.obj P.obj i j P.twist) = 0 := by
  simp only [P.isTriangularWith_iff, F.mem_loweringComponent_iff]

/-- With projective Hom-modules a stalk is triangular exactly when a common filtration
makes all twist components vanish after evaluation modulo the preceding step. -/
theorem isTriangular_iff_exists_evalMod_eq_zero
    [∀ i j : C, Module.Projective R (homModule (R := R) i j)] :
    P.IsTriangular ↔ ∃ (N : ℕ) (F : Filtration P.obj N),
      ∀ i j p, ∀ x ∈ F.step (p + 1) i,
        F.evalMod i j p x (projection P.obj P.obj i j P.twist) = 0 := by
  simp only [P.isTriangular_iff, P.isTriangularWith_iff_evalMod_eq_zero]

/-- Equip any multiplicity family with the zero twist. -/
def ofObj (X : AdditiveEnlargement.{u, w, z} R C) : PretwistedStalk.{u, v, w, z} R C where
  obj := X
  twist := 0
  twist_mem_piece_one := Submodule.zero_mem _

@[simp]
theorem ofObj_obj (X : AdditiveEnlargement.{u, w, z} R C) :
    (ofObj X).obj = X := (rfl)

@[simp]
theorem ofObj_twist (X : AdditiveEnlargement.{u, w, z} R C) :
    (ofObj X).twist = 0 := (rfl)

/-- The zero twist lowers every filtration. -/
@[simp]
theorem isTriangularWith_ofObj (X : AdditiveEnlargement.{u, w, z} R C) {N : ℕ}
    (F : Filtration (ofObj X).obj N) : (ofObj X).IsTriangularWith F := by
  rw [isTriangularWith_iff]
  intro i j
  rw [ofObj_twist, map_zero]
  exact Submodule.zero_mem _

/-- Every untwisted family is triangular. -/
@[simp]
theorem isTriangular_ofObj (X : AdditiveEnlargement.{u, w, z} R C) :
    (ofObj X).IsTriangular :=
  (isTriangular_iff _).mpr ⟨1, Filtration.oneStep _, isTriangularWith_ofObj X _⟩

end PretwistedStalk

end

end TauCeti.GradedLinearQuiver
