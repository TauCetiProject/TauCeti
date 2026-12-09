/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.One

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Gluing the two triangles of a simplicial square

The square `Δ[1] ⊗ Δ[1]` is the pushout of its two nondegenerate triangles along their
common diagonal. Consequently a square in any simplicial set is specified by two
2-simplices with the same long edge. This construction allows two chosen homotopies
to be assembled into one coherent square.

The triangulation and its side formulas are those of `SSet.prodStdSimplex₁.ι`, built
from Joël Riou's enumeration of the nondegenerate simplices of a prism in Mathlib. The two
triangles cover the square by Mathlib's `SSet.prodStdSimplex₁.filtration_last`, and the
pushout is obtained from Joël Riou's theorem `SSet.Subcomplex.BicartSq.isPushout` that a
bicartesian square of subcomplexes is a pushout.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.prodStdSimplex₁

/-- The upper triangle consists of chains whose first coordinate is at most the second. -/
lemma mem_range_ι_zero_iff {n : ℕ} (x : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋n⦌) :
    x ∈ (Subcomplex.range (ι (p := 1) 0)).obj _ ↔ ∀ i, x.1 i ≤ x.2 i := by
  rw [mem_range_ι_iff]
  refine forall_congr' fun i ↦ ?_
  generalize x.1 i = a
  generalize x.2 i = b
  fin_cases a <;> fin_cases b <;> decide

/-- The lower triangle consists of chains whose second coordinate is at most the first. -/
lemma mem_range_ι_one_iff {n : ℕ} (x : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋n⦌) :
    x ∈ (Subcomplex.range (ι (p := 1) 1)).obj _ ↔ ∀ i, x.2 i ≤ x.1 i := by
  rw [mem_range_ι_iff]
  refine forall_congr' fun i ↦ ?_
  generalize x.1 i = a
  generalize x.2 i = b
  fin_cases a <;> fin_cases b <;> decide

/-- The intersection of the two triangles is their common diagonal. -/
lemma range_ι_zero_inf_range_ι_one :
    Subcomplex.range (ι.{u} (p := 1) 0) ⊓ Subcomplex.range (ι 1) =
      Subcomplex.range (stdSimplex.δ 1 ≫ ι 0) := by
  rw [δ_one_ι_zero_eq_lift]
  ext n x
  obtain ⟨⟨n⟩⟩ := n
  simp only [Subfunctor.min_obj, Set.mem_inter_iff, mem_range_ι_zero_iff,
    mem_range_ι_one_iff]
  rw [Subfunctor.range_obj, Set.mem_range]
  constructor
  · rintro ⟨h₀, h₁⟩
    have h : x.1 = x.2 := stdSimplex.ext _ _ fun i ↦ le_antisymm (h₀ i) (h₁ i)
    exact ⟨x.1, Prod.ext rfl h⟩
  · rintro ⟨y, rfl⟩
    exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- The two nondegenerate triangles cover the square. -/
lemma range_ι_zero_sup_range_ι_one :
    Subcomplex.range (ι.{u} (p := 1) 0) ⊔ Subcomplex.range (ι 1) = ⊤ := by
  refine le_antisymm le_top ?_
  rw [← filtration_last.{u} 1, filtration, iSup_le_iff]
  rintro ⟨i, -⟩
  rw [← yonedaEquiv_ι, ← Subcomplex.range_eq_ofSimplex]
  fin_cases i
  exacts [le_sup_left, le_sup_right]

/-- The square is the pushout of its two triangles along the diagonal. -/
theorem isPushout_square :
    IsPushout (stdSimplex.δ (1 : Fin 3)) (stdSimplex.δ (1 : Fin 3))
      (ι.{u} (p := 1) 0) (ι 1) := by
  let sq : Subcomplex.BicartSq
      (Subcomplex.range (stdSimplex.δ 1 ≫ ι.{u} (p := 1) 0))
      (Subcomplex.range (ι 0)) (Subcomplex.range (ι 1)) ⊤ :=
    { sup_eq := range_ι_zero_sup_range_ι_one
      inf_eq := range_ι_zero_inf_range_ι_one }
  have : Mono (stdSimplex.δ 1 ≫ ι.{u} (p := 1) 0) := by
    rw [δ_one_ι_zero_eq_lift]
    exact mono_of_mono_fac (lift_fst (𝟙 _) (𝟙 _))
  apply sq.isPushout.of_iso'
    (asIso (Subcomplex.toRange (stdSimplex.δ 1 ≫ ι 0)))
    (asIso (Subcomplex.toRange (ι 0)))
    (asIso (Subcomplex.toRange (ι 1)))
    (Subcomplex.topIso _).symm
  · apply (cancel_mono (Subcomplex.range (ι (p := 1) 0)).ι).1
    simp
  · apply (cancel_mono (Subcomplex.range (ι (p := 1) 1)).ι).1
    simpa using δ_one_ι_zero
  · apply (cancel_mono (Subcomplex.ι (⊤ : (Δ[1] ⊗ Δ[1] : SSet.{u}).Subcomplex))).1
    simp
  · apply (cancel_mono (Subcomplex.ι (⊤ : (Δ[1] ⊗ Δ[1] : SSet.{u}).Subcomplex))).1
    simp

variable {X : SSet.{u}}

/-- Glue two triangles with the same long edge to form a square. The first triangle has
vertices `(0,0), (0,1), (1,1)` and the second `(0,0), (1,0), (1,1)`. -/
noncomputable def squareDesc (a b : Δ[2] ⟶ X)
    (h : stdSimplex.δ 1 ≫ a = stdSimplex.δ 1 ≫ b) : Δ[1] ⊗ Δ[1] ⟶ X :=
  isPushout_square.desc a b h

/-- Restricting the glued square to its upper triangle recovers the first input. -/
@[reassoc (attr := simp)]
lemma ι_zero_squareDesc (a b : Δ[2] ⟶ X)
    (h : stdSimplex.δ 1 ≫ a = stdSimplex.δ 1 ≫ b) :
    ι 0 ≫ squareDesc a b h = a :=
  isPushout_square.inl_desc a b h

/-- Restricting the glued square to its lower triangle recovers the second input. -/
@[reassoc (attr := simp)]
lemma ι_one_squareDesc (a b : Δ[2] ⟶ X)
    (h : stdSimplex.δ 1 ≫ a = stdSimplex.δ 1 ≫ b) :
    ι 1 ≫ squareDesc a b h = b :=
  isPushout_square.inr_desc a b h

/-- A map from the square is determined by its restrictions to the two triangles. -/
@[ext]
lemma square_hom_ext {a b : Δ[1] ⊗ Δ[1] ⟶ X}
    (h₀ : ι 0 ≫ a = ι 0 ≫ b) (h₁ : ι 1 ≫ a = ι 1 ≫ b) : a = b :=
  isPushout_square.hom_ext h₀ h₁

/-- A square lands in a subcomplex exactly when both of its triangles do. -/
lemma range_le_iff (a : Δ[1] ⊗ Δ[1] ⟶ X) (B : X.Subcomplex) :
    Subcomplex.range a ≤ B ↔
      Subcomplex.range (ι 0 ≫ a) ≤ B ∧ Subcomplex.range (ι 1 ≫ a) ≤ B := by
  rw [Subcomplex.range_comp, Subcomplex.range_comp, Subcomplex.image_le_iff,
    Subcomplex.image_le_iff, ← sup_le_iff, range_ι_zero_sup_range_ι_one, ← Subcomplex.image_le_iff,
    Subcomplex.image_top]

/-- Gluing the restrictions of a square gives back the square. -/
@[simp]
lemma squareDesc_ι (a : Δ[1] ⊗ Δ[1] ⟶ X) :
    squareDesc (ι 0 ≫ a) (ι 1 ≫ a) (by rw [δ_one_ι_zero_assoc]) = a := by
  ext <;> simp

/-- Gluing triangles commutes with postcomposition. -/
@[reassoc]
lemma squareDesc_comp {Y : SSet.{u}} (a b : Δ[2] ⟶ X)
    (h : stdSimplex.δ 1 ≫ a = stdSimplex.δ 1 ≫ b) (f : X ⟶ Y) :
    squareDesc a b h ≫ f = squareDesc (a ≫ f) (b ≫ f) (by simp [← Category.assoc, h]) := by
  ext <;> simp

end SSet.prodStdSimplex₁
