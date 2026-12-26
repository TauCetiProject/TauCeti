/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.ContractingPair.Polynomial

/-!
# Homology of a polynomial Koszul–Tate pair

We grade the chain complex by antifield number. Its zeroth homology is the coefficient
module whenever two is invertible. In positive degrees we use the normalized polynomial
contraction, which also requires division by the nonzero word lengths.
-/

public section

noncomputable section

namespace TauCeti.KoszulTate

open CategoryTheory SignedSym
open scoped TensorProduct

variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]

local notation "G" => grading R V
local notation "T" => SymmetricAlgebra R V ⊗[R] ExteriorAlgebra R V

private theorem nonpositive_piece {p : ℤ} {a : SignedSym G} (ha : a ∈ signedSymPiece G p)
    (hp : p ≤ 0) : (p < 0 → a = 0) ∧ algebraMap R _ (augmentation G a) = a := by
  refine homogeneous_induction G (P := fun p a ↦ p ≤ 0 →
    (p < 0 → a = 0) ∧ algebraMap R _ (augmentation G a) = a)
    (by simp) ?_ ?_ (by simp) ?_ ?_ ha hp
  · intro p x hx h
    rw [mem_grading_iff] at hx
    have hx0 : x = 0 := Prod.ext (hx.1 (by omega)) (hx.2 (by omega))
    simp [hx0]
  · intro p q a b ha hb h
    by_cases h₁ : p < 0
    · simp [(ha h₁.le).1 h₁]
    by_cases h₂ : q < 0
    · simp [(hb h₂.le).1 h₂]
    refine ⟨by omega, ?_⟩
    rw [map_mul, map_mul, (ha (by omega)).2, (hb (by omega)).2]
  · intro p x y hx hy h
    exact ⟨fun hl ↦ by rw [(hx h).1 hl, (hy h).1 hl, add_zero],
      by rw [map_add, map_add, (hx h).2, (hy h).2]⟩
  · intro p r x hx h
    refine ⟨fun hl ↦ by rw [(hx h).1 hl, smul_zero], ?_⟩
    rw [map_smul, smul_eq_mul, map_mul, (hx h).2, Algebra.smul_def]

variable [Invertible (2 : R)]

local notation "D" => tensorDifferential R V
local notation "A" => tensorAugmentation R V
local notation "E" => tensorEquiv R V

theorem tensorPiece_eq_bot_of_neg {p : ℤ} (hp : p < 0) : tensorPiece R V p = ⊥ := by
  refine eq_bot_iff.mpr fun a ha ↦ ?_
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  rw [tensorEquiv_mem_tensorPiece_iff] at ha
  rw [(nonpositive_piece R V ha hp.le).1 hp, map_zero]
  exact zero_mem _

theorem algebraMap_tensorAugmentation_of_mem {a : T} (ha : a ∈ tensorPiece R V 0) :
    algebraMap R T (A a) = a := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  rw [tensorEquiv_mem_tensorPiece_iff] at ha
  rw [tensorAugmentation_tensorEquiv, ← (tensorEquiv R V).commutes,
    (nonpositive_piece R V ha le_rfl).2]

/-- Degree zero consists precisely of coefficients. -/
def tensorPieceZeroEquiv : tensorPiece R V 0 ≃ₗ[R] R where
  toFun x := A x.val
  invFun r := ⟨algebraMap R T r, SetLike.algebraMap_mem_graded _ _⟩
  left_inv x := Subtype.ext (algebraMap_tensorAugmentation_of_mem R V x.property)
  right_inv r := (tensorAugmentation R V).commutes r
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _

@[simp] theorem tensorPieceZeroEquiv_apply (x : tensorPiece R V 0) :
    tensorPieceZeroEquiv R V x = A x.val := (rfl)

@[simp] theorem coe_tensorPieceZeroEquiv_symm_apply (r : R) :
    ((tensorPieceZeroEquiv R V).symm r).val = algebraMap R T r := (rfl)

/-- The differential from antifield number `n + 1` to `n`. -/
def pieceDifferential (n : ℕ) :
    tensorPiece R V (↑(n + 1) : ℤ) →ₗ[R] tensorPiece R V (n : ℤ) :=
  ((tensorDifferential R V).comp (tensorPiece R V _).subtype).codRestrict _ fun x ↦ by
    simpa using tensorDifferential_mem_tensorPiece R V x.property

theorem pieceDifferential_apply (n : ℕ) (x : tensorPiece R V (↑(n + 1) : ℤ)) :
    (pieceDifferential R V n x).val = D x.val := (rfl)

@[simp] theorem pieceDifferential_zero : pieceDifferential R V 0 = 0 := by
  apply LinearMap.ext
  intro x
  apply (tensorPieceZeroEquiv R V).injective
  rw [LinearMap.zero_apply, map_zero, tensorPieceZeroEquiv_apply, pieceDifferential_apply,
    tensorAugmentation_tensorDifferential]

/-- The chain complex whose degree-`n` term is the antifield-number-`n` piece of
`SymmetricAlgebra R V ⊗[R] ExteriorAlgebra R V`, with the Koszul–Tate differential. -/
abbrev tensorComplex : ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of (fun n : ℕ ↦ ModuleCat.of R (tensorPiece R V (n : ℤ)))
    (fun n ↦ ModuleCat.ofHom (pieceDifferential R V n)) (fun n ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact Subtype.ext (tensorDifferential_tensorDifferential R V x.val))

theorem tensorComplex_d (n : ℕ) :
    (tensorComplex R V).d (n + 1) n = ModuleCat.ofHom (pieceDifferential R V n) := by
  simp only [tensorComplex, ChainComplex.of_d]

/-- The augmentation identifies the zeroth homology with the coefficient module. -/
def homologyZeroEquiv : (tensorComplex R V).homology 0 ≃ₗ[R] R :=
  have h : (tensorComplex R V).d 1 0 = 0 := by
    rw [tensorComplex_d R V 0, pieceDifferential_zero]
    rfl
  ((tensorComplex R V).isoHomologyι₀ ≪≫
    ((tensorComplex R V).pOpcyclesIso 1 0 (by simp) h).symm).toLinearEquiv.trans
      (tensorPieceZeroEquiv R V)

/-- The inverse sends a coefficient to the class of its constant polynomial. -/
@[simp] theorem homologyZeroEquiv_symm_apply (r : R) :
    (homologyZeroEquiv R V).symm r =
      (tensorComplex R V).isoHomologyι₀.inv
        ((tensorComplex R V).pOpcycles 0 ((tensorPieceZeroEquiv R V).symm r)) := (rfl)

/-- The class of a zero-cycle is sent to its constant term. -/
@[simp] theorem homologyZeroEquiv_homologyπ_apply (z : (tensorComplex R V).cycles 0) :
    homologyZeroEquiv R V ((tensorComplex R V).homologyπ 0 z) =
      A (((tensorComplex R V).iCycles 0 z : tensorPiece R V 0).val) := by
  apply (homologyZeroEquiv R V).symm.injective
  rw [LinearEquiv.symm_apply_apply, homologyZeroEquiv_symm_apply,
    ← tensorPieceZeroEquiv_apply, LinearEquiv.symm_apply_apply]
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← Category.assoc,
    ← HomologicalComplex.homology_π_ι, Category.assoc,
    HomologicalComplex.isoHomologyι_hom_inv_id, Category.comp_id]

private theorem tensorComplex_exactAt_succ_iff (n : ℕ) :
    (tensorComplex R V).ExactAt (n + 1) ↔
      ∀ x, pieceDifferential R V n x = 0 → ∃ y, pieceDifferential R V (n + 1) y = x := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  simp only [HomologicalComplex.shortComplexFunctor'_obj_X₁,
    HomologicalComplex.shortComplexFunctor'_obj_X₂, HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g, ChainComplex.of_d]
  rfl

/-- Over a ℚ-algebra the polynomial pair complex is exact in every positive degree.
See `tensorDifferential_tensorHomotopy_of_cycle` for the explicit primitive. -/
theorem tensorComplex_exactAt_succ [Algebra ℚ R] (n : ℕ) :
    (tensorComplex R V).ExactAt (n + 1) := by
  rw [tensorComplex_exactAt_succ_iff]
  intro x hx
  have hc : D x.val = 0 := by
    rw [← pieceDifferential_apply R V n x, hx]
    rfl
  have hy : tensorHomotopy R V x.val ∈ tensorPiece R V (↑(n + 2) : ℤ) := by
    convert tensorHomotopy_mem_tensorPiece R V x.property using 2
    omega
  exact ⟨⟨_, hy⟩,
    Subtype.ext (tensorDifferential_tensorHomotopy_of_cycle R V (by omega) x.property hc)⟩

end TauCeti.KoszulTate
