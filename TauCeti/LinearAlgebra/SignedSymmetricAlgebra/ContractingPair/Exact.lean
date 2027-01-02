/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Homology.ModuleCat.HomologyOfDEqZero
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

open CategoryTheory

variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]

variable [Invertible (2 : R)]

local notation "D" => tensorDifferential R V
local notation "A" => tensorAugmentation R V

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

private theorem tensorComplex_d_one_zero : (tensorComplex R V).d 1 0 = 0 := by
  rw [tensorComplex_d R V 0, pieceDifferential_zero, ModuleCat.ofHom_zero]

/-- The augmentation identifies the zeroth homology with the coefficient module. -/
def homologyZeroEquiv : (tensorComplex R V).homology 0 ≃ₗ[R] R :=
  (tensorComplex R V).homologyEquivOfDEqZero (by simp) (by simp) (tensorPieceZeroEquiv R V)
    (tensorComplex_d_one_zero R V) ((tensorComplex R V).shape 0 0 (by simp))

/-- The class of a zero-cycle is sent to its constant term. -/
@[simp] theorem homologyZeroEquiv_homologyπ_apply (z : (tensorComplex R V).cycles 0) :
    homologyZeroEquiv R V ((tensorComplex R V).homologyπ 0 z) =
      A (((tensorComplex R V).iCycles 0 z : tensorPiece R V 0).val) := by
  rw [homologyZeroEquiv, HomologicalComplex.homologyEquivOfDEqZero_homologyπ,
    tensorPieceZeroEquiv_apply]

/-- The inverse sends a coefficient to the class of its constant polynomial. -/
@[simp] theorem homologyZeroEquiv_symm_apply (r : R) :
    (homologyZeroEquiv R V).symm r =
      (tensorComplex R V).isoHomologyι₀.inv
        ((tensorComplex R V).pOpcycles 0 ((tensorPieceZeroEquiv R V).symm r)) := by
  let K := tensorComplex R V
  let z := (K.iCyclesIso 0 0 (by simp) (K.shape 0 0 (by simp))).inv
    ((tensorPieceZeroEquiv R V).symm r)
  have he : K.iCycles 0 z = (tensorPieceZeroEquiv R V).symm r := by
    dsimp only [z]
    rw [← ModuleCat.comp_apply, HomologicalComplex.iCyclesIso_inv_hom_id, ModuleCat.id_apply]
  have hc : (homologyZeroEquiv R V).symm r = K.homologyπ 0 z := by
    apply (homologyZeroEquiv R V).injective
    rw [LinearEquiv.apply_symm_apply, homologyZeroEquiv_homologyπ_apply,
      ← tensorPieceZeroEquiv_apply, he, LinearEquiv.apply_symm_apply]
  rw [hc, ChainComplex.homologyπ_zero_eq_iCycles_comp_pOpcycles_comp_isoHomologyι₀_inv,
    ModuleCat.comp_apply, ModuleCat.comp_apply, he]

private theorem tensorComplex_exactAt_succ_iff (n : ℕ) :
    (tensorComplex R V).ExactAt (n + 1) ↔
      LinearMap.ker (pieceDifferential R V n) ≤
        LinearMap.range (pieceDifferential R V (n + 1)) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff_ker_sub_range]
  simp only [HomologicalComplex.shortComplexFunctor'_obj_X₁,
    HomologicalComplex.shortComplexFunctor'_obj_X₂, HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g, ChainComplex.of_d, ModuleCat.hom_ofHom]

/-- Over a ℚ-algebra the polynomial pair complex is exact in every positive degree.
See `tensorDifferential_tensorHomotopy_of_cycle` for the explicit primitive. -/
theorem tensorComplex_exactAt_succ [Algebra ℚ R] (n : ℕ) :
    (tensorComplex R V).ExactAt (n + 1) := by
  rw [tensorComplex_exactAt_succ_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have hc : D x.val = 0 :=
    (pieceDifferential_apply R V n x).symm.trans (congrArg Subtype.val hx)
  have hy : tensorHomotopy R V x.val ∈ tensorPiece R V (↑(n + 2) : ℤ) := by
    convert tensorHomotopy_mem_tensorPiece R V x.property using 2
    omega
  exact ⟨⟨_, hy⟩,
    Subtype.ext (tensorDifferential_tensorHomotopy_of_cycle R V (by omega) x.property hc)⟩

end TauCeti.KoszulTate
