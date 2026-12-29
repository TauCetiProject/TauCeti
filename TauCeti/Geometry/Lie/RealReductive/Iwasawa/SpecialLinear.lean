/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.Iwasawa.Positive
public import TauCeti.Geometry.Lie.RealReductive.SpecialLinear

/-!
# Iwasawa data of `SL(n, ℝ)`

Let `θ g = (gᵀ)⁻¹` be the Cartan involution of `SL(n, ℝ)`, with `n = r + 1`, and let `𝔞` be the
space of the trace-zero diagonal matrices. The restricted roots `e_i - e_j` with `i < j` form a
positive system, the one on which the element `diag(r, r - 2, …, -r)` of `𝔞` is positive. For the
Iwasawa data it gives, `K = SO(n)`, and the closed positive chamber consists of the trace-zero
diagonal matrices with entries `a₁ ≥ ⋯ ≥ aₙ`. This holds for any Lie group structure on the
topological group `SL(n, ℝ)`.

## Main definitions

* `TauCeti.Lie.realSpecialLinearRegularElt`: the element `diag(r, r - 2, …, -r)` of `𝔞`.
* `TauCeti.Lie.IwasawaData.specialLinear`: the Iwasawa data of `SL(r + 1, ℝ)`.

## Main results

* `TauCeti.Lie.IwasawaData.specialLinear_cartan`: the Cartan involution is `θ`.
* `TauCeti.Lie.IwasawaData.specialLinear_𝔞`: `𝔞` is `realSpecialLinearDiagonal`.
* `TauCeti.Lie.IwasawaData.mem_K_specialLinear_iff`: `K = SO(r + 1)`.
* `TauCeti.Lie.IwasawaData.mem_chamber_specialLinear_iff`: the closed positive chamber.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4.
-/

public noncomputable section

open Matrix Module
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace TauCeti.Lie

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HE : Type*} [TopologicalSpace HE] (I : ModelWithCorners ℝ E HE) (r : ℕ)
  [ChartedSpace HE (SpecialLinearGroup (Fin (r + 1)) ℝ)]
  [LieGroup I ∞ (SpecialLinearGroup (Fin (r + 1)) ℝ)]

/-- The element of `𝔞` with diagonal entries `r, r - 2, …, -r`. -/
def realSpecialLinearRegularElt : realSpecialLinearDiagonal I r :=
  (realSpecialLinearDiagonalEquiv I r).symm ⟨⟨diagonal fun i ↦ (r : ℝ) - 2 * (i : ℕ), by
    have h := congrArg (Nat.cast (R := ℝ)) (Finset.sum_range_id_mul_two (r + 1))
    rw [LieAlgebra.SpecialLinear.mem_sl_iff, trace_diagonal, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ (i : ℝ))]
    push_cast at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith⟩, (mem_specialLinearDiagonal_iff r ℝ _).2 (isDiag_diagonal _)⟩

/-- The value of `e_i - e_j` at `realSpecialLinearRegularElt` is `2 (j - i)`. -/
theorem specialLinearRestrictedRoot_realSpecialLinearRegularElt (i j : Fin (r + 1)) :
    specialLinearRestrictedRoot r ℝ i j
        (realSpecialLinearDiagonalEquiv I r (realSpecialLinearRegularElt I r)) =
      2 * ((j : ℕ) - (i : ℕ) : ℝ) := by
  rw [realSpecialLinearRegularElt, LinearEquiv.apply_symm_apply, specialLinearRestrictedRoot_apply]
  refine (congrArg₂ (· - ·) (diagonal_apply_eq _ i) (diagonal_apply_eq _ j)).trans ?_
  ring

/-- No restricted root vanishes at `realSpecialLinearRegularElt`. -/
theorem apply_realSpecialLinearRegularElt_ne_zero :
    ∀ μ ∈ (realSpecialLinearDiagonal I r).restrictedRoots,
      μ (realSpecialLinearRegularElt I r) ≠ 0 := by
  intro μ hμ
  obtain ⟨i, j, hij, rfl⟩ := mem_restrictedRoots_realSpecialLinearDiagonal_iff.1 hμ
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    specialLinearRestrictedRoot_realSpecialLinearRegularElt]
  refine mul_ne_zero two_ne_zero (sub_ne_zero.2 fun h ↦ hij ?_)
  exact Fin.ext (Nat.cast_injective h).symm

/-- The Iwasawa data of `SL(r + 1, ℝ)` with `𝔞` the diagonal matrices and with positive restricted
roots `e_i - e_j`, `i < j`. -/
def IwasawaData.specialLinear : IwasawaData I (SpecialLinearGroup (Fin (r + 1)) ℝ) :=
  (CartanInvolution.specialLinear I (r + 1)).positiveIwasawaData
    (CartanInvolution.isMaximalAbelianInP_realSpecialLinearDiagonal I r)
    (apply_realSpecialLinearRegularElt_ne_zero I r)

/-- The Cartan involution of `IwasawaData.specialLinear` is `g ↦ (gᵀ)⁻¹`. -/
@[simp]
theorem IwasawaData.specialLinear_cartan :
    (IwasawaData.specialLinear I r).cartan = CartanInvolution.specialLinear I (r + 1) :=
  CartanInvolution.positiveIwasawaData_cartan ..

/-- The subspace `𝔞` of `IwasawaData.specialLinear` is the space of the trace-zero diagonal
matrices. -/
@[simp]
theorem IwasawaData.specialLinear_𝔞 :
    (IwasawaData.specialLinear I r).𝔞 = realSpecialLinearDiagonal I r :=
  CartanInvolution.positiveIwasawaData_𝔞 ..

variable {I r}

/-- `K = SO(r + 1)`. -/
theorem IwasawaData.mem_K_specialLinear_iff {g : SpecialLinearGroup (Fin (r + 1)) ℝ} :
    g ∈ (IwasawaData.specialLinear I r).K ↔
      (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) ∈ orthogonalGroup (Fin (r + 1)) ℝ := by
  rw [IwasawaData.specialLinear, CartanInvolution.positiveIwasawaData_K,
    CartanInvolution.mem_fixedSubgroup_specialLinear_iff]

/-- **The closed positive chamber** consists of the trace-zero diagonal matrices with entries in
decreasing order. -/
theorem IwasawaData.mem_chamber_specialLinear_iff
    {X : LeftInvariantDerivation I (SpecialLinearGroup (Fin (r + 1)) ℝ)} :
    X ∈ (IwasawaData.specialLinear I r).chamber ↔
      (realSpecialLinearLieEquiv I (Fin (r + 1)) X :
        Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).IsDiag ∧
      Antitone (realSpecialLinearLieEquiv I (Fin (r + 1)) X :
        Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).diag := by
  refine (CartanInvolution.mem_positiveIwasawaData_chamber _ _ _).trans ⟨?_, ?_⟩
  · rintro ⟨hX, h⟩
    refine ⟨mem_realSpecialLinearDiagonal_iff.1 hX, fun i j hij ↦ ?_⟩
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    have h' := h _ (mem_restrictedRoots_realSpecialLinearDiagonal_iff.2 ⟨i, j, hij.ne, rfl⟩) (by
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        specialLinearRestrictedRoot_realSpecialLinearRegularElt]
      exact mul_pos two_pos (sub_pos.2 (Nat.cast_lt.2 hij)))
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, specialLinearRestrictedRoot_apply,
      coe_realSpecialLinearDiagonalEquiv] at h'
    exact sub_nonneg.1 h'
  · rintro ⟨hX, h⟩
    refine ⟨mem_realSpecialLinearDiagonal_iff.2 hX, fun μ hμ hpos ↦ ?_⟩
    obtain ⟨i, j, -, rfl⟩ := mem_restrictedRoots_realSpecialLinearDiagonal_iff.1 hμ
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      specialLinearRestrictedRoot_realSpecialLinearRegularElt] at hpos
    have hij : i < j := Nat.cast_lt.1 (sub_pos.1 (pos_of_mul_pos_right hpos two_pos.le))
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, specialLinearRestrictedRoot_apply,
      coe_realSpecialLinearDiagonalEquiv]
    exact sub_nonneg.2 (h hij.le)

end TauCeti.Lie
