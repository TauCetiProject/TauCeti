/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.Iwasawa.CartanDecomposition
public import TauCeti.Geometry.Lie.RealReductive.Iwasawa.Positive
public import TauCeti.Geometry.Lie.RealReductive.SpecialLinear
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Equiv
import TauCeti.Algebra.Lie.SpecialLinear.RestrictedRoot.Basic

/-!
# The decomposition `G = K A K` of `SL(n, ℝ)` is the singular value decomposition

Let `θ g = (gᵀ)⁻¹` be the Cartan involution of `SL(n, ℝ)`, with `n = r + 1`, and let `𝔞` be the
space of the trace-zero diagonal matrices. For the positive system of the restricted roots
`e_i - e_j` with `i < j`, the closed positive chamber consists of the trace-zero diagonal matrices
with entries `a₁ ≥ ⋯ ≥ aₙ`. So `G = K exp(𝔞₊) K` is the singular value decomposition
`g = k₁ diag(e^{a₁}, …, e^{aₙ}) k₂` with `k₁, k₂ ∈ SO(n)`, and the chamber fixes the order of the
singular values.

The description of the chamber holds for any Lie group structure on the topological group
`SL(n, ℝ)`.

## Main results

* `TauCeti.Examples.SingularValue.mem_chamber_iff`: the closed positive chamber.
* `TauCeti.Examples.SingularValue.exists_eq_mul_diagonal_exp_mul`: the singular value decomposition.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VII, §3.
-/

public noncomputable section

open Matrix Module TauCeti.Lie
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace TauCeti.Examples.SingularValue

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HE : Type*} [TopologicalSpace HE] (I : ModelWithCorners ℝ E HE) (r : ℕ)
  [ChartedSpace HE (SpecialLinearGroup (Fin (r + 1)) ℝ)]
  [LieGroup I ∞ (SpecialLinearGroup (Fin (r + 1)) ℝ)]

/-- The space `𝔞` of the trace-zero diagonal matrices, in the Lie algebra of `SL(r + 1, ℝ)`. -/
abbrev diagonalSubspace :
    Submodule ℝ (LeftInvariantDerivation I (SpecialLinearGroup (Fin (r + 1)) ℝ)) :=
  (specialLinearDiagonal r ℝ).comap
    (realSpecialLinearLieEquiv I (Fin (r + 1))).toLinearEquiv.toLinearMap

/-- `𝔞` is the space of the trace-zero diagonal matrices. -/
def diagonalSubspaceEquiv : diagonalSubspace I r ≃ₗ[ℝ] specialLinearDiagonal r ℝ :=
  (realSpecialLinearLieEquiv I (Fin (r + 1))).toLinearEquiv.ofSubmodule' _

theorem coe_diagonalSubspaceEquiv (X : diagonalSubspace I r) :
    (diagonalSubspaceEquiv I r X : LieAlgebra.SpecialLinear.sl (Fin (r + 1)) ℝ) =
      realSpecialLinearLieEquiv I (Fin (r + 1)) X := (rfl)

variable {I r}

/-- **The restricted roots of `SL(r + 1, ℝ)`** are the functionals `e_i - e_j` with `i ≠ j`. -/
theorem mem_restrictedRoots_iff {μ : Dual ℝ (diagonalSubspace I r)} :
    μ ∈ (diagonalSubspace I r).restrictedRoots ↔ ∃ i j, i ≠ j ∧
      μ = specialLinearRestrictedRoot r ℝ i j ∘ₗ (diagonalSubspaceEquiv I r).toLinearMap := by
  obtain ⟨ν, rfl⟩ : ∃ ν, μ = ν ∘ₗ (diagonalSubspaceEquiv I r).toLinearMap :=
    ⟨μ ∘ₗ (diagonalSubspaceEquiv I r).symm.toLinearMap, by ext X; simp⟩
  rw [Submodule.comp_mem_restrictedRoots_iff (coe_diagonalSubspaceEquiv I r),
    mem_restrictedRoots_specialLinearDiagonal_iff]
  exact exists₂_congr fun i j ↦ and_congr_right fun _ ↦
    (LinearMap.cancel_right (diagonalSubspaceEquiv I r).surjective).symm

variable (I r)

/-- The element of `𝔞` with diagonal entries `r, r - 2, …, -r`. -/
def regularElt : diagonalSubspace I r :=
  (diagonalSubspaceEquiv I r).symm ⟨⟨diagonal fun i ↦ (r : ℝ) - 2 * (i : ℕ), by
    have h := congrArg (Nat.cast (R := ℝ)) (Finset.sum_range_id_mul_two (r + 1))
    rw [LieAlgebra.SpecialLinear.mem_sl_iff, trace_diagonal, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ (i : ℝ))]
    push_cast at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith⟩, (mem_specialLinearDiagonal_iff r ℝ _).2 (isDiag_diagonal _)⟩

/-- The value of `e_i - e_j` at `regularElt` is `2 (j - i)`. -/
theorem specialLinearRestrictedRoot_regularElt (i j : Fin (r + 1)) :
    specialLinearRestrictedRoot r ℝ i j (diagonalSubspaceEquiv I r (regularElt I r)) =
      2 * ((j : ℕ) - (i : ℕ) : ℝ) := by
  rw [regularElt, LinearEquiv.apply_symm_apply, specialLinearRestrictedRoot_apply]
  refine (congrArg₂ (· - ·) (diagonal_apply_eq _ i) (diagonal_apply_eq _ j)).trans ?_
  ring

/-- No restricted root vanishes at `regularElt`. -/
theorem apply_regularElt_ne_zero :
    ∀ μ ∈ (diagonalSubspace I r).restrictedRoots, μ (regularElt I r) ≠ 0 := by
  intro μ hμ
  obtain ⟨i, j, hij, rfl⟩ := mem_restrictedRoots_iff.1 hμ
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, specialLinearRestrictedRoot_regularElt]
  refine mul_ne_zero two_ne_zero (sub_ne_zero.2 fun h ↦ hij ?_)
  exact Fin.ext (Nat.cast_injective h).symm

/-- The Iwasawa data of `SL(r + 1, ℝ)` with `𝔞` the diagonal matrices and with positive restricted
roots `e_i - e_j`, `i < j`. -/
def iwasawaData : IwasawaData I (SpecialLinearGroup (Fin (r + 1)) ℝ) :=
  (CartanInvolution.specialLinear I (r + 1)).positiveIwasawaData
    (CartanInvolution.isMaximalAbelianInP_comap_specialLinearDiagonal I r)
    (apply_regularElt_ne_zero I r)

variable {I r}

/-- `K = SO(r + 1)`. -/
theorem mem_K_iff {g : SpecialLinearGroup (Fin (r + 1)) ℝ} :
    g ∈ (iwasawaData I r).K ↔
      (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) ∈ orthogonalGroup (Fin (r + 1)) ℝ := by
  rw [iwasawaData, CartanInvolution.positiveIwasawaData_K,
    CartanInvolution.mem_fixedSubgroup_specialLinear_iff]

/-- **The closed positive chamber** consists of the trace-zero diagonal matrices with entries in
decreasing order. -/
theorem mem_chamber_iff {X : LeftInvariantDerivation I (SpecialLinearGroup (Fin (r + 1)) ℝ)} :
    X ∈ (iwasawaData I r).chamber ↔
      (realSpecialLinearLieEquiv I (Fin (r + 1)) X :
        Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).IsDiag ∧
      Antitone (realSpecialLinearLieEquiv I (Fin (r + 1)) X :
        Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).diag := by
  refine (CartanInvolution.mem_positiveIwasawaData_chamber _ _ _).trans ⟨?_, ?_⟩
  · rintro ⟨hX, h⟩
    refine ⟨(mem_specialLinearDiagonal_iff r ℝ _).1 hX, fun i j hij ↦ ?_⟩
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    have h' := h _ (mem_restrictedRoots_iff.2 ⟨i, j, hij.ne, rfl⟩) (by
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, specialLinearRestrictedRoot_regularElt]
      exact mul_pos two_pos (sub_pos.2 (Nat.cast_lt.2 hij)))
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, specialLinearRestrictedRoot_apply,
      coe_diagonalSubspaceEquiv] at h'
    exact sub_nonneg.1 h'
  · rintro ⟨hX, h⟩
    refine ⟨(mem_specialLinearDiagonal_iff r ℝ _).2 hX, fun μ hμ hpos ↦ ?_⟩
    obtain ⟨i, j, -, rfl⟩ := mem_restrictedRoots_iff.1 hμ
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      specialLinearRestrictedRoot_regularElt] at hpos
    have hij : i < j := Nat.cast_lt.1 (sub_pos.1 (pos_of_mul_pos_right hpos two_pos.le))
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, specialLinearRestrictedRoot_apply,
      coe_diagonalSubspaceEquiv]
    exact sub_nonneg.2 (h hij.le)

/-- **The singular value decomposition from `G = K A K`**: every `g ∈ SL(r + 1, ℝ)` is
`k₁ diag(e^{a₁}, …, e^{aₙ}) k₂` with `k₁, k₂ ∈ SO(r + 1)` and `a₁ ≥ ⋯ ≥ aₙ`. -/
theorem exists_eq_mul_diagonal_exp_mul (g : SpecialLinearGroup (Fin (r + 1)) ℝ) :
    ∃ k₁ k₂ : SpecialLinearGroup (Fin (r + 1)) ℝ, ∃ a : Fin (r + 1) → ℝ,
      (k₁ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) ∈ orthogonalGroup (Fin (r + 1)) ℝ ∧
      (k₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) ∈ orthogonalGroup (Fin (r + 1)) ℝ ∧
      Antitone a ∧ (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) =
        k₁ * diagonal (fun i ↦ Real.exp (a i)) * k₂ := by
  obtain ⟨k₁, hk₁, X, hX, k₂, hk₂, rfl⟩ :=
    (iwasawaData 𝓘(ℝ, SpecialLinearGroup.Model (Fin (r + 1)) ℝ) r).kakDecomposition g
  obtain ⟨hdiag, hanti⟩ := mem_chamber_iff.1 hX
  refine ⟨k₁, k₂, _, mem_K_iff.1 hk₁, mem_K_iff.1 hk₂, hanti, ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    ← exp_realSpecialLinearLieEquiv]
  congr 2
  conv_lhs => rw [← hdiag.diagonal_diag]
  refine (Matrix.exp_diagonal _).trans (congrArg diagonal (funext fun i ↦ ?_))
  rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]

end TauCeti.Examples.SingularValue
