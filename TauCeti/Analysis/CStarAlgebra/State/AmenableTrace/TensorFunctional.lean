/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.State.AmenableTrace.Basic
public import TauCeti.Analysis.CStarAlgebra.Matrix.Trace.Bimodule
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Opposite
import TauCeti.Analysis.CStarAlgebra.MinTensor.CompletelyPositive

/-!
# The minimal tensor bound for amenable traces

The functional `a ⊗ bᵒᵖ ↦ τ (a * b)` associated to an amenable trace is bounded by the
minimal C⋆-norm. Given a matrix approximant `φ`, the corresponding functional
`a ⊗ bᵒᵖ ↦ tr (φ a * φ b)` is contractive by the matrix bimodule identification and
complete positivity of the tensor factors.

## References

* N. P. Brown, *Invariant means and finite representation theory of C⋆-algebras*,
  Theorem 3.1.6, implication (2) ⇒ (3).
-/

public section

open MulOpposite TauCeti
open scoped CStarAlgebra ComplexOrder TensorProduct

namespace PositiveContinuousLinearMap

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {τ : A →P[ℂ] ℂ}

private theorem norm_matrixTensorFunctional_comp_le {k : ℕ}
    (φ : A →CP CStarMatrix (Fin k) (Fin k) ℂ) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (t : A ⊗[ℂ] Aᵐᵒᵖ) :
    ‖(CStarMatrix.normalizedTrace (n := Fin k) : _ →ₚ[ℂ] ℂ).gnsTensorFunctional
        (TensorProduct.map φ.toLinearMap φ.op.toLinearMap t)‖ ≤ minTensorNorm A Aᵐᵒᵖ t := by
  have hφ₁ : ‖φ.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simpa using hφ)
  have hφ₂ : ‖φ.op.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
      simpa only [CompletelyPositiveMap.toContinuousLinearMap_apply, CompletelyPositiveMap.op_apply,
        norm_op, norm_unop, one_mul] using hφ a.unop
  calc
    _ ≤ _ := CStarMatrix.norm_normalizedTrace_gnsTensorFunctional_le _
    _ ≤ _ := minTensorNorm_map_le φ φ.op t
    _ ≤ _ := mul_le_of_le_one_left (minTensorNorm_nonneg t)
      ((mul_le_mul hφ₁ hφ₂ (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

private theorem norm_matrixTrace_mul_sub_le {k : ℕ}
    (φ : A →CP CStarMatrix (Fin k) (Fin k) ℂ) {a b : A} {δ : ℝ}
    (hmul : CStarMatrix.normalizedTwoNorm (φ (a * b) - φ a * φ b) ≤ δ)
    (hrec : ‖CStarMatrix.normalizedTrace (φ (a * b)) - τ (a * b)‖ ≤ δ) :
    ‖CStarMatrix.normalizedTrace (φ a * φ b) - τ (a * b)‖ ≤ 2 * δ := by
  let tr := CStarMatrix.normalizedTrace (n := Fin k)
  have h : ‖tr (φ a * φ b) - tr (φ (a * b))‖ ≤ δ := by
    rw [norm_sub_rev, ← map_sub]
    exact (CStarMatrix.norm_normalizedTrace_le_normalizedTwoNorm _).trans hmul
  calc
    _ = ‖(tr (φ a * φ b) - tr (φ (a * b))) + (tr (φ (a * b)) - τ (a * b))‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ δ + δ := norm_add_le_of_le h hrec
    _ = 2 * δ := (two_mul δ).symm

/-- The tensor functional `a ⊗ bᵒᵖ ↦ τ (a * b)` of an amenable trace is contractive
for the minimal C⋆-norm. The result holds for possibly nonunital algebras. -/
theorem IsAmenableTrace.norm_gnsTensorFunctional_le_minTensorNorm (hτ : τ.IsAmenableTrace)
    (t : A ⊗[ℂ] Aᵐᵒᵖ) :
    ‖(τ : A →ₚ[ℂ] ℂ).gnsTensorFunctional t‖ ≤ minTensorNorm A Aᵐᵒᵖ t := by
  classical
  obtain ⟨m, a, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq t
  -- Use one approximant for every factor and product in the finite tensor sum.
  set t := ∑ i, a i ⊗ₜ[ℂ] b i with ht
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let F := Finset.univ.image a ∪ Finset.univ.image (fun i ↦ (b i).unop) ∪
    Finset.univ.image (fun i ↦ a i * (b i).unop)
  let δ := ε / (2 * ((m : ℝ) + 1))
  have hden : 0 < 2 * ((m : ℝ) + 1) := by positivity
  have hδ : 0 < δ := div_pos hε hden
  obtain ⟨k, φ, hφ, hmul, hrec⟩ := isAmenableTrace_iff.mp hτ F δ hδ
  let L := ((CStarMatrix.normalizedTrace (n := Fin k) : _ →ₚ[ℂ] ℂ).gnsTensorFunctional) ∘ₗ
    TensorProduct.map φ.toLinearMap φ.op.toLinearMap
  let μ := (τ : A →ₚ[ℂ] ℂ).gnsTensorFunctional
  have hterm (i : Fin m) : ‖(L - μ) (a i ⊗ₜ[ℂ] b i)‖ ≤ 2 * δ := by
    have ha : a i ∈ F := by simp [F]
    have hb : (b i).unop ∈ F := by simp [F]
    have hab : a i * (b i).unop ∈ F := by simp [F]
    simp only [L, μ, LinearMap.sub_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
      PositiveLinearMap.gnsTensorFunctional_tmul]
    -- Read the underlying linear maps as applications of the completely positive maps.
    change ‖CStarMatrix.normalizedTrace (φ (a i) * (φ.op (b i)).unop) -
      τ (a i * (b i).unop)‖ ≤ 2 * δ
    rw [CompletelyPositiveMap.op_apply, unop_op]
    exact norm_matrixTrace_mul_sub_le φ (hmul _ ha _ hb).le (hrec _ hab).le
  have herr : ‖(L - μ) t‖ ≤ ε := calc
    _ ≤ ∑ i, ‖(L - μ) (a i ⊗ₜ[ℂ] b i)‖ := by
      rw [ht, map_sum]
      exact norm_sum_le _ _
    _ ≤ ∑ _ : Fin m, 2 * δ := Finset.sum_le_sum fun i _ ↦ hterm i
    _ ≤ ε := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hεδ : δ * (2 * ((m : ℝ) + 1)) = ε := div_mul_cancel₀ _ hden.ne'
      nlinarith [hδ.le]
  have hbound : ‖L t‖ ≤ minTensorNorm A Aᵐᵒᵖ t := norm_matrixTensorFunctional_comp_le φ hφ t
  calc
    ‖μ t‖ = ‖L t + -(L - μ) t‖ := by rw [LinearMap.sub_apply]; abel_nf
    _ ≤ minTensorNorm A Aᵐᵒᵖ t + ε :=
      norm_add_le_of_le hbound (by simpa only [norm_neg] using herr)

end PositiveContinuousLinearMap
