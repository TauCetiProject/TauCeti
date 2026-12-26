/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Inertia.Index
public import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Leray.Reduction
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Parity of the Leray signature

For a triple of real Lagrangians, the signature of the reduced Leray form has the same
parity as the inertia index, even if no two of the Lagrangians are transverse.
The dimension lost under reduction counts the pairwise intersections, with a correction
of twice the dimension of the common intersection.
-/

public section

open LinearMap Submodule Module

/-- The sum of the pairwise intersections counts the common intersection three times. -/
theorem Submodule.finrank_lerayRadical_add_two_mul_finrank_inf {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] (A B C : Submodule K V)
    [FiniteDimensional K ↥(A ⊓ B)] [FiniteDimensional K ↥(B ⊓ C)]
    [FiniteDimensional K ↥(C ⊓ A)] :
    finrank K (lerayRadical A B C) + 2 * finrank K ↥(A ⊓ B ⊓ C) =
      finrank K ↥(A ⊓ B) + finrank K ↥(B ⊓ C) + finrank K ↥(C ⊓ A) := by
  have h : (A ⊓ B ⊔ B ⊓ C) ⊓ (C ⊓ A) = A ⊓ B ⊓ C := by
    refine le_antisymm ?_ (le_inf (inf_le_left.trans le_sup_left)
      (le_inf inf_le_right (inf_le_left.trans inf_le_left)))
    exact le_inf (le_inf (inf_le_right.trans inf_le_right)
      (inf_le_left.trans (sup_le inf_le_right inf_le_left))) (inf_le_right.trans inf_le_left)
  have h₁ := finrank_sup_add_finrank_inf_eq (A ⊓ B) (B ⊓ C)
  have h₂ := finrank_sup_add_finrank_inf_eq (A ⊓ B ⊔ B ⊓ C) (C ⊓ A)
  rw [inf_assoc, ← inf_assoc B, inf_idem, ← inf_assoc] at h₁
  rw [h] at h₂
  rw [lerayRadical_def]
  omega

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  (σ : SymplecticForm V) {A B C : Submodule ℝ V}

/-- The two indices of the reduced Leray form account for precisely the dimensions
of the middle Lagrangian remaining after reduction by the Leray radical. -/
theorem sigPos_add_sigNeg_lerayForm_add_finrank (hA : σ.orthogonal A = A)
    (hB : σ.orthogonal B = B) (hC : σ.orthogonal C = C) :
    let Q := σ.toBilinForm.lerayForm σ.isRefl σ.nondegenerate hA hB.ge hC
    sigPos Q + sigNeg Q + finrank ℝ (lerayRadical A B C) = finrank ℝ B := by
  dsimp only
  have hq := BilinForm.nondegenerate_polarBilin_lerayForm σ.isAlt σ.nondegenerate hA hB hC
  rw [QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _
    (QuadraticMap.nondegenerate_polar_iff.mp hq)]
  have dim := finrank_symplecticNormal_add_two_mul_finrank
    (ker_eq_bot.mp σ.nondegenerate.ker_eq_bot) (finrank_self ℝ)
    (lerayRadical_le_orthogonalBilin hA.ge hB.ge hC.ge)
  -- Each reduced pair spans the normal space directly, so all three dimensions agree.
  have ac := finrank_add_eq_of_isCompl
    (BilinForm.isCompl_symplecticNormalSubmodule_lerayRadical σ.nondegenerate hA hB.ge hC)
  have ab := finrank_add_eq_of_isCompl
    (BilinForm.isCompl_symplecticNormalSubmodule_lerayRadical σ.nondegenerate hA hC.ge hB)
  have bc := finrank_add_eq_of_isCompl
    (BilinForm.isCompl_symplecticNormalSubmodule_lerayRadical σ.nondegenerate hB hA.ge hC)
  rw [lerayRadical_swap] at ab
  rw [lerayRadical_swap, lerayRadical_rotate] at bc
  have half := σ.finrank_add_finrank_orthogonal B
  rw [hB] at half
  omega

/-- The inertia index agrees modulo two with the Leray signature for arbitrary
Lagrangian triples, including those with nontrivial common intersection. -/
theorem inertiaIndex_modEq_signature_lerayForm (hA : σ.orthogonal A = A)
    (hB : σ.orthogonal B = B) (hC : σ.orthogonal C = C) :
    let Q := σ.toBilinForm.lerayForm σ.isRefl σ.nondegenerate hA hB.ge hC
    σ.inertiaIndex A B C ≡ (sigPos Q : ℤ) - sigNeg Q [ZMOD 2] := by
  have lag {L} (h : σ.orthogonal L = L) : σ.IsLagrangian L :=
    isLagrangian_iff.mpr ⟨isIsotropic_iff_le.mpr h.ge, isCoisotropic_iff_le.mpr h.le⟩
  have hn := (lag hB).two_mul_finrank
  refine (σ.inertiaIndex_modEq hn.symm (lag hA) (lag hB) (lag hC)).trans ?_
  have hs := σ.sigPos_add_sigNeg_lerayForm_add_finrank hA hB hC
  have hr := finrank_lerayRadical_add_two_mul_finrank_inf A B C
  dsimp only at hs
  rw [Int.modEq_iff_dvd]
  omega

end TauCeti.SymplecticForm
