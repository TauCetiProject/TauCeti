/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.KyFan
public import TauCeti.Analysis.InnerProductSpace.Polar.Finite
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic

import TauCeti.Analysis.InnerProductSpace.EigenvalueInequalities.Lidskii.SingularValues
import TauCeti.Analysis.InnerProductSpace.FanDominance
import TauCeti.Analysis.InnerProductSpace.Polar.Isometry
import TauCeti.Analysis.InnerProductSpace.SingularValues.Symmetric

/-!
# The Fan–Hoffman theorem

An isometric extension `W` of the polar factor of `A` minimizes `N(A - Q)` over isometric
embeddings `Q`, and `-W` maximizes it, simultaneously for all unitarily invariant seminorms
`N`. This extends the square matrix result of K. Fan and A. J. Hoffman, *Some metric
inequalities in the space of matrices*, Proc. Amer. Math. Soc. **6** (1955), 111–116,
Theorem 1, p. 112, to rectangular maps and seminorms.

Factoring `A ± W = W (|A| ± 1)` gives the singular values `|σᵢ(A) ± 1|` up to order.
The lower bound follows from singular-value perturbation and the upper bound from equality
in the Ky Fan triangle inequality for `A + W`. Fan dominance transfers both bounds to `N`.
-/

public section

open Module (finrank)

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

namespace LinearMap

/-- The adjoint of an isometric extension of the polar factor recovers the modulus. -/
theorem adjoint_comp_of_eqOn_polarFactor (A : E →ₗ[𝕜] F) (W : E →ₗᵢ[𝕜] F)
    (hW : Set.EqOn W A.polarFactor A.kerᗮ) :
    W.toLinearMap.adjoint ∘ₗ A = A.operatorAbs := by
  have hw := (A.comp_operatorAbs_eq_iff_eqOn_polarFactor W.toLinearMap).mpr hW
  conv_lhs => rw [← hw]
  rw [← comp_assoc, LinearIsometry.adjoint_comp_self', id_comp]

/-- Subtracting an extension of the polar factor shifts the modulus by `-1` before composition. -/
theorem sub_eq_comp_of_eqOn_polarFactor (A W : E →ₗ[𝕜] F)
    (hW : Set.EqOn W A.polarFactor A.kerᗮ) :
    A - W = W ∘ₗ (A.operatorAbs - 1) := by
  rw [comp_sub, (A.comp_operatorAbs_eq_iff_eqOn_polarFactor W).mpr hW]
  rfl

/-- Adding an extension of the polar factor shifts the modulus by `1` before composition. -/
theorem add_eq_comp_of_eqOn_polarFactor (A W : E →ₗ[𝕜] F)
    (hW : Set.EqOn W A.polarFactor A.kerᗮ) :
    A + W = W ∘ₗ (A.operatorAbs + 1) := by
  rw [comp_add, (A.comp_operatorAbs_eq_iff_eqOn_polarFactor W).mpr hW]
  rfl

/-- The singular values of `A - W` are the decreasing rearrangement of `|σᵢ(A) - 1|`
over the source dimension, followed by zeros. -/
theorem exists_perm_singularValues_sub_of_eqOn_polarFactor (A : E →ₗ[𝕜] F)
    (W : E →ₗᵢ[𝕜] F) (hW : Set.EqOn W A.polarFactor A.kerᗮ) :
    ∃ π : Equiv.Perm ℕ, ∀ i, (A - W.toLinearMap).singularValues i =
      |A.singularValues (π i) - W.toLinearMap.singularValues (π i)| := by
  rw [A.sub_eq_comp_of_eqOn_polarFactor W.toLinearMap hW, singularValues_linearIsometry_comp]
  have h := A.isPositive_operatorAbs.isSymmetric
  have hs := h.sub IsSymmetric.one
  have he := hs.eigenvalues_eq_of_eigenbasis rfl (h.eigenvectorBasis rfl).toBasis
    (μ := fun i ↦ h.eigenvalues rfl i - 1)
    (fun _ _ hij ↦ sub_le_sub (h.eigenvalues_antitone rfl hij) le_rfl) fun j ↦ by
      simp [h.apply_eigenvectorBasis, sub_smul]
  obtain ⟨π, hπ⟩ := hs.exists_perm_singularValues_eq_abs_eigenvalues rfl
  -- Preserve the zero tail so the permutation applies to the full singular-value sequence.
  refine ⟨π.extendDomain Fin.equivSubtype, fun i ↦ ?_⟩
  by_cases hi : i < finrank 𝕜 E
  · rw [π.extendDomain_apply_subtype Fin.equivSubtype hi]
    let j : Fin (finrank 𝕜 E) := ⟨i, hi⟩
    change (A.operatorAbs - 1).singularValues j =
      |A.singularValues (π j) - W.toLinearMap.singularValues (π j)|
    rw [hπ, he, W.singularValues_toLinearMap, ite_eq_left (π j).isLt]
    simp [A.isPositive_operatorAbs.eigenvalues_eq_singularValues, A.singularValues_operatorAbs]
  · rw [π.extendDomain_apply_not_subtype Fin.equivSubtype hi,
      singularValues_of_finrank_le _ (not_lt.mp hi), A.singularValues_of_finrank_le (not_lt.mp hi),
      W.singularValues_toLinearMap, ite_eq_right hi, sub_zero, abs_zero]

/-- Adding an isometric extension of the polar factor increases each singular value within
the source dimension by one, preserving their order. -/
theorem singularValues_add_of_eqOn_polarFactor (A : E →ₗ[𝕜] F) (W : E →ₗᵢ[𝕜] F)
    (hW : Set.EqOn W A.polarFactor A.kerᗮ) (i : ℕ) :
    (A + W.toLinearMap).singularValues i =
      if i < finrank 𝕜 E then A.singularValues i + 1 else 0 := by
  split_ifs with hi
  · rw [A.add_eq_comp_of_eqOn_polarFactor W.toLinearMap hW, singularValues_linearIsometry_comp]
    have h := A.isPositive_operatorAbs.isSymmetric
    have hp := A.isPositive_operatorAbs.add isPositive_one
    have he := hp.isSymmetric.eigenvalues_eq_of_eigenbasis rfl (h.eigenvectorBasis rfl).toBasis
      ((h.eigenvalues_antitone rfl).add_const 1) fun j ↦ by
        simp [h.apply_eigenvectorBasis, add_smul]
    simpa [hp.eigenvalues_eq_singularValues, A.isPositive_operatorAbs.eigenvalues_eq_singularValues,
      A.singularValues_operatorAbs] using congrFun he ⟨i, hi⟩
  · exact singularValues_of_finrank_le _ (not_lt.mp hi)

/-- An isometric extension of the polar factor minimizes every Ky Fan distance to `A`. -/
theorem kyFanSum_sub_le_kyFanSum_sub_of_eqOn_polarFactor (A : E →ₗ[𝕜] F)
    (W Q : E →ₗᵢ[𝕜] F) (hW : Set.EqOn W A.polarFactor A.kerᗮ) (k : ℕ) :
    (A - W.toLinearMap).kyFanSum k ≤ (A - Q.toLinearMap).kyFanSum k := by
  obtain ⟨π, hπ⟩ := A.exists_perm_singularValues_sub_of_eqOn_polarFactor W hW
  refine kyFanSum_le_kyFanSum_sub_of_singularValues_eq π (fun i ↦ ?_) k
  rw [hπ, W.singularValues_toLinearMap, Q.singularValues_toLinearMap]

/-- Equality in the Ky Fan triangle inequality for `A` and a polar extension `W`, with
the contribution of `W` written using any isometry `Q`. -/
theorem kyFanSum_add_of_eqOn_polarFactor (A : E →ₗ[𝕜] F) (W Q : E →ₗᵢ[𝕜] F)
    (hW : Set.EqOn W A.polarFactor A.kerᗮ) (k : ℕ) :
    (A + W.toLinearMap).kyFanSum k = A.kyFanSum k + Q.toLinearMap.kyFanSum k := by
  rw [kyFanSum_def, kyFanSum_def, kyFanSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [A.singularValues_add_of_eqOn_polarFactor W hW, Q.singularValues_toLinearMap]
  split_ifs with hi
  · rfl
  · rw [A.singularValues_of_finrank_le (not_lt.mp hi), add_zero]

/-- The negative of an isometric polar extension maximizes every Ky Fan distance to `A`. -/
theorem kyFanSum_sub_le_kyFanSum_add_of_eqOn_polarFactor (A : E →ₗ[𝕜] F)
    (W Q : E →ₗᵢ[𝕜] F) (hW : Set.EqOn W A.polarFactor A.kerᗮ) (k : ℕ) :
    (A - Q.toLinearMap).kyFanSum k ≤ (A + W.toLinearMap).kyFanSum k := by
  rw [A.kyFanSum_add_of_eqOn_polarFactor W Q hW, sub_eq_add_neg]
  simpa only [kyFanSum_neg] using A.kyFanSum_add_le (-Q.toLinearMap) k

end LinearMap

namespace TauCeti.UnitarilyInvariantSeminorm

/-- **Fan–Hoffman theorem.** In every unitarily invariant seminorm, an isometric extension
of the polar factor is a nearest isometry to `A`, and its negative is a farthest one. -/
theorem map_sub_le_map_sub_of_eqOn_polarFactor (N : UnitarilyInvariantSeminorm 𝕜 E F)
    (A : E →ₗ[𝕜] F) (W Q : E →ₗᵢ[𝕜] F)
    (hW : ∀ x ∈ (LinearMap.ker A)ᗮ, W x = A.polarFactor x) :
    N (A - W.toLinearMap) ≤ N (A - Q.toLinearMap) ∧
      N (A - Q.toLinearMap) ≤ N (A + W.toLinearMap) := by
  have he : Set.EqOn W A.polarFactor A.kerᗮ := fun _ ↦ hW _
  exact ⟨N.map_le_of_kyFanSum_le (A.kyFanSum_sub_le_kyFanSum_sub_of_eqOn_polarFactor W Q he),
    N.map_le_of_kyFanSum_le (A.kyFanSum_sub_le_kyFanSum_add_of_eqOn_polarFactor W Q he)⟩

/-- For injective `A`, the polar factor itself and its negative attain the two bounds. -/
theorem map_sub_polarFactor_le_of_injective (N : UnitarilyInvariantSeminorm 𝕜 E F)
    (A : E →ₗ[𝕜] F) (hA : Function.Injective A) (Q : E →ₗᵢ[𝕜] F) :
    N (A - A.polarFactor) ≤ N (A - Q.toLinearMap) ∧
      N (A - Q.toLinearMap) ≤ N (A + A.polarFactor) := by
  simpa only [A.polarIsometry_toLinearMap hA] using
    N.map_sub_le_map_sub_of_eqOn_polarFactor A (A.polarIsometry hA) Q
      (fun x _ ↦ congrFun (A.coe_polarIsometry hA) x)

omit [FiniteDimensional 𝕜 F] in
/-- If the target has sufficient dimension, one pair of opposite isometries attains both
Fan–Hoffman bounds simultaneously for all unitarily invariant seminorms. -/
theorem exists_linearIsometry_map_sub_le_map_sub (A : E →ₗ[𝕜] F)
    (hdim : finrank 𝕜 E ≤ finrank 𝕜 F) :
    ∃ W : E →ₗᵢ[𝕜] F, ∀ Q : E →ₗᵢ[𝕜] F, ∀ N : UnitarilyInvariantSeminorm 𝕜 E F,
      N (A - W.toLinearMap) ≤ N (A - Q.toLinearMap) ∧
        N (A - Q.toLinearMap) ≤ N (A + W.toLinearMap) := by
  rcases subsingleton_or_nontrivial E with h | h
  · refine ⟨⟨0, fun x ↦ by simp [Subsingleton.elim x 0]⟩, fun Q N ↦ ?_⟩
    simp [Subsingleton.elim Q.toLinearMap 0]
  have : FiniteDimensional 𝕜 F := Module.finite_of_finrank_pos
    ((Module.finrank_pos_iff.mpr h).trans_le hdim)
  obtain ⟨W, hW⟩ := A.exists_linearIsometry_eqOn_polarFactor hdim
  exact ⟨W, fun Q N ↦ N.map_sub_le_map_sub_of_eqOn_polarFactor A W Q fun _ hx ↦ hW hx⟩

end TauCeti.UnitarilyInvariantSeminorm
