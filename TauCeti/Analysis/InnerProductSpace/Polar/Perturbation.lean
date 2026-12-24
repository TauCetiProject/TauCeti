/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Polar.Finite
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Sylvester.Basic

import TauCeti.Analysis.InnerProductSpace.PartialIsometry
import TauCeti.Analysis.InnerProductSpace.SingularValues.Least

/-!
# Perturbation of the polar factor between spaces of equal dimension

Let `A, B : E →ₗ[𝕜] F` be injective maps between finite-dimensional inner product spaces of the
same dimension `n`, with canonical polar factors `U_A`, `U_B` and smallest singular values
`σₙ(A) = A.singularValues (n - 1)` and `σₙ(B)`. For every unitarily invariant seminorm `N`,

`N(U_A - U_B) ≤ 2 / (σₙ(A) + σₙ(B)) · N(A - B)`.

This is R.-C. Li's perturbation bound for the unitary polar factor. For two isometric
equivalences both smallest singular values are `1`, and the bound becomes the equality
`N(U_A - U_B) = N(A - B)`, so the constant cannot be improved.

## The Sylvester equation

Write `|A| = √(A† A)` and `|B†| = √(B B†)`, so that `A = U_A |A|` and `B = |B†| U_B`. Since
`A† U_A = |A|` and `U_B B† = |B†|`, the difference `Y = U_A - U_B` satisfies

`|B†| Y + Y |A| = (A - B) - U_B (A - B)† U_A`.

The right side has seminorm at most `2 N(A - B)`, because `U_B (A - B)† U_A` has the singular
values of `A - B`. The eigenvalues of `-|A|` lie in `[-σ₁(A), -σₙ(A)]` and those of `|B†|` in
`[σₙ(B), ∞)`, so the interval/exterior Sylvester bound
`TauCeti.UnitarilyInvariantSeminorm.mul_map_le_map_sylvester_apply_of_pointIntervalExteriorGap_swap`
gives `(σₙ(A) + σₙ(B)) N(Y) ≤ 2 N(A - B)`.

When only `A` is known, Weyl's inequality `σₙ(B) ≥ σₙ(A) - ‖A - B‖`
(`LinearMap.abs_singularValues_sub_singularValues_le`) turns this into the one-sided bound
`N(U_A - U_B) ≤ 2 / (2 σₙ(A) - ‖A - B‖) · N(A - B)` for `‖A - B‖ < 2 σₙ(A)`.

## Main statements

* `TauCeti.UnitarilyInvariantSeminorm.mul_map_polarFactor_sub_le_of_finrank_eq`:
  `(σₙ(A) + σₙ(B)) N(U_A - U_B) ≤ 2 N(A - B)`.
* `TauCeti.UnitarilyInvariantSeminorm.map_polarFactor_sub_le_of_finrank_eq`:
  `N(U_A - U_B) ≤ 2 / (σₙ(A) + σₙ(B)) · N(A - B)`.
* `TauCeti.UnitarilyInvariantSeminorm.map_polarFactor_sub_eq_of_linearIsometryEquiv`: the bound
  is an equality at isometric equivalences.
* `TauCeti.UnitarilyInvariantSeminorm.map_polarFactor_sub_le_of_opNorm_sub_lt`: the one-sided
  form.

## References

* R.-C. Li, *New perturbation bounds for the unitary polar factor*, SIAM J. Matrix Anal. Appl.
  **16** (1995), 327–332; Technical Report UCB/CSD-94-852, University of California, Berkeley,
  1994, Lemma 1, Theorem 1 (15) and Remarks 1 and 2 (20).
-/

public section

open Module LinearMap

namespace TauCeti.UnitarilyInvariantSeminorm

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The Sylvester equation of two polar factors:
`|B†| (U_A - U_B) + (U_A - U_B) |A| = (A - B) - U_B (A - B)† U_A`. -/
private theorem operatorAbs_adjoint_comp_polarFactor_sub_sub (A B : E →ₗ[𝕜] F) :
    (adjoint B).operatorAbs ∘ₗ (A.polarFactor - B.polarFactor) -
        (A.polarFactor - B.polarFactor) ∘ₗ (-A.operatorAbs) =
      A - B - B.polarFactor ∘ₗ adjoint (A - B) ∘ₗ A.polarFactor := by
  ext x
  have h₁ : B.polarFactor (adjoint B (A.polarFactor x)) =
      (adjoint B).operatorAbs (A.polarFactor x) := by
    simpa only [polarFactor_adjoint, adjoint_adjoint] using
      (adjoint B).adjoint_polarFactor_apply_apply (A.polarFactor x)
  have h₂ : adjoint A (A.polarFactor x) = A.operatorAbs x := by
    simpa only [polarFactor_adjoint, adjoint_adjoint, comp_apply] using
      (LinearMap.congr_fun (adjoint A).operatorAbs_adjoint x).symm
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, map_sub, map_neg,
    h₁, h₂, polarFactor_operatorAbs_apply, operatorAbs_adjoint_apply_polarFactor_apply]
  abel

/-- **Li's perturbation bound for the polar factor, product form.** Let `A` and `B` be injective
maps between finite-dimensional inner product spaces of the same dimension `n`. For every
unitarily invariant seminorm `N`, `(σₙ(A) + σₙ(B)) N(U_A - U_B) ≤ 2 N(A - B)`, where `σₙ` is the
smallest singular value and `U_A`, `U_B` are the canonical polar factors. -/
theorem mul_map_polarFactor_sub_le_of_finrank_eq (N : UnitarilyInvariantSeminorm 𝕜 E F)
    {A B : E →ₗ[𝕜] F} (hA : Function.Injective A) (hB : Function.Injective B)
    (h : finrank 𝕜 E = finrank 𝕜 F) :
    (A.singularValues (finrank 𝕜 E - 1) + B.singularValues (finrank 𝕜 E - 1)) *
      N (A.polarFactor - B.polarFactor) ≤ 2 * N (A - B) := by
  obtain ⟨U, hU⟩ := A.exists_linearIsometryEquiv_eq_polarFactor hA h
  obtain ⟨V, hV⟩ := B.exists_linearIsometryEquiv_eq_polarFactor hB h
  -- The Sylvester equation `P Y - Y Q = C` with `P = |B†|`, `Q = -|A|` and `Y = U_A - U_B`.
  let P : F →L[𝕜] F := toContinuousLinearMap (adjoint B).operatorAbs
  let Q : E →L[𝕜] E := toContinuousLinearMap (-A.operatorAbs)
  have hP : (P : F →ₗ[𝕜] F).IsSymmetric := by
    simpa [P] using (adjoint B).isSymmetric_operatorAbs
  have hQ : (Q : E →ₗ[𝕜] E).IsSymmetric := by
    simpa [Q] using A.isSymmetric_operatorAbs.neg
  -- The eigenvalues of `Q` lie in `[-σ₁(A), -σₙ(A)]` and those of `P` in `[σₙ(B), ∞)`.
  have hgap : End.PointIntervalExteriorGap (Q : E →ₗ[𝕜] E) ⊤ (P : F →ₗ[𝕜] F) ⊤
      (-A.singularValues 0) (-A.singularValues (finrank 𝕜 E - 1))
      (A.singularValues (finrank 𝕜 E - 1) + B.singularValues (finrank 𝕜 E - 1)) := by
    refine ⟨End.pointSpectrumIn_iff.mpr fun x _ hx μ hμ ↦ ?_,
      End.pointSpectrumIn_iff.mpr fun y _ hy μ hμ ↦ ?_⟩
    · have hμ' : A.operatorAbs x = ((-μ : ℝ) : 𝕜) • x := by
        rw [RCLike.ofReal_neg, neg_smul, ← hμ]
        simp [Q]
      -- Every eigenvalue of `|A|` is a singular value of `A`.
      obtain ⟨i, hi⟩ := A.exists_singularValues_eq_of_hasEigenvalue_operatorAbs
        (End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr hμ', hx⟩)
      have h₁ := A.minimalStretch_le_singularValues i.isLt
      rw [minimalStretch_def] at h₁
      have h₂ := A.singularValues_antitone (Nat.zero_le i)
      exact ⟨by linarith, by linarith⟩
    · -- Every eigenvalue of `|B†|` is a singular value of `B†`, hence of `B`.
      obtain ⟨i, hi⟩ := (adjoint B).exists_singularValues_eq_of_hasEigenvalue_operatorAbs
        (End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr hμ, hy⟩)
      have h₁ := (adjoint B).singularValues_antitone (show (i : ℕ) ≤ finrank 𝕜 E - 1 by omega)
      rw [singularValues_adjoint] at h₁ hi
      simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and, not_lt]
      intro
      linarith
  have key := N.mul_map_le_map_sylvester_apply_of_pointIntervalExteriorGap_swap hP hQ hgap
    (toContinuousLinearMap (A.polarFactor - B.polarFactor))
  rw [ContinuousLinearMap.sylvester_apply, ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp] at key
  simp only [coe_toContinuousLinearMap, P, Q] at key
  rw [operatorAbs_adjoint_comp_polarFactor_sub_sub] at key
  -- The correction term `U_B (A - B)† U_A` has the singular values of `A - B`.
  have hcorr : N (B.polarFactor ∘ₗ adjoint (A - B) ∘ₗ A.polarFactor) = N (A - B) := by
    refine N.map_eq_of_singularValues_eq ?_
    rw [← hU, ← hV, singularValues_linearIsometryEquiv_comp,
      singularValues_comp_linearIsometryEquiv, singularValues_adjoint]
  linarith [map_sub_le_add N (A - B) (B.polarFactor ∘ₗ adjoint (A - B) ∘ₗ A.polarFactor)]

/-- **Li's perturbation bound for the polar factor.** Let `A` and `B` be injective maps between
finite-dimensional inner product spaces of the same dimension `n`. For every unitarily invariant
seminorm `N`, `N(U_A - U_B) ≤ 2 / (σₙ(A) + σₙ(B)) · N(A - B)`, where `σₙ` is the smallest singular
value and `U_A`, `U_B` are the canonical polar factors. -/
theorem map_polarFactor_sub_le_of_finrank_eq (N : UnitarilyInvariantSeminorm 𝕜 E F)
    {A B : E →ₗ[𝕜] F} (hA : Function.Injective A) (hB : Function.Injective B)
    (h : finrank 𝕜 E = finrank 𝕜 F) :
    N (A.polarFactor - B.polarFactor) ≤
      2 / (A.singularValues (finrank 𝕜 E - 1) + B.singularValues (finrank 𝕜 E - 1)) *
        N (A - B) := by
  rcases Nat.eq_zero_or_pos (finrank 𝕜 E) with hE | hE
  · -- On the zero space every map vanishes.
    have : Subsingleton E := finrank_zero_iff.mp hE
    rw [Subsingleton.elim (A.polarFactor - B.polarFactor) 0, map_zero]
    exact mul_nonneg (div_nonneg zero_le_two (add_nonneg (A.singularValues_nonneg _)
      (B.singularValues_nonneg _))) (apply_nonneg N _)
  · have : Nontrivial E := Module.nontrivial_of_finrank_pos hE
    have hpos {C : E →ₗ[𝕜] F} (hC : Function.Injective C) :
        0 < C.singularValues (finrank 𝕜 E - 1) := by
      rw [← minimalStretch_def]
      exact C.minimalStretch_pos_iff.2 hC
    rw [div_mul_eq_mul_div, le_div_iff₀ (add_pos (hpos hA) (hpos hB)), mul_comm]
    exact N.mul_map_polarFactor_sub_le_of_finrank_eq hA hB h

/-- **Li's bound is attained.** At two linear isometric equivalences `U` and `V` the bound
`TauCeti.UnitarilyInvariantSeminorm.map_polarFactor_sub_le_of_finrank_eq` is an equality: each is
its own polar factor and, in positive dimension, both smallest singular values are `1`. -/
theorem map_polarFactor_sub_eq_of_linearIsometryEquiv (N : UnitarilyInvariantSeminorm 𝕜 E F)
    (U V : E ≃ₗᵢ[𝕜] F) :
    N ((U : E →ₗ[𝕜] F).polarFactor - (V : E →ₗ[𝕜] F).polarFactor) =
      2 / ((U : E →ₗ[𝕜] F).singularValues (finrank 𝕜 E - 1) +
        (V : E →ₗ[𝕜] F).singularValues (finrank 𝕜 E - 1)) * N ((U : E →ₗ[𝕜] F) - V) := by
  -- The coercion of an isometric equivalence is, by definition, its underlying isometry's map.
  have hW (W : E ≃ₗᵢ[𝕜] F) : (W : E →ₗ[𝕜] F) = W.toLinearIsometry.toLinearMap := rfl
  rw [hW, hW, polarFactor_linearIsometry, polarFactor_linearIsometry]
  rcases Nat.eq_zero_or_pos (finrank 𝕜 E) with hE | hE
  · -- On the zero space every map vanishes.
    have : Subsingleton E := finrank_zero_iff.mp hE
    simp [Subsingleton.elim (U.toLinearIsometry.toLinearMap - V.toLinearIsometry.toLinearMap) 0]
  · rw [LinearIsometry.singularValues_toLinearMap, LinearIsometry.singularValues_toLinearMap,
      ite_eq_left (by omega)]
    norm_num

/-- **Li's one-sided perturbation bound for the polar factor.** Let `A` and `B` be maps between
finite-dimensional inner product spaces of the same dimension `n`, with `B` injective and
`‖A - B‖ < 2 σₙ(A)` in operator norm. For every unitarily invariant seminorm `N`,
`N(U_A - U_B) ≤ 2 / (2 σₙ(A) - ‖A - B‖) · N(A - B)`. -/
theorem map_polarFactor_sub_le_of_opNorm_sub_lt (N : UnitarilyInvariantSeminorm 𝕜 E F)
    {A B : E →ₗ[𝕜] F} (hB : Function.Injective B)
    (h : finrank 𝕜 E = finrank 𝕜 F)
    (hAB : ‖toContinuousLinearMap (A - B)‖ < 2 * A.singularValues (finrank 𝕜 E - 1)) :
    N (A.polarFactor - B.polarFactor) ≤
      2 / (2 * A.singularValues (finrank 𝕜 E - 1) - ‖toContinuousLinearMap (A - B)‖) *
        N (A - B) := by
  -- The norm hypothesis forces `σₙ(A) > 0`, so `A` is injective.
  have hA : Function.Injective A :=
    A.injective_iff_forall_lt_finrank_singularValues_pos.mpr fun i hi ↦
      (by linarith [norm_nonneg (toContinuousLinearMap (A - B))] :
        0 < A.singularValues (finrank 𝕜 E - 1)).trans_le
        (A.singularValues_antitone (by omega))
  have hWeyl := (abs_le.mp (A.abs_singularValues_sub_singularValues_le B
    (finrank 𝕜 E - 1))).2
  refine (N.map_polarFactor_sub_le_of_finrank_eq hA hB h).trans
    (mul_le_mul_of_nonneg_right ?_ (apply_nonneg N _))
  exact div_le_div_of_nonneg_left zero_le_two (by linarith) (by linarith)

end TauCeti.UnitarilyInvariantSeminorm
