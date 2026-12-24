/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Analysis.InnerProductSpace.Adjoint.LeftInverse
import TauCeti.Analysis.InnerProductSpace.SubspaceCorrection.BDDC
import TauCeti.LinearAlgebra.Eigenspace.ComplementaryIdempotents

/-!
# The BDDC and FETI-DP operators have the same spectrum

Balancing domain decomposition by constraints (BDDC) and dual-primal finite element tearing and
interconnecting (FETI-DP) both work in the space `W` of interface functions that are continuous
only in the primal constraints, with the energy inner product.

* BDDC solves for the continuous functions `H`. They embed isometrically into `W` by `J`, and an
  averaging map `E : W → H` with `E J = 1` returns to them. The preconditioned operator is `E E*`,
  as in `TauCeti.spectrum_bddc_averaging_subset`.
* FETI-DP solves for multipliers that enforce continuity. The jump map `B : W → Λ` vanishes on the
  continuous functions, and the preconditioner uses a scaled jump map, the adjoint of
  `C : Λ → W`. The operator is `B B*`, the preconditioner is `C* C`, and the preconditioned operator
  is `(C* C) (B B*)`.

The two methods have corresponding primal constraints and scalings when they share `W` and
`J E + C B = 1`: a function is the sum of its average and of the correction `C B` of its jumps.
This file proves that the two preconditioned operators then have the same spectrum and the same
eigenvalue multiplicities, except possibly at the eigenvalue `1`. Hence a bound `‖E w‖ ≤ c ‖w‖`,
which bounds the condition number of BDDC by `c²`, does the same for FETI-DP.

The matrix form, in terms of Schur complements, is in
`TauCeti.Analysis.Matrix.DualPrimalSubstructuring`.

## Main results

* `TauCeti.spectrum_fetiDP_sdiff_one`: the spectra agree away from `1`.
* `TauCeti.finrank_eigenspace_fetiDP`: the multiplicities agree away from `1`.
* `TauCeti.spectrum_fetiDP_subset`: the FETI-DP spectrum lies in `[1, max 1 c²]`.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Remark 7.8.20, p. 210.
* J. Mandel, C. R. Dohrmann and R. Tezaur, *An algebraic theory for primal and dual substructuring
  methods by constraints*, Appl. Numer. Math. 54 (2005), 167–193.
* J. Li and O. B. Widlund, *FETI-DP, BDDC, and block Cholesky methods*, Internat. J. Numer. Methods
  Engrg. 66 (2006), 250–271.
-/

public section

open ContinuousLinearMap Module Module.End

namespace TauCeti

variable {𝕜 H W Λ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]
  [NormedAddCommGroup Λ] [InnerProductSpace 𝕜 Λ] [CompleteSpace Λ]
  {B : W →L[𝕜] Λ} {C : Λ →L[𝕜] W}

section Isometry

variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {E : W →L[𝕜] H} {J : H →ₗᵢ[𝕜] W}

/-- The splitting `J E + C B = 1` and its adjoint, as identities of linear maps. -/
private theorem splitting_identities (hJ : Function.LeftInverse E J)
    (h : ∀ w, J (E w) + C (B w) = w) :
    E.toLinearMap ∘ₗ J.toLinearMap = .id ∧
      J.toContinuousLinearMap.adjoint.toLinearMap ∘ₗ E.adjoint.toLinearMap = .id ∧
      J.toLinearMap ∘ₗ E.toLinearMap + C.toLinearMap ∘ₗ B.toLinearMap = .id ∧
      E.adjoint.toLinearMap ∘ₗ J.toContinuousLinearMap.adjoint.toLinearMap +
        B.adjoint.toLinearMap ∘ₗ C.adjoint.toLinearMap = .id := by
  have hEJ : E ∘L J.toContinuousLinearMap = .id 𝕜 H := ContinuousLinearMap.ext hJ
  have hsum : J.toContinuousLinearMap ∘L E + C ∘L B = .id 𝕜 W := ContinuousLinearMap.ext h
  refine ⟨LinearMap.ext hJ, ?_, LinearMap.ext h, ?_⟩
  · simpa [adjoint_comp] using congr($(congrArg adjoint hEJ).toLinearMap)
  · simpa [adjoint_comp] using congr($(congrArg adjoint hsum).toLinearMap)

/-- The preconditioned BDDC operator in the form to which the comparison of splittings applies. -/
private theorem bddc_eq_comp (E : W →L[𝕜] H) (J : H →ₗᵢ[𝕜] W) :
    (E ∘L E.adjoint).toLinearMap = (E.toLinearMap ∘ₗ E.adjoint.toLinearMap) ∘ₗ
      (J.toContinuousLinearMap.adjoint.toLinearMap ∘ₗ J.toLinearMap) := by
  have hJ : J.toContinuousLinearMap.adjoint ∘L J.toContinuousLinearMap = 1 :=
    (norm_map_iff_adjoint_comp_self _).1 J.norm_map
  ext u
  exact congr(E (E.adjoint $(DFunLike.congr_fun hJ u))).symm

/-- **BDDC and FETI-DP have the same spectrum** away from `1` (Brenner–Scott, Remark 7.8.20).
Let `J` embed the continuous functions `H` isometrically into the partially continuous functions
`W`, with averaging map `E`, and let `B : W → Λ` be a jump map with right inverse `C` such that
`J E + C B = 1`. Then the preconditioned FETI-DP operator `(C* C) (B B*)` on the multipliers and
the preconditioned BDDC operator `E E*` have the same spectrum, except possibly for `1`. -/
theorem spectrum_fetiDP_sdiff_one (hJ : Function.LeftInverse E J) (hC : Function.LeftInverse B C)
    (h : ∀ w, J (E w) + C (B w) = w) :
    spectrum 𝕜 ((C.adjoint ∘L C) ∘L (B ∘L B.adjoint)) \ {1} =
      spectrum 𝕜 (E ∘L E.adjoint) \ {1} := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := splitting_identities hJ h
  have key := LinearMap.spectrum_comp_sdiff_zero_one_of_splittings h₁ h₂ h₃ h₄
  have hΛ : (0 : 𝕜) ∉ spectrum 𝕜 ((C.adjoint ∘L C) ∘L (B ∘L B.adjoint)) :=
    spectrum.zero_notMem 𝕜 ((isUnit_adjoint_comp_self_of_leftInverse hC).mul
      (isUnit_self_comp_adjoint_of_leftInverse hC))
  have hH : (0 : 𝕜) ∉ spectrum 𝕜 (E ∘L E.adjoint) :=
    spectrum.zero_notMem 𝕜
      (isUnit_self_comp_adjoint_of_leftInverse (J := J.toContinuousLinearMap) hJ)
  rw [← bddc_eq_comp, ← spectrum_eq] at key
  rw [← Set.sdiff_singleton_eq_self hΛ, ← Set.sdiff_singleton_eq_self hH, Set.sdiff_sdiff,
    Set.sdiff_sdiff, ← Set.insert_eq, key, spectrum_eq]
  simp only [toLinearMap_comp]

/-- **BDDC and FETI-DP have the same eigenvalue multiplicities** away from `1`: in the setting of
`TauCeti.spectrum_fetiDP_sdiff_one`, the eigenspaces of the two preconditioned operators at `μ ≠ 1`
have the same dimension. -/
theorem finrank_eigenspace_fetiDP (hJ : Function.LeftInverse E J) (hC : Function.LeftInverse B C)
    (h : ∀ w, J (E w) + C (B w) = w) {μ : 𝕜} (hμ : μ ≠ 1) :
    finrank 𝕜 (eigenspace ((C.adjoint ∘L C) ∘L (B ∘L B.adjoint)).toLinearMap μ) =
      finrank 𝕜 (eigenspace (E ∘L E.adjoint).toLinearMap μ) := by
  obtain rfl | h₀ := eq_or_ne μ 0
  · -- Both operators are invertible, so their kernels vanish.
    have hΛ : Function.Injective ((C.adjoint ∘L C) ∘L (B ∘L B.adjoint)) :=
      (isUnit_iff_bijective.1 ((isUnit_adjoint_comp_self_of_leftInverse hC).mul
        (isUnit_self_comp_adjoint_of_leftInverse hC))).injective
    have hH : Function.Injective (E ∘L E.adjoint) :=
      (isUnit_iff_bijective.1 (isUnit_self_comp_adjoint_of_leftInverse
        (J := J.toContinuousLinearMap) hJ)).injective
    rw [eigenspace_zero, eigenspace_zero, LinearMap.ker_eq_bot.2 hΛ, LinearMap.ker_eq_bot.2 hH,
      finrank_bot, finrank_bot]
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := splitting_identities hJ h
    rw [bddc_eq_comp E J, toLinearMap_comp, toLinearMap_comp, toLinearMap_comp]
    exact (LinearMap.finrank_eigenspace_comp_of_splittings h₁ h₂ h₃ h₄ (.mk0 μ h₀)
      (.mk0 _ (sub_ne_zero.2 hμ.symm))).symm

private theorem spectrum_fetiDP_subset_of_leftInverse [Algebra ℝ (Λ →L[𝕜] Λ)]
    [IsScalarTower ℝ 𝕜 (Λ →L[𝕜] Λ)] (hJ : Function.LeftInverse E J)
    (hC : Function.LeftInverse B C) (h : ∀ w, J (E w) + C (B w) = w) {c : ℝ}
    (hE : ∀ w, ‖E w‖ ≤ c * ‖w‖) :
    spectrum ℝ ((C.adjoint ∘L C) ∘L (B ∘L B.adjoint)) ⊆ Set.Icc 1 (max 1 (c ^ 2)) := by
  intro x hx
  obtain rfl | hx₁ := eq_or_ne x 1
  · simp
  have hmem : (algebraMap ℝ 𝕜 x) ∈ spectrum 𝕜 (E ∘L E.adjoint) \ {1} := by
    rw [← spectrum_fetiDP_sdiff_one hJ hC h]
    exact ⟨spectrum.algebraMap_mem 𝕜 hx, by simpa using hx₁⟩
  let : Algebra ℝ (H →L[𝕜] H) := .compHom _ (algebraMap ℝ 𝕜)
  have : IsScalarTower ℝ 𝕜 (H →L[𝕜] H) := .of_algebraMap_eq fun _ ↦ rfl
  have hx' := spectrum_bddc_averaging_subset E J.toContinuousLinearMap hJ
    J.norm_toContinuousLinearMap_le hE (spectrum.of_algebraMap_mem 𝕜 hmem.1)
  exact ⟨hx'.1, hx'.2.trans (le_max_right _ _)⟩

end Isometry

/-- **The FETI-DP bound from the averaging bound.** Let `J` be a contraction, let `C` be a right
inverse of the jump map `B`, and let `J E + C B = 1`. If `‖E w‖ ≤ c * ‖w‖` for every `w`, then the
real spectrum of the preconditioned FETI-DP operator lies in `[1, max 1 c²]`. Unlike for
`TauCeti.spectrum_fetiDP_sdiff_one`, `J` need not be an isometry, `E J = 1` is not needed, and `H`
need only be a seminormed space. -/
theorem spectrum_fetiDP_subset [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]
    [Algebra ℝ (Λ →L[𝕜] Λ)] [IsScalarTower ℝ 𝕜 (Λ →L[𝕜] Λ)] {E : W →L[𝕜] H} {J : H →L[𝕜] W}
    (hJ : ‖J‖ ≤ 1) (hC : Function.LeftInverse B C) (h : ∀ w, J (E w) + C (B w) = w) {c : ℝ}
    (hE : ∀ w, ‖E w‖ ≤ c * ‖w‖) :
    spectrum ℝ ((C.adjoint ∘L C) ∘L (B ∘L B.adjoint)) ⊆ Set.Icc 1 (max 1 (c ^ 2)) := by
  -- Replace `H` by the range of the projection `J E`, on which the averaging map is a left inverse.
  let P : W →L[𝕜] W := J ∘L E
  have hP (w : W) : P (P w) = P w := by
    have hPw (w : W) : P w = w - C (B w) := eq_sub_of_add_eq (h w)
    rw [hPw (P w), hPw w, map_sub, hC, sub_self, map_zero, sub_zero]
  have : CompleteSpace P.range :=
    (ContinuousLinearMap.IsIdempotentElem.isClosed_range (p := P)
      (ContinuousLinearMap.ext hP)).completeSpace_coe
  let E₁ : W →L[𝕜] P.range := P.rangeRestrict
  let J₁ : P.range →ₗᵢ[𝕜] W := P.range.subtypeₗᵢ
  have hJ₁ : Function.LeftInverse E₁ J₁ := by
    rintro ⟨_, w, rfl⟩
    exact Subtype.ext (hP w)
  have hE₁ (w : W) : ‖E₁ w‖ ≤ c * ‖w‖ := calc
    ‖E₁ w‖ = ‖J (E w)‖ := by
      rw [← Submodule.norm_coe, coe_rangeRestrict, Set.subtypeVal_rangeFactorization, comp_apply]
    _ ≤ 1 * ‖E w‖ := J.le_of_opNorm_le hJ (E w)
    _ ≤ c * ‖w‖ := (one_mul _).trans_le (hE w)
  exact spectrum_fetiDP_subset_of_leftInverse (J := J₁) hJ₁ hC h hE₁

end TauCeti
