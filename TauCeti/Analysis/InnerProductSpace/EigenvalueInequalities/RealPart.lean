/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.Polar.Finite

/-!
# Eigenvalues of the Hermitian part and comparison by a unitary

Let `T` be an endomorphism of a finite-dimensional inner product space `E` over `𝕜 = ℝ, ℂ`, and
let `H` be its Hermitian part, the symmetric operator with `2 • H = T + T†`. The decreasingly
sorted eigenvalues of `H` are bounded by the singular values of `T`, index by index. Two
symmetric operators whose sorted eigenvalues are comparable index by index are comparable in the
Loewner order after conjugating the larger one by a unitary; together, the Hermitian part of `T`
is below a unitary conjugate of the modulus `|T|`.

## Main results

* `LinearMap.IsSymmetric.eigenvalues_le_singularValues_of_two_smul_eq`: the **Fan–Hoffman
  inequality** `λⱼ(H) ≤ sⱼ(T)`.
* `LinearMap.exists_unitary_le_conj_operatorAbs_of_two_smul_eq`: `H ≤ U |T| U⁻¹` for some
  unitary `U`.
* `LinearMap.exists_unitary_operatorAbs_add_le`: **Thompson’s triangle inequality**
  `|A + B| ≤ U |A| U⁻¹ + V |B| V⁻¹` for some unitaries `U` and `V`.

The Hermitian part is the symmetric part `2⁻¹ • (T + T†)` of `T` regarded as a continuous
operator, so it is symmetric and has the real quadratic form of `T`
(`ContinuousLinearMap.isSymmetric_two_inv_smul_add_adjoint` and
`ContinuousLinearMap.re_inner_two_inv_smul_add_adjoint_apply`, in
`TauCeti.Analysis.InnerProductSpace.Adjoint`); the comparison by a unitary is
`LinearMap.IsSymmetric.exists_unitary_le_conj_of_eigenvalues_le`, in
`TauCeti.Analysis.InnerProductSpace.CourantFischer`.

## References

* R. Bhatia, *Matrix Analysis*, Springer, 1997: Proposition III.5.1 (p. 73) and
  Exercise III.5.5 and Theorem III.5.6 (p. 74).
* A. W. Marshall, I. Olkin and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer, 2011: 9.F.4 (p. 327).
-/

public section

open Module
open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

namespace LinearMap

/-- A solution `H` of `2 • H = T + T†` is the symmetric part of `T` regarded as a continuous
operator. -/
private theorem eq_two_inv_smul_add_adjoint_of_two_smul_eq [CompleteSpace E] {T H : E →ₗ[𝕜] E}
    (hHT : (2 : 𝕜) • H = T + adjoint T) :
    H = (((2⁻¹ : 𝕜) • (T.toContinuousLinearMap + T.toContinuousLinearMap.adjoint) :
      E →L[𝕜] E) : E →ₗ[𝕜] E) := by
  rw [← adjoint_toContinuousLinearMap, ← map_add, ContinuousLinearMap.toLinearMap_smul,
    coe_toContinuousLinearMap, ← hHT, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

namespace IsSymmetric

/-- **Fan–Hoffman inequality.** If `H` is the Hermitian part of `T`, given by `2 • H = T + T†`,
then the `j`-th largest eigenvalue of `H` is at most the `j`-th singular value of `T`. -/
theorem eigenvalues_le_singularValues_of_two_smul_eq {T H : E →ₗ[𝕜] E} (hH : H.IsSymmetric)
    (hHT : (2 : 𝕜) • H = T + adjoint T) {n : ℕ} (hn : finrank 𝕜 E = n) (j : Fin n) :
    hH.eigenvalues hn j ≤ T.singularValues j := by
  -- A unit vector `x` in the span of the top `j + 1` eigenvectors of `H` with `‖T x‖ ≤ sⱼ(T)`.
  obtain ⟨V, hVdim, hV⟩ := hH.exists_submodule_forall_unit_eigenvalue_le_re_inner hn j
  obtain ⟨x, hxV, hx1, hx⟩ := T.exists_unit_vector_norm_apply_le_singularValues V hVdim.ge
  calc hH.eigenvalues hn j ≤ RCLike.re ⟪H x, x⟫_𝕜 := hV x hxV hx1
    _ = RCLike.re ⟪T x, x⟫_𝕜 := by
      have := FiniteDimensional.completeSpace 𝕜 E
      rw [eq_two_inv_smul_add_adjoint_of_two_smul_eq hHT, ContinuousLinearMap.coe_coe,
        T.toContinuousLinearMap.re_inner_two_inv_smul_add_adjoint_apply x,
        coe_toContinuousLinearMap']
    _ ≤ ‖⟪T x, x⟫_𝕜‖ := RCLike.re_le_norm _
    _ ≤ ‖T x‖ * ‖x‖ := norm_inner_le_norm _ _
    _ ≤ T.singularValues j := by rwa [hx1, mul_one]

end IsSymmetric

/-- The Hermitian part `H` of `T`, given by `2 • H = T + T†`, satisfies `H ≤ U |T| U⁻¹` for some
unitary `U`. -/
theorem exists_unitary_le_conj_operatorAbs_of_two_smul_eq {T H : E →ₗ[𝕜] E}
    (hHT : (2 : 𝕜) • H = T + adjoint T) :
    ∃ U : E ≃ₗᵢ[𝕜] E,
      ((U : E →ₗ[𝕜] E) ∘ₗ T.operatorAbs ∘ₗ (U.symm : E →ₗ[𝕜] E) - H).IsPositive :=
  have := FiniteDimensional.completeSpace 𝕜 E
  have hH : H.IsSymmetric := eq_two_inv_smul_add_adjoint_of_two_smul_eq hHT ▸
    T.toContinuousLinearMap.isSymmetric_two_inv_smul_add_adjoint
  hH.exists_unitary_le_conj_of_eigenvalues_le T.isSymmetric_operatorAbs rfl fun j ↦ by
    rw [T.isPositive_operatorAbs.eigenvalues_eq_singularValues, singularValues_operatorAbs]
    exact hH.eigenvalues_le_singularValues_of_two_smul_eq hHT rfl j

/-- **Thompson’s triangle inequality.** For endomorphisms `A` and `B` of a finite-dimensional inner
product space over `ℝ` or `ℂ`, there are unitaries `U` and `V` with
`|A + B| ≤ U |A| U⁻¹ + V |B| V⁻¹` in the Loewner order.
See Bhatia, *Matrix Analysis*, Theorem III.5.6. -/
theorem exists_unitary_operatorAbs_add_le (A B : E →ₗ[𝕜] E) :
    ∃ U V : E ≃ₗᵢ[𝕜] E,
      ((U : E →ₗ[𝕜] E) ∘ₗ A.operatorAbs ∘ₗ (U.symm : E →ₗ[𝕜] E) +
        (V : E →ₗ[𝕜] E) ∘ₗ B.operatorAbs ∘ₗ (V.symm : E →ₗ[𝕜] E) -
        (A + B).operatorAbs).IsPositive := by
  obtain ⟨W, hW⟩ := (A + B).exists_linearIsometryEquiv_eqOn_polarFactor rfl
  have hpolar : W.toLinearMap ∘ₗ (A + B).operatorAbs = A + B :=
    ((A + B).comp_operatorAbs_eq_iff_eqOn_polarFactor W.toLinearMap).2 hW
  let T (X : E →ₗ[𝕜] E) : E →ₗ[𝕜] E := W.symm.toLinearIsometry.toLinearMap ∘ₗ X
  have hT : T (A + B) = (A + B).operatorAbs :=
    (W.toLinearEquiv.toLinearMap_symm_comp_eq _ _).2 hpolar.symm
  -- Apply the Hermitian-part comparison to each summand after removing the polar unitary.
  let H (X : E →ₗ[𝕜] E) : E →ₗ[𝕜] E := (2⁻¹ : 𝕜) • (T X + adjoint (T X))
  have hbound (X : E →ₗ[𝕜] E) : ∃ U : E ≃ₗᵢ[𝕜] E,
      ((U : E →ₗ[𝕜] E) ∘ₗ X.operatorAbs ∘ₗ (U.symm : E →ₗ[𝕜] E) - H X).IsPositive := by
    obtain ⟨U, hU⟩ := exists_unitary_le_conj_operatorAbs_of_two_smul_eq (T := T X) (H := H X)
      (by simp only [H, smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : 𝕜) ≠ 0), one_smul])
    exact ⟨U, operatorAbs_linearIsometry_comp W.symm.toLinearIsometry X ▸ hU⟩
  have hsum : H A + H B = (A + B).operatorAbs := calc
    _ = H (A + B) := by
      simp only [H, T, comp_add, map_add, ← smul_add]
      congr 1
      abel
    _ = _ := by
      simp only [H, hT, (A + B).isSymmetric_operatorAbs.adjoint_eq, ← two_smul 𝕜,
        smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : 𝕜) ≠ 0), one_smul]
  obtain ⟨U, hU⟩ := hbound A
  obtain ⟨V, hV⟩ := hbound B
  exact ⟨U, V, by simpa only [← add_sub_add_comm, hsum] using hU.add hV⟩

end LinearMap
