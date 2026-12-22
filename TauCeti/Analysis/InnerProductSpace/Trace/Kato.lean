/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Bilinear
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Algebra.Star.Module
import TauCeti.Algebra.BigOperators.Finset.TraceFreeCubic
import Mathlib.Data.Finset.CastCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The refined Kato inequality for Codazzi tensors

Let `S` be an endomorphism of a real inner product space `V` of dimension `n`, and let
`D : V → End V` have symmetric trace-free values and satisfy the Codazzi symmetry
`D u v = D v u`. In an orthonormal basis `(eᵢ)`, the coefficients `D eₖ eᵢ · eⱼ` form a totally
symmetric cubic tensor whose traces vanish. Such a tensor has diagonal energy at most
`n / (n + 2)` times its full energy. Replacing `S` by its symmetric part, diagonalizing it and
applying Cauchy–Schwarz gives

`(n + 2) ∑ᵢ ⟪S, D eᵢ⟫_HS² ≤ n ⟪S, S⟫_HS · |D|²`

(`OrthonormalBasis.kato_le_of_codazzi`), where `|D|²` is the Hilbert–Schmidt energy of `D` as a
bilinear map. The endomorphism `S` need be neither symmetric nor trace-free. For the second
fundamental form `S = A` of a minimal hypersurface of dimension `n` in a space form and its
covariant derivative `D = ∇A`, wherever `A ≠ 0` this is the refined Kato inequality
`|∇|A||² ≤ n / (n + 2) |∇A|²` of Schoen, Simon and Yau. In dimension `2`, for symmetric
trace-free `S`, equality holds: `OrthonormalBasis.planar_kato_identity_of_codazzi`.

## References

* R. Schoen, L. Simon and S.-T. Yau, *Curvature estimates for minimal hypersurfaces*,
  Acta Math. **134** (1975), 275–288. https://doi.org/10.1007/BF02392104
-/

public noncomputable section

open Module
open scoped InnerProductSpace

namespace OrthonormalBasis

variable {ι : Type*} [Fintype ι]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem kato_le_of_codazzi_of_isSymmetric (b : OrthonormalBasis ι ℝ V)
    (S : V →L[ℝ] V) (D : V →L[ℝ] (V →L[ℝ] V))
    (hS : S.toLinearMap.IsSymmetric) (hD : ∀ w, (D w).toLinearMap.IsSymmetric)
    (hDtrace : ∀ w, LinearMap.trace ℝ V (D w).toLinearMap = 0)
    (hCodazzi : ∀ u v, D u v = D v u) :
    ((finrank ℝ V : ℝ) + 2) * ∑ i, S.hilbertSchmidtInner (D (b i)) ^ 2 ≤
      finrank ℝ V * S.hilbertSchmidtInner S * D.bilinearHilbertSchmidtEnergy := by
  let e := hS.eigenvectorBasis rfl
  let lam := hS.eigenvalues rfl
  let t := fun k i j ↦ ⟪D (e k) (e i), e j⟫_ℝ
  have hSe (i) : S (e i) = lam i • e i := hS.apply_eigenvectorBasis rfl i
  have htrace (k) : ∑ i, t k i i = 0 := by
    rw [← hDtrace (e k), LinearMap.trace_eq_sum_inner _ e]
    exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
  have hcore : ((finrank ℝ V : ℝ) + 2) * (∑ k, ∑ i, t k i i ^ 2) ≤
      finrank ℝ V * D.bilinearHilbertSchmidtEnergy := by
    have h := Finset.card_add_two_mul_sum_sq_diagonal_le_of_traceFree t
      (fun k i j ↦ congrArg (⟪·, e j⟫_ℝ) (hCodazzi (e k) (e i)))
      (fun k i j ↦ (hD (e k) (e i) (e j)).trans (real_inner_comm _ _)) htrace
    rw [Fintype.card_fin] at h
    rw [D.bilinearHilbertSchmidtEnergy_eq_sum e e]
    simpa only [t, e.sum_sq_inner_left] using h
  have hnorm : S.hilbertSchmidtInner S = ∑ i, lam i ^ 2 := by
    rw [S.hilbertSchmidtInner_eq_sum S e]
    simp only [hSe, real_inner_smul_left, real_inner_smul_right, e.inner_eq_ite, ite_true,
      mul_one, pow_two]
  have hpair (k) : S.hilbertSchmidtInner (D (e k)) = ∑ i, lam i * t k i i := by
    rw [S.hilbertSchmidtInner_eq_sum _ e]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hSe, real_inner_smul_left, real_inner_comm]
  have hcs : (∑ k, S.hilbertSchmidtInner (D (e k)) ^ 2) ≤
      S.hilbertSchmidtInner S * ∑ k, ∑ i, t k i i ^ 2 := by
    rw [hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ hpair k ▸
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ lam fun i ↦ t k i i
  have hsum : (∑ i, S.hilbertSchmidtInner (D (b i)) ^ 2) =
      ∑ i, S.hilbertSchmidtInner (D (e i)) ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.hilbertSchmidtInnerL_apply] using
      (S.hilbertSchmidtInnerL ∘L D).toLinearMap.sum_norm_apply_sq_eq_sum_norm_apply_sq b e
  rw [hsum]
  calc
    _ ≤ ((finrank ℝ V : ℝ) + 2) * (S.hilbertSchmidtInner S * ∑ k, ∑ i, t k i i ^ 2) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = S.hilbertSchmidtInner S * (((finrank ℝ V : ℝ) + 2) * ∑ k, ∑ i, t k i i ^ 2) := by ring
    _ ≤ S.hilbertSchmidtInner S * (finrank ℝ V * D.bilinearHilbertSchmidtEnergy) :=
      mul_le_mul_of_nonneg_left hcore S.hilbertSchmidtInner_self_nonneg
    _ = _ := by ring

/-- **Refined Kato inequality for Codazzi tensors.** Let `S` be an endomorphism of a real inner
product space of dimension `n`, and `D` an endomorphism-valued linear map with symmetric
trace-free values satisfying the Codazzi symmetry `D u v = D v u`. Then
`(n + 2) ∑ᵢ ⟪S, D eᵢ⟫_HS² ≤ n ⟪S, S⟫_HS · |D|²` for any orthonormal basis `(eᵢ)`. -/
theorem kato_le_of_codazzi (b : OrthonormalBasis ι ℝ V)
    (S : V →L[ℝ] V) (D : V →L[ℝ] (V →L[ℝ] V)) (hD : ∀ w, (D w).toLinearMap.IsSymmetric)
    (hDtrace : ∀ w, LinearMap.trace ℝ V (D w).toLinearMap = 0)
    (hCodazzi : ∀ u v, D u v = D v u) :
    ((finrank ℝ V : ℝ) + 2) * ∑ i, S.hilbertSchmidtInner (D (b i)) ^ 2 ≤
      finrank ℝ V * S.hilbertSchmidtInner S * D.bilinearHilbertSchmidtEnergy := by
  let T : V →L[ℝ] V := selfAdjointPart ℝ S
  have hT : T.toLinearMap.IsSymmetric :=
    (show IsSelfAdjoint T from (selfAdjointPart ℝ S).property).isSymmetric
  have hTform : T = (2 : ℝ)⁻¹ • (S + ContinuousLinearMap.adjoint S) := by
    simp only [T, selfAdjointPart_apply_coe, invOf_eq_inv, ContinuousLinearMap.star_eq_adjoint]
  have hpair (w : V) : T.hilbertSchmidtInner (D w) = S.hilbertSchmidtInner (D w) := by
    simp only [hTform, ContinuousLinearMap.hilbertSchmidtInner_smul_left,
      ContinuousLinearMap.hilbertSchmidtInner_add_left,
      ContinuousLinearMap.hilbertSchmidtInner_adjoint_left_of_isSymmetric S _ (hD w)]
    ring
  have h := kato_le_of_codazzi_of_isSymmetric b T D hT hD hDtrace hCodazzi
  simp only [hpair] at h
  have hnorm : T.hilbertSchmidtInner T ≤ S.hilbertSchmidtInner S := by
    rw [hTform]
    exact S.hilbertSchmidtInner_symmetricPart_le
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _))
    D.bilinearHilbertSchmidtEnergy_nonneg)

end OrthonormalBasis
