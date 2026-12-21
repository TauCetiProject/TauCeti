/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Bilinear
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
covariant derivative `D = ∇A`, this is the refined Kato inequality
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

/-- Trace-freeness bounds the completely diagonal coefficients by the remaining diagonal ones. -/
private theorem sum_sq_diagonal_le_of_sum_eq_zero (t : ι → ι → ι → ℝ)
    (htrace : ∀ k, ∑ i, t k i i = 0) :
    (∑ k, t k k k ^ 2) ≤ ((Fintype.card ι : ℝ) - 1) *
      ((∑ k, ∑ i, t k i i ^ 2) - ∑ k, t k k k ^ 2) := by
  classical
  have hrow (k : ι) : t k k k ^ 2 ≤ ((Fintype.card ι : ℝ) - 1) *
      ((∑ i, t k i i ^ 2) - t k k k ^ 2) := by
    have hs : (∑ i ∈ Finset.univ.erase k, t k i i) = -t k k k := by
      have heq := Finset.add_sum_erase Finset.univ (fun i ↦ t k i i) (Finset.mem_univ k)
      rw [htrace k] at heq
      exact eq_neg_of_add_eq_zero_right heq
    have hsq : (∑ i ∈ Finset.univ.erase k, t k i i ^ 2) =
        (∑ i, t k i i ^ 2) - t k k k ^ 2 := by
      have heq := Finset.add_sum_erase Finset.univ (fun i ↦ t k i i ^ 2)
        (Finset.mem_univ k)
      linarith only [heq]
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase k)
      (fun _ ↦ (1 : ℝ)) (fun i ↦ t k i i)
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.cast_card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, hs, neg_sq, hsq]
      using h
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hrow k
  simpa only [← Finset.mul_sum, Finset.sum_sub_distrib] using hsum

omit [Fintype ι] in
private theorem pair_indicator_sq_le [DecidableEq ι] (t : ι → ι → ι → ℝ) (k i j : ι) :
    (if i = j then t k i j ^ 2 else 0) + (if k = j then t k i j ^ 2 else 0) +
      (if k = i then t k i j ^ 2 else 0) ≤
      t k i j ^ 2 + 2 * (if k = i ∧ i = j then t k i j ^ 2 else 0) := by
  by_cases hki : k = i <;> by_cases hij : i = j <;> by_cases hkj : k = j <;>
    simp_all <;> nlinarith [sq_nonneg (t k i j)]

/-- For a totally symmetric cubic, each coefficient with a repeated index is counted three times
and the completely diagonal ones once. -/
private theorem three_mul_sum_sq_diagonal_le (t : ι → ι → ι → ℝ)
    (hfirst : ∀ k i j, t k i j = t i k j) (hlast : ∀ k i j, t k i j = t k j i) :
    3 * (∑ k, ∑ i, t k i i ^ 2) ≤
      (∑ k, ∑ i, ∑ j, t k i j ^ 2) + 2 * ∑ k, t k k k ^ 2 := by
  classical
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ pair_indicator_sq_le t k i j
  have hdiag : (∑ k, ∑ i, ∑ j, if k = i ∧ i = j then t k i j ^ 2 else 0) =
      ∑ k, t k k k ^ 2 := by
    simp only [ite_and]
    simp
  have hp₁ : (∑ k, ∑ i, ∑ j, if i = j then t k i j ^ 2 else 0) =
      ∑ k, ∑ i, t k i i ^ 2 := by simp
  have hp₂ : (∑ k, ∑ i, ∑ j, if k = j then t k i j ^ 2 else 0) =
      ∑ k, ∑ i, t k i i ^ 2 := by
    calc
      _ = ∑ k, ∑ i, t k i k ^ 2 := by simp
      _ = ∑ k, ∑ i, t i k k ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
          congrArg (fun r : ℝ ↦ r ^ 2) (hfirst k i k)
      _ = _ := Finset.sum_comm
  have hp₃ : (∑ k, ∑ i, ∑ j, if k = i then t k i j ^ 2 else 0) =
      ∑ k, ∑ i, t k i i ^ 2 := by
    calc
      _ = ∑ k, ∑ j, t k k j ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]
        simp
      _ = ∑ k, ∑ j, t j k k ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
          congrArg (fun r : ℝ ↦ r ^ 2) ((hlast k k j).trans (hfirst k j k))
      _ = _ := Finset.sum_comm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [hp₁, hp₂, hp₃, hdiag] at hsum
  linarith only [hsum]

/-- The diagonal energy of a trace-free totally symmetric cubic is at most `n / (n + 2)` times
its full energy. -/
private theorem card_add_two_mul_sum_sq_diagonal_le (t : ι → ι → ι → ℝ)
    (hfirst : ∀ k i j, t k i j = t i k j) (hlast : ∀ k i j, t k i j = t k j i)
    (htrace : ∀ k, ∑ i, t k i i = 0) :
    ((Fintype.card ι : ℝ) + 2) * (∑ k, ∑ i, t k i i ^ 2) ≤
      (Fintype.card ι : ℝ) * (∑ k, ∑ i, ∑ j, t k i j ^ 2) := by
  have ht := sum_sq_diagonal_le_of_sum_eq_zero t htrace
  have hp := mul_le_mul_of_nonneg_left (three_mul_sum_sq_diagonal_le t hfirst hlast)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  nlinarith only [ht, hp]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The sum of the squared Hilbert–Schmidt pairings `⟪S, D eᵢ⟫_HS` does not depend on the
orthonormal basis. -/
private theorem sum_sq_hilbertSchmidtInner_eq {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis ι ℝ V) (e : OrthonormalBasis κ ℝ V)
    (S : V →L[ℝ] V) (D : V →L[ℝ] (V →L[ℝ] V)) :
    (∑ i, S.hilbertSchmidtInner (D (b i)) ^ 2) = ∑ j, S.hilbertSchmidtInner (D (e j)) ^ 2 := by
  let x := (InnerProductSpace.toDual ℝ V).symm (S.hilbertSchmidtInnerL ∘L D)
  have h (v : V) : S.hilbertSchmidtInner (D v) = ⟪x, v⟫_ℝ := by
    rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.hilbertSchmidtInnerL_apply]
  simp only [h, b.sum_sq_inner_left, e.sum_sq_inner_left]

/-- Pairing with a symmetric endomorphism does not see the difference between an endomorphism
and its adjoint. -/
private theorem hilbertSchmidtInner_adjoint_left_of_isSymmetric (S T : V →L[ℝ] V)
    (hT : T.toLinearMap.IsSymmetric) :
    (ContinuousLinearMap.adjoint S).hilbertSchmidtInner T = S.hilbertSchmidtInner T := by
  have hT' : ContinuousLinearMap.adjoint T = T :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 hT).adjoint_eq
  have h : S.hilbertSchmidtInner T = S.hilbertSchmidtInner (ContinuousLinearMap.adjoint T) := by
    rw [hT']
  rw [h, ContinuousLinearMap.hilbertSchmidtInner_comm,
    ContinuousLinearMap.hilbertSchmidtInner_adjoint_right,
    ContinuousLinearMap.hilbertSchmidtInner_adjoint_right]
  exact LinearMap.trace_comp_comm' (T : V →ₗ[ℝ] V) S

/-- The symmetric part of an endomorphism has at most its Hilbert–Schmidt norm. -/
private theorem hilbertSchmidtInner_symmetricPart_le (S : V →L[ℝ] V) :
    ((2 : ℝ)⁻¹ • (S + ContinuousLinearMap.adjoint S)).hilbertSchmidtInner
      ((2 : ℝ)⁻¹ • (S + ContinuousLinearMap.adjoint S)) ≤ S.hilbertSchmidtInner S := by
  set S' := ContinuousLinearMap.adjoint S
  have h₁ : S'.hilbertSchmidtInner S' = S.hilbertSchmidtInner S := by
    have h : S.hilbertSchmidtInner S = S.hilbertSchmidtInner (ContinuousLinearMap.adjoint S') := by
      rw [ContinuousLinearMap.adjoint_adjoint]
    rw [h, ContinuousLinearMap.hilbertSchmidtInner_adjoint_right,
      ContinuousLinearMap.hilbertSchmidtInner_adjoint_right]
    exact LinearMap.trace_comp_comm' (S' : V →ₗ[ℝ] V) S
  have h₂ := (S - S').hilbertSchmidtInner_self_nonneg
  have h₃ := S'.hilbertSchmidtInner_comm S
  simp only [ContinuousLinearMap.hilbertSchmidtInner_add_left,
    ContinuousLinearMap.hilbertSchmidtInner_add_right,
    ContinuousLinearMap.hilbertSchmidtInner_sub_left,
    ContinuousLinearMap.hilbertSchmidtInner_sub_right,
    ContinuousLinearMap.hilbertSchmidtInner_smul_left,
    ContinuousLinearMap.hilbertSchmidtInner_smul_right] at h₂ ⊢
  linarith only [h₁, h₂, h₃]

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
    have h := card_add_two_mul_sum_sq_diagonal_le t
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
  rw [sum_sq_hilbertSchmidtInner_eq b e]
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
  set T := (2 : ℝ)⁻¹ • (S + ContinuousLinearMap.adjoint S)
  have hT : T.toLinearMap.IsSymmetric := fun x y ↦ by
    simp [T, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right, add_comm]
  have hpair (w : V) : T.hilbertSchmidtInner (D w) = S.hilbertSchmidtInner (D w) := by
    simp only [T, ContinuousLinearMap.hilbertSchmidtInner_smul_left,
      ContinuousLinearMap.hilbertSchmidtInner_add_left,
      hilbertSchmidtInner_adjoint_left_of_isSymmetric S _ (hD w)]
    ring
  have h := kato_le_of_codazzi_of_isSymmetric b T D hT hD hDtrace hCodazzi
  simp only [hpair] at h
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hilbertSchmidtInner_symmetricPart_le S) (Nat.cast_nonneg _)) ?_)
  rw [D.bilinearHilbertSchmidtEnergy_eq_sum (stdOrthonormalBasis ℝ V) (stdOrthonormalBasis ℝ V)]
  positivity

end OrthonormalBasis
