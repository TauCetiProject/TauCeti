/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.RepresentationTheory.ClassicalGroups.SpecialOrthogonal.Isotropic
public import TauCeti.RepresentationTheory.ExteriorPower
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Highest weight vectors of `SO(2r)` in the exterior powers of `ℂ²ʳ`

Let `uᵢ, vᵢ` be the isotropic basis `TauCeti.isotropicBasis r` of `ℂ²ʳ`. This file shows that the
wedges `u₀ ∧ ⋯ ∧ u_(k-1)`, for `k ≤ r`, and, for `1 ≤ r`, the wedge
`u₀ ∧ ⋯ ∧ u_(r-2) ∧ v_(r-1)` are nonzero common eigenvectors of the elements of `SO(2r)` which
stabilize the isotropic flag `⟨u₀⟩ ⊆ ⟨u₀, u₁⟩ ⊆ ⋯ ⊆ ⟨u₀, …, u_(r-1)⟩`. Such an element `g` is
given on the `uⱼ` by an upper triangular matrix `A`, with `g uⱼ = ∑ᵢ Aᵢⱼ uᵢ`, and its eigenvalues
are

  `A₀₀ ⋯ A_(k-1,k-1)` and `A₀₀ ⋯ A_(r-2,r-2) * A_(r-1,r-1)⁻¹`.

For the element of `TauCeti.isotropicTorus` with parameters `t` these are `t₀ ⋯ t_(k-1)` and
`t₀ ⋯ t_(r-2) * t_(r-1)⁻¹`. In the middle degree `k = r` they are the weights `ε₁ + ⋯ + ε_r` and
`ε₁ + ⋯ + ε_(r-1) - ε_r`, twice the two half-spin weights.

## Main definitions

* `TauCeti.isotropicWedge r hk`: the wedge `u₀ ∧ ⋯ ∧ u_(k-1)`.
* `TauCeti.isotropicWedgeFlip r`: the wedge `u₀ ∧ ⋯ ∧ u_(r-1) ∧ v_r` in `⋀ʳ⁺¹ ℂ²ʳ⁺²`.

## Main results

* `TauCeti.exteriorPower_stdSpecialOrthogonalRep_isotropicWedge` and
  `TauCeti.exteriorPower_stdSpecialOrthogonalRep_isotropicWedgeFlip`: the eigenvalues for the
  stabilizer of the flag.
* `TauCeti.exteriorPower_isotropicTorus_isotropicWedge` and
  `TauCeti.exteriorPower_isotropicTorus_isotropicWedgeFlip`: the weights for the torus.
-/

public section

noncomputable section

open Matrix Module exteriorPower

namespace TauCeti

variable (r : ℕ) {k : ℕ}

/-- The wedge `u₀ ∧ ⋯ ∧ u_(k-1)` of the first `k ≤ r` vectors `uᵢ` of `isotropicBasis r`. -/
def isotropicWedge (hk : k ≤ r) : ⋀[ℂ]^k (Fin (2 * r) → ℂ) :=
  ιMulti ℂ k fun i ↦ isotropicBasis r (.inl (i.castLE hk))

/-- `isotropicWedge` is the exterior product of the first `k` vectors `uᵢ`. -/
theorem isotropicWedge_def (hk : k ≤ r) :
    isotropicWedge r hk = ιMulti ℂ k fun i ↦ isotropicBasis r (.inl (i.castLE hk)) :=
  (rfl)

/-- The wedge `u₀ ∧ ⋯ ∧ u_(k-1)` is nonzero. -/
theorem isotropicWedge_ne_zero (hk : k ≤ r) : isotropicWedge r hk ≠ 0 :=
  (ιMulti_ne_zero_iff _).2 <| (isotropicBasis r).linearIndependent.comp _ <|
    Sum.inl_injective.comp (Fin.castLE_injective hk)

/-- The wedge `u₀ ∧ ⋯ ∧ u_(r-1) ∧ v_r` in the middle exterior power of `ℂ²ʳ⁺²`, obtained from
`u₀ ∧ ⋯ ∧ u_r` by replacing the last factor with its dual vector in `isotropicBasis (r + 1)`. -/
def isotropicWedgeFlip : ⋀[ℂ]^(r + 1) (Fin (2 * (r + 1)) → ℂ) :=
  ιMulti ℂ (r + 1) (Fin.snoc (fun i : Fin r ↦ isotropicBasis (r + 1) (.inl i.castSucc))
    (isotropicBasis (r + 1) (.inr (Fin.last r))))

/-- `isotropicWedgeFlip` is the exterior product of the family `u₀, …, u_(r-1), v_r`. -/
theorem isotropicWedgeFlip_def :
    isotropicWedgeFlip r =
      ιMulti ℂ (r + 1) (Fin.snoc (fun i : Fin r ↦ isotropicBasis (r + 1) (.inl i.castSucc))
        (isotropicBasis (r + 1) (.inr (Fin.last r)))) :=
  (rfl)

/-- The wedge `u₀ ∧ ⋯ ∧ u_(r-1) ∧ v_r` is nonzero. -/
theorem isotropicWedgeFlip_ne_zero : isotropicWedgeFlip r ≠ 0 := by
  let f : Fin (r + 1) → Fin (r + 1) ⊕ Fin (r + 1) :=
    Fin.snoc (fun i ↦ .inl i.castSucc) (.inr (Fin.last r))
  have hf : Function.Injective f :=
    Fin.snoc_injective_iff.2 ⟨Sum.inl_injective.comp (Fin.castSucc_injective r), by simp⟩
  have h := (isotropicBasis (r + 1)).linearIndependent.comp f hf
  rw [Fin.comp_snoc] at h
  exact (ιMulti_ne_zero_iff _).2 h

variable {r}

/-- **The weight of `u₀ ∧ ⋯ ∧ u_(k-1)`**: if `g ∈ SO(2r)` acts on the vectors `uⱼ` by
`g uⱼ = ∑ᵢ Aᵢⱼ uᵢ` with `A` upper triangular, then it multiplies `u₀ ∧ ⋯ ∧ u_(k-1)` by the product
of the first `k` diagonal entries of `A`. -/
theorem exteriorPower_stdSpecialOrthogonalRep_isotropicWedge (hk : k ≤ r)
    {g : Matrix.specialOrthogonalGroup (Fin (2 * r)) ℂ} {A : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.IsUpperTriangular)
    (hg : ∀ j, stdSpecialOrthogonalRep ℂ (2 * r) g (isotropicBasis r (.inl j)) =
      ∑ i, A i j • isotropicBasis r (.inl i)) :
    (stdSpecialOrthogonalRep ℂ (2 * r)).exteriorPower k g (isotropicWedge r hk) =
      (∏ i : Fin k, A (i.castLE hk) (i.castLE hk)) • isotropicWedge r hk := by
  rw [Representation.exteriorPower_apply, isotropicWedge_def]
  have hA' : (A.submatrix (Fin.castLE hk) (Fin.castLE hk)).IsUpperTriangular :=
    fun i j hij ↦ hA hij
  refine (map_ιMulti_eq_det_smul (A := A.submatrix (Fin.castLE hk) (Fin.castLE hk))
    fun j ↦ ?_).trans (by rw [det_of_isUpperTriangular hA']; simp only [submatrix_apply])
  rw [hg]
  refine (Fintype.sum_of_injective _ (Fin.castLE_injective hk) _ _ (fun i hi ↦ ?_)
    fun i ↦ rfl).symm
  -- An index outside `Fin k` is larger than `j`.
  have hij : j.castLE hk < i := by
    by_contra h
    exact hi ⟨⟨i, (Fin.le_def.1 (not_lt.1 h)).trans_lt j.isLt⟩, rfl⟩
  have h0 : A i (j.castLE hk) = 0 := hA hij
  rw [h0, zero_smul]

/-- `isotropicTorus r t` multiplies `u₀ ∧ ⋯ ∧ u_(k-1)` by `t₀ ⋯ t_(k-1)`. -/
theorem exteriorPower_isotropicTorus_isotropicWedge (hk : k ≤ r) (t : Fin r → ℂˣ) :
    (stdSpecialOrthogonalRep ℂ (2 * r)).exteriorPower k (isotropicTorus r t)
        (isotropicWedge r hk) =
      (∏ i : Fin k, (t (i.castLE hk) : ℂ)) • isotropicWedge r hk := by
  simpa using exteriorPower_stdSpecialOrthogonalRep_isotropicWedge hk
    (blockTriangular_diagonal fun i ↦ (t i : ℂ)) (g := isotropicTorus r t) fun j ↦ by
      simp only [stdSpecialOrthogonalRep_isotropicTorus_inl, diagonal_apply, ite_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The dot products of the vectors `uᵢ` with `g v_r`, for `g` upper triangular on the `uᵢ`. -/
private theorem isotropicBasis_inl_dotProduct_stdSpecialOrthogonalRep_inr_last
    {g : Matrix.specialOrthogonalGroup (Fin (2 * (r + 1))) ℂ}
    {A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hA : A.IsUpperTriangular)
    (hg : ∀ j, stdSpecialOrthogonalRep ℂ (2 * (r + 1)) g (isotropicBasis (r + 1) (.inl j)) =
      ∑ i, A i j • isotropicBasis (r + 1) (.inl i)) :
    A (Fin.last r) (Fin.last r) ≠ 0 ∧ ∀ i, isotropicBasis (r + 1) (.inl i) ⬝ᵥ
      stdSpecialOrthogonalRep ℂ (2 * (r + 1)) g (isotropicBasis (r + 1) (.inr (Fin.last r))) =
        if i = Fin.last r then (A (Fin.last r) (Fin.last r))⁻¹ else 0 := by
  -- `A` is invertible, since `g` does not kill the wedge of the vectors `uᵢ`.
  have hdet : A.det ≠ 0 := fun h ↦ by
    have h₁ := exteriorPower_stdSpecialOrthogonalRep_isotropicWedge le_rfl hA hg
    simp only [Fin.castLE_rfl, id] at h₁
    rw [← det_of_isUpperTriangular hA, h, zero_smul] at h₁
    exact isotropicWedge_ne_zero (r + 1) le_rfl
      ((Representation.apply_bijective _ g).injective (h₁.trans (map_zero _).symm))
  have : Invertible A := A.invertibleOfIsUnitDet hdet.isUnit
  have hdiag := inv_apply_diag_mul_of_isUpperTriangular hA (Fin.last r)
  have hinv : A⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular hA
  refine ⟨right_ne_zero_of_mul_eq_one hdiag, fun i ↦ ?_⟩
  generalize hw : stdSpecialOrthogonalRep ℂ (2 * (r + 1)) g
    (isotropicBasis (r + 1) (.inr (Fin.last r))) = w
  -- The pairings form the last row of `A⁻¹`.
  have hvec : (fun i ↦ isotropicBasis (r + 1) (.inl i) ⬝ᵥ w) ᵥ* A = Pi.single (Fin.last r) 1 := by
    ext j
    have h := stdSpecialOrthogonalRep_dotProduct_stdSpecialOrthogonalRep ℂ (2 * (r + 1)) g
      (isotropicBasis (r + 1) (.inl j)) (isotropicBasis (r + 1) (.inr (Fin.last r)))
    rw [hg, hw, isotropicBasis_dotProduct, sum_dotProduct] at h
    simpa only [vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_dotProduct,
      Pi.single_apply, mul_comm, Sum.swap_inr, Sum.inl.injEq] using h
  have h := congrArg (· ᵥ* A⁻¹) hvec
  simp only [vecMul_vecMul, mul_inv_of_invertible, vecMul_one, single_one_vecMul] at h
  refine (congrFun h i).trans ?_
  split_ifs with hi
  · rw [hi]
    exact eq_inv_of_mul_eq_one_left hdiag
  · exact hinv (Fin.lt_last_iff_ne_last.2 hi)

/-- An element of `SO(2r + 2)` which is upper triangular on the `uᵢ` maps `v_r` into the span of
`v_r` and the `uᵢ` with `i < r`. -/
private theorem exists_stdSpecialOrthogonalRep_inr_last
    {g : Matrix.specialOrthogonalGroup (Fin (2 * (r + 1))) ℂ}
    {A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hA : A.IsUpperTriangular)
    (hg : ∀ j, stdSpecialOrthogonalRep ℂ (2 * (r + 1)) g (isotropicBasis (r + 1) (.inl j)) =
      ∑ i, A i j • isotropicBasis (r + 1) (.inl i)) :
    ∃ c : Fin r → ℂ,
      stdSpecialOrthogonalRep ℂ (2 * (r + 1)) g (isotropicBasis (r + 1) (.inr (Fin.last r))) =
        ∑ i, c i • isotropicBasis (r + 1) (.inl i.castSucc) +
          (A (Fin.last r) (Fin.last r))⁻¹ • isotropicBasis (r + 1) (.inr (Fin.last r)) := by
  obtain ⟨hne, hrow⟩ := isotropicBasis_inl_dotProduct_stdSpecialOrthogonalRep_inr_last hA hg
  have hiso := stdSpecialOrthogonalRep_dotProduct_stdSpecialOrthogonalRep ℂ (2 * (r + 1)) g
    (isotropicBasis (r + 1) (.inr (Fin.last r))) (isotropicBasis (r + 1) (.inr (Fin.last r)))
  rw [isotropicBasis_dotProduct, ite_eq_right (by simp)] at hiso
  generalize stdSpecialOrthogonalRep ℂ (2 * (r + 1)) g
    (isotropicBasis (r + 1) (.inr (Fin.last r))) = w at hrow hiso ⊢
  have hexp : w = ∑ i, (isotropicBasis (r + 1) (.inr i) ⬝ᵥ w) • isotropicBasis (r + 1) (.inl i) +
      (A (Fin.last r) (Fin.last r))⁻¹ • isotropicBasis (r + 1) (.inr (Fin.last r)) := by
    have h := ((isotropicBasis (r + 1)).sum_repr w).symm
    simpa only [Fintype.sum_sum_type, isotropicBasis_repr_apply, Sum.swap_inl, Sum.swap_inr, hrow,
      ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h
  -- `w` is isotropic, which kills its coefficient at `u_r`.
  have hlast : isotropicBasis (r + 1) (.inr (Fin.last r)) ⬝ᵥ w = 0 := by
    nth_rw 1 [hexp] at hiso
    simp only [add_dotProduct, sum_dotProduct, smul_dotProduct, hrow, smul_eq_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hiso
    have h2 : 2 * ((A (Fin.last r) (Fin.last r))⁻¹ *
        (isotropicBasis (r + 1) (.inr (Fin.last r)) ⬝ᵥ w)) = 0 := by
      linear_combination hiso
    simpa [hne] using h2
  refine ⟨fun i ↦ isotropicBasis (r + 1) (.inr i.castSucc) ⬝ᵥ w, ?_⟩
  conv_lhs => rw [hexp, Fin.sum_univ_castSucc, hlast, zero_smul, add_zero]

/-- **The weight of `u₀ ∧ ⋯ ∧ u_(r-1) ∧ v_r`**: if `g ∈ SO(2r + 2)` acts on the vectors `uⱼ` by
`g uⱼ = ∑ᵢ Aᵢⱼ uᵢ` with `A` upper triangular, then it multiplies `u₀ ∧ ⋯ ∧ u_(r-1) ∧ v_r` by the
product of the first `r` diagonal entries of `A` and the inverse of the last one. -/
theorem exteriorPower_stdSpecialOrthogonalRep_isotropicWedgeFlip
    {g : Matrix.specialOrthogonalGroup (Fin (2 * (r + 1))) ℂ}
    {A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hA : A.IsUpperTriangular)
    (hg : ∀ j, stdSpecialOrthogonalRep ℂ (2 * (r + 1)) g (isotropicBasis (r + 1) (.inl j)) =
      ∑ i, A i j • isotropicBasis (r + 1) (.inl i)) :
    (stdSpecialOrthogonalRep ℂ (2 * (r + 1))).exteriorPower (r + 1) g (isotropicWedgeFlip r) =
      ((∏ i : Fin r, A i.castSucc i.castSucc) * (A (Fin.last r) (Fin.last r))⁻¹) •
        isotropicWedgeFlip r := by
  obtain ⟨c, hc⟩ := exists_stdSpecialOrthogonalRep_inr_last hA hg
  -- The matrix of `g` on the span of the factors: `A` with its last column replaced.
  let B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
    A.updateCol (Fin.last r) (Fin.snoc c (A (Fin.last r) (Fin.last r))⁻¹)
  have hB : B.IsUpperTriangular := fun i j hij ↦ by
    have hj : j ≠ Fin.last r := (hij.trans_le (Fin.le_last i)).ne
    simpa [B, hj] using hA hij
  have hprod : ∏ i, B i i =
      (∏ i : Fin r, A i.castSucc i.castSucc) * (A (Fin.last r) (Fin.last r))⁻¹ := by
    rw [Fin.prod_univ_castSucc]
    simp [B, Fin.castSucc_ne_last]
  rw [Representation.exteriorPower_apply, isotropicWedgeFlip_def, ← hprod,
    ← det_of_isUpperTriangular hB]
  refine map_ιMulti_eq_det_smul fun j ↦ ?_
  rw [Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · simpa [B] using hc
  · have h0 : A (Fin.last r) j.castSucc = 0 := hA (Fin.castSucc_lt_last j)
    have h := hg j.castSucc
    rw [Fin.sum_univ_castSucc, h0, zero_smul, add_zero] at h
    simpa [h0, B, Fin.castSucc_ne_last] using h

/-- `isotropicTorus (r + 1) t` multiplies `u₀ ∧ ⋯ ∧ u_(r-1) ∧ v_r` by `t₀ ⋯ t_(r-1) * t_r⁻¹`. -/
theorem exteriorPower_isotropicTorus_isotropicWedgeFlip (t : Fin (r + 1) → ℂˣ) :
    (stdSpecialOrthogonalRep ℂ (2 * (r + 1))).exteriorPower (r + 1) (isotropicTorus (r + 1) t)
        (isotropicWedgeFlip r) =
      ((∏ i : Fin r, (t i.castSucc : ℂ)) * (t (Fin.last r) : ℂ)⁻¹) • isotropicWedgeFlip r := by
  simpa using exteriorPower_stdSpecialOrthogonalRep_isotropicWedgeFlip
    (blockTriangular_diagonal fun i ↦ (t i : ℂ)) (g := isotropicTorus (r + 1) t) fun j ↦ by
      simp only [stdSpecialOrthogonalRep_isotropicTorus_inl, diagonal_apply, ite_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end TauCeti
