/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.HodgeStar
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Isotropic
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# The Hodge star on wedges of the isotropic basis of `ℂ²ʳ`

Let `uᵢ, vᵢ` be the isotropic basis `TauCeti.isotropicBasis r` of `ℂ²ʳ`. This file defines the
wedges `u₀ ∧ ⋯ ∧ u_(k-1)` and `u₀ ∧ ⋯ ∧ u_(r-1) ∧ v_r`, shows that they are nonzero, and computes
the Hodge star, for the dot product and the volume of the standard basis, on them in the middle
degree. A wedge which takes one vector from each pair `{uᵢ, vᵢ}` is an eigenvector of the Hodge
star with eigenvalue `η` or `-η`, where `η = (-1) ^ (r * (r - 1) / 2) * (-I) ^ r`.

## Main definitions

* `TauCeti.isotropicWedge r hk`: the wedge `u₀ ∧ ⋯ ∧ u_(k-1)`.
* `TauCeti.isotropicWedgeFlip r`: the wedge `u₀ ∧ ⋯ ∧ u_(r-1) ∧ v_r` in `⋀ʳ⁺¹ ℂ²ʳ⁺²`.
* `TauCeti.hodgeEigenvalue r`: the scalar `η`.

## Main results

* `TauCeti.stdHodgeStar_ιMulti_isotropicBasis`: the Hodge star on the wedges which take one vector
  from each pair.
* `TauCeti.stdHodgeStar_isotropicWedge` and `TauCeti.stdHodgeStar_isotropicWedgeFlip`: the
  eigenvalues of `u₀ ∧ ⋯ ∧ u_(r-1)` and `u₀ ∧ ⋯ ∧ u_(r-1) ∧ v_r`.
-/

public section

noncomputable section

open Matrix Module Complex exteriorPower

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
@[simp]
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
@[simp]
theorem isotropicWedgeFlip_ne_zero : isotropicWedgeFlip r ≠ 0 := by
  let f : Fin (r + 1) → Fin (r + 1) ⊕ Fin (r + 1) :=
    Fin.snoc (fun i ↦ .inl i.castSucc) (.inr (Fin.last r))
  have hf : Function.Injective f :=
    Fin.snoc_injective_iff.2 ⟨Sum.inl_injective.comp (Fin.castSucc_injective r), by simp⟩
  have h := (isotropicBasis (r + 1)).linearIndependent.comp f hf
  rw [Fin.comp_snoc] at h
  exact (ιMulti_ne_zero_iff _).2 h

/-- The scalar `η = (-1) ^ (r * (r - 1) / 2) * (-I) ^ r`, the eigenvalue of the Hodge star of `ℂ²ʳ`
on the wedge `u₀ ∧ ⋯ ∧ u_(r-1)` of the isotropic basis. -/
def hodgeEigenvalue : ℂ := (-1) ^ (r * (r - 1) / 2) * (-I) ^ r

/-- The formula for `hodgeEigenvalue`. -/
theorem hodgeEigenvalue_def : hodgeEigenvalue r = (-1) ^ (r * (r - 1) / 2) * (-I) ^ r := (rfl)

/-- `η * η = (-1) ^ (r * r)`, the scalar by which `⋆⋆` acts on the middle exterior power. -/
theorem hodgeEigenvalue_mul_self : hodgeEigenvalue r * hodgeEigenvalue r = (-1) ^ (r * r) := by
  have h : (-1 : ℂ) ^ (r * r) = (-1) ^ r := by
    rcases Nat.even_or_odd r with hr | hr
    · rw [(hr.mul_right r).neg_one_pow, hr.neg_one_pow]
    · rw [(hr.mul hr).neg_one_pow, hr.neg_one_pow]
  rw [h, hodgeEigenvalue_def, mul_mul_mul_comm, ← mul_pow, ← mul_pow]
  simp

/-- The scalar `η` is nonzero. -/
@[simp]
theorem hodgeEigenvalue_ne_zero : hodgeEigenvalue r ≠ 0 := by
  simp [hodgeEigenvalue_def]

/-- **The Hodge star on wedges of the isotropic basis**. Let `σ` be a permutation of the indices of
`isotropicBasis r` which respects the pairs `{uᵢ, vᵢ}`. The wedge of the vectors at the indices
`σ (inl i)`, which takes one vector from each pair, is an eigenvector of the Hodge star with
eigenvalue `sign σ * η`. -/
theorem stdHodgeStar_ιMulti_isotropicBasis (σ : Equiv.Perm (Fin r ⊕ Fin r))
    (hσ : ∀ x, σ x.swap = (σ x).swap) :
    stdHodgeStar ℂ (two_mul r).symm (ιMulti ℂ r fun i ↦ isotropicBasis r (σ (.inl i))) =
      ((Equiv.Perm.sign σ : ℤ) * hodgeEigenvalue r) •
        ιMulti ℂ r fun i ↦ isotropicBasis r (σ (.inl i)) := by
  have hb (x) : (isotropicBasis r).reindex σ.symm x = isotropicBasis r (σ x) := by simp
  have hdot (x y) : (dotProductBilin ℂ ℂ) (isotropicBasis r (σ x)) (isotropicBasis r (σ y)) =
      if x = y.swap then 1 else 0 := by
    rw [dotProductBilin_apply_apply, isotropicBasis_dotProduct]
    simp only [← hσ, σ.apply_eq_iff_eq]
  have h := hodgeStar_ιMulti_basis_inl (dotProductBilin ℂ ℂ)
    (dotProductBilin_isPerfPair ℂ (Fin (2 * r))).bijective_left
    (Pi.basisFun ℂ (Fin (2 * r))).exteriorPowerFinrankEquiv ((isotropicBasis r).reindex σ.symm)
    (c := fun i ↦ isotropicBasis r (σ (.inl i))) (fun i j ↦ by simp [hb, hdot])
    (fun i j ↦ by simp [hb, hdot]) ((two_mul r).symm.trans (finrank_fin_fun ℂ).symm)
  rw [Basis.wedgePairing_exteriorPowerFinrankEquiv_ιMulti _ _ (two_mul r).symm] at h
  let e : Fin r ⊕ Fin r ≃ Fin (2 * r) := finSumFinEquiv.trans (finCongr (two_mul r).symm)
  have hperm : Fin.append ((isotropicBasis r).reindex σ.symm ∘ Sum.inl)
        ((isotropicBasis r).reindex σ.symm ∘ Sum.inr) ∘ Fin.cast (two_mul r) =
      (Fin.append (isotropicBasis r ∘ Sum.inl) (isotropicBasis r ∘ Sum.inr) ∘
        Fin.cast (two_mul r)) ∘ e.permCongr σ := by
    have happ (f : Fin r ⊕ Fin r → Fin (2 * r) → ℂ) (x) :
        Fin.append (f ∘ Sum.inl) (f ∘ Sum.inr) (Fin.cast (two_mul r) (e x)) = f x := by
      rcases x with i | i <;> simp [e, -Fin.natAdd_eq_addNat]
    funext x
    obtain ⟨x, rfl⟩ := e.surjective x
    simp only [Function.comp_apply, happ, hb, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rw [hperm, AlternatingMap.map_perm, det_append_isotropicBasis, Equiv.Perm.sign_permCongr,
    ← hodgeEigenvalue_def, Units.smul_def, zsmul_eq_mul] at h
  simpa only [stdHodgeStar_def, Function.comp_def, hb] using h

/-- The Hodge star multiplies `u₀ ∧ ⋯ ∧ u_(r-1)` by `η`. -/
@[simp]
theorem stdHodgeStar_isotropicWedge :
    stdHodgeStar ℂ (two_mul r).symm (isotropicWedge r le_rfl) =
      hodgeEigenvalue r • isotropicWedge r le_rfl := by
  simpa [isotropicWedge_def] using stdHodgeStar_ιMulti_isotropicBasis r 1 fun _ ↦ rfl

/-- The Hodge star of `ℂ²ʳ⁺²` multiplies `u₀ ∧ ⋯ ∧ u_(r-1) ∧ v_r` by `-η`. -/
@[simp]
theorem stdHodgeStar_isotropicWedgeFlip :
    stdHodgeStar ℂ (two_mul (r + 1)).symm (isotropicWedgeFlip r) =
      -hodgeEigenvalue (r + 1) • isotropicWedgeFlip r := by
  have hf : (fun i ↦ isotropicBasis (r + 1)
      (Equiv.swap (.inl (Fin.last r)) (.inr (Fin.last r)) (.inl i))) =
      Fin.snoc (fun i : Fin r ↦ isotropicBasis (r + 1) (.inl i.castSucc))
        (isotropicBasis (r + 1) (.inr (Fin.last r))) := by
    refine funext <| Fin.lastCases (by simp) fun i ↦ ?_
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.castSucc_ne_last]) (by simp), Fin.snoc_castSucc]
  have h := stdHodgeStar_ιMulti_isotropicBasis (r + 1)
    (Equiv.swap (.inl (Fin.last r)) (.inr (Fin.last r))) fun x ↦ by
      simp only [Equiv.swap_apply_def]
      rcases x with i | i <;> by_cases hi : i = Fin.last r <;> simp [hi]
  rw [hf, ← isotropicWedgeFlip_def, Equiv.Perm.sign_swap (by simp)] at h
  simpa using h

end TauCeti
