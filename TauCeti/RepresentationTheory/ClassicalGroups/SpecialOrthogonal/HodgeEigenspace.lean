/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.SpecialOrthogonal.HodgeStar
public import TauCeti.RepresentationTheory.ClassicalGroups.SpecialOrthogonal.IsotropicWedge
public import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.LinearAlgebra.Eigenspace.Quadratic

/-!
# The two halves of the middle exterior power of `ℂ²ʳ`

The Hodge star `⋆` of `ℂ²ʳ`, for the dot product and the volume of the standard basis, is a complex
linear endomorphism of the middle exterior power `⋀ʳ ℂ²ʳ` with square `(-1) ^ (r * r)`. Its
eigenvalues are `±η`, where `η = (-1) ^ (r * (r - 1) / 2) * (-I) ^ r`. Since `⋆` commutes with
`SO(2r)`, the two eigenspaces are subrepresentations, and the middle exterior power is their direct
sum. For `0 < r` an orthogonal reflection exchanges them, so both have half of its dimension.

The signs are fixed by the isotropic basis `uᵢ, vᵢ` of `TauCeti.isotropicBasis`: the vector
`u₀ ∧ ⋯ ∧ u_(r-1)` has eigenvalue `η`, and replacing `u_(r-1)` by `v_(r-1)` gives a vector with
eigenvalue `-η`. These are the vectors whose weights are computed in
`TauCeti.exteriorPower_stdSpecialOrthogonalRep_isotropicWedge` and
`TauCeti.exteriorPower_stdSpecialOrthogonalRep_isotropicWedgeFlip`.

## Main definitions

* `TauCeti.hodgeEigenvalue r`: the scalar `η`.
* `TauCeti.hodgeEigenspace r ε`: for a sign `ε`, the eigenspace of `⋆` for `ε * η`, as a
  subrepresentation of the middle exterior power.
* `TauCeti.hodgeProjection r ε`: the equivariant projection onto it along the other eigenspace.

## Main results

* `TauCeti.isCompl_hodgeEigenspace`: the middle exterior power is the direct sum of the two
  eigenspaces.
* `TauCeti.two_mul_finrank_hodgeEigenspace`: for `0 < r`, each has half the dimension of `⋀ʳ ℂ²ʳ`.
* `TauCeti.stdHodgeStar_isotropicWedge` and `TauCeti.stdHodgeStar_isotropicWedgeFlip`: the
  eigenvalues of the two wedges above.
-/

public section

noncomputable section

open Matrix Module Complex exteriorPower

namespace TauCeti

variable (r : ℕ)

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
theorem hodgeEigenvalue_ne_zero : hodgeEigenvalue r ≠ 0 := by
  simp [hodgeEigenvalue_def]

/-- **The two halves of the middle exterior power of `ℂ²ʳ`**: for a sign `ε`, the eigenspace of the
Hodge star for the eigenvalue `ε * hodgeEigenvalue r`, as a subrepresentation of the `r`-th exterior
power of the standard representation of `SO(2r)`. -/
def hodgeEigenspace (ε : ℤˣ) :
    Subrepresentation ((stdSpecialOrthogonalRep ℂ (2 * r)).exteriorPower r) where
  toSubmodule := Module.End.eigenspace
    (stdHodgeStar ℂ (two_mul r).symm : Module.End ℂ (⋀[ℂ]^r (Fin (2 * r) → ℂ)))
    (ε * hodgeEigenvalue r)
  apply_mem_toSubmodule g x hx := by
    rw [Module.End.mem_eigenspace_iff, LinearEquiv.coe_toLinearMap] at hx ⊢
    rw [stdHodgeStar_exteriorPower_stdSpecialOrthogonalRep, hx, map_smul]

variable {r} in
/-- Membership in `hodgeEigenspace r ε` is the eigenvalue equation `⋆x = (ε * η) • x`. -/
@[simp]
theorem mem_hodgeEigenspace_iff {ε : ℤˣ} {x : ⋀[ℂ]^r (Fin (2 * r) → ℂ)} :
    x ∈ hodgeEigenspace r ε ↔
      stdHodgeStar ℂ (two_mul r).symm x = (ε * hodgeEigenvalue r) • x :=
  Module.End.mem_eigenspace_iff

/-- **The middle exterior power of `ℂ²ʳ` is the direct sum of the two Hodge eigenspaces.** -/
theorem isCompl_hodgeEigenspace :
    IsCompl (hodgeEigenspace r 1) (hodgeEigenspace r (-1)) := by
  refine Subrepresentation.isCompl_toSubmodule.1 <|
    Module.End.isCompl_eigenspace_of_sub_smul_one_mul_eq_zero (LinearMap.ext fun x ↦ ?_) ?_
  · have h := stdHodgeStar_stdHodgeStar ℂ (two_mul r).symm (two_mul r).symm x
    rw [← hodgeEigenvalue_mul_self] at h
    simpa [h, smul_smul, sub_eq_zero] using add_comm _ _
  · simpa [← two_mul] using hodgeEigenvalue_ne_zero r

/-- **The projection onto a Hodge eigenspace**: the `SO(2r)`-equivariant endomorphism
`x ↦ (x + (ε * η)⁻¹ • ⋆x) / 2` of the middle exterior power. It is the projection onto
`hodgeEigenspace r ε` along `hodgeEigenspace r (-ε)`. -/
def hodgeProjection (ε : ℤˣ) :
    ((stdSpecialOrthogonalRep ℂ (2 * r)).exteriorPower r).IntertwiningMap
      ((stdSpecialOrthogonalRep ℂ (2 * r)).exteriorPower r) :=
  (2⁻¹ : ℂ) • (.id _ + (ε * hodgeEigenvalue r)⁻¹ •
    (specialOrthogonalHodgeStar ℂ (two_mul r).symm).toIntertwiningMap)

/-- The formula for `hodgeProjection`. -/
theorem hodgeProjection_apply (ε : ℤˣ) (x : ⋀[ℂ]^r (Fin (2 * r) → ℂ)) :
    hodgeProjection r ε x =
      (2⁻¹ : ℂ) • (x + (ε * hodgeEigenvalue r)⁻¹ • stdHodgeStar ℂ (two_mul r).symm x) := by
  simp [hodgeProjection]

/-- The projection `hodgeProjection r ε` takes its values in `hodgeEigenspace r ε`. -/
theorem hodgeProjection_mem (ε : ℤˣ) (x : ⋀[ℂ]^r (Fin (2 * r) → ℂ)) :
    hodgeProjection r ε x ∈ hodgeEigenspace r ε := by
  have h := stdHodgeStar_stdHodgeStar ℂ (two_mul r).symm (two_mul r).symm x
  have hη : (ε : ℂ) * hodgeEigenvalue r ≠ 0 :=
    mul_ne_zero (by simp) (hodgeEigenvalue_ne_zero r)
  have hsq : (ε : ℂ) * hodgeEigenvalue r * (ε * hodgeEigenvalue r) =
      hodgeEigenvalue r * hodgeEigenvalue r := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  rw [← hodgeEigenvalue_mul_self, ← hsq] at h
  rw [mem_hodgeEigenspace_iff, hodgeProjection_apply, map_smul, map_add, map_smul, h,
    mul_smul (ε * hodgeEigenvalue r : ℂ) (ε * hodgeEigenvalue r), inv_smul_smul₀ hη,
    smul_comm (ε * hodgeEigenvalue r : ℂ) (2⁻¹ : ℂ), smul_add (ε * hodgeEigenvalue r : ℂ),
    smul_inv_smul₀ hη, add_comm]

variable {r} in
/-- The projection `hodgeProjection r ε` fixes the vectors of `hodgeEigenspace r ε`. -/
theorem hodgeProjection_of_mem {ε : ℤˣ} {x : ⋀[ℂ]^r (Fin (2 * r) → ℂ)}
    (hx : x ∈ hodgeEigenspace r ε) : hodgeProjection r ε x = x := by
  have hη : (ε : ℂ) * hodgeEigenvalue r ≠ 0 :=
    mul_ne_zero (by simp) (hodgeEigenvalue_ne_zero r)
  rw [mem_hodgeEigenspace_iff] at hx
  rw [hodgeProjection_apply, hx, inv_smul_smul₀ hη, ← two_smul ℂ x, inv_smul_smul₀ two_ne_zero]

/-- The projections onto the two Hodge eigenspaces add up to the identity. -/
theorem hodgeProjection_add_hodgeProjection_neg (ε : ℤˣ) (x : ⋀[ℂ]^r (Fin (2 * r) → ℂ)) :
    hodgeProjection r ε x + hodgeProjection r (-ε) x = x := by
  rw [hodgeProjection_apply, hodgeProjection_apply]
  push_cast
  rw [neg_mul, inv_neg]
  module

variable {r} in
/-- The kernel of the projection onto one Hodge eigenspace is the other one. -/
theorem hodgeProjection_eq_zero_iff {ε : ℤˣ} {x : ⋀[ℂ]^r (Fin (2 * r) → ℂ)} :
    hodgeProjection r ε x = 0 ↔ x ∈ hodgeEigenspace r (-ε) := by
  have h := hodgeProjection_add_hodgeProjection_neg r ε x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [hx, zero_add] at h
    exact h ▸ hodgeProjection_mem r (-ε) x
  · rwa [hodgeProjection_of_mem hx, add_eq_right] at h

variable {r} in
/-- An orthogonal transformation of determinant `-1` exchanges the two Hodge eigenspaces. -/
theorem exteriorPower_stdOrthogonalRep_mem_hodgeEigenspace_neg {ε : ℤˣ}
    {g : Matrix.orthogonalGroup (Fin (2 * r)) ℂ}
    (hg : (g : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ).det = -1)
    {x : ⋀[ℂ]^r (Fin (2 * r) → ℂ)} (hx : x ∈ hodgeEigenspace r ε) :
    (stdOrthogonalRep ℂ (2 * r)).exteriorPower r g x ∈ hodgeEigenspace r (-ε) := by
  rw [mem_hodgeEigenspace_iff] at hx ⊢
  rw [stdHodgeStar_exteriorPower_stdOrthogonalRep, hx, hg, map_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- **The dimension of the Hodge eigenspaces**: for `0 < r`, each has half the dimension
`(2r).choose r` of the middle exterior power. For `r = 0` this fails, as `⋀⁰` is a line. -/
theorem two_mul_finrank_hodgeEigenspace (hr : 0 < r) (ε : ℤˣ) :
    2 * finrank ℂ (hodgeEigenspace r ε).toSubmodule = (2 * r).choose r := by
  let s := orthogonalDiagonalReflection ℂ (⟨0, by omega⟩ : Fin (2 * r))
  have hs := det_orthogonalDiagonalReflection ℂ (⟨0, by omega⟩ : Fin (2 * r))
  have hinj : Function.Injective ((stdOrthogonalRep ℂ (2 * r)).exteriorPower r s) :=
    (Representation.apply_bijective _ s).injective
  have hle (δ : ℤˣ) : finrank ℂ (hodgeEigenspace r δ).toSubmodule ≤
      finrank ℂ (hodgeEigenspace r (-δ)).toSubmodule :=
    LinearMap.finrank_le_finrank_of_injective <| (LinearMap.injective_restrict_iff
      fun _ hx ↦ exteriorPower_stdOrthogonalRep_mem_hodgeEigenspace_neg hs hx).2 <| by
        rw [LinearMap.ker_eq_bot.2 hinj]
        exact disjoint_bot_right
  have hadd := Submodule.finrank_add_eq_of_isCompl
    (Subrepresentation.isCompl_toSubmodule.2 (isCompl_hodgeEigenspace r))
  rw [exteriorPower.finrank_eq, finrank_fin_fun] at hadd
  have h₁ := hle 1
  have h₂ := hle (-1)
  rw [neg_neg] at h₂
  rcases Int.units_eq_one_or ε with rfl | rfl <;> omega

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
theorem stdHodgeStar_isotropicWedge :
    stdHodgeStar ℂ (two_mul r).symm (isotropicWedge r le_rfl) =
      hodgeEigenvalue r • isotropicWedge r le_rfl := by
  simpa [isotropicWedge_def] using stdHodgeStar_ιMulti_isotropicBasis r 1 fun _ ↦ rfl

/-- The Hodge star of `ℂ²ʳ⁺²` multiplies `u₀ ∧ ⋯ ∧ u_(r-1) ∧ v_r` by `-η`. -/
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

/-- The wedge `u₀ ∧ ⋯ ∧ u_(r-1)` lies in the Hodge eigenspace of sign `1`. -/
theorem isotropicWedge_mem_hodgeEigenspace :
    isotropicWedge r le_rfl ∈ hodgeEigenspace r 1 := by
  simp [stdHodgeStar_isotropicWedge]

/-- The wedge `u₀ ∧ ⋯ ∧ u_(r-1) ∧ v_r` lies in the Hodge eigenspace of sign `-1`. -/
theorem isotropicWedgeFlip_mem_hodgeEigenspace :
    isotropicWedgeFlip r ∈ hodgeEigenspace (r + 1) (-1) := by
  simp [stdHodgeStar_isotropicWedgeFlip]

end TauCeti
