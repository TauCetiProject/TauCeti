/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.SpecialOrthogonal.Hodge.Star
public import TauCeti.RepresentationTheory.ClassicalGroups.SpecialOrthogonal.Isotropic.Wedge
public import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.LinearAlgebra.Eigenspace.Anticommute
import TauCeti.LinearAlgebra.Eigenspace.Quadratic
import TauCeti.RepresentationTheory.Subrepresentation.GenEigenspace

/-!
# The two halves of the middle exterior power of `ℂ²ʳ`

The Hodge star `⋆` of `ℂ²ʳ`, for the dot product and the volume of the standard basis, is a complex
linear endomorphism of the middle exterior power `⋀ʳ ℂ²ʳ` with square `(-1) ^ (r * r) = η ^ 2`,
where `η = (-1) ^ (r * (r - 1) / 2) * (-I) ^ r`. Since `⋆` commutes with `SO(2r)`, its eigenspaces
for `η` and `-η` are subrepresentations, and the middle exterior power is their direct sum. For
`0 < r` an orthogonal reflection exchanges them, so both have half of its dimension and both `η`
and `-η` are eigenvalues. For `r = 0` the Hodge star is the identity of the line `⋀⁰`, `η = 1`, and
the eigenspace for `-η` is zero.

The signs are fixed by the isotropic basis `uᵢ, vᵢ` of `TauCeti.isotropicBasis`: the vector
`u₀ ∧ ⋯ ∧ u_(r-1)` has eigenvalue `η`, and, for `0 < r`, replacing `u_(r-1)` by `v_(r-1)` gives a
vector with eigenvalue `-η`. These are the vectors whose weights are computed in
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
* `TauCeti.hodgeProjection_toLinearMap`: `hodgeProjection` is the projection attached to this
  decomposition.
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
@[simp]
theorem hodgeEigenvalue_ne_zero : hodgeEigenvalue r ≠ 0 := by
  simp [hodgeEigenvalue_def]

private theorem neg_mul_hodgeEigenvalue (ε : ℤˣ) :
    ((-ε : ℤˣ) : ℂ) * hodgeEigenvalue r = -(ε * hodgeEigenvalue r) := by
  simp

/-- **The two halves of the middle exterior power of `ℂ²ʳ`**: for a sign `ε`, the subspace on which
the Hodge star acts by the scalar `ε * hodgeEigenvalue r`, as a subrepresentation of the `r`-th
exterior power of the standard representation of `SO(2r)`. It is nonzero except for `r = 0` and
`ε = -1`. -/
def hodgeEigenspace (ε : ℤˣ) :
    Subrepresentation ((stdSpecialOrthogonalRep ℂ (2 * r)).exteriorPower r) :=
  Representation.genEigenspaceSubrepresentation _
    (S := (stdHodgeStar ℂ (two_mul r).symm : Module.End ℂ (⋀[ℂ]^r (Fin (2 * r) → ℂ))))
    (fun g ↦ LinearMap.ext
      (stdHodgeStar_exteriorPower_stdSpecialOrthogonalRep ℂ (two_mul r).symm g))
    (ε * hodgeEigenvalue r) 1

/-- The underlying submodule of `hodgeEigenspace r ε` is the eigenspace of the Hodge star for
`ε * hodgeEigenvalue r`. -/
@[simp]
theorem hodgeEigenspace_toSubmodule (ε : ℤˣ) :
    (hodgeEigenspace r ε).toSubmodule = Module.End.eigenspace
      (stdHodgeStar ℂ (two_mul r).symm : Module.End ℂ (⋀[ℂ]^r (Fin (2 * r) → ℂ)))
      (ε * hodgeEigenvalue r) :=
  Representation.toSubmodule_genEigenspaceSubrepresentation _ _ _ _

variable {r} in
/-- Membership in `hodgeEigenspace r ε` is the eigenvalue equation `⋆x = (ε * η) • x`. -/
@[simp]
theorem mem_hodgeEigenspace_iff {ε : ℤˣ} {x : ⋀[ℂ]^r (Fin (2 * r) → ℂ)} :
    x ∈ hodgeEigenspace r ε ↔
      stdHodgeStar ℂ (two_mul r).symm x = (ε * hodgeEigenvalue r) • x := by
  rw [← Subrepresentation.mem_toSubmodule, hodgeEigenspace_toSubmodule,
    Module.End.mem_eigenspace_iff, LinearEquiv.coe_toLinearMap]

/-- **The middle exterior power of `ℂ²ʳ` is the direct sum of the two Hodge eigenspaces.** -/
theorem isCompl_hodgeEigenspace (ε : ℤˣ) :
    IsCompl (hodgeEigenspace r ε) (hodgeEigenspace r (-ε)) := by
  have hsq : (ε : ℂ) * hodgeEigenvalue r * (ε * hodgeEigenvalue r) = (-1) ^ (r * r) := by
    rw [← hodgeEigenvalue_mul_self]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have hstar : (stdHodgeStar ℂ (two_mul r).symm : Module.End ℂ (⋀[ℂ]^r (Fin (2 * r) → ℂ))) *
      stdHodgeStar ℂ (two_mul r).symm = (ε * hodgeEigenvalue r * (ε * hodgeEigenvalue r)) • 1 :=
    LinearMap.ext fun x ↦ by
      rw [hsq]
      exact stdHodgeStar_stdHodgeStar ℂ (two_mul r).symm (two_mul r).symm x
  rw [← Subrepresentation.isCompl_toSubmodule, hodgeEigenspace_toSubmodule,
    hodgeEigenspace_toSubmodule, neg_mul_hodgeEigenvalue]
  refine Module.End.isCompl_eigenspace_of_sub_smul_one_mul_eq_zero
    ((sub_smul_one_mul_sub_smul_one_eq_zero_iff
      (A := Module.End ℂ (⋀[ℂ]^r (Fin (2 * r) → ℂ)))).mpr ?_) (by simp [← two_mul])
  rw [hstar]
  module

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

/-- The underlying linear map of `hodgeProjection r ε` is the projection onto `hodgeEigenspace r ε`
along `hodgeEigenspace r (-ε)`. -/
theorem hodgeProjection_toLinearMap (ε : ℤˣ) :
    (hodgeProjection r ε).toLinearMap =
      (hodgeEigenspace r ε).toSubmodule.projection (hodgeEigenspace r (-ε)).toSubmodule
        (Subrepresentation.isCompl_toSubmodule.2 (isCompl_hodgeEigenspace r ε)) := by
  have hη : (ε : ℂ) * hodgeEigenvalue r ≠ 0 := by simp
  have hc := Subrepresentation.isCompl_toSubmodule.2 (isCompl_hodgeEigenspace r ε)
  -- By linearity it is enough to evaluate the formula on the two eigenspaces.
  have hpos {y} (hy : y ∈ hodgeEigenspace r ε) : hodgeProjection r ε y = y := by
    rw [mem_hodgeEigenspace_iff] at hy
    rw [hodgeProjection_apply, hy, inv_smul_smul₀ hη]
    module
  have hneg {z} (hz : z ∈ hodgeEigenspace r (-ε)) : hodgeProjection r ε z = 0 := by
    rw [mem_hodgeEigenspace_iff, neg_mul_hodgeEigenvalue] at hz
    rw [hodgeProjection_apply, hz, smul_smul, mul_neg, inv_mul_cancel₀ hη]
    module
  refine LinearMap.ext fun x ↦ ?_
  conv_lhs => rw [← Submodule.projection_add_projection_eq_self hc x]
  rw [map_add, Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.toLinearMap_apply, hpos (Submodule.projection_apply_mem hc x),
    hneg (Submodule.projection_apply_mem hc.symm x), add_zero]

/-- The projection `hodgeProjection r ε` takes its values in `hodgeEigenspace r ε`. -/
theorem hodgeProjection_mem (ε : ℤˣ) (x : ⋀[ℂ]^r (Fin (2 * r) → ℂ)) :
    hodgeProjection r ε x ∈ hodgeEigenspace r ε := by
  rw [← Representation.IntertwiningMap.toLinearMap_apply, hodgeProjection_toLinearMap]
  exact Submodule.projection_apply_mem _ x

variable {r} in
/-- The projection `hodgeProjection r ε` fixes the vectors of `hodgeEigenspace r ε`. -/
theorem hodgeProjection_of_mem {ε : ℤˣ} {x : ⋀[ℂ]^r (Fin (2 * r) → ℂ)}
    (hx : x ∈ hodgeEigenspace r ε) : hodgeProjection r ε x = x := by
  rw [← Representation.IntertwiningMap.toLinearMap_apply, hodgeProjection_toLinearMap]
  exact Submodule.projection_apply_of_mem_left _ hx

/-- Applying `hodgeProjection r ε` twice is the same as applying it once. -/
@[simp]
theorem hodgeProjection_hodgeProjection (ε : ℤˣ) (x : ⋀[ℂ]^r (Fin (2 * r) → ℂ)) :
    hodgeProjection r ε (hodgeProjection r ε x) = hodgeProjection r ε x :=
  hodgeProjection_of_mem (hodgeProjection_mem r ε x)

/-- The projections onto the two Hodge eigenspaces add up to the identity. -/
theorem hodgeProjection_add_hodgeProjection_neg (ε : ℤˣ) (x : ⋀[ℂ]^r (Fin (2 * r) → ℂ)) :
    hodgeProjection r ε x + hodgeProjection r (-ε) x = x := by
  simp only [← Representation.IntertwiningMap.toLinearMap_apply, hodgeProjection_toLinearMap,
    neg_neg]
  exact Submodule.projection_add_projection_eq_self _ x

variable {r} in
/-- The projection onto one Hodge eigenspace vanishes exactly on the other one. -/
theorem hodgeProjection_eq_zero_iff {ε : ℤˣ} {x : ⋀[ℂ]^r (Fin (2 * r) → ℂ)} :
    hodgeProjection r ε x = 0 ↔ x ∈ hodgeEigenspace r (-ε) := by
  rw [← Representation.IntertwiningMap.toLinearMap_apply, hodgeProjection_toLinearMap]
  exact Submodule.projection_apply_eq_zero_iff _

/-- The range of `hodgeProjection r ε` is `hodgeEigenspace r ε`. -/
@[simp]
theorem range_hodgeProjection (ε : ℤˣ) : (hodgeProjection r ε).range = hodgeEigenspace r ε :=
  Subrepresentation.toSubmodule_injective <| by
    simp only [Representation.IntertwiningMap.range, hodgeProjection_toLinearMap,
      Submodule.range_projection]

/-- The kernel of `hodgeProjection r ε` is `hodgeEigenspace r (-ε)`. -/
@[simp]
theorem ker_hodgeProjection (ε : ℤˣ) : (hodgeProjection r ε).ker = hodgeEigenspace r (-ε) :=
  Subrepresentation.toSubmodule_injective <| by
    simp only [Representation.IntertwiningMap.ker, hodgeProjection_toLinearMap,
      Submodule.ker_projection]

variable {r} in
/-- The Hodge star of the middle exterior power anticommutes with the orthogonal transformations of
determinant `-1`. -/
private theorem stdHodgeStar_mul_add_mul_stdHodgeStar_eq_zero
    {g : Matrix.orthogonalGroup (Fin (2 * r)) ℂ}
    (hg : (g : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ).det = -1) :
    (stdHodgeStar ℂ (two_mul r).symm : Module.End ℂ (⋀[ℂ]^r (Fin (2 * r) → ℂ))) *
        (stdOrthogonalRep ℂ (2 * r)).exteriorPower r g +
      (stdOrthogonalRep ℂ (2 * r)).exteriorPower r g *
        (stdHodgeStar ℂ (two_mul r).symm : Module.End ℂ (⋀[ℂ]^r (Fin (2 * r) → ℂ))) = 0 :=
  LinearMap.ext fun x ↦ by
    have h := stdHodgeStar_exteriorPower_stdOrthogonalRep ℂ (two_mul r).symm g x
    rw [hg] at h
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearEquiv.coe_toLinearMap, h,
      LinearMap.zero_apply]
    module

variable {r} in
/-- An orthogonal transformation of determinant `-1` exchanges the two Hodge eigenspaces. -/
theorem exteriorPower_stdOrthogonalRep_mem_hodgeEigenspace_neg {ε : ℤˣ}
    {g : Matrix.orthogonalGroup (Fin (2 * r)) ℂ}
    (hg : (g : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ).det = -1)
    {x : ⋀[ℂ]^r (Fin (2 * r) → ℂ)} (hx : x ∈ hodgeEigenspace r ε) :
    (stdOrthogonalRep ℂ (2 * r)).exteriorPower r g x ∈ hodgeEigenspace r (-ε) := by
  rw [← Subrepresentation.mem_toSubmodule, hodgeEigenspace_toSubmodule] at hx ⊢
  rw [neg_mul_hodgeEigenvalue]
  exact Module.End.mapsTo_genEigenspace_neg_of_anticommute
    (stdHodgeStar_mul_add_mul_stdHodgeStar_eq_zero hg) (ε * hodgeEigenvalue r) 1 hx

/-- **The dimension of the Hodge eigenspaces**: for `0 < r`, each has half the dimension
`(2r).choose r` of the middle exterior power. For `r = 0` this fails, as `⋀⁰` is a line. -/
theorem two_mul_finrank_hodgeEigenspace (hr : 0 < r) (ε : ℤˣ) :
    2 * finrank ℂ (hodgeEigenspace r ε).toSubmodule = (2 * r).choose r := by
  have hs := det_orthogonalDiagonalReflection ℂ (⟨0, by omega⟩ : Fin (2 * r))
  have heq := Module.End.finrank_genEigenspace_neg_of_anticommute
    (.ofBijective _ (Representation.apply_bijective
      ((stdOrthogonalRep ℂ (2 * r)).exteriorPower r) _))
    (stdHodgeStar_mul_add_mul_stdHodgeStar_eq_zero hs) (ε * hodgeEigenvalue r) 1
  have hadd := Submodule.finrank_add_eq_of_isCompl
    (Subrepresentation.isCompl_toSubmodule.2 (isCompl_hodgeEigenspace r ε))
  rw [exteriorPower.finrank_eq, finrank_fin_fun, hodgeEigenspace_toSubmodule,
    hodgeEigenspace_toSubmodule, neg_mul_hodgeEigenvalue] at hadd
  rw [hodgeEigenspace_toSubmodule, two_mul, ← hadd]
  exact congrArg _ heq.symm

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

/-- The wedge `u₀ ∧ ⋯ ∧ u_(r-1)` lies in the Hodge eigenspace of sign `1`. -/
theorem isotropicWedge_mem_hodgeEigenspace :
    isotropicWedge r le_rfl ∈ hodgeEigenspace r 1 := by
  simp

/-- The wedge `u₀ ∧ ⋯ ∧ u_(r-1) ∧ v_r` lies in the Hodge eigenspace of sign `-1`. -/
theorem isotropicWedgeFlip_mem_hodgeEigenspace :
    isotropicWedgeFlip r ∈ hodgeEigenspace (r + 1) (-1) := by
  simp

end TauCeti
