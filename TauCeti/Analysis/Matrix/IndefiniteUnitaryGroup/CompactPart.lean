/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Accretive
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.NoncompactPart
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Polar
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Analysis.Normed.Group.Pi
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Diagonal.Sign
import TauCeti.Topology.Instances.Matrix

/-!
# Strict accretivity of `a_g⁻¹ g` in an indefinite unitary group

Let `ε : n → ℤˣ` be a sign assignment and `J = diagonal (fun i ↦ (ε i : ℂ))`. For a complex
matrix `g` preserving the hermitian form of `J` (`gᴴ * J * g = J`), the compact part
`a_g = Matrix.compactPart ε g`, the block diagonal part of `g` for the splitting of the indices by
sign, is invertible and `a_g⁻¹ * g` is strictly accretive. Indeed `J * g * J = g⁻¹ᴴ`, so
`a_g = (g + J * g * J) / 2` and `g⁻¹ * a_g = (1 + (g * J)ᴴ * (g * J)) / 2` is positive definite;
hence `a_g⁻¹ * g`, the inverse of a strictly accretive matrix, is strictly accretive.

This factorization `g = a_g * (a_g⁻¹ * g)` of `g` into an invertible block diagonal matrix and a
strictly accretive one is what makes the products of principal minors
`Matrix.principalMinorProd (kᴴ * (a_g⁻¹ * g) * k) w`, for unitary block diagonal `k`, nonzero
(`Matrix.IsStrictlyAccretive.principalMinorProd_ne_zero`), and it persists for matrices near `g`
(`Matrix.IsStrictlyAccretive.eventually_nhds_mul_left`).

## Main results

* `Matrix.isStrictlyAccretive_inv_compactPart_mul`: if `gᴴ * J * g = J`, then
  `(compactPart ε g)⁻¹ * g` is strictly accretive.
* `Matrix.IsStrictlyAccretive.eventually_nhds_inv_compactPart_mul`: this normalization is
  strictly accretive near any matrix where it is strictly accretive.
* `Matrix.PosDef.det_compactPart_eq_prod`: for positive definite `z` preserving `J` over `ℝ` or `ℂ`,
  `(compactPart ε z).det = ∏ x, (λ x + (λ x)⁻¹) / 2` for the eigenvalues `λ` of `z`.
* `Matrix.sq_le_norm_det_compactPart`: for `g` preserving `J` over `ℝ` or `ℂ`,
  `(‖g‖ / 2) ^ 2 ≤ ‖(compactPart ε g).det‖` in the `L²` operator norm.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): `Matrix.isStrictlyAccretive_inv_compactPart_mul`
  is adapted from `New.isAccretive_blockDiagPart_inv_mul` in
  `src/Lib/General/LinearAlgebra/PolarDecomposition.lean`, and `Matrix.sq_le_norm_det_compactPart`
  is adapted from `New.sq_le_norm_det_blockDiagPart` in
  `src/Lib/DiscreteSeries/FlenstedJensen/SquareIntegrability.lean`, with `New.blockDiagPart`
  replaced by `Matrix.compactPart` and `New.USign ε` by the hypothesis `gᴴ * J * g = J` (and
  generalized to `[RCLike 𝕜]`).
-/

public section

open scoped ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For `g` preserving `J = diagonal (fun i ↦ (ε i : ℂ))` (`gᴴ * J * g = J`) and its compact part
`a_g = compactPart ε g`, the matrix `a_g⁻¹ * g` is strictly accretive. In particular its
determinant is nonzero, so `a_g` is invertible. -/
theorem isStrictlyAccretive_inv_compactPart_mul (ε : n → ℤˣ) {g : Matrix n n ℂ}
    (hg : gᴴ * diagonal (fun i ↦ (ε i : ℂ)) * g = diagonal (fun i ↦ (ε i : ℂ))) :
    ((compactPart ε g)⁻¹ * g).IsStrictlyAccretive := by
  set J : Matrix n n ℂ := diagonal fun i ↦ (ε i : ℂ) with hJ
  -- Each sign squares to one and is real.
  have hJJ : J * J = 1 := TauCeti.diagonal_intCast_units_mul_self ε
  have hJ_star : Jᴴ = J := by simp [hJ, diagonal_conjTranspose]
  -- The compact part keeps the entries on which `g` and `J * g * J` agree.
  have hc : compactPart ε g = (2 : ℂ)⁻¹ • (g + J * g * J) :=
    compactPart_eq_inv_two_smul ε g
  have hleft : J * gᴴ * J * g = 1 := diagonal_mul_conjTranspose_mul_diagonal_mul_self ε hg
  have hleft' : J * (gᴴ * (J * g)) = 1 := by simpa only [Matrix.mul_assoc] using hleft
  have hJJ' (M : Matrix n n ℂ) : J * (J * M) = M := by rw [← Matrix.mul_assoc, hJJ, Matrix.one_mul]
  have key : g⁻¹ * compactPart ε g = (2 : ℂ)⁻¹ • (1 + (g * J)ᴴ * (g * J)) := by
    rw [inv_eq_left_inv hleft, hc]
    simp only [Matrix.mul_smul, Matrix.mul_add, conjTranspose_mul, hJ_star, Matrix.mul_assoc,
      hleft', hJJ']
  have hpos : (g⁻¹ * compactPart ε g).PosDef := by
    rw [key]
    exact (PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self _)).smul (by norm_num)
  exact isStrictlyAccretive_inv_mul_comm.mp hpos.isStrictlyAccretive

open scoped Matrix.Norms.Operator Topology in
/-- Strict accretivity of the compact-part normalization persists in a neighborhood. -/
theorem IsStrictlyAccretive.eventually_nhds_inv_compactPart_mul {ε : n → ℤˣ} {g : Matrix n n ℂ}
    (hg : ((compactPart ε g)⁻¹ * g).IsStrictlyAccretive) :
    ∀ᶠ x in 𝓝 g, ((compactPart ε x)⁻¹ * x).IsStrictlyAccretive := by
  have hc : Continuous (compactPart ε : Matrix n n ℂ → Matrix n n ℂ) := by
    simp only [funext (compactPart_eq_inv_two_smul ε)]
    fun_prop
  exact ((ContinuousAt.matrix_inv hc.continuousAt hg.det_ne_zero_of_inv_mul).mul
    continuousAt_id).eventually hg.eventually_nhds

/-- **The determinant of the compact part of a positive definite matrix.** For positive definite `z`
preserving `J = diagonal (fun i ↦ (ε i : 𝕜))` (`zᴴ * J * z = J`), the determinant of
`compactPart ε z` is the product of `(λ x + (λ x)⁻¹) / 2` over the eigenvalues `λ` of `z`. -/
theorem PosDef.det_compactPart_eq_prod {𝕜 : Type*} [RCLike 𝕜] {ε : n → ℤˣ} {z : Matrix n n 𝕜}
    (hz : z.PosDef)
    (hz_form : zᴴ * diagonal (fun i ↦ (ε i : 𝕜)) * z = diagonal (fun i ↦ (ε i : 𝕜))) :
    (compactPart ε z).det =
      ((∏ x, (hz.1.eigenvalues x + (hz.1.eigenvalues x)⁻¹) / 2 : ℝ) : 𝕜) := by
  have hJ : diagonal (fun i ↦ (ε i : 𝕜)) * z * diagonal (fun i ↦ (ε i : 𝕜)) = z⁻¹ := by
    have h := diagonal_mul_conjTranspose_mul_diagonal_mul_self ε hz_form
    rw [hz.1.eq] at h
    exact (inv_eq_left_inv h).symm
  have hinv := hz.1.inv_sub_smul_one_eq_conjStarAlgAut_diagonal (spectrum.zero_notMem 𝕜 hz.isUnit)
  simp only [zero_smul, sub_zero] at hinv
  have hcompact : compactPart ε z = Unitary.conjStarAlgAut 𝕜 _ hz.1.eigenvectorUnitary
      (diagonal fun x ↦ (((hz.1.eigenvalues x + (hz.1.eigenvalues x)⁻¹) / 2 : ℝ) : 𝕜)) := by
    calc compactPart ε z = (2 : 𝕜)⁻¹ • (z + z⁻¹) := by rw [compactPart_eq_inv_two_smul, hJ]
      _ = (2 : 𝕜)⁻¹ • (Unitary.conjStarAlgAut 𝕜 _ hz.1.eigenvectorUnitary
            (diagonal (RCLike.ofReal ∘ hz.1.eigenvalues)) + z⁻¹) :=
          congrArg (fun M ↦ (2 : 𝕜)⁻¹ • (M + z⁻¹)) hz.1.spectral_theorem
      _ = _ := by
          rw [hinv, ← map_add, ← map_smul, diagonal_add, ← diagonal_smul]
          congr 2
          funext x
          simp [div_eq_inv_mul, map_ofNat]
  rw [hcompact, Unitary.conjStarAlgAut_apply,
    det_conj_of_mul_eq_one (Unitary.coe_mul_star_self _) (Unitary.coe_star_mul_self _),
    det_diagonal, RCLike.ofReal_prod]

section OperatorNorm

open scoped Matrix.Norms.L2Operator

/-- Positive-definite case of `Matrix.sq_le_norm_det_compactPart`: both `‖z‖` and `‖z‖⁻¹` are
eigenvalues of `z`, and every factor `(λ x + (λ x)⁻¹) / 2` is at least `1`. -/
private theorem sq_le_norm_det_compactPart_of_posDef {𝕜 : Type*} [RCLike 𝕜] [Nonempty n]
    (ε : n → ℤˣ) {z : GL n 𝕜}
    (hz_mem : z ∈ unitaryGroupOf (diagonal fun i ↦ (ε i : 𝕜)))
    (hz_pos : (z : Matrix n n 𝕜).PosDef) :
    (‖(z : Matrix n n 𝕜)‖ / 2) ^ 2 ≤ ‖(compactPart ε (z : Matrix n n 𝕜)).det‖ := by
  have hJ_u : diagonal (fun i ↦ (ε i : 𝕜)) ∈ unitary (Matrix n n 𝕜) :=
    TauCeti.diagonal_intCast_units_mem_unitary ε
  let ev : n → ℝ := hz_pos.1.eigenvalues
  have hev (x : n) : 0 < ev x := hz_pos.eigenvalues_pos x
  obtain ⟨i, hi⟩ := Pi.exists_norm_apply_eq_norm ev
  rw [Real.norm_of_nonneg (hev i).le, ← hz_pos.1.l2_opNorm_eq_norm_eigenvalues] at hi
  obtain ⟨j, hj⟩ := Pi.exists_norm_apply_eq_norm fun x ↦ ((ev x : 𝕜) - 0)⁻¹
  rw [← hz_pos.1.l2_opNorm_inv_sub_smul_one (spectrum.zero_notMem 𝕜 hz_pos.isUnit), zero_smul,
    sub_zero, sub_zero, norm_inv, RCLike.norm_of_nonneg (hev j).le, ← coe_units_inv,
    norm_val_inv_of_mem_unitaryGroupOf hJ_u hz_mem] at hj
  have h_factor (x : n) : 1 ≤ (ev x + (ev x)⁻¹) / 2 := by
    linarith [two_mul_le_add_mul_sq (a := (1 : ℝ)) (b := 1) (hev x)]
  have hz_one : 1 ≤ ‖(z : Matrix n n 𝕜)‖ := one_le_norm_val_of_mem_unitaryGroupOf hJ_u hz_mem
  rw [hz_pos.det_compactPart_eq_prod (mem_unitaryGroupOf_iff.1 hz_mem), RCLike.norm_ofReal,
    abs_of_nonneg (Finset.prod_nonneg fun x _ ↦ zero_le_one.trans (h_factor x))]
  rcases eq_or_ne i j with rfl | hne
  · have h1 : ‖(z : Matrix n n 𝕜)‖ = 1 := by
      have hle := inv_le_one_of_one_le₀ hz_one
      rw [← hi, hj] at hle
      exact le_antisymm hle hz_one
    rw [h1]
    exact (by norm_num : ((1 : ℝ) / 2) ^ 2 ≤ 1).trans (Finset.one_le_prod₀ fun x _ ↦ h_factor x)
  · calc (‖(z : Matrix n n 𝕜)‖ / 2) ^ 2
        ≤ ((ev i + (ev i)⁻¹) / 2) * ((ev j + (ev j)⁻¹) / 2) := by
          rw [hj, hi, sq]
          have := (hev j).le
          have := inv_nonneg.2 (norm_nonneg (z : Matrix n n 𝕜))
          gcongr <;> linarith
      _ = ∏ x ∈ ({i, j} : Finset n), (ev x + (ev x)⁻¹) / 2 := by
          rw [Finset.prod_pair hne]
      _ ≤ ∏ x, (ev x + (ev x)⁻¹) / 2 :=
          Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
            (fun x _ ↦ zero_le_one.trans (h_factor x)) fun x _ _ ↦ h_factor x

/-- For `g` preserving `J = diagonal (fun i ↦ (ε i : 𝕜))` (`gᴴ * J * g = J`) over `ℝ` or `ℂ`,
the determinant of its compact part `a_g = compactPart ε g` satisfies
`(‖g‖ / 2) ^ 2 ≤ ‖a_g.det‖` in the `L²` operator norm. -/
theorem sq_le_norm_det_compactPart {𝕜 : Type*} [RCLike 𝕜] (ε : n → ℤˣ)
    {g : Matrix n n 𝕜}
    (hg : gᴴ * diagonal (fun i ↦ (ε i : 𝕜)) * g = diagonal (fun i ↦ (ε i : 𝕜))) :
    (‖g‖ / 2) ^ 2 ≤ ‖(compactPart ε g).det‖ := by
  cases isEmpty_or_nonempty n
  · simp [Subsingleton.elim g 0]
  set J : Matrix n n 𝕜 := diagonal fun i ↦ (ε i : 𝕜)
  have hJJ : J * J = 1 := TauCeti.diagonal_intCast_units_mul_self ε
  have hleft : J * gᴴ * J * g = 1 := diagonal_mul_conjTranspose_mul_diagonal_mul_self ε hg
  let gu : GL n 𝕜 := ⟨g, J * gᴴ * J, mul_eq_one_comm.1 hleft, hleft⟩
  obtain ⟨k, hk_mem, hk_u, z, hz_mem, hz_pos, hkz⟩ :=
    unitaryGroupOf.exists_unitary_mul_posDef_eq hJJ
      (show gu ∈ unitaryGroupOf J from mem_unitaryGroupOf_iff.2 hg)
  have hgkz : g = (k : Matrix n n 𝕜) * (z : Matrix n n 𝕜) := congrArg Units.val hkz
  have hk_comm : (k : Matrix n n 𝕜) * J = J * (k : Matrix n n 𝕜) :=
    ((commute_unitary_iff_star_left_conjugate hk_u).2 (mem_unitaryGroupOf_iff.1 hk_mem)).eq
  have hk_compact : compactPart ε (k : Matrix n n 𝕜) = (k : Matrix n n 𝕜) := by
    rw [compactPart_eq_inv_two_smul, ← hk_comm, Matrix.mul_assoc, hJJ, Matrix.mul_one,
      ← two_smul 𝕜, inv_smul_smul₀ two_ne_zero]
  rw [hgkz, CStarRing.norm_mem_unitary_mul _ hk_u,
    compactPart_mul_of_compactPart_eq_left hk_compact, det_mul, norm_mul,
    CStarRing.norm_of_mem_unitary (det_of_mem_unitary hk_u), one_mul]
  exact sq_le_norm_det_compactPart_of_posDef ε hz_mem hz_pos

end OperatorNorm

end Matrix
