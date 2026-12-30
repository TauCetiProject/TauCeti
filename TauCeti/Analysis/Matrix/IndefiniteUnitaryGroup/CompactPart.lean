/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Accretive
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.NoncompactPart
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Polar
import TauCeti.LinearAlgebra.Matrix.Diagonal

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

open scoped ComplexOrder Matrix.Norms.L2Operator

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

/-- Spectral factorization of the inverse of a positive definite matrix. -/
private theorem posDef_inv_eq_spectral {𝕜 : Type*} [RCLike 𝕜] {z : Matrix n n 𝕜}
    (hz : z.PosDef) :
    z⁻¹ = (hz.1.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun x ↦ ((hz.1.eigenvalues x)⁻¹ : 𝕜)) *
      star (hz.1.eigenvectorUnitary : Matrix n n 𝕜) := by
  let U := hz.1.eigenvectorUnitary
  let ev : n → ℝ := hz.1.eigenvalues
  have hz_eq : z = (U : Matrix n n 𝕜) * diagonal (RCLike.ofReal ∘ ev) *
      star (U : Matrix n n 𝕜) := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply] using hz.1.spectral_theorem
  refine inv_eq_right_inv ?_
  calc z * ((U : Matrix n n 𝕜) * diagonal (fun x ↦ ((ev x)⁻¹ : 𝕜)) * star (U : Matrix n n 𝕜))
      = (U : Matrix n n 𝕜) * diagonal (RCLike.ofReal ∘ ev) * star (U : Matrix n n 𝕜) *
          ((U : Matrix n n 𝕜) * diagonal (fun x ↦ ((ev x)⁻¹ : 𝕜)) * star (U : Matrix n n 𝕜)) := by
        rw [hz_eq]
    _ = (U : Matrix n n 𝕜) * (diagonal (RCLike.ofReal ∘ ev) *
          (star (U : Matrix n n 𝕜) * (U : Matrix n n 𝕜)) *
          diagonal (fun x ↦ ((ev x)⁻¹ : 𝕜))) * star (U : Matrix n n 𝕜) := by
        simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n 𝕜) * diagonal (fun _ ↦ (1 : 𝕜)) * star (U : Matrix n n 𝕜) := by
        rw [Unitary.coe_star_mul_self, Matrix.mul_one, diagonal_mul_diagonal]
        congr 2; congr 1; funext x
        simp only [Function.comp_apply, ← map_inv₀, ← map_mul]
        rw [mul_inv_cancel₀ (hz.eigenvalues_pos x).ne', map_one]
    _ = 1 := by rw [diagonal_one, Matrix.mul_one, (Unitary.mem_iff.1 U.property).2]

/-- For positive definite `z` preserving `J = diagonal (fun i ↦ (ε i : 𝕜))`, `compactPart ε z`
has determinant norm `∏ x, 2⁻¹ * (ev x + (ev x)⁻¹)` in terms of the eigenvalues `ev` of `z`. -/
private theorem norm_det_compactPart_of_posDef {𝕜 : Type*} [RCLike 𝕜] (ε : n → ℤˣ) {z : GL n 𝕜}
    (hz_mem : z ∈ unitaryGroupOf (diagonal fun i ↦ (ε i : 𝕜)))
    (hz_pos : (z : Matrix n n 𝕜).PosDef) :
    ‖(compactPart ε (z : Matrix n n 𝕜)).det‖ =
      ∏ x : n, (2 : ℝ)⁻¹ * (hz_pos.1.eigenvalues x + (hz_pos.1.eigenvalues x)⁻¹) := by
  set J : Matrix n n 𝕜 := diagonal fun i ↦ (ε i : 𝕜)
  have hz_herm : (z : Matrix n n 𝕜).IsHermitian := hz_pos.1
  let U := hz_herm.eigenvectorUnitary
  let ev : n → ℝ := hz_herm.eigenvalues
  have hz_eq : (z : Matrix n n 𝕜) = (U : Matrix n n 𝕜) * diagonal (RCLike.ofReal ∘ ev) *
      star (U : Matrix n n 𝕜) := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply] using hz_herm.spectral_theorem
  have hz_inv_J : (z : Matrix n n 𝕜)⁻¹ = J * (z : Matrix n n 𝕜) * J := by
    have h1 := diagonal_mul_conjTranspose_mul_diagonal_mul_self ε (mem_unitaryGroupOf_iff.1 hz_mem)
    rw [hz_herm.eq] at h1
    exact inv_eq_left_inv h1
  have h_block : compactPart ε (z : Matrix n n 𝕜) = (U : Matrix n n 𝕜) *
      diagonal (fun x ↦ (((2 : ℝ)⁻¹ * (ev x + (ev x)⁻¹) : ℝ) : 𝕜)) * star (U : Matrix n n 𝕜) := by
    have hz_inv : (z : Matrix n n 𝕜)⁻¹ = (U : Matrix n n 𝕜) *
        diagonal (fun x ↦ ((ev x)⁻¹ : 𝕜)) * star (U : Matrix n n 𝕜) :=
      posDef_inv_eq_spectral hz_pos
    rw [compactPart_eq_inv_two_smul, ← hz_inv_J, hz_inv, hz_eq,
      ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add, ← smul_mul_assoc,
      ← mul_smul_comm, ← diagonal_smul]
    congr 2; congr 1; funext x
    simp [Function.comp_apply, map_ofNat]
  rw [h_block, det_mul, det_mul, mul_right_comm, ← det_mul, (Unitary.mem_iff.1 U.property).2,
    det_one, one_mul, det_diagonal, norm_prod]
  exact Finset.prod_congr rfl fun x _ ↦ by
    rw [RCLike.norm_ofReal, abs_of_pos (mul_pos (by positivity)
      (add_pos (hz_pos.eigenvalues_pos x) (inv_pos.2 (hz_pos.eigenvalues_pos x))))]

/-- Positive-definite case of `Matrix.sq_le_norm_det_compactPart`: both `‖z‖` and `‖z‖⁻¹` are
eigenvalues of `z`, and every factor `(ev x + (ev x)⁻¹) / 2` is at least `1`. -/
private theorem sq_le_norm_det_compactPart_of_posDef {𝕜 : Type*} [RCLike 𝕜] [Nonempty n]
    (ε : n → ℤˣ) {z : GL n 𝕜}
    (hz_mem : z ∈ unitaryGroupOf (diagonal fun i ↦ (ε i : 𝕜)))
    (hz_pos : (z : Matrix n n 𝕜).PosDef) :
    (‖(z : Matrix n n 𝕜)‖ / 2) ^ 2 ≤ ‖(compactPart ε (z : Matrix n n 𝕜)).det‖ := by
  set J : Matrix n n 𝕜 := diagonal fun i ↦ (ε i : 𝕜)
  have hJ_u : J ∈ unitary (Matrix n n 𝕜) := by
    rw [Unitary.mem_iff, star_eq_conjTranspose, diagonal_conjTranspose,
      show diagonal (star fun i : n ↦ (ε i : 𝕜)) = J from by ext i j; simp [J, diagonal_apply],
      TauCeti.diagonal_intCast_units_mul_self ε, and_self]
  let ev : n → ℝ := hz_pos.1.eigenvalues
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun x ↦ ‖ev x‖₊)
  have hi' : ‖(z : Matrix n n 𝕜)‖ = ev i := by
    rw [hz_pos.1.l2_opNorm_eq_norm_eigenvalues, Pi.norm_def, hi, coe_nnNorm, Real.norm_eq_abs,
      abs_of_pos (hz_pos.eigenvalues_pos i)]
  have hinv : ‖(z : Matrix n n 𝕜)⁻¹‖ = ‖(z : Matrix n n 𝕜)‖ := by
    simpa [Units.val_inv_eq_inv_val] using norm_val_inv_of_mem_unitaryGroupOf hJ_u hz_mem
  have hdiag : ‖(z : Matrix n n 𝕜)‖ = ‖fun x ↦ ((ev x)⁻¹ : 𝕜)‖ := by
    rw [← hinv, posDef_inv_eq_spectral hz_pos, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun x ↦ ‖((ev x)⁻¹ : 𝕜)‖₊)
  have hj' : ev j = ‖(z : Matrix n n 𝕜)‖⁻¹ := by
    have h1 : ‖(z : Matrix n n 𝕜)‖ = (ev j)⁻¹ := by
      rw [hdiag, Pi.norm_def, hj, coe_nnNorm, ← map_inv₀, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.2 (hz_pos.eigenvalues_pos j))]
    rw [h1, inv_inv]
  have h_factor (x : n) : 1 ≤ (2 : ℝ)⁻¹ * (ev x + (ev x)⁻¹) := by
    have hx := hz_pos.eigenvalues_pos x
    have hmul : 2 * ev x ≤ (ev x + (ev x)⁻¹) * ev x := by
      rw [add_mul, inv_mul_cancel₀ hx.ne']; nlinarith [sq_nonneg (ev x - 1)]
    linarith [le_of_mul_le_mul_right hmul hx]
  have hz_pos_norm : 0 < ‖(z : Matrix n n 𝕜)‖ :=
    zero_lt_one.trans_le (one_le_norm_val_of_mem_unitaryGroupOf hJ_u hz_mem)
  rw [norm_det_compactPart_of_posDef ε hz_mem hz_pos]
  refine (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right (inv_nonneg.2 hz_pos_norm.le))
      zero_le_two) 2).trans ?_
  rcases eq_or_ne i j with rfl | hne
  · have h1 : ‖(z : Matrix n n 𝕜)‖ = 1 := by
      have hsq : ‖(z : Matrix n n 𝕜)‖ ^ 2 = 1 := by
        rw [sq, mul_eq_one_iff_eq_inv₀ hz_pos_norm.ne']; exact hi'.trans hj'
      nlinarith
    rw [h1, inv_one, show ((1 + 1) / 2 : ℝ) ^ 2 = 1 by norm_num]
    exact Finset.one_le_prod₀ fun x _ ↦ h_factor x
  · calc ((‖(z : Matrix n n 𝕜)‖ + ‖(z : Matrix n n 𝕜)‖⁻¹) / 2) ^ 2
        = ∏ x ∈ ({i, j} : Finset n), (2 : ℝ)⁻¹ * (ev x + (ev x)⁻¹) := by
          rw [Finset.prod_pair hne, ← hi', hj', inv_inv, add_comm (‖(z : Matrix n n 𝕜)‖⁻¹)]; ring
      _ ≤ ∏ x : n, (2 : ℝ)⁻¹ * (ev x + (ev x)⁻¹) :=
          Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
            (fun x _ ↦ zero_le_one.trans (h_factor x)) fun x _ _ ↦ h_factor x

/-- For `g` preserving `J = diagonal (fun i ↦ (ε i : 𝕜))` (`gᴴ * J * g = J`) over `ℝ` or `ℂ`,
the determinant of its compact part `a_g = compactPart ε g` satisfies
`(‖g‖ / 2) ^ 2 ≤ ‖a_g.det‖` in the `L²` operator norm. -/
theorem sq_le_norm_det_compactPart {𝕜 : Type*} [RCLike 𝕜] (ε : n → ℤˣ)
    {g : Matrix n n 𝕜}
    (hg : gᴴ * diagonal (fun i ↦ (ε i : 𝕜)) * g = diagonal (fun i ↦ (ε i : 𝕜))) :
    (‖g‖ / 2) ^ 2 ≤ ‖(compactPart ε g).det‖ := by
  by_cases hne : Nonempty n
  · set J : Matrix n n 𝕜 := diagonal fun i ↦ (ε i : 𝕜)
    have hJJ : J * J = 1 := TauCeti.diagonal_intCast_units_mul_self ε
    have hleft : J * gᴴ * J * g = 1 := diagonal_mul_conjTranspose_mul_diagonal_mul_self ε hg
    let gu : GL n 𝕜 := ⟨g, J * gᴴ * J, mul_eq_one_comm.1 hleft, hleft⟩
    have hgu_mem : gu ∈ unitaryGroupOf J := mem_unitaryGroupOf_iff.2 hg
    obtain ⟨k, hk_mem, hk_u, z, hz_mem, hz_pos, hkz⟩ :=
      unitaryGroupOf.exists_unitary_mul_posDef_eq hJJ hgu_mem
    have hgkz : g = (k : Matrix n n 𝕜) * (z : Matrix n n 𝕜) := by
      simpa [gu, Units.val_mul] using congrArg (fun u : GL n 𝕜 ↦ (u : Matrix n n 𝕜)) hkz
    have hk_comm : (k : Matrix n n 𝕜) * J = J * (k : Matrix n n 𝕜) := by
      have hk1 : (k : Matrix n n 𝕜)ᴴ * J * (k : Matrix n n 𝕜) = J := mem_unitaryGroupOf_iff.1 hk_mem
      have hk2 : (k : Matrix n n 𝕜) * (k : Matrix n n 𝕜)ᴴ = 1 := mem_unitaryGroup_iff.1 hk_u
      calc (k : Matrix n n 𝕜) * J
          = (k : Matrix n n 𝕜) * ((k : Matrix n n 𝕜)ᴴ * J * (k : Matrix n n 𝕜)) := by rw [hk1]
        _ = ((k : Matrix n n 𝕜) * (k : Matrix n n 𝕜)ᴴ) * J * (k : Matrix n n 𝕜) := by
            simp only [Matrix.mul_assoc]
        _ = J * (k : Matrix n n 𝕜) := by rw [hk2, Matrix.one_mul]
    have hk_compact : compactPart ε (k : Matrix n n 𝕜) = (k : Matrix n n 𝕜) := by
      rw [compactPart_eq_inv_two_smul, ← hk_comm, Matrix.mul_assoc, hJJ, Matrix.mul_one,
        ← two_smul 𝕜, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    have hk_unitary : (k : Matrix n n 𝕜) ∈ unitary (Matrix n n 𝕜) :=
      Unitary.mem_iff.2 ⟨mem_unitaryGroup_iff'.1 hk_u, mem_unitaryGroup_iff.1 hk_u⟩
    have h_norm : ‖g‖ = ‖(z : Matrix n n 𝕜)‖ := by
      rw [hgkz, CStarRing.norm_coe_unitary_mul ⟨(k : Matrix n n 𝕜), hk_unitary⟩]
    have h_det : ‖(compactPart ε g).det‖ = ‖(compactPart ε (z : Matrix n n 𝕜)).det‖ := by
      rw [hgkz, compactPart_mul_of_compactPart_eq_left hk_compact, det_mul, norm_mul,
        CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hk_u), one_mul]
    rw [h_norm, h_det]
    exact sq_le_norm_det_compactPart_of_posDef ε hz_mem hz_pos
  · have : IsEmpty n := not_nonempty_iff.1 hne
    rw [Subsingleton.elim g 0, norm_zero, zero_div, zero_pow two_ne_zero]
    exact norm_nonneg _

end Matrix
