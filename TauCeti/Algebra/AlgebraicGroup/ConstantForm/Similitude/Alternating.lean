/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.GeneralLinear
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Centralizer.Basic
import Mathlib.Algebra.CharP.Frobenius
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Isometry
import TauCeti.LinearAlgebra.BilinearForm.Isometry.InvariantForm
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Transvection.Basic
import TauCeti.LinearAlgebra.BilinearForm.Similitude
import TauCeti.LinearAlgebra.Matrix.IsometryMatrices.Basic

/-!
# What the group of symplectic similitudes determines

Let `G` be the Gram matrix of a nondegenerate alternating form on `kⁿ`, and `GSp(G) ⊆ GLₙ` its
group of similitudes (`TauCeti.GeneralLinear.similitudeHopfIdeal`). This file proves two
rigidity statements for the standard representation of `GSp(G)`, both from the action of the
symplectic transvections `x ↦ x + G(v, x) v`.

* `GSp(G)` has exactly one invariant line of nondegenerate bilinear similitude forms: if
  `GSp(G) ⊆ GSim(G')`, then `G'` is a multiple of `G`
  (`TauCeti.GeneralLinear.exists_eq_smul_of_similitudeHopfIdeal_le`).
* A matrix commuting with `GSp(G)` is scalar
  (`TauCeti.GeneralLinear.mem_range_scalar_of_centralizerHopfIdeal_le`).

For the first statement a transvection `t` satisfies `tᵀ G' t = r G'` for some scalar `r`, and one
has to see that `r = 1`. Taking determinants gives `r ^ n = 1`. If `n` is invertible, `t` is itself
the `n`-th power of a transvection, whose multiplier has `n`-th power one for the same reason;
otherwise `k` has characteristic `p > 0` and `t ^ p = 1`.
-/

public section

open Matrix WithConv

namespace TauCeti.GeneralLinear

universe u

variable {k : Type u} [Field k] {n : ℕ} {G : Matrix (Fin n) (Fin n) k}

/-- An isometry of the form with Gram matrix `G`, read as an invertible matrix, is a rational point
of `GSp(G)`. -/
private theorem exists_le_ker_generalLinearToPoint_of_isIsometry (hG : IsUnit G.det)
    {f : (Fin n → k) →ₗ[k] (Fin n → k)} (hf : BilinForm.IsIsometry (Matrix.toBilin' G) f) :
    ∃ M : GL (Fin n) k, M.val = LinearMap.toMatrix' f ∧ M.valᵀ * G * M.val = G ∧
      (similitudeHopfIdeal G).toIdeal ≤ RingHom.ker
        ((generalLinearToPoint (R := k) n M).ofConv : coordinateHopfAlgebra k n →+* k) := by
  have hM : (LinearMap.toMatrix' f)ᵀ * G * LinearMap.toMatrix' f = G := by
    simpa [LinearMap.BilinForm.toMatrix_basisFun] using
      (BilinForm.isIsometry_iff_toMatrix (Pi.basisFun k (Fin n))).mp hf
  obtain ⟨M, hMf⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_det_of_mem_isometryMatrices hG.isRegular (mem_isometryMatrices.mpr hM))
  rw [← hMf] at hM
  exact ⟨M, hMf, hM, (similitudeHopfIdeal_toIdeal_le_ker_generalLinearToPoint_iff hG M).mpr
    ⟨1, by rw [Units.val_one, one_smul, hM]⟩⟩

/-- If `GSp(G) ⊆ GSim(G')`, an isometry of the form of `G` scales that of `G'` by an `n`-th root of
unity. -/
private theorem exists_pow_eq_one_of_isIsometry {G' : Matrix (Fin n) (Fin n) k}
    (hG : IsUnit G.det) (hG' : IsUnit G'.det)
    (hle : similitudeHopfIdeal G' ≤ similitudeHopfIdeal G) {f : (Fin n → k) →ₗ[k] (Fin n → k)}
    (hf : BilinForm.IsIsometry (Matrix.toBilin' G) f) :
    ∃ r : k, r ^ n = 1 ∧ ∀ x y, Matrix.toBilin' G' (f x) (f y) = r * Matrix.toBilin' G' x y := by
  obtain ⟨M, hMf, hM, hker⟩ := exists_le_ker_generalLinearToPoint_of_isIsometry hG hf
  obtain ⟨r, hM'⟩ := (similitudeHopfIdeal_toIdeal_le_ker_generalLinearToPoint_iff hG' M).mp
    ((HopfIdeal.toIdeal_le_toIdeal.mpr hle).trans hker)
  rw [hMf] at hM hM'
  refine ⟨r, ?_, fun x y ↦ ?_⟩
  · have h1 := congrArg Matrix.det hM'
    have h2 := congrArg Matrix.det hM
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul,
      Fintype.card_fin] at h1
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h2
    have h3 : (LinearMap.toMatrix' f).det * (LinearMap.toMatrix' f).det = 1 :=
      mul_right_cancel₀ hG.ne_zero (by linear_combination h2)
    exact mul_right_cancel₀ hG'.ne_zero (by linear_combination G'.det * h3 - h1)
  · have h1 := congrArg Matrix.toBilin' hM'
    rw [← Matrix.toBilin'_comp, LinearMap.mulVecLin_toMatrix', map_smul] at h1
    simpa using LinearMap.congr_fun₂ h1 x y

/-- If `GSp(G) ⊆ GSim(G')`, the symplectic transvections preserve the form of `G'`: the multiplier
`r` of a transvection `t` is an `n`-th root of unity. If `n` is invertible in `k`, then `t` is the
`n`-th power of a transvection, so `r = 1`. Otherwise `k` has characteristic `p > 0`, and
`t ^ p = 1` gives `r ^ p = 1`, so `r = 1`. -/
private theorem isIsometry_transvection_of_similitudeHopfIdeal_le {G' : Matrix (Fin n) (Fin n) k}
    (hG : IsUnit G.det) (halt : (Matrix.toBilin' G).IsAlt) (hG' : IsUnit G'.det)
    (hle : similitudeHopfIdeal G' ≤ similitudeHopfIdeal G) (v : Fin n → k) :
    BilinForm.IsIsometry (Matrix.toBilin' G')
      (LinearMap.transvection (Matrix.toBilin' G v) v) := by
  have hpow {f : (Fin n → k) →ₗ[k] (Fin n → k)} {r : k}
      (hf : ∀ x y, Matrix.toBilin' G' (f x) (f y) = r * Matrix.toBilin' G' x y) (m : ℕ)
      (x y : Fin n → k) :
      Matrix.toBilin' G' ((f ^ m) x) ((f ^ m) y) = r ^ m * Matrix.toBilin' G' x y := by
    have h := LinearMap.congr_fun₂ (LinearMap.BilinForm.compl₁₂_pow_self_eq_smul
      (B := Matrix.toBilin' G') (φ := f) (c := r) (LinearMap.ext₂ fun x y ↦ by
        rw [LinearMap.compl₁₂_apply, hf, LinearMap.smul_apply, LinearMap.smul_apply,
          smul_eq_mul]) m) x y
    rwa [LinearMap.compl₁₂_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] at h
  have hpowT (a : k) (m : ℕ) : LinearMap.transvection (a • Matrix.toBilin' G v) v ^ m =
      LinearMap.transvection (((m : k) * a) • Matrix.toBilin' G v) v := by
    have h := halt.symplecticTransvection_zpow v a m
    rw [zpow_natCast, Int.cast_natCast] at h
    rw [← halt.coe_symplecticTransvection, ← halt.coe_symplecticTransvection, ← h]
    simpa only [LinearEquiv.automorphismGroup.toLinearMapMonoidHom_apply, Subgroup.coe_pow] using
      (map_pow (LinearEquiv.automorphismGroup.toLinearMapMonoidHom (R := k) (M := Fin n → k))
        (halt.symplecticTransvection v a : (Fin n → k) ≃ₗ[k] (Fin n → k)) m).symm
  refine BilinForm.isIsometry_iff.mpr fun x y ↦ ?_
  by_cases hn : (n : k) = 0
  · obtain ⟨r, -, hr⟩ :=
      exists_pow_eq_one_of_isIsometry hG hG' hle (halt.isIsometry_transvection v 1)
    by_cases hxy : Matrix.toBilin' G' x y = 0
    · have h := hr x y
      rwa [hxy, mul_zero, one_smul, ← hxy] at h
    obtain ⟨p, hp⟩ := CharP.exists k
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hxy (by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply])
    have hp0 : p ≠ 0 := by
      rintro rfl
      exact hn0 (zero_dvd_iff.mp ((CharP.cast_eq_zero_iff k 0 n).mp hn))
    have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero k p).resolve_right hp0⟩
    have h := hpow hr p x y
    rw [hpowT, CharP.cast_eq_zero, zero_mul, zero_smul, LinearMap.transvection.of_left_eq_zero,
      LinearMap.id_apply, LinearMap.id_apply] at h
    have hr1 : r ^ p = 1 := mul_right_cancel₀ hxy (by rw [← h, one_mul])
    have : r = 1 := frobenius_inj k p (by rw [frobenius_def, frobenius_def, hr1, one_pow])
    simpa [this] using hr x y
  · obtain ⟨r, hrn, hr⟩ :=
      exists_pow_eq_one_of_isIsometry hG hG' hle (halt.isIsometry_transvection v ((n : k)⁻¹))
    have h := hpow hr n x y
    rwa [hpowT, mul_inv_cancel₀ hn, one_smul, hrn, one_mul] at h

/-- **`GSp(G)` determines its form up to a scalar.** Let `G` be the Gram matrix of a nondegenerate
alternating form and `G'` that of a nondegenerate bilinear form. If `GSp(G) ⊆ GSim(G')`, then `G'`
is a nonzero multiple of `G`. -/
theorem exists_eq_smul_of_similitudeHopfIdeal_le {G' : Matrix (Fin n) (Fin n) k}
    (hG : IsUnit G.det) (halt : (Matrix.toBilin' G).IsAlt) (hG' : IsUnit G'.det)
    (hle : similitudeHopfIdeal G' ≤ similitudeHopfIdeal G) : ∃ c : k, c ≠ 0 ∧ G' = c • G := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, one_ne_zero, Subsingleton.elim _ _⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨c, hc⟩ := LinearMap.BilinForm.exists_eq_smul_of_forall_isIsometry_transvection
    (B := Matrix.toBilin' G') (Matrix.nondegenerate_toBilin'_iff.mpr
      (Matrix.Nondegenerate.of_det_ne_zero hG.ne_zero)).1
    (isIsometry_transvection_of_similitudeHopfIdeal_le hG halt hG' hle)
  have hGc : G' = c • G := Matrix.toBilin'.injective (by rw [map_smul]; exact hc)
  refine ⟨c, ?_, hGc⟩
  rintro rfl
  refine hG'.ne_zero ?_
  rw [hGc, zero_smul, Matrix.det_zero]

/-- **The commutant of the group of symplectic similitudes consists of scalars**: if the centralizer
of a matrix `A` in `GLₙ` contains `GSp(G)`, then `A` is scalar. -/
theorem mem_range_scalar_of_centralizerHopfIdeal_le (hG : IsUnit G.det)
    (halt : (Matrix.toBilin' G).IsAlt) {A : Matrix (Fin n) (Fin n) k}
    (hA : centralizerHopfIdeal (coordinateHopfAlgebra k n) (cotangentDualMatrixEquiv.symm A) ≤
      similitudeHopfIdeal G) :
    A ∈ Set.range (Matrix.scalar (Fin n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, Subsingleton.elim _ _⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hω : (Matrix.toBilin' G).flip ≠ 0 := fun h ↦ hG.ne_zero <| by
    have h0 : Matrix.toBilin' G = 0 := LinearMap.ext₂ fun x y ↦ by
      simpa using LinearMap.congr_fun₂ h y x
    rw [(map_eq_zero_iff _ Matrix.toBilin'.injective).mp h0, Matrix.det_zero]
  -- `A` commutes with the symplectic transvections, which are rational points of `GSp(G)`
  obtain ⟨c, hc⟩ := LinearMap.BilinForm.exists_eq_smul_one_of_commute_smulRight_flip hω
    (Matrix.mulVecLin A) fun v ↦ by
    have hf : BilinForm.IsIsometry (Matrix.toBilin' G)
        (LinearMap.transvection (Matrix.toBilin' G v) v) := by
      simpa using halt.isIsometry_transvection v 1
    obtain ⟨M, hMf, -, hker⟩ := exists_le_ker_generalLinearToPoint_of_isIsometry hG hf
    have h := (centralizerHopfIdeal_le_ker_iff_commute_map_genericMatrix A
      (generalLinearToPoint (R := k) n M).ofConv).mp
        ((HopfIdeal.toIdeal_le_toIdeal.mpr hA).trans hker)
    simp only [map_genericMatrix_generalLinearToPoint, Algebra.algebraMap_self, RingHom.coe_id,
      Matrix.map_id, hMf] at h
    have hcomp := congrArg Matrix.mulVecLin h.eq
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix'] at hcomp
    have hsub : ((Matrix.toBilin' G).flip.flip v).smulRight v =
        LinearMap.transvection (Matrix.toBilin' G v) v - 1 := by
      refine LinearMap.ext fun x ↦ ?_
      simp [LinearMap.transvection.apply]
    rw [hsub]
    exact Commute.sub_right hcomp (Commute.one_right _)
  have hcA := congrArg LinearMap.toMatrix' hc
  rw [Matrix.toMatrix'_mulVecLin, map_smul, LinearMap.toMatrix'_one] at hcA
  exact ⟨c, by rw [hcA, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩

end TauCeti.GeneralLinear
