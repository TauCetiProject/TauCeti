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
import TauCeti.LinearAlgebra.BilinearForm.Isometry.InvariantForm

/-!
# What the group of symplectic similitudes determines

Let `G` be the Gram matrix of a nondegenerate alternating form on `kⁿ`, and `GSp(G) ⊆ GLₙ` its
group of similitudes (`TauCeti.GeneralLinear.similitudeHopfIdeal`). This file proves two
rigidity statements for the standard representation of `GSp(G)`, both from the action of the
symplectic transvections `x ↦ x + G(v, x) v`.

* `GSp(G)` has exactly one invariant line of nondegenerate
  bilinear similitude forms: if `GSp(G) ⊆ GSim(G')`, then `G'` is a multiple of `G`
  (`TauCeti.GeneralLinear.exists_eq_smul_of_similitudeHopfIdeal_le`).
* A matrix commuting with `GSp(G)` is scalar
  (`TauCeti.GeneralLinear.mem_range_scalar_of_forall_commute`,
  `TauCeti.GeneralLinear.mem_range_scalar_of_centralizerHopfIdeal_le`).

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

/-- A rational matrix `M` with `Mᵀ G M = r G` is a rational point of `GSim(G)`. -/
theorem similitudeHopfIdeal_toIdeal_le_ker_generalLinearToPoint (hG : IsUnit G.det)
    (M : GL (Fin n) k) (r : kˣ) (h : M.valᵀ * G * M.val = (r : k) • G) :
    (similitudeHopfIdeal G).toIdeal ≤
      RingHom.ker ((generalLinearToPoint (R := k) n M).ofConv : coordinateHopfAlgebra k n →+* k) :=
  (similitudeHopfIdeal_toIdeal_le_ker_iff hG _).mpr ⟨r, by
    simpa only [map_genericMatrix_generalLinearToPoint, Algebra.algebraMap_self, RingHom.coe_id,
      Matrix.map_id] using h⟩

/-- A matrix preserving a nondegenerate form is invertible. -/
private theorem isUnit_det_of_preserves (hG : IsUnit G.det) {M : Matrix (Fin n) (Fin n) k}
    (h : Mᵀ * G * M = G) : IsUnit M.det := by
  have h1 : (Mᵀ * G * M).det = G.det := by rw [h]
  rw [Matrix.det_mul] at h1
  exact isUnit_of_mul_isUnit_right (h1 ▸ hG)

/-- An isometry of the form with Gram matrix `G`, read as a matrix. -/
private theorem transpose_mul_mul_toMatrix'_eq {f : (Fin n → k) →ₗ[k] (Fin n → k)}
    (hf : BilinForm.IsIsometry (Matrix.toBilin' G) f) :
    (LinearMap.toMatrix' f)ᵀ * G * LinearMap.toMatrix' f = G := by
  apply Matrix.toBilin'.injective
  rw [← Matrix.toBilin'_comp, LinearMap.mulVecLin_toMatrix']
  exact BilinForm.isIsometry_iff_comp.mp hf

/-- If `GSp(G) ⊆ GSim(G')`, an isometry of the form of `G` scales that of `G'` by an `n`-th root of
unity. -/
private theorem exists_pow_eq_one_of_isIsometry {G' : Matrix (Fin n) (Fin n) k}
    (hG : IsUnit G.det) (hG' : IsUnit G'.det)
    (hle : similitudeHopfIdeal G' ≤ similitudeHopfIdeal G) {f : (Fin n → k) →ₗ[k] (Fin n → k)}
    (hf : BilinForm.IsIsometry (Matrix.toBilin' G) f) :
    ∃ r : k, r ^ n = 1 ∧ ∀ x y, Matrix.toBilin' G' (f x) (f y) = r * Matrix.toBilin' G' x y := by
  have hM := transpose_mul_mul_toMatrix'_eq hf
  let M : GL (Fin n) k := Matrix.GeneralLinearGroup.mk'' _ (isUnit_det_of_preserves hG hM)
  have hker := similitudeHopfIdeal_toIdeal_le_ker_generalLinearToPoint hG M 1
    (by rw [Units.val_one, one_smul]; exact hM)
  obtain ⟨r, hr⟩ := (similitudeHopfIdeal_toIdeal_le_ker_iff hG' _).mp
    (le_trans (fun x hx ↦ hle hx) hker)
  simp only [map_genericMatrix_generalLinearToPoint, Algebra.algebraMap_self, RingHom.coe_id,
    Matrix.map_id] at hr
  have hM' : (LinearMap.toMatrix' f)ᵀ * G' * LinearMap.toMatrix' f = (r : k) • G' := hr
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

/-- The powers of a symplectic transvection: `(x ↦ x + a ω(v, x) v) ^ m` is
`x ↦ x + m a ω(v, x) v`. -/
private theorem transvection_smul_pow_apply {ω : LinearMap.BilinForm k (Fin n → k)}
    (hω : ω.IsAlt) (v : Fin n → k) (a : k) (m : ℕ) (x : Fin n → k) :
    (LinearMap.transvection (a • ω v) v ^ m) x = x + ((m : k) * a * ω v x) • v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.transvection.apply]
    simp only [LinearMap.smul_apply, map_add, map_smul, hω.self_eq_zero, smul_eq_mul,
      mul_zero, add_zero]
    push_cast
    module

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
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hf, ih]
      ring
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
    rw [transvection_smul_pow_apply halt, transvection_smul_pow_apply halt, CharP.cast_eq_zero,
      zero_mul, zero_mul, zero_mul, zero_smul, add_zero, add_zero] at h
    have hr1 : r ^ p = 1 := mul_right_cancel₀ hxy (by rw [← h, one_mul])
    have : r = 1 := frobenius_inj k p (by rw [frobenius_def, frobenius_def, hr1, one_pow])
    simpa [this] using hr x y
  · obtain ⟨r, hrn, hr⟩ :=
      exists_pow_eq_one_of_isIsometry hG hG' hle (halt.isIsometry_transvection v ((n : k)⁻¹))
    have h := hpow hr n x y
    rw [transvection_smul_pow_apply halt, transvection_smul_pow_apply halt, mul_inv_cancel₀ hn,
      hrn, one_mul, one_mul, one_mul] at h
    simpa only [LinearMap.transvection.apply] using h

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

/-- **A matrix commuting with `GSp(G)` is scalar.** It is enough that the matrix commutes with the
rational points of the symplectic group of a nondegenerate alternating form. -/
theorem mem_range_scalar_of_forall_commute (hG : IsUnit G.det)
    (halt : (Matrix.toBilin' G).IsAlt) {A : Matrix (Fin n) (Fin n) k}
    (hA : ∀ M : Matrix (Fin n) (Fin n) k, Mᵀ * G * M = G → Commute M A) :
    A ∈ Set.range (Matrix.scalar (Fin n)) := by
  set ω := Matrix.toBilin' G
  have hnd : ω.Nondegenerate := Matrix.nondegenerate_toBilin'_iff.mpr
    (Matrix.Nondegenerate.of_det_ne_zero hG.ne_zero)
  -- the form `ω (A x) y` is invariant under the transvections, hence a multiple of `ω`
  obtain ⟨c, hc⟩ := LinearMap.BilinForm.exists_eq_smul_of_forall_isIsometry_transvection
    (B := ω.compLeft (Matrix.mulVecLin A)) hnd.1 fun v ↦ by
    have hf := by simpa using halt.isIsometry_transvection v 1
    have hcomm := hA _ (transpose_mul_mul_toMatrix'_eq hf)
    refine BilinForm.isIsometry_iff.mpr fun x y ↦ ?_
    set f := LinearMap.transvection (ω v) v
    have hAf : Matrix.mulVecLin A (f x) = f (Matrix.mulVecLin A x) := by
      have h := congrArg Matrix.mulVecLin hcomm.eq
      rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix'] at h
      exact (LinearMap.congr_fun h x).symm
    rw [LinearMap.BilinForm.compLeft_apply, LinearMap.BilinForm.compLeft_apply, hAf]
    exact BilinForm.isIsometry_iff.mp hf _ _
  refine ⟨c, Matrix.mulVec_injective (funext fun x ↦ ?_)⟩
  have hx : ω (Matrix.mulVecLin A x - c • x) = 0 := by
    refine LinearMap.ext fun y ↦ ?_
    have h := LinearMap.congr_fun₂ hc x y
    rw [LinearMap.BilinForm.compLeft_apply] at h
    rw [map_sub, LinearMap.sub_apply, h, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      sub_self, LinearMap.zero_apply]
  have := hnd.1 _ fun y ↦ LinearMap.congr_fun hx y
  rw [sub_eq_zero] at this
  rw [← Matrix.mulVecLin_apply A, this]
  simp [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.smul_mulVec]

/-- **The commutant of the group of symplectic similitudes consists of scalars**: if the centralizer
of a matrix `A` in `GLₙ` contains `GSp(G)`, then `A` is scalar. -/
theorem mem_range_scalar_of_centralizerHopfIdeal_le (hG : IsUnit G.det)
    (halt : (Matrix.toBilin' G).IsAlt) {A : Matrix (Fin n) (Fin n) k}
    (hA : centralizerHopfIdeal (coordinateHopfAlgebra k n) (cotangentDualMatrixEquiv.symm A) ≤
      similitudeHopfIdeal G) :
    A ∈ Set.range (Matrix.scalar (Fin n)) := by
  refine mem_range_scalar_of_forall_commute hG halt fun M hM ↦ ?_
  let M' : GL (Fin n) k := Matrix.GeneralLinearGroup.mk'' M (isUnit_det_of_preserves hG hM)
  have h := (centralizerHopfIdeal_le_ker_iff_commute_map_genericMatrix A
    (generalLinearToPoint (R := k) n M').ofConv).mp (le_trans hA
      (similitudeHopfIdeal_toIdeal_le_ker_generalLinearToPoint hG M' 1 (by simpa [M'] using hM)))
  rw [map_genericMatrix_generalLinearToPoint] at h
  exact (by simpa [M'] using h : Commute A M).symm

end TauCeti.GeneralLinear
