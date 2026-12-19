/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Integral diagonal powers over a fraction field

Integral changes of basis preserve entrywise integrality, so a negative power of an
irreducible cannot occur in an integral diagonal representative.
-/

public section

namespace Matrix.GeneralLinearGroup

/-- If integral changes of basis carry a diagonal of uniformizer powers to an integral
matrix, every exponent is nonnegative. -/
theorem nonneg_of_diagonal_zpow_of_mem_range {R K ι : Type*} [CommRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Fintype ι] [DecidableEq ι] {ϖ : R} {π : Kˣ} {g : GL ι K}
    (hent : ∀ i j, (g : Matrix ι ι K) i j ∈ Set.range (algebraMap R K))
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) {a : ι → ℤ} {x y : GL ι R}
    (hg : g = map (algebraMap R K) x * GeneralLinearGroup.diagonal (fun k ↦ π ^ a k) *
      map (algebraMap R K) y) (i : ι) :
    0 ≤ a i := by
  by_contra hi; push Not at hi
  let m : ℕ := (-a i).toNat
  have hmpos : 0 < m := by omega
  have hma : a i = -(m : ℤ) := by omega
  let hmat : Matrix ι ι K :=
    ((x⁻¹ : GL ι R) : Matrix ι ι R).map (algebraMap R K) *
      (g : Matrix ι ι K) *
      ((y⁻¹ : GL ι R) : Matrix ι ι R).map (algebraMap R K)
  have hdiag : hmat = ((GeneralLinearGroup.diagonal fun k ↦ π ^ a k : GL ι K) :
      Matrix ι ι K) := by
    have hGL : map (algebraMap R K) x⁻¹ * g * map (algebraMap R K) y⁻¹ =
        GeneralLinearGroup.diagonal fun k ↦ π ^ a k := by rw [hg, map_inv, map_inv]; group
    simpa only [hmat, Units.val_mul, val_map_apply, RingHom.mapMatrix_apply] using
      congrArg (fun u : GL ι K ↦ (u : Matrix ι ι K)) hGL
  let hS := (algebraMap R K).range
  have hmem : hmat i i ∈ hS := by
    simpa only [hmat, Matrix.mul_apply, Matrix.map_apply] using hS.sum_mem fun k _ ↦ hS.mul_mem
      (hS.sum_mem fun l _ ↦ hS.mul_mem (RingHom.mem_range_self _ _) (hent l k))
      (RingHom.mem_range_self _ _)
  obtain ⟨r, hr⟩ := hmem
  rw [hdiag, coe_diagonal_apply, Matrix.diagonal_apply_eq, hma, Units.val_zpow_eq_zpow_val,
    _root_.zpow_neg, zpow_natCast] at hr
  have hmul : algebraMap R K (ϖ ^ m * r) = algebraMap R K 1 := by
    rw [map_mul, map_one, hr, map_pow, hπ, mul_inv_cancel₀ (pow_ne_zero m π.ne_zero)]
  exact hϖ.not_isUnit ((isUnit_pow_iff hmpos.ne').mp
    (isUnit_iff_exists_inv.mpr ⟨r, IsFractionRing.injective R K hmul⟩))

end Matrix.GeneralLinearGroup
