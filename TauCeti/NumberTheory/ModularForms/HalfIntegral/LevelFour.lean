/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HalfIntegral.MulModularForm
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.LevelFour
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.HalfIntegral.Product
import TauCeti.NumberTheory.ModularForms.HalfIntegral.SturmBound
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Forms of half-integral weight on `Γ₀(4)`: Cohen's basis

Let `θ(z) = jacobiTheta (2z) = 1 + 2q + 2q⁴ + ⋯` and let
`F = ∑_{n odd} σ(n) qⁿ = q + 4q³ + ⋯` be the weight-two form on `Γ₀(4)` of
`TauCeti.EisensteinSeries.oddSigmaForm`. This file proves Cohen's structure theorem: the forms
`θ^{2k+1-4j} F^j`, `0 ≤ j ≤ ⌊k/2⌋`, are a basis of the forms of weight `k + 1/2` on `Γ₀(4)`, so

  `dim M_{k+1/2}(Γ₀(4)) = ⌊k/2⌋ + 1`.

The forms are independent because `θ^{2k+1-4j} F^j = q^j + O(q^{j+1})`, so the matrix of
their first `⌊k/2⌋ + 1` Fourier coefficients is unitriangular. They span because, by the Sturm
bound `TauCeti.HalfIntegralForm.eq_zero_of_coeff_eq_zero` on `Γ₀(4)`, of index `6`, those first
`⌊k/2⌋ + 1` coefficients determine a form.

## Main definitions

* `TauCeti.HalfIntegralForm.cohenForm k j`: the form `θ^{2(k-2j)+1} F^j` of weight `k + 1/2` on
  `Γ₀(4)`, for `j ≤ ⌊k/2⌋`.
* `TauCeti.HalfIntegralForm.cohenBasis k`: these forms, as a basis.

## Main results

* `TauCeti.HalfIntegralForm.coeff_cohenForm_of_lt`, `TauCeti.HalfIntegralForm.coeff_cohenForm_self`:
  `θ^{2(k-2j)+1} F^j = q^j + O(q^{j+1})`.
* `TauCeti.HalfIntegralForm.linearIndependent_cohenForm`: these forms are linearly independent.
* `TauCeti.HalfIntegralForm.finrank_four`: `dim M_{k+1/2}(Γ₀(4)) = ⌊k/2⌋ + 1`.

## References

* H. Cohen, *Sums involving the values at negative integers of L-functions of quadratic
  characters*, Math. Ann. **217** (1975), 271–285.
* N. Koblitz, *Introduction to Elliptic Curves and Modular Forms*, 2nd ed., Springer GTM 97,
  1993, Chapter IV, §1, Proposition 4.
-/

public section

open Complex Filter UpperHalfPlane CongruenceSubgroup ModularForm PowerSeries
open Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm

namespace TauCeti

namespace HalfIntegralForm

variable {k : ℕ} {Γ : Subgroup SL(2, ℤ)}

/-! ### Cohen's basis -/

/-- `F^j` as a modular form of weight `2j` on `Γ₀(4)`. -/
private noncomputable def oddSigmaPow (j : ℕ) :
    ModularForm ((Gamma0 4).map (mapGL ℝ)) (2 * j : ℕ) :=
  ModularForm.mcast (by push_cast; ring) (EisensteinSeries.oddSigmaForm.pow j)

/-- On `Γ₀(4)` the character `χ₄(d)^{2j}` is trivial. -/
private theorem χ₄_pow_two_mul_eq_one (j : ℕ) :
    ∀ γ ∈ Gamma0 4, ZMod.χ₄ (γ 1 1 : ZMod 4) ^ (2 * j) = 1 :=
  fun _ hγ ↦ χ₄_pow_eq_one_of_even le_rfl (even_two_mul j) hγ

/-- Transport of a form along an equality of weights. -/
private def castWeight {k k' : ℕ} (h : k = k') (f : HalfIntegralForm k Γ) :
    HalfIntegralForm k' Γ :=
  h ▸ f

private theorem coe_castWeight {k k' : ℕ} (h : k = k') (f : HalfIntegralForm k Γ) :
    ⇑(castWeight h f) = ⇑f := by
  subst h
  rfl

/-- **Cohen's forms** `θ^{2(k-2j)+1} F^j` of weight `k + 1/2` on `Γ₀(4)`, for `0 ≤ j ≤ ⌊k/2⌋`,
where `θ(z) = jacobiTheta (2z)` and `F = ∑_{n odd} σ(n) qⁿ` is
`TauCeti.EisensteinSeries.oddSigmaForm`. They form a basis
(`TauCeti.HalfIntegralForm.cohenBasis`). -/
noncomputable def cohenForm (k : ℕ) (j : Fin (k / 2 + 1)) : HalfIntegralForm k (Gamma0 4) :=
  castWeight (by omega) (mulModularForm le_rfl (χ₄_pow_two_mul_eq_one j)
    (thetaPow (k - 2 * j)) (oddSigmaPow j))

/-- The values of `TauCeti.HalfIntegralForm.cohenForm`:
`θ^{2(k-2j)+1} F^j` at `z` is `jacobiTheta (2z)^{2(k-2j)+1} F(z)^j`. -/
@[simp]
theorem cohenForm_apply (k : ℕ) (j : Fin (k / 2 + 1)) (z : ℍ) :
    cohenForm k j z = jacobiTheta (2 * (z : ℂ)) ^ (2 * (k - 2 * j) + 1) *
      EisensteinSeries.oddSigmaForm z ^ (j : ℕ) := by
  simp [cohenForm, coe_castWeight, oddSigmaPow, mulModularForm_apply]

/-- The `q`-expansion of `θ^{2(k-2j)+1} F^j` is `q^j` times a power series with constant
term `1`. -/
private theorem exists_qExpansion_cohenForm (k : ℕ) (j : Fin (k / 2 + 1)) :
    ∃ P : ℂ⟦X⟧, constantCoeff P = 1 ∧ qExpansion 1 (cohenForm k j) = X ^ (j : ℕ) * P := by
  have hT : ModularGroup.T ∈ Gamma0 4 := by simp [ModularGroup.coe_T]
  -- `qExpansion 1 F = X C` with `C(0) = 1`
  obtain ⟨C, hC⟩ : X ∣ qExpansion 1 EisensteinSeries.oddSigmaForm := X_dvd_iff.mpr <| by
    simp [← coeff_zero_eq_constantCoeff_apply]
  have hC0 : constantCoeff C = 1 := by
    have h := congr(PowerSeries.coeff 1 $hC)
    rw [EisensteinSeries.qExpansion_coeff_oddSigmaForm, coeff_succ_X_mul] at h
    simpa using h.symm
  have hθ : constantCoeff (qExpansion 1 (thetaPow (k - 2 * j) : HalfIntegralForm _ (Gamma0 4))) =
      1 := by
    have h := coeff_natCast_eq_qExpansion_coeff
      (thetaPow (k - 2 * j) : HalfIntegralForm _ (Gamma0 4)) hT 0
    rw [Nat.cast_zero, coeff_zero_thetaPow] at h
    rw [← coeff_zero_eq_constantCoeff_apply, ← h]
  refine ⟨qExpansion 1 (thetaPow (k - 2 * j) : HalfIntegralForm _ (Gamma0 4)) * C ^ (j : ℕ),
    by rw [map_mul, map_pow, hθ, hC0, one_pow, one_mul], ?_⟩
  have hF : qExpansion 1 (oddSigmaPow j) = (X * C) ^ (j : ℕ) := by
    rw [oddSigmaPow, ModularForm.qExpansion_mcast,
      ModularForm.qExpansion_pow one_pos (one_mem_strictPeriods_Gamma0_map 4), hC]
  rw [cohenForm, coe_castWeight, qExpansion_mulModularForm le_rfl _ hT, hF]
  ring

/-- The coefficients of `θ^{2(k-2j)+1} F^j` below `q^j` vanish. -/
theorem coeff_cohenForm_of_lt {k : ℕ} {j : Fin (k / 2 + 1)} {n : ℕ} (hn : n < j) :
    coeff (cohenForm k j) n = 0 := by
  have hT : ModularGroup.T ∈ Gamma0 4 := by simp [ModularGroup.coe_T]
  obtain ⟨P, -, hP⟩ := exists_qExpansion_cohenForm k j
  rw [coeff_natCast_eq_qExpansion_coeff _ hT, hP, coeff_X_pow_mul', ite_eq_right (by omega)]

/-- The coefficient of `q^j` in `θ^{2(k-2j)+1} F^j` is `1`. -/
theorem coeff_cohenForm_self (k : ℕ) (j : Fin (k / 2 + 1)) : coeff (cohenForm k j) j = 1 := by
  have hT : ModularGroup.T ∈ Gamma0 4 := by simp [ModularGroup.coe_T]
  obtain ⟨P, hP1, hP⟩ := exists_qExpansion_cohenForm k j
  rw [coeff_natCast_eq_qExpansion_coeff _ hT, hP, coeff_X_pow_mul', ite_eq_left le_rfl,
    Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hP1]

/-- The first `⌊k/2⌋ + 1` Fourier coefficients of a form on `Γ₀(4)`, as a linear map. -/
private noncomputable def firstCoeffs (k : ℕ) :
    HalfIntegralForm k (Gamma0 4) →ₗ[ℂ] Fin (k / 2 + 1) → ℂ where
  toFun f i := coeff f i
  map_add' f g := funext fun i ↦ coeff_add f g i
  map_smul' c f := funext fun i ↦ coeff_smul c f i

/-- On `Γ₀(4)`, a form of weight `k + 1/2` is determined by its first `⌊k/2⌋ + 1` coefficients. -/
private theorem firstCoeffs_injective (k : ℕ) : Function.Injective (firstCoeffs k) := by
  have hT : ModularGroup.T ∈ Gamma0 4 := by simp [ModularGroup.coe_T]
  refine (injective_iff_map_eq_zero _).mpr fun f hf ↦
    eq_zero_of_coeff_eq_zero le_rfl hT fun n hn ↦ ?_
  rw [Gamma0_four_index] at hn
  exact congr_fun hf ⟨n, by omega⟩

/-- Cohen's forms `θ^{2(k-2j)+1} F^j`, `0 ≤ j ≤ ⌊k/2⌋`, are linearly independent: the matrix of
their first `⌊k/2⌋ + 1` coefficients is unitriangular. -/
theorem linearIndependent_cohenForm (k : ℕ) : LinearIndependent ℂ (cohenForm k) := by
  let M : Matrix (Fin (k / 2 + 1)) (Fin (k / 2 + 1)) ℂ :=
    Matrix.of fun i j ↦ coeff (cohenForm k j) i
  have hM : M.IsLowerTriangular := fun i j hij ↦ coeff_cohenForm_of_lt (by simpa using hij)
  have hdet : M.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular M hM]
    exact Finset.prod_eq_one fun i _ ↦ coeff_cohenForm_self k i
  refine LinearIndependent.of_comp (firstCoeffs k) ?_
  exact Matrix.linearIndependent_cols_of_det_ne_zero (A := M) (by simp [hdet])

/-- **Cohen's dimension formula**: the forms of weight `k + 1/2` on `Γ₀(4)` make up a space of
dimension `⌊k/2⌋ + 1`. -/
theorem finrank_four (k : ℕ) : Module.finrank ℂ (HalfIntegralForm k (Gamma0 4)) = k / 2 + 1 :=
  le_antisymm
    (by simpa using LinearMap.finrank_le_finrank_of_injective (firstCoeffs_injective k))
    (by simpa using (linearIndependent_cohenForm k).fintype_card_le_finrank)

/-- **Cohen's basis** of the forms of weight `k + 1/2` on `Γ₀(4)`: the forms
`θ^{2(k-2j)+1} F^j`, `0 ≤ j ≤ ⌊k/2⌋` (`TauCeti.HalfIntegralForm.cohenForm`). -/
noncomputable def cohenBasis (k : ℕ) :
    Module.Basis (Fin (k / 2 + 1)) ℂ (HalfIntegralForm k (Gamma0 4)) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_cohenForm k) (by simp [finrank_four])

/-- The elements of Cohen's basis are Cohen's forms. -/
@[simp]
theorem cohenBasis_apply (k : ℕ) (j : Fin (k / 2 + 1)) : cohenBasis k j = cohenForm k j := by
  simp [cohenBasis]

end HalfIntegralForm

end TauCeti
