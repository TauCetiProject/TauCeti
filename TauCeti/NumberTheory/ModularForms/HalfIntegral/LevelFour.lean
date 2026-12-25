/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HalfIntegral.MulModularForm
public import TauCeti.NumberTheory.ModularForms.HalfIntegral.AdjoinNegOne
public import TauCeti.NumberTheory.ModularForms.HalfIntegral.DiamondOperators
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.LevelFour
public import TauCeti.NumberTheory.ModularForms.HalfIntegral.SturmBound
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.HalfIntegral.Product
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
bound `TauCeti.HalfIntegralForm.sturmCoeffsₗ_injective` on `Γ₀(4)`, of index `6`, those first
`⌊k/2⌋ + 1` coefficients determine a form.

At level `4`, every diamond operator is trivial. Consequently, every form on `Γ₁(4)` has
trivial character and is the restriction of a unique form on `Γ₀(4)`, so the two spaces have
the same dimension.

## Main definitions

* `TauCeti.HalfIntegralForm.cohenForm k j`: the form `θ^{2(k-2j)+1} F^j` of weight `k + 1/2` on
  `Γ₀(4)`, for `j ≤ ⌊k/2⌋`.
* `TauCeti.HalfIntegralForm.cohenBasis k`: these forms, as a basis.
* `TauCeti.HalfIntegralForm.gamma0FourEquivGamma1Four`: restriction from `Γ₀(4)` to `Γ₁(4)`
  as a linear equivalence.

## Main results

* `TauCeti.HalfIntegralForm.coeff_cohenForm_of_lt`, `TauCeti.HalfIntegralForm.coeff_cohenForm_self`:
  `θ^{2(k-2j)+1} F^j = q^j + O(q^{j+1})`.
* `TauCeti.HalfIntegralForm.sturmLength_Gamma0_four`: on `Γ₀(4)` the Sturm length is `⌊k/2⌋ + 1`.
* `TauCeti.HalfIntegralForm.linearIndependent_cohenForm`: these forms are linearly independent.
* `TauCeti.HalfIntegralForm.finrank_four`: `dim M_{k+1/2}(Γ₀(4)) = ⌊k/2⌋ + 1`.
* `TauCeti.HalfIntegralForm.diamondOp_four`: every diamond operator at level `4` is the identity.
* `TauCeti.HalfIntegralForm.charSpace_one_four`: every form on `Γ₁(4)` has trivial character.
* `TauCeti.HalfIntegralForm.finrank_Gamma1_four`: the same dimension formula on `Γ₁(4)`.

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

/-- **Cohen's forms** `θ^{2(k-2j)+1} F^j` of weight `k + 1/2` on `Γ₀(4)`, for `0 ≤ j ≤ ⌊k/2⌋`,
where `θ(z) = jacobiTheta (2z)` and `F = ∑_{n odd} σ(n) qⁿ` is
`TauCeti.EisensteinSeries.oddSigmaForm`. They form a basis
(`TauCeti.HalfIntegralForm.cohenBasis`). -/
noncomputable def cohenForm (k : ℕ) (j : Fin (k / 2 + 1)) : HalfIntegralForm k (Gamma0 4) :=
  mcast (by omega) (mulModularForm le_rfl (χ₄_pow_two_mul_eq_one j)
    (thetaPow (k - 2 * j)) (oddSigmaPow j))

/-- The values of `TauCeti.HalfIntegralForm.cohenForm`:
`θ^{2(k-2j)+1} F^j` at `z` is `jacobiTheta (2z)^{2(k-2j)+1} F(z)^j`. -/
@[simp]
theorem cohenForm_apply (k : ℕ) (j : Fin (k / 2 + 1)) (z : ℍ) :
    cohenForm k j z = jacobiTheta (2 * (z : ℂ)) ^ (2 * (k - 2 * j) + 1) *
      EisensteinSeries.oddSigmaForm z ^ (j : ℕ) := by
  simp [cohenForm, coe_mcast, oddSigmaPow, mulModularForm_apply]

/-- The `q`-expansion of `θ^{2(k-2j)+1} F^j` is `q^j` times a power series with constant
term `1`. -/
private theorem exists_qExpansion_cohenForm (k : ℕ) (j : Fin (k / 2 + 1)) :
    ∃ P : ℂ⟦X⟧, constantCoeff P = 1 ∧ qExpansion 1 (cohenForm k j) = X ^ (j : ℕ) * P := by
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
      (thetaPow (k - 2 * j) : HalfIntegralForm _ (Gamma0 4)) (T_mem_Gamma0 4) 0
    rw [Nat.cast_zero, coeff_zero_thetaPow] at h
    rw [← coeff_zero_eq_constantCoeff_apply, ← h]
  refine ⟨qExpansion 1 (thetaPow (k - 2 * j) : HalfIntegralForm _ (Gamma0 4)) * C ^ (j : ℕ),
    by rw [map_mul, map_pow, hθ, hC0, one_pow, one_mul], ?_⟩
  have hF : qExpansion 1 (oddSigmaPow j) = (X * C) ^ (j : ℕ) := by
    rw [oddSigmaPow, ModularForm.qExpansion_mcast,
      ModularForm.qExpansion_pow one_pos (one_mem_strictPeriods_Gamma0_map 4), hC]
  rw [cohenForm, coe_mcast, qExpansion_mulModularForm le_rfl _ (T_mem_Gamma0 4), hF]
  ring

/-- The coefficients of `θ^{2(k-2j)+1} F^j` below `q^j` vanish. -/
theorem coeff_cohenForm_of_lt {k : ℕ} {j : Fin (k / 2 + 1)} {n : ℕ} (hn : n < j) :
    coeff (cohenForm k j) n = 0 := by
  obtain ⟨P, -, hP⟩ := exists_qExpansion_cohenForm k j
  rw [coeff_natCast_eq_qExpansion_coeff _ (T_mem_Gamma0 4), hP, coeff_X_pow_mul',
    ite_eq_right (by omega)]

/-- The coefficient of `q^j` in `θ^{2(k-2j)+1} F^j` is `1`. -/
theorem coeff_cohenForm_self (k : ℕ) (j : Fin (k / 2 + 1)) : coeff (cohenForm k j) j = 1 := by
  obtain ⟨P, hP1, hP⟩ := exists_qExpansion_cohenForm k j
  rw [coeff_natCast_eq_qExpansion_coeff _ (T_mem_Gamma0 4), hP, coeff_X_pow_mul',
    ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hP1]

/-- On `Γ₀(4)`, of index `6`, the half-integral Sturm length in weight `k + 1/2` is `⌊k/2⌋ + 1`:
a form is determined by its first `⌊k/2⌋ + 1` coefficients. -/
theorem sturmLength_Gamma0_four (k : ℕ) : sturmLength k (Gamma0 4) = k / 2 + 1 := by
  rw [sturmLength_def, Gamma0_four_index]
  omega

/-- Cohen's forms `θ^{2(k-2j)+1} F^j`, `0 ≤ j ≤ ⌊k/2⌋`, are linearly independent: the matrix of
their first `⌊k/2⌋ + 1` coefficients is unitriangular. -/
theorem linearIndependent_cohenForm (k : ℕ) : LinearIndependent ℂ (cohenForm k) := by
  let M : Matrix (Fin (k / 2 + 1)) (Fin (k / 2 + 1)) ℂ :=
    Matrix.of fun i j ↦ coeff (cohenForm k j) i
  have hM : M.IsLowerTriangular := fun i j hij ↦ by
    simp only [M, Matrix.of_apply]
    exact coeff_cohenForm_of_lt (by simpa using hij)
  have hdet : M.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular M hM]
    exact Finset.prod_eq_one fun i _ ↦ by
      simp only [M, Matrix.of_apply, coeff_cohenForm_self]
  refine LinearIndependent.of_comp
    (LinearMap.funLeft ℂ ℂ (Fin.cast (sturmLength_Gamma0_four k).symm) ∘ₗ
      sturmCoeffsₗ k (Gamma0 4)) ?_
  convert Matrix.linearIndependent_cols_of_det_ne_zero (A := M) (by simp [hdet]) using 1
  ext j i
  simp [M, Matrix.col_apply]

/-- **Cohen's dimension formula**: the forms of weight `k + 1/2` on `Γ₀(4)` make up a space of
dimension `⌊k/2⌋ + 1`. -/
theorem finrank_four (k : ℕ) : Module.finrank ℂ (HalfIntegralForm k (Gamma0 4)) = k / 2 + 1 := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (sturmCoeffsₗ_injective (k := k) le_rfl (T_mem_Gamma0 4))
  rw [Module.finrank_fin_fun, sturmLength_Gamma0_four] at h
  exact le_antisymm h (by simpa using (linearIndependent_cohenForm k).fintype_card_le_finrank)

/-! ### Level four -/

/-- **Every diamond operator at level `4` is the identity**: the units modulo `4` are `±1`. -/
@[simp]
theorem diamondOp_four (d : (ZMod 4)ˣ) : diamondOp (dvd_refl 4) k d = LinearMap.id := by
  have key : ∀ d : (ZMod 4)ˣ, d = 1 ∨ d = -1 := by decide
  rcases key d with rfl | rfl
  · exact diamondOp_one _
  · exact diamondOp_neg_one _

/-- **Every form on `Γ₁(4)` has trivial character**: `M_{k+1/2}(4, 1)` is the whole space. -/
theorem charSpace_one_four : charSpace (dvd_refl 4) k 1 = ⊤ := by
  refine eq_top_iff.mpr fun f _ ↦ (mem_charSpace_iff _).mpr fun d ↦ ?_
  have hd : ((1 : DirichletCharacter ℂ 4) d : ℂ) = 1 := MulChar.one_apply_coe d
  rw [diamondOp_four, hd, one_smul, LinearMap.id_apply]

/-- Restriction from `Γ₀(4)` to `Γ₁(4)` is bijective on forms of weight `k + 1/2`: every
form on `Γ₁(4)` is the restriction of a unique form on `Γ₀(4)`. -/
theorem restrict_Gamma1_four_bijective :
    Function.Bijective (restrict (k := k) (Gamma1_le_Gamma0 4)) := by
  refine ⟨restrict_injective _, LinearMap.range_eq_top.mp ?_⟩
  rw [← charSpace_one_eq_range (dvd_refl 4), charSpace_one_four]

/-- Restriction from `Γ₀(4)` to `Γ₁(4)` as a `ℂ`-linear equivalence of forms of weight
`k + 1/2`. -/
noncomputable def gamma0FourEquivGamma1Four (k : ℕ) :
    HalfIntegralForm k (Gamma0 4) ≃ₗ[ℂ] HalfIntegralForm k (Gamma1 4) :=
  restrictEquivOfLeAdjoinNegOne k (Gamma1_le_Gamma0 4) (by
    -- Every unit modulo `4` is `±1`, so `Γ₀(4)` is generated by `Γ₁(4)` and `-I`.
    intro γ hγ
    apply Subgroup.mem_adjoinNegOne_iff.mpr
    have hu : ∀ u : (ZMod 4)ˣ, u = 1 ∨ u = -1 := by decide
    rcases hu ((Gamma0Map 4).toHomUnits ⟨γ, hγ⟩) with h | h
    · exact Or.inl ((mem_Gamma1_iff_toHomUnits_eq_one ⟨γ, hγ⟩).mpr h)
    · apply Or.inr
      have h' : (Gamma0Map 4).toHomUnits (Gamma0.negOne 4 * ⟨γ, hγ⟩) = 1 := by
        rw [map_mul, Gamma0Map_toHomUnits_negOne, h, neg_one_mul, neg_neg]
      have hneg : ((Gamma0.negOne 4 * ⟨γ, hγ⟩ : Gamma0 4) : SL(2, ℤ)) = -γ := by
        rw [Subgroup.coe_mul, Gamma0.coe_negOne, neg_one_mul]
      rw [← hneg]
      exact (mem_Gamma1_iff_toHomUnits_eq_one (Gamma0.negOne 4 * ⟨γ, hγ⟩)).mpr h')

/-- The equivalence `TauCeti.HalfIntegralForm.gamma0FourEquivGamma1Four` does not change the
underlying function. -/
@[simp]
theorem coe_gamma0FourEquivGamma1Four (f : HalfIntegralForm k (Gamma0 4)) :
    ⇑(gamma0FourEquivGamma1Four k f) = f := by
  simp [gamma0FourEquivGamma1Four]

/-- The inverse equivalence also preserves the underlying function. -/
@[simp]
theorem coe_gamma0FourEquivGamma1Four_symm (f : HalfIntegralForm k (Gamma1 4)) :
    ⇑((gamma0FourEquivGamma1Four k).symm f) = f := by
  conv_rhs => rw [← (gamma0FourEquivGamma1Four k).apply_symm_apply f]
  rw [coe_gamma0FourEquivGamma1Four]

/-- **Cohen's dimension formula on `Γ₁(4)`**: `dim M_{k+1/2}(Γ₁(4)) = ⌊k/2⌋ + 1`, the same as on
`Γ₀(4)` (`TauCeti.HalfIntegralForm.finrank_four`). -/
theorem finrank_Gamma1_four (k : ℕ) :
    Module.finrank ℂ (HalfIntegralForm k (Gamma1 4)) = k / 2 + 1 := by
  rw [← (gamma0FourEquivGamma1Four k).finrank_eq, finrank_four]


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
