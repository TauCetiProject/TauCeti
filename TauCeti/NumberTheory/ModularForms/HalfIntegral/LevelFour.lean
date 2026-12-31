/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HalfIntegral.MulModularForm
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.LevelFour
public import TauCeti.NumberTheory.ModularForms.HalfIntegral.Fricke
public import TauCeti.NumberTheory.ModularForms.HalfIntegral.SturmBound
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.HalfIntegral.CuspForm.Criterion
import TauCeti.NumberTheory.ModularForms.HalfIntegral.Product
import TauCeti.NumberTheory.ModularForms.JacobiTheta.Product
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Forms of half-integral weight on `Γ₀(4)`: Cohen's basis and the cusp forms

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
the same dimension. Restriction also identifies their cusp-form subspaces.

The second part of the file counts the cusp forms:

  `dim S_{k+1/2}(Γ₀(4)) = ⌊k/2⌋ - 1` for `k ≥ 2`, and `S_{k+1/2}(Γ₀(4)) = 0` for `k ≤ 1`.

`Γ₀(4)` has three cusps, `∞`, `0` and `1/2`, and only the first two impose a condition: the cusp
`1/2` is irregular (`TauCeti.HalfIntegralForm.isZeroAtImInfty_of_emod_four_eq_two`), so
`f ∈ S_{k+1/2}(Γ₀(4)) ↔ a_f(0) = 0 ∧ a_{W₄ f}(0) = 0`
(`TauCeti.HalfIntegralForm.isCuspForm_iff_coeff_zero_frickeOperator`).

**The dimension.** The map `f ↦ (a_f(0), a_{W₄ f}(0))` on `M_{k+1/2}(Γ₀(4))` therefore has
kernel `S_{k+1/2}(Γ₀(4))`. It is onto for `k ≥ 2`: `θ^{2k+1}` goes to `(1, 1)` and Cohen's form
`θ^{2k-3} F` goes to `(0, 1/16)`
(`TauCeti.HalfIntegralForm.coeff_zero_frickeOperator_cohenForm_one`). The value `1/16` comes
from the constant term `-1/64` of `F` at the cusp `0`
(`TauCeti.EisensteinSeries.tendsto_oddSigmaForm_slash_S`). The count then follows from
`TauCeti.HalfIntegralForm.finrank_four`.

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
* `TauCeti.HalfIntegralForm.map_cuspSpace_restrict_Gamma1_four`: restriction sends the cusp
  subspace on `Γ₀(4)` onto that on `Γ₁(4)`.
* `TauCeti.HalfIntegralForm.finrank_Gamma1_four`: the same dimension formula on `Γ₁(4)`.

* `TauCeti.HalfIntegralForm.coeff_zero_frickeOperator_cohenForm_one`:
  `(W₄ (θ^{2k-3} F))(∞) = 1/16`.
* `TauCeti.HalfIntegralForm.finrank_cuspSpace_four`: `dim S_{k+1/2}(Γ₀(4)) = ⌊k/2⌋ - 1` for
  `k ≥ 2`.
* `TauCeti.HalfIntegralForm.finrank_cuspSpace_four_of_le_one`: `S_{k+1/2}(Γ₀(4)) = 0` for
  `k ≤ 1`.

## References

* H. Cohen, *Sums involving the values at negative integers of L-functions of quadratic
  characters*, Math. Ann. **217** (1975), 271–285.
* N. Koblitz, *Introduction to Elliptic Curves and Modular Forms*, 2nd ed., Springer GTM 97,
  1993, Chapter IV, §1, Proposition 4.
* W. Kohnen, *Modular forms of half-integral weight on `Γ₀(4)`*, Math. Ann. **248** (1980),
  249–266, §1.
* H. Cohen and J. Oesterlé, *Dimensions des espaces de formes modulaires*, Lecture Notes in
  Math. **627** (1977), 69–78.
-/

public section

open Complex Filter UpperHalfPlane CongruenceSubgroup ModularForm PowerSeries
open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Topology Manifold Pointwise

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
@[simp]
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

/-- Restriction maps the cusp subspace on `Γ₀(4)` onto the cusp subspace on `Γ₁(4)`. -/
@[simp]
theorem map_cuspSpace_restrict_Gamma1_four :
    (cuspSpace k (Gamma0 4)).map (restrict (Gamma1_le_Gamma0 4)) = cuspSpace k (Gamma1 4) := by
  have hsurj := (restrict_Gamma1_four_bijective (k := k)).2
  rw [← comap_restrict_cuspSpace (Gamma1_le_Gamma0 4)]
  exact Submodule.map_comap_eq_of_surjective hsurj _

/-- Restriction from `Γ₀(4)` to `Γ₁(4)` as a `ℂ`-linear equivalence of forms of weight
`k + 1/2`. -/
noncomputable def gamma0FourEquivGamma1Four (k : ℕ) :
    HalfIntegralForm k (Gamma0 4) ≃ₗ[ℂ] HalfIntegralForm k (Gamma1 4) :=
  LinearEquiv.ofBijective (restrict (Gamma1_le_Gamma0 4)) restrict_Gamma1_four_bijective

/-- The underlying linear map of
`TauCeti.HalfIntegralForm.gamma0FourEquivGamma1Four` is restriction. -/
@[simp]
theorem gamma0FourEquivGamma1Four_toLinearMap (k : ℕ) :
    (gamma0FourEquivGamma1Four k).toLinearMap = restrict (Gamma1_le_Gamma0 4) :=
  LinearMap.ext fun _ ↦ by
    simp only [LinearEquiv.coe_toLinearMap, gamma0FourEquivGamma1Four,
      LinearEquiv.ofBijective_apply]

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

/-! ### The dimension of `S_{k+1/2}(Γ₀(4))` -/

/-- **`W₄ (θ^{2k-3} F)` tends to `1/16`.** For `k ≥ 2`, the Fricke involution of Cohen's form
`θ^{2k-3} F` is `-4 θ(z)^{2k-3} (F ∣[2] S)(4 z)`, whose limit at `i∞` is `-4 · (-1/64)`. -/
theorem coeff_zero_frickeOperator_cohenForm_one (hk : 2 ≤ k) :
    coeff (frickeOperator le_rfl (fun γ hγ ↦ frickeConjSL_mem_Gamma0 ⟨γ, hγ⟩)
      (cohenForm k ⟨1, by omega⟩)) 0 = 1 / 16 := by
  refine tendsto_nhds_unique ((frickeOperator le_rfl _ _).tendsto_atImInfty (T_mem_Gamma0 4)) ?_
  -- the pointwise formula `W₄ (θ^{2k-3} F) (z) = -4 θ(z)^{2k-3} (F ∣[2] S)(4 z)`
  have hpt (z : ℍ) : frickeSlash k (cohenForm k ⟨1, by omega⟩) z =
      -4 * jacobiTheta (2 * (z : ℂ)) ^ (2 * (k - 2) + 1) *
        (⇑EisensteinSeries.oddSigmaForm ∣[(2 : ℤ)] ModularGroup.S) (scaleGL 4 • z) := by
    have hW : frickeGL ℝ 4 • z = ModularGroup.S • (scaleGL 4 • z) := by
      rw [frickeGL_eq_mapGL_S_mul_scaleGL, mul_smul, ← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
        ← ModularGroup.sl_moeb]
    have hθ := jacobiTheta_two_mul_frickeGL_smul_sq z
    have hθ0 := jacobiTheta_two_mul_ne_zero z
    have hθW := jacobiTheta_two_mul_ne_zero (frickeGL ℝ 4 • z)
    have hz : (z : ℂ) ≠ 0 := ne_zero z
    have hn : 2 * k + 1 = 2 * (k - 2) + 1 + 2 * 2 := by omega
    have hden : denom ModularGroup.S ((scaleGL 4 • z : ℍ) : ℂ) = 4 * z := by
      rw [ModularGroup.denom_S, coe_scaleGL_smul, Nat.cast_ofNat]
    have h4 : jacobiTheta (2 * ((frickeGL ℝ 4 • z : ℍ) : ℂ)) ^ (2 * k + 1) =
        jacobiTheta (2 * ((frickeGL ℝ 4 • z : ℍ) : ℂ)) ^ (2 * (k - 2) + 1) *
          (-4 * (z : ℂ) ^ 2 * jacobiTheta (2 * (z : ℂ)) ^ 4) := by
      rw [hn, pow_add _ (2 * (k - 2) + 1) (2 * 2), pow_mul, hθ]
      linear_combination (4 * jacobiTheta (2 * ((frickeGL ℝ 4 • z : ℍ) : ℂ)) ^ (2 * (k - 2) + 1) *
        (z : ℂ) ^ 2 * jacobiTheta (2 * (z : ℂ)) ^ 4) * I_sq
    have hθz : jacobiTheta (2 * (z : ℂ)) ^ (2 * k + 1) =
        jacobiTheta (2 * (z : ℂ)) ^ (2 * (k - 2) + 1) * jacobiTheta (2 * (z : ℂ)) ^ 4 := by
      rw [hn, pow_add _ (2 * (k - 2) + 1) (2 * 2)]
    rw [frickeSlash_apply, cohenForm_apply, SL_slash_apply, ← hW, hden, pow_one, h4, hθz,
      show (-(2 : ℤ)) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    field_simp
  have hθ : Tendsto (fun z : ℍ ↦ jacobiTheta (2 * (z : ℂ)) ^ (2 * (k - 2) + 1)) atImInfty
      (𝓝 1) := by
    have h := tendsto_thetaPow_atImInfty (Γ := Gamma0 4) (k - 2)
    rwa [show ⇑(thetaPow (k - 2) : HalfIntegralForm (k - 2) (Gamma0 4)) = fun z : ℍ ↦
      jacobiTheta (2 * (z : ℂ)) ^ (2 * (k - 2) + 1) from funext (thetaPow_apply _)] at h
  have hu : (scaleGL 4 : GL (Fin 2) ℝ) 1 0 = 0 := by simp
  have hF := EisensteinSeries.tendsto_oddSigmaForm_slash_S.comp (tendsto_smul_atImInfty hu)
  have h := (hθ.const_mul (-4)).mul hF
  rw [show (-4 : ℂ) * 1 * (-1 / 64) = 1 / 16 by norm_num] at h
  rw [coe_frickeOperator, funext hpt]
  exact h

/-- The constant terms at `∞` and at `0`, `f ↦ (a_f(0), a_{W₄ f}(0))`, on the forms of weight
`k + 1/2` on `Γ₀(4)`. -/
private noncomputable def constantTerms (k : ℕ) :
    HalfIntegralForm k (Gamma0 4) →ₗ[ℂ] ℂ × ℂ where
  toFun f := (coeff f 0,
    coeff (frickeOperator le_rfl (fun γ hγ ↦ frickeConjSL_mem_Gamma0 ⟨γ, hγ⟩) f) 0)
  map_add' f g := by simp
  map_smul' c f := by simp

/-- The kernel of the constant-term map is the space of cusp forms. -/
private theorem ker_constantTerms (k : ℕ) :
    LinearMap.ker (constantTerms k) = cuspSpace k (Gamma0 4) := by
  ext f
  rw [LinearMap.mem_ker, mem_cuspSpace,
    isCuspForm_iff_coeff_zero_frickeOperator (Gamma1_le_Gamma0 4) le_rfl
      (fun γ hγ ↦ frickeConjSL_mem_Gamma0 ⟨γ, hγ⟩)]
  simp [constantTerms, Prod.ext_iff]

/-- For `k ≥ 2` the constant-term map is onto: `θ^{2k+1} ↦ (1, 1)` and `θ^{2k-3} F ↦ (0, 1/16)`. -/
private theorem constantTerms_surjective (hk : 2 ≤ k) :
    Function.Surjective (constantTerms k) := by
  rintro ⟨x, y⟩
  refine ⟨x • thetaPow k + (16 * (y - x)) • cohenForm k ⟨1, by omega⟩, ?_⟩
  have h₁ : coeff (cohenForm k ⟨1, by omega⟩) 0 = 0 :=
    coeff_cohenForm_of_lt (j := ⟨1, by omega⟩) (n := 0) (by simp)
  have h₂ := coeff_zero_frickeOperator_cohenForm_one hk
  simp only [constantTerms, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
    coeff_zero_thetaPow, h₁, frickeOperator_thetaPow, h₂]
  ext
  · simp
  · simp only [Prod.smul_mk, smul_eq_mul, mul_one, one_div, mul_zero, Prod.mk_add_mk, add_zero]
    ring

/-- **The dimension of `S_{k+1/2}(Γ₀(4))`.** For `k ≥ 2`, the cusp forms of weight `k + 1/2` on
`Γ₀(4)` make up a space of dimension `⌊k/2⌋ - 1`: two less than Cohen's `⌊k/2⌋ + 1`, one
Eisenstein dimension for each of the regular cusps `∞` and `0`. For `k ≤ 1` see
`TauCeti.HalfIntegralForm.finrank_cuspSpace_four_of_le_one`. -/
theorem finrank_cuspSpace_four (k : ℕ) (hk : 2 ≤ k) :
    Module.finrank ℂ (cuspSpace k (Gamma0 4)) = k / 2 - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (constantTerms k)
  rw [LinearMap.range_eq_top.mpr (constantTerms_surjective hk), finrank_top,
    Module.finrank_prod, Module.finrank_self, ker_constantTerms, finrank_four] at h
  omega

/-- **There are no cusp forms of weight `1/2` or `3/2` on `Γ₀(4)`.** For `k ≤ 1` the space of
forms is the line spanned by `θ^{2k+1}`, which is not a cusp form. -/
theorem finrank_cuspSpace_four_of_le_one (k : ℕ) (hk : k ≤ 1) :
    Module.finrank ℂ (cuspSpace k (Gamma0 4)) = 0 := by
  have hne : cuspSpace k (Gamma0 4) ≠ ⊤ := fun h ↦
    not_isCuspForm_thetaPow k (mem_cuspSpace.mp (h ▸ Submodule.mem_top))
  have := Submodule.finrank_lt hne
  rw [finrank_four] at this
  omega

end HalfIntegralForm

end TauCeti
