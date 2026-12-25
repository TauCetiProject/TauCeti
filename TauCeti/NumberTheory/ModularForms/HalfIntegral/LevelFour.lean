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
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.ConstantTerm
import TauCeti.NumberTheory.ModularForms.HalfIntegral.Product
import TauCeti.NumberTheory.ModularForms.JacobiTheta.Product
import TauCeti.NumberTheory.ModularForms.QExpansion.Irregular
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

The second part of the file counts the cusp forms:

  `dim S_{k+1/2}(Γ₀(4)) = ⌊k/2⌋ - 1` for `k ≥ 2`, and `S_{k+1/2}(Γ₀(4)) = 0` for `k ≤ 1`.

`Γ₀(4)` has three cusps, `∞`, `0` and `1/2`, and only the first two impose a condition.

**The cusp `1/2` is irregular.** Let `A = (1 0; 2 1)`, so that `A ∞ = 1/2`, and let `f` be a form
of weight `k + 1/2` on a group `Γ ⊇ Γ₁(4)`. The square `f²` is a form of the odd weight `2k + 1`
on `Γ ∩ Γ₁(4)` (`TauCeti.HalfIntegralForm.mul_slash_of_mem_Gamma1`). Now `A (-T) A⁻¹ = (1 -1; 4 -3)`
lies in `Γ₁(4)`, so the translate `G = f² ∣[2k+1] A` is a form of odd weight on a group
containing `-T`. Only the `e(nz/2)` with `n` of the parity of the weight occur in its expansion
(`TauCeti.ModularForm.qExpansion_coeff_eq_zero_of_parity_ne`), so its constant term vanishes and
`G → 0`. Since `|G(z)| = (|f(A z)| / |2 z + 1|^{k+1/2})²`, the cusp quotient
of `f` at `A` tends to `0`. The same holds at every `A ∈ SL(2, ℤ)` whose lower-left entry is `2`
modulo `4`, because such an `A` lies in `Γ₀(4) (1 0; 2 1)`
(`TauCeti.HalfIntegralForm.isZeroAtImInfty_of_emod_four_eq_two`). Classically: the theta
multiplier gives the cusp `1/2` the phase `κ = (2k+1)/4 ∉ ℤ`, so no constant term can occur there.

**The cusp criterion.** Every `A ∈ SL(2, ℤ)` lies in `Γ₀(4) B T^m`, where `B = 1` when `4 ∣ c`,
`B = (1 0; 2 1)` when `c ≡ 2 (mod 4)` and `B = S` when `c` is odd. The quotient
`|f|² / |c z + d|^{2k+1}` does not change under `Γ₀(4)` on the left or `T` on the right. So
vanishing at every cusp reduces to vanishing at `∞` and at `0`, and vanishing at `0` is vanishing
of `W₄ f` at `∞`, since `W (w / 4) = S w`. For `Γ₁(4) ≤ Γ ≤ Γ₀(4)` normalized by the Fricke
matrix, such as `Γ₀(4)` and `Γ₁(4)`, this gives
`f ∈ S_{k+1/2}(Γ) ↔ a_f(0) = 0 ∧ a_{W₄ f}(0) = 0`
(`TauCeti.HalfIntegralForm.isCuspForm_iff_coeff_zero_frickeOperator`).

**The dimension.** The map `f ↦ (a_f(0), a_{W₄ f}(0))` on `M_{k+1/2}(Γ₀(4))` therefore has
kernel `S_{k+1/2}(Γ₀(4))`. It is onto for `k ≥ 2`: `θ^{2k+1}` goes to `(1, 1)` and Cohen's form
`θ^{2k-3} F` goes to `(0, 1/16)`
(`TauCeti.HalfIntegralForm.coeff_zero_frickeOperator_cohenForm_one`). The value `1/16` comes
from the constant term `-1/64` of `F` at the cusp `0`, which is read off the constant terms
`1 - gcd(c, t)² / t` of the corrected series `E₂(z) - t E₂(t z)`. The count then follows from
`TauCeti.HalfIntegralForm.finrank_four`.

## Main definitions

* `TauCeti.HalfIntegralForm.cohenForm k j`: the form `θ^{2(k-2j)+1} F^j` of weight `k + 1/2` on
  `Γ₀(4)`, for `j ≤ ⌊k/2⌋`.
* `TauCeti.HalfIntegralForm.cohenBasis k`: these forms, as a basis.

## Main results

* `TauCeti.HalfIntegralForm.coeff_cohenForm_of_lt`, `TauCeti.HalfIntegralForm.coeff_cohenForm_self`:
  `θ^{2(k-2j)+1} F^j = q^j + O(q^{j+1})`.
* `TauCeti.HalfIntegralForm.sturmLength_Gamma0_four`: on `Γ₀(4)` the Sturm length is `⌊k/2⌋ + 1`.
* `TauCeti.HalfIntegralForm.linearIndependent_cohenForm`: these forms are linearly independent.
* `TauCeti.HalfIntegralForm.finrank_four`: `dim M_{k+1/2}(Γ₀(4)) = ⌊k/2⌋ + 1`.
* `TauCeti.HalfIntegralForm.isZeroAtImInfty_of_emod_four_eq_two`: the cusp `1/2` is irregular:
  every form of weight `k + 1/2` on `Γ ⊇ Γ₁(4)` vanishes at every `A` with `c ≡ 2 (mod 4)`.
* `TauCeti.HalfIntegralForm.isCuspForm_iff_coeff_zero_frickeOperator`: for `Γ₁(4) ≤ Γ ≤ Γ₀(4)`
  normalized by `W₄`, `f` is a cusp form exactly when `a_f(0) = 0` and `a_{W₄ f}(0) = 0`.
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

/-- **Cohen's basis** of the forms of weight `k + 1/2` on `Γ₀(4)`: the forms
`θ^{2(k-2j)+1} F^j`, `0 ≤ j ≤ ⌊k/2⌋` (`TauCeti.HalfIntegralForm.cohenForm`). -/
noncomputable def cohenBasis (k : ℕ) :
    Module.Basis (Fin (k / 2 + 1)) ℂ (HalfIntegralForm k (Gamma0 4)) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_cohenForm k) (by simp [finrank_four])

/-- The elements of Cohen's basis are Cohen's forms. -/
@[simp]
theorem cohenBasis_apply (k : ℕ) (j : Fin (k / 2 + 1)) : cohenBasis k j = cohenForm k j := by
  simp [cohenBasis]

/-! ### Cusp quotients through the square -/

/-- The cusp quotient `|f(A z)| / |c z + d|^{k+1/2}` tends to `0` exactly when the
weight-`2k+1` slash of `f²` by `A` does: the norm of the latter is the square of the former. -/
private theorem isZeroAtImInfty_cuspQuotient_iff (f : ℍ → ℂ) (A : SL(2, ℤ)) :
    IsZeroAtImInfty (fun z : ℍ ↦ ‖f (A • z)‖ / ‖denom A z‖ ^ ((2 * k + 1 : ℝ) / 2)) ↔
      IsZeroAtImInfty ((f * f) ∣[(k + k + 1 : ℤ)] A) := by
  set Q := fun z : ℍ ↦ ‖f (A • z)‖ / ‖denom A z‖ ^ ((2 * k + 1 : ℝ) / 2)
  have hQ (z : ℍ) : 0 ≤ Q z := by positivity
  have hn : (fun z ↦ ‖((f * f) ∣[(k + k + 1 : ℤ)] A) z‖) = fun z ↦ Q z * Q z :=
    funext fun z ↦ norm_mul_slash_apply k k f f A z
  rw [IsZeroAtImInfty, ZeroAtFilter, IsZeroAtImInfty, ZeroAtFilter,
    tendsto_zero_iff_norm_tendsto_zero (f := (f * f) ∣[(k + k + 1 : ℤ)] A), hn]
  refine ⟨fun h ↦ by simpa using h.mul h, fun h ↦ ?_⟩
  simpa [Function.comp_def, Real.sqrt_mul_self (hQ _)] using
    (Real.continuous_sqrt.tendsto 0).comp h

/-! ### The action of `Γ₀(4)` on the square -/

/-- Every element of `Γ₀(4)` lies in `Γ₁(4)` up to sign. -/
private theorem mem_Gamma1_or_neg_mem_Gamma1 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) :
    γ ∈ Gamma1 4 ∨ -γ ∈ Gamma1 4 := by
  have hc : ((γ 1 0 : ℤ) : ZMod 4) = 0 := Gamma0_mem.mp hγ
  have hdet : ((γ 0 0 : ℤ) : ZMod 4) * (γ 1 1 : ℤ) - (γ 0 1 : ℤ) * (γ 1 0 : ℤ) = 1 := by
    have h := γ.det_coe
    rw [Matrix.det_fin_two] at h
    have := congrArg (fun x : ℤ ↦ (x : ZMod 4)) h
    push_cast at this
    exact this
  rw [hc, mul_zero, sub_zero] at hdet
  simp only [Gamma1_mem, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg, hc,
    neg_zero, and_true]
  generalize ((γ 0 0 : ℤ) : ZMod 4) = a at hdet ⊢
  generalize ((γ 1 1 : ℤ) : ZMod 4) = d at hdet ⊢
  revert a d
  decide

/-- For `γ ∈ Γ₁(4)` and `Γ ⊇ Γ₁(4)`, the square of a form of weight `k + 1/2` on `Γ` changes sign
under `-γ` in the odd weight `2k + 1`. -/
private theorem mul_self_slash_neg (hΓ : Gamma1 4 ≤ Γ) (f : HalfIntegralForm k Γ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma1 4) : (⇑f * ⇑f) ∣[(k + k + 1 : ℤ)] (-γ) = -(⇑f * ⇑f) := by
  ext z
  have h := congrFun (mul_slash_of_mem_Gamma1 f f (hΓ hγ) hγ) z
  have hodd : Odd (-(k + k + 1 : ℤ)) := ⟨-(k : ℤ) - 1, by ring⟩
  rw [SL_slash_apply] at h ⊢
  have hd : denom ((-γ : SL(2, ℤ)) : GL (Fin 2) ℝ) z = -denom (γ : GL (Fin 2) ℝ) z := by
    rw [ModularGroup.denom_apply, ModularGroup.denom_apply]
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]
    ring
  rw [ModularGroup.SL_neg_smul, hd, hodd.neg_zpow, Pi.neg_apply, ← h]
  ring

/-- For `γ ∈ Γ₀(4)` and `Γ ⊇ Γ₁(4)`, the square `F = f²` of a form of weight `k + 1/2` on `Γ`
satisfies `F ∣ γ = ±F`, so `F ∣ (γ A)` vanishes at `i∞` exactly when `F ∣ A` does. -/
private theorem isZeroAtImInfty_mul_self_slash_mul_iff (hΓ : Gamma1 4 ≤ Γ)
    (f : HalfIntegralForm k Γ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) (A : SL(2, ℤ)) :
    IsZeroAtImInfty ((⇑f * ⇑f) ∣[(k + k + 1 : ℤ)] (γ * A)) ↔
      IsZeroAtImInfty ((⇑f * ⇑f) ∣[(k + k + 1 : ℤ)] A) := by
  rw [SlashAction.slash_mul]
  rcases mem_Gamma1_or_neg_mem_Gamma1 hγ with h | h
  · rw [mul_slash_of_mem_Gamma1 f f (hΓ h) h]
  · rw [← neg_neg γ, mul_self_slash_neg hΓ f h, SlashAction.neg_slash]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa using (h : Tendsto _ _ _).neg
    · simpa using (h : Tendsto _ _ _).neg

/-! ### The irregular cusp `1/2` -/

/-- The matrix `(1 0; 2 1)`, which carries `∞` to the cusp `1/2`. -/
private def cuspHalf : SL(2, ℤ) :=
  ⟨!![1, 0; 2, 1], by norm_num [Matrix.det_fin_two_of]⟩

/-- **The square of a form vanishes at the cusp `1/2`.** -/
private theorem isZeroAtImInfty_mul_self_slash_cuspHalf (hΓ : Gamma1 4 ≤ Γ)
    (f : HalfIntegralForm k Γ) :
    IsZeroAtImInfty ((⇑f * ⇑f) ∣[(k + k + 1 : ℤ)] cuspHalf) := by
  -- `(1 0; 2 1) (-T) = γ (1 0; 2 1)` with `γ = (1 -1; 4 -3) ∈ Γ₁(4)`, so `-T` lies in the
  -- conjugate of `Γ ∩ Γ₁(4)`, where `f²` is a form of odd weight
  let γ : SL(2, ℤ) := ⟨!![1, -1; 4, -3], by norm_num [Matrix.det_fin_two_of]⟩
  have hγ : γ ∈ Gamma1 4 := by
    rw [Gamma1_mem]
    refine ⟨?_, ?_, ?_⟩ <;> decide
  have hmul : cuspHalf * -ModularGroup.T = γ * cuspHalf := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hneg : -upperRightHom (1 : ℝ) ∈ ConjAct.toConjAct (mapGL ℝ cuspHalf)⁻¹ •
      ((Γ ⊓ Gamma1 4 : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) := by
    rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, ConjAct.toConjAct_smul]
    refine ⟨γ, Subgroup.mem_inf.mpr ⟨hΓ hγ, hγ⟩, ?_⟩
    have h1 := ModularGroup.mapGL_T_zpow_eq_upperRightHom (S := ℝ) 1
    rw [zpow_one, Int.cast_one] at h1
    have hn : mapGL ℝ (-ModularGroup.T) = -mapGL ℝ ModularGroup.T := by
      ext i j
      simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    rw [← h1, ← hn, ← map_mul, ← map_inv, ← map_mul, hmul, mul_inv_cancel_right]
  have hper : (2 : ℝ) ∈ (ConjAct.toConjAct (mapGL ℝ cuspHalf)⁻¹ •
      ((Γ ⊓ Gamma1 4 : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))).strictPeriods := by
    rw [Subgroup.mem_strictPeriods_iff]
    have hs := Subgroup.pow_mem _ hneg 2
    rwa [neg_sq, ← AddChar.map_nsmul_eq_pow, two_nsmul, one_add_one_eq_two] at hs
  -- the translate of `f²` by `(1 0; 2 1)` has odd weight, so its constant term vanishes
  set G := _root_.ModularForm.translate (f.mul f) (mapGL ℝ cuspHalf)
  have h0 := TauCeti.ModularForm.qExpansion_coeff_eq_zero_of_parity_ne G one_pos hneg (n := 0)
    fun h ↦ (Int.not_even_iff_odd.mpr ⟨(k : ℤ), by ring⟩) (h.mp ⟨0, rfl⟩)
  have ht := ModularFormClass.tendsto_atImInfty G (h := 2 * 1) (by norm_num) (by simpa using hper)
  rw [h0, _root_.ModularForm.coe_translate, coe_mul] at ht
  rw [ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
  exact ht

/-- **The cusp `1/2` is irregular.** Let `f` be a form of weight `k + 1/2` on a group
`Γ ⊇ Γ₁(4)`, such as `Γ₀(4)` or `Γ₁(4)`. For every `A = (a b; c d) ∈ SL(2, ℤ)` with
`c ≡ 2 (mod 4)`, that is, every `A` carrying `∞` to a cusp `Γ₀(4)`-equivalent to `1/2`, the cusp
quotient `|f(A z)| / |c z + d|^{k+1/2}` tends to `0` at `i∞`. So `f` vanishes at the cusp `1/2`
whatever its behaviour at `∞` and `0`. -/
theorem isZeroAtImInfty_of_emod_four_eq_two (hΓ : Gamma1 4 ≤ Γ) (f : HalfIntegralForm k Γ)
    {A : SL(2, ℤ)} (hA : A 1 0 % 4 = 2) :
    IsZeroAtImInfty fun z : ℍ ↦ ‖f (A • z)‖ / ‖denom A z‖ ^ ((2 * k + 1 : ℝ) / 2) := by
  rw [isZeroAtImInfty_cuspQuotient_iff]
  -- `A = (A (1 0; 2 1)⁻¹) (1 0; 2 1)` with `A (1 0; 2 1)⁻¹ ∈ Γ₀(4)`
  have hγ : A * cuspHalf⁻¹ ∈ Gamma0 4 := by
    rw [Gamma0_mem]
    have hdet := A.det_coe
    rw [Matrix.det_fin_two] at hdet
    have h10 : (A * cuspHalf⁻¹) 1 0 = A 1 0 - 2 * A 1 1 := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two]
      simp [cuspHalf, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    obtain ⟨t, ht⟩ : ∃ t, A 1 0 = 4 * t + 2 := ⟨A 1 0 / 4, by omega⟩
    have hodd : Odd (A 0 0 * A 1 1) := ⟨A 0 1 * (2 * t + 1), by
      rw [ht] at hdet; linear_combination hdet⟩
    obtain ⟨e, he⟩ := (Int.odd_mul.mp hodd).2
    rw [h10, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨t - e, by rw [ht, he]; push_cast; ring⟩
  rw [show A = A * cuspHalf⁻¹ * cuspHalf by group,
    isZeroAtImInfty_mul_self_slash_mul_iff hΓ f hγ]
  exact isZeroAtImInfty_mul_self_slash_cuspHalf hΓ f

/-! ### The cusp criterion -/

/-- **Reduction to the cusps `∞` and `0`.** On `Γ ⊇ Γ₁(4)`, if `f²` vanishes at `i∞` and so does
its weight-`2k+1` slash by `S`, then every slash of `f²` by `SL(2, ℤ)` vanishes at `i∞`. -/
private theorem isZeroAtImInfty_mul_self_slash (hΓ : Gamma1 4 ≤ Γ) (f : HalfIntegralForm k Γ)
    (hinf : IsZeroAtImInfty (⇑f * ⇑f))
    (h0 : IsZeroAtImInfty ((⇑f * ⇑f) ∣[(k + k + 1 : ℤ)] ModularGroup.S)) (A : SL(2, ℤ)) :
    IsZeroAtImInfty ((⇑f * ⇑f) ∣[(k + k + 1 : ℤ)] A) := by
  have hdet := A.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hc : A 1 0 % 4 = 0 ∨ A 1 0 % 4 = 2 ∨ A 1 0 % 2 = 1 := by omega
  rcases hc with hc | hc | hc
  · -- `A ∈ Γ₀(4)`
    have hA : A ∈ Gamma0 4 := by
      rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
      omega
    rw [← mul_one A, isZeroAtImInfty_mul_self_slash_mul_iff hΓ f hA, SlashAction.slash_one]
    exact hinf
  · exact (isZeroAtImInfty_cuspQuotient_iff _ A).mp (isZeroAtImInfty_of_emod_four_eq_two hΓ f hc)
  · -- `A = γ S T^m` with `m = c d` and `γ ∈ Γ₀(4)`
    set m := A 1 0 * A 1 1
    have hγ : A * (ModularGroup.S * ModularGroup.T ^ m)⁻¹ ∈ Gamma0 4 := by
      rw [Gamma0_mem]
      have h10 : (A * (ModularGroup.S * ModularGroup.T ^ m)⁻¹) 1 0 = A 1 0 * m - A 1 1 := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
          Matrix.adjugate_fin_two, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow]
        simp [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      obtain ⟨t, ht⟩ : ∃ t, A 1 0 = 2 * t + 1 := ⟨A 1 0 / 2, by omega⟩
      rw [h10, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨A 1 1 * (t * (t + 1)), by rw [show m = A 1 0 * A 1 1 from rfl, ht]; ring⟩
    rw [show A = A * (ModularGroup.S * ModularGroup.T ^ m)⁻¹ * (ModularGroup.S *
      ModularGroup.T ^ m) by group, isZeroAtImInfty_mul_self_slash_mul_iff hΓ f hγ,
      SlashAction.slash_mul]
    have h := tendsto_slash_atImInfty_of_upperTriangular (k + k + 1 : ℤ)
      (mapGL ℝ (ModularGroup.T ^ m)) (by simp) h0
    rw [map_zero, zero_mul, zero_mul] at h
    rwa [ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]

/-- The weight-`2k+1` slash of `f²` by `S` is `(-i/2)^{2k+1}` times the square of `W₄ f`,
evaluated at `w / 4`: since `W (w / 4) = S w`, both are `f(S w)² / w^{2k+1}` up to this factor. -/
private theorem mul_self_slash_S_apply (f : ℍ → ℂ) (w : ℍ) :
    ((f * f) ∣[(k + k + 1 : ℤ)] ModularGroup.S) w =
      (-I / 2) ^ (2 * k + 1) * frickeSlash k f ((scaleGL 4)⁻¹ • w) ^ 2 := by
  set z := (scaleGL 4)⁻¹ • w
  have hz : (z : ℂ) = w / 4 := by simp [z]
  have hW : frickeGL ℝ 4 • z = ModularGroup.S • w := by
    ext1
    rw [coe_frickeGL_smul, modular_S_smul, UpperHalfPlane.coe_mk, hz]
    have : (w : ℂ) ≠ 0 := ne_zero w
    push_cast
    field_simp
  have hθ := jacobiTheta_two_mul_frickeGL_smul_sq z
  have hθ0 := jacobiTheta_two_mul_ne_zero z
  have hθW := jacobiTheta_two_mul_ne_zero (frickeGL ℝ 4 • z)
  have hw : (w : ℂ) ≠ 0 := ne_zero w
  rw [hW] at hθ hθW
  have hθn : jacobiTheta (2 * ((ModularGroup.S • w : ℍ) : ℂ)) ^ (2 * (2 * k + 1)) =
      (-2 * I * z) ^ (2 * k + 1) * jacobiTheta (2 * (z : ℂ)) ^ (2 * (2 * k + 1)) := by
    rw [pow_mul, hθ, mul_pow, ← pow_mul]
  have hfs : frickeSlash k f z ^ 2 * (-2 * I * z) ^ (2 * k + 1) = f (ModularGroup.S • w) ^ 2 := by
    rw [frickeSlash_apply, hW, div_pow, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm (2 * k + 1) 2, hθn]
    field_simp
  have hz' : -2 * I * (z : ℂ) = -I / 2 * w := by rw [hz]; ring
  have hden : denom ModularGroup.S w = w := by
    rw [ModularGroup.denom_apply]
    simp [ModularGroup.S]
  rw [hz', mul_pow] at hfs
  rw [SL_slash_apply, Pi.mul_apply, hden, ← sq, ← hfs,
    show (-(k + k + 1 : ℤ)) = -((2 * k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  field_simp

/-- If `W₄ f` tends to `0` at `i∞`, then so does the slash of `f²` by `S`. -/
private theorem isZeroAtImInfty_mul_self_slash_S {f : ℍ → ℂ}
    (hf : IsZeroAtImInfty (frickeSlash k f)) :
    IsZeroAtImInfty ((f * f) ∣[(k + k + 1 : ℤ)] ModularGroup.S) := by
  have hu : ((scaleGL 4)⁻¹ : GL (Fin 2) ℝ) 1 0 = 0 := by rw [coe_inv_scaleGL]; simp
  have h := ((hf : Tendsto _ _ _).comp (tendsto_smul_atImInfty hu)).pow 2 |>.const_mul
    ((-I / 2) ^ (2 * k + 1))
  rw [IsZeroAtImInfty, ZeroAtFilter, funext (mul_self_slash_S_apply (k := k) f)]
  simpa [Function.comp_def] using h

/-- **The cusp criterion.** Let `Γ₁(4) ≤ Γ ≤ Γ₀(4)` be normalized by the Fricke matrix `W`, such
as `Γ₀(4)` or `Γ₁(4)`. A form `f` of weight `k + 1/2` on `Γ` is a cusp form exactly when its
constant term `a_f(0)` at `∞` and the constant term `a_{W₄ f}(0)` of `W₄ f`, which is its value at
the cusp `0`, both vanish: the cusp `1/2` imposes no condition
(`TauCeti.HalfIntegralForm.isZeroAtImInfty_of_emod_four_eq_two`). -/
theorem isCuspForm_iff_coeff_zero_frickeOperator (hΓ₁ : Gamma1 4 ≤ Γ) (hΓ : Γ ≤ Gamma0 4)
    (hW : ∀ γ (hγ : γ ∈ Γ), frickeConjSL ⟨γ, hΓ hγ⟩ ∈ Γ) {f : HalfIntegralForm k Γ} :
    IsCuspForm f ↔ coeff f 0 = 0 ∧ coeff (frickeOperator hΓ hW f) 0 = 0 := by
  have hT : ModularGroup.T ∈ Γ := hΓ₁ <| by
    rw [Gamma1_mem]
    refine ⟨?_, ?_, ?_⟩ <;> simp [ModularGroup.T]
  refine ⟨fun hf ↦ ⟨hf.coeff_zero hT, ?_⟩, fun ⟨hinf, h0⟩ ↦ ?_⟩
  · exact ((isCuspForm_frickeOperator_iff hΓ hW).mpr hf).coeff_zero hT
  have hfinf : IsZeroAtImInfty f := by
    simpa [IsZeroAtImInfty, ZeroAtFilter, hinf] using f.tendsto_atImInfty hT
  have hW0 : IsZeroAtImInfty (frickeSlash k f) := by
    simpa [IsZeroAtImInfty, ZeroAtFilter, h0] using (frickeOperator hΓ hW f).tendsto_atImInfty hT
  rw [isCuspForm_iff, zeroAtCusps_iff]
  refine fun A ↦ (isZeroAtImInfty_cuspQuotient_iff _ A).mpr ?_
  refine isZeroAtImInfty_mul_self_slash hΓ₁ f ?_ (isZeroAtImInfty_mul_self_slash_S hW0) A
  have h := (hfinf : Tendsto _ _ _).mul hfinf
  rw [mul_zero] at h
  exact h

/-! ### The dimension of `S_{k+1/2}(Γ₀(4))` -/

/-- **The constant term of `F` at the cusp `0`.** The weight-two form `F = ∑_{n odd} σ(n) qⁿ`
satisfies `(F ∣[2] S)(z) → -1/64` at `i∞`; this is
`(E₂(z) - 4 E₂(4z)) - 3 (E₂(z) - 2 E₂(2z))` divided by `48`, with constant terms `3/4` and `1/2`
at the cusp `0`. -/
private theorem tendsto_oddSigmaForm_slash_S :
    Tendsto (⇑EisensteinSeries.oddSigmaForm ∣[(2 : ℤ)] ModularGroup.S) atImInfty
      (𝓝 (-1 / 64)) := by
  have h4 := EisensteinSeries.tendsto_correctedE2_slash_atImInfty 4 ModularGroup.S
  have h2 := EisensteinSeries.tendsto_correctedE2_slash_atImInfty 2 ModularGroup.S
  rw [EisensteinSeries.coe_oddSigmaForm, ModularForm.SL_slash,
    Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ModularForm.smul_slash, SlashAction.sub_slash,
    ModularForm.smul_slash]
  have hσ : ∀ c : ℂ, σ (mapGL ℝ ModularGroup.S) c = c := fun c ↦ by
    simp [σ]
  simp only [hσ]
  have h := (h4.sub (h2.const_smul (3 : ℂ))).const_smul (48 : ℂ)⁻¹
  convert h using 2
  simp [ModularGroup.S]
  norm_num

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
      ext1
      simp only [coe_frickeGL_smul, modular_S_smul, UpperHalfPlane.coe_mk, coe_scaleGL_smul]
      push_cast
      field_simp
    have hθ := jacobiTheta_two_mul_frickeGL_smul_sq z
    have hθ0 := jacobiTheta_two_mul_ne_zero z
    have hθW := jacobiTheta_two_mul_ne_zero (frickeGL ℝ 4 • z)
    have hz : (z : ℂ) ≠ 0 := ne_zero z
    have hn : 2 * k + 1 = 2 * (k - 2) + 1 + 2 * 2 := by omega
    have hden : denom ModularGroup.S ((scaleGL 4 • z : ℍ) : ℂ) = 4 * z := by
      rw [ModularGroup.denom_apply, coe_scaleGL_smul]
      simp [ModularGroup.S]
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
  have hF := tendsto_oddSigmaForm_slash_S.comp (tendsto_smul_atImInfty hu)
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
  ext <;> simp
  ring

/-- **The dimension of `S_{k+1/2}(Γ₀(4))`.** For `k ≥ 2`, the cusp forms of weight `k + 1/2` on
`Γ₀(4)` make up a space of dimension `⌊k/2⌋ - 1`: two less than Cohen's `⌊k/2⌋ + 1`, one
Eisenstein dimension for each of the regular cusps `∞` and `0`. For `k ≤ 1` see
`TauCeti.HalfIntegralForm.finrank_cuspSpace_four_of_le_one`. -/
theorem finrank_cuspSpace_four (hk : 2 ≤ k) :
    Module.finrank ℂ (cuspSpace k (Gamma0 4)) = k / 2 - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (constantTerms k)
  rw [LinearMap.range_eq_top.mpr (constantTerms_surjective hk), finrank_top,
    Module.finrank_prod, Module.finrank_self, ker_constantTerms, finrank_four] at h
  omega

/-- **There are no cusp forms of weight `1/2` or `3/2` on `Γ₀(4)`.** For `k ≤ 1` the space of
forms is the line spanned by `θ^{2k+1}`, which is not a cusp form. -/
theorem finrank_cuspSpace_four_of_le_one (hk : k ≤ 1) :
    Module.finrank ℂ (cuspSpace k (Gamma0 4)) = 0 := by
  have hne : cuspSpace k (Gamma0 4) ≠ ⊤ := fun h ↦
    not_isCuspForm_thetaPow k (mem_cuspSpace.mp (h ▸ Submodule.mem_top))
  have := Submodule.finrank_lt hne
  rw [finrank_four] at this
  omega

end HalfIntegralForm

end TauCeti
