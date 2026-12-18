/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HalfIntegral.QExpansion
import TauCeti.NumberTheory.ModularForms.HalfIntegral.MulModularForm
import TauCeti.NumberTheory.ModularForms.HalfIntegral.Product

/-!
# The Sturm bound in half-integral weight

Let `Γ ≤ Γ₀(4)` have finite index in `SL(2, ℤ)` and contain `T`, and let `f` be a form of weight
`k + 1/2` on `Γ` with Fourier coefficients `a(n)`. If `a(n) = 0` for every `n` with
`24 n ≤ (2k + 1) [SL(2, ℤ) : Γ]`, then `f = 0`. In particular a form is determined by its
coefficients `a(n)` with `24 n ≤ (2k + 1) [SL(2, ℤ) : Γ]`; on `Γ₀(4)`, of index `6`, these are the
`a(n)` with `n ≤ ⌊k/2⌋`.

By the product law, `f²` transforms in integral weight `2k + 1` with the character
`χ₄(d)^{2k+1}`, whose square is trivial, so `f⁴` is a modular form of weight `2(2k + 1)` on `Γ`.
Its `q`-expansion is the fourth power of that of `f`, so it vanishes at `∞` to four times the
order of `f`, which exceeds the integral-weight Sturm bound `2(2k + 1) [SL(2, ℤ) : Γ] / 12`
(`ModularForm.sturm_bound_finiteIndex_SL2Z`).

## Main definitions

* `TauCeti.HalfIntegralForm.sturmLength k Γ`: one more than the Sturm bound
  `(2k + 1) [SL(2, ℤ) : Γ] / 24`.
* `TauCeti.HalfIntegralForm.sturmCoeffsₗ k Γ`: the first `sturmLength k Γ` Fourier coefficients,
  as a linear map.

## Main results

* `TauCeti.HalfIntegralForm.eq_zero_of_coeff_eq_zero`: the Sturm bound in half-integral weight.
* `TauCeti.HalfIntegralForm.sturmCoeffsₗ_injective`: a form is determined by its first
  `TauCeti.HalfIntegralForm.sturmLength k Γ` coefficients.

## References

* J. Sturm, *On the congruence of modular forms*, in *Number theory (New York, 1984–1985)*,
  Lecture Notes in Math. **1240**, Springer, 1987, 275–280.
-/

public section

open Complex UpperHalfPlane CongruenceSubgroup ModularForm PowerSeries Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm

namespace TauCeti

namespace HalfIntegralForm

variable {k : ℕ} {Γ : Subgroup SL(2, ℤ)}

/-- The fourth power of a form `f` of weight `k + 1/2` on `Γ ≤ Γ₀(4)`, a modular form of weight
`2(2k+1)` on `Γ`: `f²` transforms with the character `χ₄(d)^{2k+1}`, whose square is trivial. -/
private noncomputable def fourthPow (hΓ : Γ ≤ Gamma0 4) (f : HalfIntegralForm k Γ) :
    ModularForm (Γ.map (mapGL ℝ)) ((k + k + 1 : ℤ) + (k + k + 1 : ℤ)) where
  toFun := (⇑f * ⇑f) * (⇑f * ⇑f)
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    rw [← coe_GL_eq_mapGL, ← SL_slash]
    have hχ : ((ZMod.χ₄ (γ 1 1 : ZMod 4) : ℂ) ^ (k + k + 1)) *
        (ZMod.χ₄ (γ 1 1 : ZMod 4) : ℂ) ^ (k + k + 1) = 1 := by
      rw [← mul_pow, ← sq, ← pow_mul, ← Int.cast_pow,
        χ₄_pow_eq_one_of_even le_rfl (even_two_mul _) (hΓ hγ), Int.cast_one]
    rw [mul_slash_SL2, mul_slash_of_mem_Gamma0 f f hγ (hΓ hγ), smul_mul_smul_comm, hχ, one_smul]
  holo' := (f.holo.mul f.holo).mul (f.holo.mul f.holo)
  bdd_at_cusps' hc :=
    (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))).mpr fun A _ ↦ by
      rw [mul_slash_SL2]
      exact (f.bdd.isBoundedAtImInfty_mul_slash f.bdd A).mul
        (f.bdd.isBoundedAtImInfty_mul_slash f.bdd A)

private theorem coe_fourthPow (hΓ : Γ ≤ Gamma0 4) (f : HalfIntegralForm k Γ) :
    ⇑(fourthPow hΓ f) = (⇑f * ⇑f) * (⇑f * ⇑f) :=
  (rfl)

/-- **The Sturm bound in half-integral weight.** Let `Γ ≤ Γ₀(4)` have finite index in `SL(2, ℤ)`
and contain `T`. A form `f` of weight `k + 1/2` on `Γ` whose Fourier coefficients `a(n)` vanish
for all `n` with `24 n ≤ (2k + 1) [SL(2, ℤ) : Γ]` is zero. -/
theorem eq_zero_of_coeff_eq_zero [Γ.FiniteIndex] (hΓ : Γ ≤ Gamma0 4) (hT : ModularGroup.T ∈ Γ)
    {f : HalfIntegralForm k Γ} (hf : ∀ n : ℕ, 24 * n ≤ (2 * k + 1) * Γ.index → coeff f n = 0) :
    f = 0 := by
  set m := (2 * k + 1) * Γ.index / 24 + 1
  -- `qExpansion 1 f = X^m g` with `m` beyond the bound, so `f⁴` vanishes to order `4m`
  obtain ⟨g, hg⟩ : X ^ m ∣ qExpansion 1 f := X_pow_dvd_iff.mpr fun i hi ↦ by
    rw [← coeff_natCast_eq_qExpansion_coeff f hT]
    exact hf i (by omega)
  have ha := f.analyticAt_cuspFunction_zero hT
  have ha2 : AnalyticAt ℂ (cuspFunction 1 (⇑f * ⇑f)) 0 := by
    rw [cuspFunction_mul ha.continuousAt ha.continuousAt]
    exact ha.mul ha
  have hP : qExpansion 1 (fourthPow hΓ f) = X ^ (4 * m) * ((g * g) * (g * g)) := by
    rw [coe_fourthPow, qExpansion_mul ha2 ha2, qExpansion_mul ha ha, hg]
    ring
  have h4 : fourthPow hΓ f = 0 := by
    refine ModularForm.sturm_bound_finiteIndex_SL2Z _ ?_
    rw [Subgroup.strictWidthInfty_eq_one_of_T_mem hT, hP]
    refine lt_of_lt_of_le ?_ (nat_le_order _ (4 * m) fun i hi ↦ ?_)
    · have hw : ((k + k + 1 : ℤ) + (k + k + 1 : ℤ)) * Γ.index =
          2 * (((2 * k + 1) * Γ.index : ℕ) : ℤ) := by
        push_cast
        ring
      rw [hw]
      exact_mod_cast (by omega : (2 * (((2 * k + 1) * Γ.index : ℕ) : ℤ)).toNat / 12 < 4 * m)
    · rw [coeff_X_pow_mul', ite_eq_right (by omega)]
  ext z
  have h := congr($h4 z)
  rw [coe_fourthPow, zero_apply, Pi.mul_apply, Pi.mul_apply, mul_self_eq_zero,
    mul_self_eq_zero] at h
  rw [h, zero_apply]

variable (k Γ) in
/-- The number of Fourier coefficients that determine a form of weight `k + 1/2` on `Γ`: one more
than the half-integral Sturm bound `(2k + 1) [SL(2, ℤ) : Γ] / 24`. -/
noncomputable def sturmLength : ℕ :=
  (2 * k + 1) * Γ.index / 24 + 1

variable (k Γ) in
/-- The Sturm length is one more than the half-integral Sturm bound. -/
theorem sturmLength_def : sturmLength k Γ = (2 * k + 1) * Γ.index / 24 + 1 := by
  rfl

/-- The indices below the Sturm length are exactly those within the half-integral Sturm bound. -/
theorem lt_sturmLength_iff {n : ℕ} : n < sturmLength k Γ ↔ 24 * n ≤ (2 * k + 1) * Γ.index := by
  rw [sturmLength_def, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by norm_num), mul_comm]

variable (k Γ) in
/-- The first `TauCeti.HalfIntegralForm.sturmLength k Γ` Fourier coefficients of a form of weight
`k + 1/2` on `Γ`, as a `ℂ`-linear map. By the Sturm bound it is injective
(`TauCeti.HalfIntegralForm.sturmCoeffsₗ_injective`). -/
noncomputable def sturmCoeffsₗ : HalfIntegralForm k Γ →ₗ[ℂ] Fin (sturmLength k Γ) → ℂ where
  toFun f i := coeff f i
  map_add' f g := funext fun i ↦ coeff_add f g i
  map_smul' c f := funext fun i ↦ coeff_smul c f i

/-- The `i`-th entry of `TauCeti.HalfIntegralForm.sturmCoeffsₗ k Γ f` is the `i`-th Fourier
coefficient of `f`. -/
@[simp]
theorem sturmCoeffsₗ_apply (f : HalfIntegralForm k Γ) (i : Fin (sturmLength k Γ)) :
    sturmCoeffsₗ k Γ f i = coeff f i := by
  simp [sturmCoeffsₗ]

/-- **A form of half-integral weight is determined by its coefficients up to the Sturm bound.** -/
theorem sturmCoeffsₗ_injective [Γ.FiniteIndex] (hΓ : Γ ≤ Gamma0 4) (hT : ModularGroup.T ∈ Γ) :
    Function.Injective (sturmCoeffsₗ k Γ) :=
  (injective_iff_map_eq_zero _).mpr fun f hf ↦ eq_zero_of_coeff_eq_zero hΓ hT fun n hn ↦ by
    simpa using congr_fun hf ⟨n, lt_sturmLength_iff.mpr hn⟩

end HalfIntegralForm

end TauCeti
