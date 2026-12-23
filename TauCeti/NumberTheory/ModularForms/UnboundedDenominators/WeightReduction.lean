/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.WeightedGenFun
public import TauCeti.NumberTheory.ModularForms.UnboundedDenominators.BoundedDenominatorSpan
import TauCeti.Analysis.Complex.UpperHalfPlane.Affine
import TauCeti.Combinatorics.Enumerative.Pentagonal.EulerFunction
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.WeakForm
import TauCeti.NumberTheory.ModularForms.ModularLambda.WeakForm

/-!
# Integral reduction to weight zero

The function `h₀(τ) = λ(τ) / (16 η(τ / 2)²)` (`TauCeti.ModularForm.weightReductionForm`) is
holomorphic without zeros on the upper half-plane and is a weak form of weight `-1` on `Γ(24)`,
with trivial multiplier. With `q = exp (π i τ)`, its expansion at `i∞` is

`h₀ = q ^ (11 / 12) (1 - 6 q + ⋯)`,

where the second factor is a unit of `ℤ⟦X⟧` evaluated at `q`
(`TauCeti.ModularForm.weightReductionSeries`). Multiplying by `h₀ ^ k` therefore turns a weak form
of weight `k` into one of weight `0`, after intersecting the group with `Γ(24)`, and neither
creates nor destroys bounded denominators once the period is a multiple of `24`. This is how
Calegari, Dimitrov and Tang reduce the unbounded denominators theorem to weight `0`.

The period `24` cannot be replaced by `12`: `q` is fixed by `τ ↦ τ + 12`, but `q ^ (11 / 12)`
changes sign.

## Main declarations

* `TauCeti.ModularForm.weightReductionForm`: the function `h₀`.
* `TauCeti.ModularForm.isWeakForm_weightReductionForm_zpow`: `h₀ ^ k` is a weak form of weight
  `-k` on `Γ(24)`.
* `TauCeti.ModularForm.weightReductionSeries`: the unit of `ℤ⟦X⟧` in the expansion of `h₀`.
* `TauCeti.ModularForm.laurentQExpansion_weightReductionForm_zpow`: the expansion of `h₀ ^ k` at
  every period `24 N`.
* `TauCeti.ModularForm.hasBoundedDenominators_laurentQExpansion_weightReductionForm_zpow`: these
  expansions have bounded denominators.
* `TauCeti.IsWeakForm.mul_weightReductionForm_zpow`,
  `TauCeti.ModularForm.isWeakForm_mul_weightReductionForm_zpow_iff`: multiplication by `h₀ ^ k`
  lowers the weight by `k`, and is reversible on subgroups of `Γ(24)`.
* `TauCeti.ModularForm.hasBoundedDenominators_laurentQExpansion_mul_weightReductionForm_zpow_iff`:
  multiplication by `h₀ ^ k` preserves and reflects bounded denominators.
* `TauCeti.IsWeakForm.isBoundedDenominatorGenerator_mul_weightReductionForm_zpow`: if `f` has
  weight `k` and bounded denominators, then `f h₀ ^ k` is a generator of the bounded-denominator
  span `R₂N`, for suitable `N`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), 627–702, the reduction following (1.0.2), p. 628.
-/

public noncomputable section

open UpperHalfPlane CongruenceSubgroup PowerSeries
open scoped ModularForm MatrixGroups Manifold LaurentSeries Real

namespace TauCeti.ModularForm

local notation "𝕢" => Function.Periodic.qParam

/-! ### The function `h₀` -/

/-- The function `h₀(τ) = λ(τ) / (16 η(τ / 2)²)`, of weight `-1` on `Γ(24)`. -/
def weightReductionForm (τ : ℍ) : ℂ :=
  modularLambda τ / (16 * η (τ / 2) ^ 2)

/-- The defining formula for `h₀`. -/
theorem weightReductionForm_apply (τ : ℍ) :
    weightReductionForm τ = modularLambda τ / (16 * η (τ / 2) ^ 2) :=
  (rfl)

/-- `h₀` as a quotient of functions on the upper half-plane. -/
theorem weightReductionForm_eq :
    weightReductionForm =
      (fun τ : ℍ ↦ modularLambda τ) / ((16 : ℂ) • fun τ : ℍ ↦ η (τ / 2) ^ 2) := by
  funext τ
  simp only [weightReductionForm_apply, Pi.div_apply, Pi.smul_apply, smul_eq_mul]

/-- The denominator `η(τ / 2)` of `h₀` does not vanish. -/
private theorem eta_div_two_ne_zero (τ : ℍ) : η ((τ : ℂ) / 2) ≠ 0 :=
  _root_.ModularForm.eta_ne_zero (mod_cast im_div_natCast_pos τ.im_pos 2)

/-- The denominator `16 η(τ / 2)²` of `h₀` does not vanish. -/
private theorem smul_eta_div_two_sq_ne_zero (τ : ℍ) :
    ((16 : ℂ) • fun τ : ℍ ↦ η (τ / 2) ^ 2) τ ≠ 0 := by
  rw [Pi.smul_apply, smul_eq_mul]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (eta_div_two_ne_zero τ))

/-- `h₀` has no zeros on the upper half-plane. -/
theorem weightReductionForm_ne_zero (τ : ℍ) : weightReductionForm τ ≠ 0 := by
  rw [weightReductionForm_eq, Pi.div_apply]
  exact div_ne_zero (modularLambda_ne_zero τ.im_pos) (smul_eta_div_two_sq_ne_zero τ)

/-- `η(τ / 2)²` is a weak form of weight `1` on `Γ(24)`. -/
private theorem isWeakForm_eta_div_two_sq :
    IsWeakForm (Gamma 24) 1 fun τ : ℍ ↦ η (τ / 2) ^ 2 := by
  exact_mod_cast isWeakForm_eta_div_zpow_two_mul (m := 2) (N := 12) (k := 1) (by simp)

/-- **`h₀` is a weak form of weight `-1` on `Γ(24)`**. -/
theorem isWeakForm_weightReductionForm : IsWeakForm (Gamma 24) (-1) weightReductionForm := by
  have hη := isWeakForm_eta_div_two_sq.smul 16
  have hlam := isWeakForm_modularLambda.mono (Gamma_le_Gamma_of_dvd (by decide : 2 ∣ 24))
  rw [← zero_sub, weightReductionForm_eq]
  exact hlam.div hη smul_eta_div_two_sq_ne_zero

/-- `h₀ ^ k` is a weak form of weight `-k` on `Γ(24)`, for every integer `k`. -/
theorem isWeakForm_weightReductionForm_zpow (k : ℤ) :
    IsWeakForm (Gamma 24) (-k) (weightReductionForm ^ k) := by
  simpa using isWeakForm_weightReductionForm.zpow weightReductionForm_ne_zero k

/-! ### The expansion of `h₀` -/

/-- The unit `1 - 6 X + ⋯` of `ℤ⟦X⟧` in the expansion of `h₀`: the series of `λ / (16 q)` times
the square of the inverse of the Euler product `∏ (1 - X ^ n)`. -/
def weightReductionSeries : ℤ⟦X⟧ˣ :=
  modularLambdaCoordinate.unitsEquiv *
    Units.mkOfMulEqOne _ _ (Nat.Partition.partCountGenFun_one_mul_pentagonalSeries ℤ) ^ 2

/-- The defining formula for `weightReductionSeries`, as a power series: the unit in the series of
`λ / 16` times the square of the generating function `∏ (1 - X ^ n)⁻¹` of partitions. -/
theorem coe_weightReductionSeries :
    (weightReductionSeries : ℤ⟦X⟧) =
      (modularLambdaCoordinate.unitsEquiv : ℤ⟦X⟧) *
        Nat.Partition.partCountGenFun (1 : ℤ) ^ 2 := by
  simp [weightReductionSeries]

/-- `weightReductionSeries` is characterized by `X · V · (∏ (1 - X ^ n))² = λ / 16`, as power series
in `q = exp (π i τ)`. -/
theorem X_mul_weightReductionSeries_mul_pentagonalSeries_sq :
    X * (weightReductionSeries : ℤ⟦X⟧) * pentagonalSeries ℤ ^ 2 =
      modularLambdaCoordinate.toPowerSeries := by
  rw [coe_weightReductionSeries, ← FormalCoordinate.X_mul_val_unitsEquiv, mul_assoc, mul_assoc,
    ← mul_pow, Nat.Partition.partCountGenFun_one_mul_pentagonalSeries, one_pow, mul_one]

/-- The unit `weightReductionSeries` has constant coefficient `1`. -/
@[simp]
theorem constantCoeff_weightReductionSeries :
    constantCoeff (weightReductionSeries : ℤ⟦X⟧) = 1 := by
  simp [coe_weightReductionSeries]

/-- Every integer power of `weightReductionSeries` has constant coefficient `1`. -/
@[simp]
theorem constantCoeff_weightReductionSeries_zpow (k : ℤ) :
    constantCoeff ((weightReductionSeries ^ k : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = 1 := by
  have h : Units.map (constantCoeff (R := ℤ) : ℤ⟦X⟧ →* ℤ) weightReductionSeries = 1 :=
    Units.ext (by simp)
  have hk : Units.map (constantCoeff (R := ℤ) : ℤ⟦X⟧ →* ℤ) (weightReductionSeries ^ k) = 1 := by
    rw [map_zpow, h, one_zpow]
  simpa only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_one] using congrArg Units.val hk

/-- The unit `weightReductionSeries` begins `1 - 6 X + ⋯`. -/
@[simp]
theorem coeff_one_weightReductionSeries :
    coeff 1 (weightReductionSeries : ℤ⟦X⟧) = -6 := by
  simp [coe_weightReductionSeries, coeff_one_mul, coeff_one_pow,
    Nat.Partition.coeff_partCountGenFun]

/-- `η(τ / 2)² = q ^ (1 / 12) ∏ (1 - q ^ n)²`, with `q ^ (1 / 12)` the parameter of period `24`. -/
private theorem eta_div_two_sq_eq (τ : ℍ) :
    η ((τ : ℂ) / 2) ^ 2 = 𝕢 ((12 : ℕ+) * 2) τ ^ (1 : ℤ) * eulerFunction (𝕢 2 τ) ^ 2 := by
  have hq : Complex.exp (2 * π * Complex.I * (τ / 2)) = 𝕢 2 τ := by
    rw [← Periodic.exp_pi_mul_I_mul_eq_qParam_two]
    ring_nf
  have hq₁ : ‖𝕢 2 (τ : ℂ)‖ < 1 := Function.Periodic.norm_qParam_lt_one two_pos τ.im_pos
  rw [eta_eq_exp_mul_tprod, hq, ← eulerFunction_eq_tprod hq₁, mul_pow, ← Complex.exp_natCast_mul,
    zpow_one, Function.Periodic.qParam]
  congr 2
  push_cast
  ring

/-- The expansion of `η(τ / 2)²` at period `24`. -/
private theorem laurentQExpansion_eta_div_two_sq :
    TauCeti.UpperHalfPlane.laurentQExpansion ((12 : ℕ+) * 2) (fun τ : ℍ ↦ η (τ / 2) ^ 2) =
      HahnSeries.single 1 1 *
        LaurentSeries.expand ℂ 12 ((pentagonalSeries ℂ ^ 2 : ℂ⟦X⟧) : ℂ⸨X⸩) := by
  have hE := analyticAt_eulerFunction_zero (𝕜 := ℂ)
  have hE₂ : AnalyticAt ℂ ((eulerFunction : ℂ → ℂ) ^ 2) 0 := hE.pow 2
  have hev := TauCeti.UpperHalfPlane.cuspFunction_comp_qParam_eventuallyEq two_pos
    hE₂.continuousAt
  have han := hE₂.congr hev.symm
  rw [funext eta_div_two_sq_eq]
  refine (TauCeti.UpperHalfPlane.laurentQExpansion_qParam_zpow_mul_pnat_mul two_pos
    ((TauCeti.UpperHalfPlane.periodic_qParam_comp_ofComplex (h := 2)).comp
      ((eulerFunction : ℂ → ℂ) ^ 2)) han.meromorphicAt 12 1).trans ?_
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt han,
    TauCeti.UpperHalfPlane.qExpansion_eq_taylorSeries han, taylorSeries_congr hev,
    taylorSeries_pow hE, taylorSeries_eulerFunction]

/-- A weak form on `Γ(24)` has period `24` and is meromorphic at `i∞`. -/
private theorem periodic_and_meromorphicAt_of_isWeakForm_Gamma {k : ℤ} {f : ℍ → ℂ}
    (hf : IsWeakForm (Gamma 24) k f) :
    Function.Periodic (f ∘ ofComplex) (24 : ℝ) ∧ MeromorphicAt (cuspFunction 24 f) 0 := by
  exact ⟨by exact_mod_cast hf.periodic_level, by exact_mod_cast hf.meromorphicAt_cuspFunction_level⟩

/-- The series of `∏ (1 - q ^ n)²` in the variable of period `24` is nonzero. -/
private theorem expand_pentagonalSeries_sq_ne_zero :
    LaurentSeries.expand ℂ 12 ((pentagonalSeries ℂ ^ 2 : ℂ⟦X⟧) : ℂ⸨X⸩) ≠ 0 := by
  exact (map_ne_zero_iff _ (LaurentSeries.expand_injective 12)).mpr <|
    (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr
      (pow_ne_zero 2 (pentagonalSeries_ne_zero ℂ))

/-- The expansion of `h₀` at period `24`, from `h₀ · 16 η(τ / 2)² = λ`. -/
private theorem laurentQExpansion_weightReductionForm_base :
    TauCeti.UpperHalfPlane.laurentQExpansion 24 weightReductionForm =
      HahnSeries.single 11 1 * LaurentSeries.expand ℂ 12
        ((weightReductionSeries : ℤ⟦X⟧).map (Int.castRingHom ℂ) : ℂ⸨X⸩) := by
  have hη := isWeakForm_eta_div_two_sq
  have hηL := laurentQExpansion_eta_div_two_sq
  have hlam := laurentQExpansion_modularLambda 12
  rw [show (((12 : ℕ+) : ℕ) : ℝ) * 2 = 24 by norm_num] at hηL
  rw [show (2 : ℝ) * (((12 : ℕ+) : ℕ) : ℝ) = 24 by norm_num] at hlam
  have hprod : weightReductionForm * ((16 : ℂ) • fun τ : ℍ ↦ η (τ / 2) ^ 2) =
      fun τ : ℍ ↦ modularLambda τ := by
    funext τ
    rw [weightReductionForm_eq, Pi.mul_apply, Pi.div_apply,
      div_mul_cancel₀ _ (smul_eta_div_two_sq_ne_zero τ)]
  have h := congrArg (TauCeti.UpperHalfPlane.laurentQExpansion 24) hprod
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_mul
      (periodic_and_meromorphicAt_of_isWeakForm_Gamma isWeakForm_weightReductionForm).2
      (periodic_and_meromorphicAt_of_isWeakForm_Gamma (hη.smul 16)).2,
    TauCeti.UpperHalfPlane.laurentQExpansion_smul
      (periodic_and_meromorphicAt_of_isWeakForm_Gamma hη).2, hηL, hlam,
    ← X_mul_weightReductionSeries_mul_pentagonalSeries_sq, ← HahnSeries.C_mul_eq_smul,
    map_ofNat] at h
  have h16 : (16 : ℂ⸨X⸩) ≠ 0 := by
    rw [← map_ofNat HahnSeries.C 16]
    exact HahnSeries.C_ne_zero (by norm_num)
  have hs : (HahnSeries.single (1 : ℤ) (1 : ℂ) : ℂ⸨X⸩) ≠ 0 := by simp
  have hsplit : (HahnSeries.single (12 : ℤ) (1 : ℂ) : ℂ⸨X⸩) =
      HahnSeries.single 11 1 * HahnSeries.single 1 1 := by
    rw [HahnSeries.single_mul_single, one_mul]
    norm_num
  refine mul_right_cancel₀
    (mul_ne_zero h16 (mul_ne_zero hs expand_pentagonalSeries_sq_ne_zero)) (h.trans ?_)
  simp only [map_mul, map_pow, map_X, map_pentagonalSeries, HahnSeries.ofPowerSeries_X,
    LaurentSeries.expand_single, PNat.val_ofNat, Nat.cast_ofNat, mul_one, hsplit]
  ring

/-- **The expansion of `h₀ ^ k` at period `24 N`.** In `t = exp (2 π i τ / (24 N))` it is
`t ^ (11 N k)` times the unit `weightReductionSeries ^ k` of `ℤ⟦X⟧` evaluated at
`t ^ (12 N) = exp (π i τ)`. The case `k = -1` is the expansion of `h₀⁻¹`. -/
theorem laurentQExpansion_weightReductionForm_zpow (N : ℕ+) (k : ℤ) :
    TauCeti.UpperHalfPlane.laurentQExpansion ((N : ℕ) * 24) (weightReductionForm ^ k) =
      HahnSeries.single (11 * N * k) 1 * LaurentSeries.expand ℂ (N * 12)
        (((weightReductionSeries ^ k : ℤ⟦X⟧ˣ) : ℤ⟦X⟧).map (Int.castRingHom ℂ) : ℂ⸨X⸩) := by
  have hk := periodic_and_meromorphicAt_of_isWeakForm_Gamma
    (isWeakForm_weightReductionForm_zpow k)
  have hu : (((weightReductionSeries ^ k : ℤ⟦X⟧ˣ) : ℤ⟦X⟧).map (Int.castRingHom ℂ) : ℂ⸨X⸩) =
      ((weightReductionSeries : ℤ⟦X⟧).map (Int.castRingHom ℂ) : ℂ⸨X⸩) ^ k := by
    have h := congrArg Units.val <| map_zpow (Units.map
      (((HahnSeries.ofPowerSeries ℤ ℂ).comp (PowerSeries.map (Int.castRingHom ℂ)) :
        ℤ⟦X⟧ →+* ℂ⸨X⸩) : ℤ⟦X⟧ →* ℂ⸨X⸩)) weightReductionSeries k
    simpa only [Units.val_zpow_eq_zpow_val, Units.coe_map, MonoidHom.coe_ofClass,
      RingHom.comp_apply] using h
  have hsingle (a b : ℤ) :
      (HahnSeries.single (a * b) (1 : ℂ) : ℂ⸨X⸩) = HahnSeries.single a 1 ^ b := by
    rw [RatFunc.single_zpow, RatFunc.single_zpow a, zpow_mul]
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_pnat_mul hk.1 hk.2,
    TauCeti.UpperHalfPlane.laurentQExpansion_zpow
      (periodic_and_meromorphicAt_of_isWeakForm_Gamma isWeakForm_weightReductionForm).2,
    laurentQExpansion_weightReductionForm_base, hu, map_zpow₀, map_zpow₀, map_mul,
    LaurentSeries.expand_single, LaurentSeries.expand_expand, mul_zpow]
  congr 1
  rw [← hsingle]
  congr 2
  ring

/-- The expansion of `h₀ ^ k` at period `24 N` has integer coefficients, so it has bounded
denominators over every coefficient ring `R`. -/
theorem hasBoundedDenominators_laurentQExpansion_weightReductionForm_zpow (R : Type*) [CommRing R]
    [Algebra R ℂ] (N : ℕ+) (k : ℤ) :
    (TauCeti.UpperHalfPlane.laurentQExpansion ((N : ℕ) * 24)
      (weightReductionForm ^ k)).HasBoundedDenominators R := by
  have hint (n : ℤ) : IsLocalization.IsInteger R (n : ℂ) := ⟨n, map_intCast (algebraMap R ℂ) n⟩
  rw [laurentQExpansion_weightReductionForm_zpow]
  refine (HahnSeries.HasBoundedDenominators.of_isInteger fun n ↦ ?_).mul
    ((LaurentSeries.hasBoundedDenominators_expand_iff _).mpr <| .of_isInteger fun n ↦ ?_)
  · rw [HahnSeries.coeff_single]
    split_ifs
    · exact_mod_cast hint 1
    · exact_mod_cast hint 0
  · rw [PowerSeries.coeff_coe]
    split_ifs
    · exact_mod_cast hint 0
    · rw [coeff_map]
      exact hint _

/-! ### Multiplication by `h₀ ^ k` -/

/-- Multiplication by `h₀ ^ (-k)` undoes multiplication by `h₀ ^ k`. -/
private theorem mul_zpow_mul_zpow_neg (f : ℍ → ℂ) (k : ℤ) :
    f * weightReductionForm ^ k * weightReductionForm ^ (-k) = f := by
  funext τ
  simp [weightReductionForm_ne_zero τ]

/-- **Multiplication by `h₀ ^ k` preserves and reflects bounded denominators** at every period
`24 N`, over any ring of coefficients, for functions meromorphic at `i∞`. -/
theorem hasBoundedDenominators_laurentQExpansion_mul_weightReductionForm_zpow_iff
    {R : Type*} [CommRing R] [Algebra R ℂ] {N : ℕ+} {f : ℍ → ℂ}
    (hf : MeromorphicAt (cuspFunction ((N : ℕ) * 24) f) 0) (k : ℤ) :
    (TauCeti.UpperHalfPlane.laurentQExpansion ((N : ℕ) * 24)
        (f * weightReductionForm ^ k)).HasBoundedDenominators R ↔
      (TauCeti.UpperHalfPlane.laurentQExpansion ((N : ℕ) * 24) f).HasBoundedDenominators R := by
  have hm (j : ℤ) : MeromorphicAt (cuspFunction ((N : ℕ) * 24) (weightReductionForm ^ j)) 0 :=
    have h := periodic_and_meromorphicAt_of_isWeakForm_Gamma
      (isWeakForm_weightReductionForm_zpow j)
    TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pnat_mul (by norm_num) h.1 h.2 N
  have hmul {g : ℍ → ℂ} (hg : MeromorphicAt (cuspFunction ((N : ℕ) * 24) g) 0) (j : ℤ)
      (hgd : (TauCeti.UpperHalfPlane.laurentQExpansion ((N : ℕ) * 24) g).HasBoundedDenominators R) :
      (TauCeti.UpperHalfPlane.laurentQExpansion ((N : ℕ) * 24)
        (g * weightReductionForm ^ j)).HasBoundedDenominators R := by
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_mul hg (hm j)]
    exact hgd.mul (hasBoundedDenominators_laurentQExpansion_weightReductionForm_zpow R N j)
  refine ⟨fun h ↦ ?_, hmul hf k⟩
  have := hmul (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul hf (hm k)) (-k) h
  rwa [mul_zpow_mul_zpow_neg] at this

variable {Γ : Subgroup SL(2, ℤ)} {k l : ℤ} {f : ℍ → ℂ}

/-- **Weight reduction.** If `f` is a weak form of weight `l` on `Γ`, then `f h₀ ^ k` is a weak form
of weight `l - k` on `Γ ⊓ Γ(24)`; for `k = l` the weight is `0`. -/
theorem _root_.TauCeti.IsWeakForm.mul_weightReductionForm_zpow (hf : IsWeakForm Γ l f) (k : ℤ) :
    IsWeakForm (Γ ⊓ Gamma 24) (l - k) (f * weightReductionForm ^ k) := by
  rw [sub_eq_add_neg]
  exact (hf.mono inf_le_left).mul ((isWeakForm_weightReductionForm_zpow k).mono inf_le_right)

/-- On a subgroup of `Γ(24)`, multiplication by `h₀ ^ k` identifies the weak forms of weight `l`
with those of weight `l - k`. -/
theorem isWeakForm_mul_weightReductionForm_zpow_iff (hΓ : Γ ≤ Gamma 24) :
    IsWeakForm Γ (l - k) (f * weightReductionForm ^ k) ↔ IsWeakForm Γ l f := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [mul_zpow_mul_zpow_neg, sub_neg_eq_add, sub_add_cancel, inf_of_le_left hΓ] using
      h.mul_weightReductionForm_zpow (-k)
  · simpa only [inf_of_le_left hΓ] using h.mul_weightReductionForm_zpow k

/-- `f h₀ ^ k` is a weak form of weight `l - k` on some congruence subgroup exactly when `f` is a
weak form of weight `l` on some congruence subgroup. -/
theorem exists_isCongruenceSubgroup_isWeakForm_mul_weightReductionForm_zpow_iff :
    (∃ Γ, IsCongruenceSubgroup Γ ∧ IsWeakForm Γ (l - k) (f * weightReductionForm ^ k)) ↔
      ∃ Γ, IsCongruenceSubgroup Γ ∧ IsWeakForm Γ l f := by
  have h24 : IsCongruenceSubgroup (Gamma 24) := Gamma_is_cong_sub 24
  refine ⟨fun ⟨Γ, hΓ, h⟩ ↦ ⟨Γ ⊓ Gamma 24, hΓ.inf h24, ?_⟩, fun ⟨Γ, hΓ, h⟩ ↦
    ⟨Γ ⊓ Gamma 24, hΓ.inf h24, h.mul_weightReductionForm_zpow k⟩⟩
  exact (isWeakForm_mul_weightReductionForm_zpow_iff inf_le_right).mp (h.mono inf_le_left)

/-- **Weight reduction to generators of `R₂N`.** Let `f` be a weak form of weight `k` on a
finite-index subgroup `Γ` whose expansion at period `2 N` has bounded denominators. If `12 ∣ N` and
the strict level of `Γ` divides `2 N`, then `f h₀ ^ k` is a generator of the bounded-denominator
span `R₂N`. The strict level is needed because, in odd weight, `f` need not be invariant under
`±Γ`. -/
theorem _root_.TauCeti.IsWeakForm.isBoundedDenominatorGenerator_mul_weightReductionForm_zpow
    [Γ.FiniteIndex] (hf : IsWeakForm Γ k f) {N : ℕ+} (hN : 12 ∣ (N : ℕ))
    (hΓ : Γ.strictLevel ∣ 2 * N)
    (hfd : (TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℕ)) f).HasBoundedDenominators ℤ) :
    IsBoundedDenominatorGenerator N (f * weightReductionForm ^ k) := by
  have h₀ := hf.mul_weightReductionForm_zpow k
  rw [sub_self] at h₀
  set Δ := Γ ⊓ Gamma 24
  have : Δ.adjoinNegOne.FiniteIndex := Subgroup.finiteIndex_of_le Δ.le_adjoinNegOne
  refine isBoundedDenominatorGenerator_iff.mpr ⟨Δ.adjoinNegOne, this,
    Subgroup.neg_one_mem_adjoinNegOne Δ, ?_, h₀.adjoinNegOne Even.zero, ?_⟩
  · rw [Subgroup.geometricLevel_adjoinNegOne]
    refine Δ.geometricLevel_dvd_strictLevel.trans ?_
    rw [Subgroup.strictLevel_inf, strictLevel_Gamma]
    exact Nat.lcm_dvd hΓ (by omega)
  · obtain ⟨M, hM⟩ := hN
    have hM₀ : 0 < M := Nat.pos_of_ne_zero fun h ↦ N.ne_zero (by simp [hM, h])
    lift M to ℕ+ using hM₀
    have hper : ((2 : ℝ) * (N : ℕ)) = (M : ℕ) * 24 := by
      rw [hM]
      push_cast
      ring
    have hm : MeromorphicAt (cuspFunction (2 * (N : ℕ)) f) 0 := by
      refine hf.meromorphicAt_cuspFunction ?_
      obtain ⟨c, hc⟩ := hΓ
      have := (periodic_slash_comp_ofComplex hf.slash_eq 1).nat_mul c
      rw [SlashAction.slash_one] at this
      convert this using 1
      exact_mod_cast hc.trans (mul_comm _ _)
    rw [hper] at hfd hm ⊢
    exact (hasBoundedDenominators_laurentQExpansion_mul_weightReductionForm_zpow_iff hm k).mpr hfd

/-- A weak form `f` of weight `k` on a finite-index subgroup, with bounded denominators at any
period `h`, becomes a generator of `R₂N` after multiplication by `h₀ ^ k`, for some multiple `N` of
`12` with `h ∣ 2 N`. -/
theorem _root_.TauCeti.IsWeakForm.exists_isBoundedDenominatorGenerator_mul_weightReductionForm_zpow
    [Γ.FiniteIndex] (hf : IsWeakForm Γ k f) {h : ℕ+}
    (hper : Function.Periodic (f ∘ ofComplex) (h : ℕ))
    (hfd : (TauCeti.UpperHalfPlane.laurentQExpansion (h : ℕ) f).HasBoundedDenominators ℤ) :
    ∃ N : ℕ+, (h : ℕ) ∣ 2 * N ∧ 12 ∣ (N : ℕ) ∧
      IsBoundedDenominatorGenerator N (f * weightReductionForm ^ k) := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ+, (L : ℕ) = Γ.strictLevel :=
    ⟨⟨Γ.strictLevel, Γ.strictLevel_pos⟩, PNat.mk_coe _ _⟩
  have hN : ((12 * L * h : ℕ+) : ℕ) = 12 * (L * h) := by
    rw [PNat.mul_coe, PNat.mul_coe, PNat.val_ofNat, mul_assoc]
  have h24 : ((24 * L : ℕ+) : ℕ) = 24 * L := by rw [PNat.mul_coe, PNat.val_ofNat]
  refine ⟨12 * L * h, ⟨24 * L, by rw [hN]; ring⟩, ⟨L * h, hN⟩,
    hf.isBoundedDenominatorGenerator_mul_weightReductionForm_zpow ⟨L * h, hN⟩
      ⟨24 * h, by rw [hN, hL]; ring⟩ ?_⟩
  rw [show (2 : ℝ) * ((12 * L * h : ℕ+) : ℕ) = ((24 * L : ℕ+) : ℕ) * (h : ℕ) by
    rw [hN, h24]; push_cast; ring]
  exact (TauCeti.UpperHalfPlane.hasBoundedDenominators_laurentQExpansion_pnat_mul_iff hper
    (hf.meromorphicAt_cuspFunction hper) _).mpr hfd

end TauCeti.ModularForm
