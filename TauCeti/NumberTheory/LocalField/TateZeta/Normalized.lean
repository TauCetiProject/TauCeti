/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.TateZeta.Continuation
public import TauCeti.NumberTheory.LocalField.TateZeta.Eigendistribution
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.NumberTheory.LocalField.Unramified.Character
import TauCeti.RingTheory.Valuation.ValuativeRel.ResidueCard

/-!
# The normalized zeta distributions `z₀(s, ω)` over a nonarchimedean local field

Let `K` be a nonarchimedean local field with residue field of cardinality `q`, `ν` a Haar measure
on `Kˣ`, `ω : Kˣ → ℂˣ` a quasi-character of exponent `r` and `ω_s = |·| ^ s`. The zeta
distribution `z(s, ω) : f ↦ z(s, ω; f)` on the test functions `S(K)`
(`TauCeti.TateZeta.localZetaFunctional`) is only defined on the half-plane `re s + r > 0`. Following
Kudla, this file constructs for **every** `s ∈ ℂ` a nonzero `ω ω_s`-eigendistribution `z₀(s, ω)`,
depending holomorphically on `s`, which is `L(s, ω)⁻¹ z(s, ω)` on the half-plane:

* the **regularized zeta distribution** `R_s(f) = z(s, ω; f - f(0) 1_𝒪)`
  (`TauCeti.TateZeta.regularizedZetaFunctional`). As `f - f(0) 1_𝒪` vanishes near `0` and far
  out, the integral converges absolutely for every `s` and is a Laurent polynomial in `q ^ (-s)`.
  It agrees with `z(s, ω)` on test functions vanishing at `0`, and `z(s, ω) = R_s + z(s, ω; 1_𝒪) δ₀`
  on the half-plane. For `ω = 1` and `s = 0` it is Kudla's lift `λ₀(f) = ∫ (f - f(0) 1_𝒪) d^×x`
  (3.12) of the multiplicative Haar measure: it is invariant under `𝒪[K]ˣ`, and translating by a
  uniformizer `ϖ` changes it by `-ν(𝒪[K]ˣ) δ₀` (3.13). In particular the Haar measure `d^×x` on
  `Kˣ` is the restriction of no `Kˣ`-invariant distribution on `S(K)`
  (`TauCeti.TateZeta.exists_apply_extendByZeroUnits_ne_integral`), since the indicator of `𝒪[K]ˣ`
  is the difference of `1_𝒪` and its translate by `ϖ`.
* the **normalized zeta distribution** `z₀(s, ω)` (`TauCeti.TateZeta.normalizedZetaFunctional`).
  For ramified `ω` (nontrivial on `𝒪[K]ˣ`) it is `R_s`, which is then already an
  eigendistribution and equals `z(s, ω)` on the half-plane, where `z(s, ω; 1_𝒪) = 0`: the local
  `L`-factor is `1` (3.16). For unramified `ω` it is Kudla's (3.5)
  `z₀(s, ω)(f) = z(s, ω; f - f(ϖ⁻¹ ·))`, the regularized distribution of the difference
  `f - f(ϖ⁻¹ ·)`, which vanishes near `0`; equivalently
  `z₀(s, ω) = (1 - ω(ϖ) q ^ (-s)) R_s + ν(𝒪[K]ˣ) δ₀`, which does not depend on `ϖ`. On the
  half-plane `z(s, ω) = L(s, ω) z₀(s, ω)` with `L(s, ω) = (1 - ω(ϖ) q ^ (-s))⁻¹` (3.6), and
  `z₀(s, ω)(1_𝒪) = ν(𝒪[K]ˣ)` for every `s` (3.8).

Consequently `z₀(s, ω)` is a nonzero element of `S′(ω ω_s)` for every `s`, and every
quasi-character `ω` has a nonzero eigendistribution `z₀(0, ω) ∈ S′(ω)`. At the poles of
`L(s, ω)`, where `ω ω_s = 1`, it is `ν(𝒪[K]ˣ) δ₀`.

## Main definitions

* `TauCeti.TateZeta.indicatorInteger K`: the test function `1_𝒪`.
* `TauCeti.TateZeta.regularizedZetaFunctional ν ω s`: the distribution
  `f ↦ z(s, ω; f - f(0) 1_𝒪)`.
* `TauCeti.TateZeta.normalizedZetaFunctional ν ω s`: Kudla's normalized zeta distribution
  `z₀(s, ω)`.

## Main results

* `TauCeti.TateZeta.localZetaFunctional_eq_regularizedZetaFunctional_add`:
  `z(s, ω) = R_s + z(s, ω; 1_𝒪) δ₀` on `re s + r > 0`.
* `TauCeti.TateZeta.regularizedZetaFunctional_apply_rep_of_mem_unitFiltration_zero`,
  `TauCeti.TateZeta.regularizedZetaFunctional_apply_rep_of_isUniformizer`: the translation laws
  (3.13) of the regularized distribution.
* `TauCeti.TateZeta.exists_apply_extendByZeroUnits_ne_integral`: no invariant distribution
  restricts to the Haar measure on `Kˣ`.
* `TauCeti.TateZeta.normalizedZetaFunctional_of_unramified`,
  `TauCeti.TateZeta.normalizedZetaFunctional_apply_of_unramified`,
  `TauCeti.TateZeta.normalizedZetaFunctional_of_ramified`: the two descriptions of `z₀(s, ω)`.
* `TauCeti.TateZeta.normalizedZetaFunctional_mem_eigendistributions`: `z₀(s, ω) ∈ S′(ω ω_s)`.
* `TauCeti.TateZeta.differentiable_normalizedZetaFunctional_apply`: `s ↦ z₀(s, ω)(f)` is entire.
* `TauCeti.TateZeta.smul_localZetaFunctional_eq_normalizedZetaFunctional_of_unramified`,
  `TauCeti.TateZeta.localZetaFunctional_eq_normalizedZetaFunctional_of_ramified`:
  `z(s, ω) = L(s, ω) z₀(s, ω)` on the half-plane of convergence.
* `TauCeti.TateZeta.normalizedZetaFunctional_indicatorInteger_of_unramified`:
  `z₀(s, ω)(1_𝒪) = ν(𝒪[K]ˣ)`.
* `TauCeti.TateZeta.normalizedZetaFunctional_ne_zero`, `TauCeti.TateZeta.eigendistributions_ne_bot`:
  `z₀(s, ω) ≠ 0`, so `S′(ω) ≠ 0` for every quasi-character `ω`.
* `TauCeti.TateZeta.normalizedZetaFunctional_eq_smul_evalₗ_zero`: `z₀(s, ω) = ν(𝒪[K]ˣ) δ₀` when
  `ω ω_s = 1`.

## References

* S. S. Kudla, *Tate's thesis*, in J. Bernstein and S. Gelbart, eds., *An Introduction to the
  Langlands Program*, §3, pp. 115–119, (3.5)–(3.17).
-/

public section
noncomputable section

open MeasureTheory Complex ValuativeRel Set Filter Topology LocallyConstant

namespace TauCeti.TateZeta

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- The local zeta integral `z(s, ω; f)` for `ν` and the normalized absolute value. -/
local notation "𝔷[" ν "]" => localZetaIntegral ν (fun x ↦ (normalizedAbsoluteValue _ x : ℝ))

/-! ### The test function `1_𝒪` -/

variable (K) in
/-- The indicator `1_𝒪` of the ring of integers, as a test function in `S(K)`. -/
def indicatorInteger : compactlySupported ℂ K ℂ :=
  ⟨⟨(𝒪[K] : Set K).indicator 1, isLocallyConstant_indicator_integer K⟩,
    mem_compactlySupported.2 (hasCompactSupport_indicator_integer K)⟩

omit [MeasurableSpace K] [BorelSpace K] in
@[simp]
theorem coe_indicatorInteger :
    ⇑(indicatorInteger K : LocallyConstant K ℂ) = (𝒪[K] : Set K).indicator 1 :=
  (rfl)

omit [MeasurableSpace K] [BorelSpace K] in
/-- Translating `1_𝒪` by a unit of `𝒪[K]` leaves it unchanged. -/
theorem compactlySupportedRep_indicatorInteger_of_mem_unitFiltration_zero {u : Kˣ}
    (hu : u ∈ unitFiltration K 0) :
    compactlySupportedRep ℂ Kˣ K ℂ u (indicatorInteger K) = indicatorInteger K := by
  refine compactlySupported.ext fun x ↦ ?_
  simp only [compactlySupportedRep_apply_coe, Units.smul_def, smul_eq_mul, coe_indicatorInteger,
    Set.indicator, SetLike.mem_coe, mem_integer_iff_normalizedAbsoluteValue_le_one, map_mul,
    normalizedAbsoluteValue_of_mem_unitFiltration_zero (inv_mem hu), one_mul, Pi.one_apply]

omit [MeasurableSpace K] [BorelSpace K] in
/-- On units, `1_𝒪 - 1_𝒪(ϖ⁻¹ ·)` is the indicator of `𝒪[K]ˣ`, for a uniformizer `ϖ`. -/
private theorem indicator_integer_sub_indicator_integer_inv_mul {ϖ : Kˣ}
    (hϖ : IsUniformizer K ϖ) (x : Kˣ) :
    (𝒪[K] : Set K).indicator (1 : K → ℂ) x -
        (𝒪[K] : Set K).indicator 1 ((ϖ⁻¹ : Kˣ) * (x : K)) =
      (unitFiltration K 0 : Set Kˣ).indicator 1 x := by
  have h₁ := mem_integer_iff_toAdd_normalizedValuation_nonneg x
  have h₂ := mem_integer_iff_toAdd_normalizedValuation_nonneg (ϖ⁻¹ * x)
  have h₀ : x ∈ unitFiltration K 0 ↔ (normalizedValuation K x).toAdd = 0 := by
    rw [mem_unitFiltration_zero, ← normalizedValuation_eq_one_iff, ← toAdd_eq_zero]
  have hv : (normalizedValuation K (ϖ⁻¹ * x)).toAdd = (normalizedValuation K x).toAdd - 1 := by
    rw [map_mul, map_inv, (isUniformizer_def ϖ).1 hϖ, toAdd_mul, toAdd_inv, toAdd_ofAdd]
    ring
  rw [Units.val_mul] at h₂
  rw [hv] at h₂
  by_cases hx : 0 ≤ (normalizedValuation K x).toAdd - 1
  · rw [Set.indicator_of_mem (h₁.2 (by omega)), Set.indicator_of_mem (h₂.2 hx),
      Set.indicator_of_notMem (mt h₀.1 (by omega))]
    simp
  · rw [Set.indicator_of_notMem (mt h₂.1 hx), sub_zero]
    by_cases hx' : (normalizedValuation K x).toAdd = 0
    · rw [Set.indicator_of_mem (h₁.2 hx'.ge), Set.indicator_of_mem (h₀.2 hx')]
      simp
    · rw [Set.indicator_of_notMem (mt h₁.1 (by omega)), Set.indicator_of_notMem (mt h₀.1 hx')]

/-! ### The regularized zeta distribution -/

variable (ν : Measure Kˣ) [ν.IsHaarMeasure] (ω : Kˣ →ₜ* ℂˣ) (s : ℂ)

/-- The integrand of `z(s, ω; f - f(0) 1_𝒪)` is integrable for every `s`. -/
private theorem integrable_sub_indicator (f : compactlySupported ℂ K ℂ) :
    Integrable (fun x : Kˣ ↦ ((f : LocallyConstant K ℂ) x - (f : LocallyConstant K ℂ) 0 *
      (𝒪[K] : Set K).indicator 1 (x : K)) * (ω x : ℂ) *
        ((normalizedAbsoluteValue K x : ℝ) : ℂ) ^ s) ν := by
  obtain ⟨a, b, hab⟩ := exists_forall_valuationShell_sub_indicator_eq_zero
    (f : LocallyConstant K ℂ).isLocallyConstant (mem_compactlySupported.1 f.property)
  exact integrable_of_forall_valuationShell ν ω ((f : LocallyConstant K ℂ).continuous.sub
    (continuous_const.mul (continuous_indicator_integer K))) hab s

/-- **The regularized zeta distribution** `R_s : f ↦ z(s, ω; f - f(0) 1_𝒪)` on `S(K)`. Since
`f - f(0) 1_𝒪` vanishes near `0`, the integral converges absolutely for every `s ∈ ℂ`. For
`ω = 1` and `s = 0` it is Kudla's lift `λ₀` of the Haar measure on `Kˣ`. -/
def regularizedZetaFunctional : Module.Dual ℂ (compactlySupported ℂ K ℂ) where
  toFun f := 𝔷[ν] ω (fun x ↦ (f : LocallyConstant K ℂ) x -
    (f : LocallyConstant K ℂ) 0 * (𝒪[K] : Set K).indicator 1 x) s
  map_add' f g := by
    rw [← localZetaIntegral_add ν _ ω (integrable_sub_indicator ν ω s f)
      (integrable_sub_indicator ν ω s g)]
    congr 1
    ext x
    simp only [Submodule.coe_add, coe_add, Pi.add_apply]
    ring
  map_smul' c f := by
    rw [RingHom.id_apply, smul_eq_mul, ← localZetaIntegral_const_mul]
    congr 1
    ext x
    simp only [Submodule.coe_smul, LocallyConstant.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

theorem regularizedZetaFunctional_apply (f : compactlySupported ℂ K ℂ) :
    regularizedZetaFunctional ν ω s f = 𝔷[ν] ω (fun x ↦ (f : LocallyConstant K ℂ) x -
      (f : LocallyConstant K ℂ) 0 * (𝒪[K] : Set K).indicator 1 x) s :=
  (rfl)

/-- On a test function vanishing at `0`, the regularized distribution is the zeta integral. -/
theorem regularizedZetaFunctional_apply_of_apply_zero {f : compactlySupported ℂ K ℂ}
    (hf : (f : LocallyConstant K ℂ) 0 = 0) :
    regularizedZetaFunctional ν ω s f = 𝔷[ν] ω (f : LocallyConstant K ℂ) s := by
  rw [regularizedZetaFunctional_apply]
  simp [hf]

/-- On the extension by zero of a test function on `Kˣ`, the regularized distribution is the zeta
integral: `R_s` restricts to `ω(x) |x| ^ s d^×x` on `C_c^∞(Kˣ)`. -/
theorem regularizedZetaFunctional_apply_extendByZeroUnits (f : compactlySupported ℂ Kˣ ℂ) :
    regularizedZetaFunctional ν ω s (extendByZeroUnits ℂ K ℂ f) =
      ∫ x, (f : LocallyConstant Kˣ ℂ) x * (ω x : ℂ) *
        ((normalizedAbsoluteValue K x : ℝ) : ℂ) ^ s ∂ν := by
  rw [regularizedZetaFunctional_apply_of_apply_zero _ _ _
    (extendByZeroUnits_apply_of_not_isUnit f not_isUnit_zero), localZetaIntegral_def]
  simp only [extendByZeroUnits_apply_val]

/-- `R_s` vanishes on `1_𝒪`. -/
@[simp]
theorem regularizedZetaFunctional_indicatorInteger :
    regularizedZetaFunctional ν ω s (indicatorInteger K) = 0 := by
  rw [regularizedZetaFunctional_apply, coe_indicatorInteger]
  simp only [Set.indicator_of_mem (zero_mem 𝒪[K]), Pi.one_apply, one_mul, sub_self]
  simp [localZetaIntegral_def]

/-- `s ↦ R_s(f)` is entire: it is a Laurent polynomial in `q ^ (-s)`. -/
theorem differentiable_regularizedZetaFunctional_apply (f : compactlySupported ℂ K ℂ) :
    Differentiable ℂ fun s ↦ regularizedZetaFunctional ν ω s f := by
  obtain ⟨a, b, hab⟩ := exists_forall_valuationShell_sub_indicator_eq_zero
    (f : LocallyConstant K ℂ).isLocallyConstant (mem_compactlySupported.1 f.property)
  exact differentiable_localZetaIntegral_of_forall_valuationShell ν ω
    ((f : LocallyConstant K ℂ).continuous.sub
      (continuous_const.mul (continuous_indicator_integer K))) hab

/-- **The zeta distribution in terms of the regularized one.** On the half-plane `re s + r > 0`
of absolute convergence, `z(s, ω) = R_s + z(s, ω; 1_𝒪) δ₀`. -/
theorem localZetaFunctional_eq_regularizedZetaFunctional_add {s : ℂ}
    (hs : 0 < s.re + characterExponent K ω) :
    localZetaFunctional ν ω hs = regularizedZetaFunctional ν ω s +
      𝔷[ν] ω ((𝒪[K] : Set K).indicator 1) s • compactlySupported.evalₗ ℂ ℂ (0 : K) := by
  ext f
  have hfg : ⇑(f : LocallyConstant K ℂ) = (fun x ↦ (f : LocallyConstant K ℂ) x -
      (f : LocallyConstant K ℂ) 0 * (𝒪[K] : Set K).indicator 1 x) +
        fun x ↦ (f : LocallyConstant K ℂ) 0 * (𝒪[K] : Set K).indicator 1 x := by
    ext x
    simp
  rw [localZetaFunctional_apply, hfg, localZetaIntegral_add ν _ ω
    (integrable_sub_indicator ν ω s f) (localZetaIntegral_convergent ν ω
      (continuous_const.mul (continuous_indicator_integer K))
      (hasCompactSupport_indicator_integer K).mul_left hs), localZetaIntegral_const_mul,
    LinearMap.add_apply, LinearMap.smul_apply, regularizedZetaFunctional_apply,
    compactlySupported.evalₗ_apply, smul_eq_mul, mul_comm]

/-- On test functions vanishing at `0`, the regularized distribution is an `ω ω_s`-eigenvector:
`R_s(f(a⁻¹ ·)) = ω(a) |a| ^ s R_s(f)`. -/
private theorem regularizedZetaFunctional_apply_rep_of_apply_zero (a : Kˣ)
    {f : compactlySupported ℂ K ℂ} (hf : (f : LocallyConstant K ℂ) 0 = 0) :
    regularizedZetaFunctional ν ω s (compactlySupportedRep ℂ Kˣ K ℂ a f) =
      ((ω * normalizedAbsCpowCharacter K s) a : ℂ) * regularizedZetaFunctional ν ω s f := by
  have hf' : (compactlySupportedRep ℂ Kˣ K ℂ a f : LocallyConstant K ℂ) 0 = 0 := by
    rw [compactlySupportedRep_apply_coe, smul_zero]
    exact hf
  have hcomp : ⇑(compactlySupportedRep ℂ Kˣ K ℂ a f : LocallyConstant K ℂ) =
      fun x ↦ (f : LocallyConstant K ℂ) ((a⁻¹ : Kˣ) * x) := by
    ext x
    rw [compactlySupportedRep_apply_coe, Units.smul_def, smul_eq_mul]
  rw [regularizedZetaFunctional_apply_of_apply_zero _ _ _ hf',
    regularizedZetaFunctional_apply_of_apply_zero _ _ _ hf, hcomp, localZetaIntegral_comp_inv_mul]

/-- **The translation law of `R_s`.** Translating a test function `f` by `a ∈ Kˣ` multiplies
`R_s(f)` by `ω(a) |a| ^ s`, up to the defect `f(0) R_s(1_𝒪(a⁻¹ ·))`. -/
private theorem regularizedZetaFunctional_apply_rep (a : Kˣ) (f : compactlySupported ℂ K ℂ) :
    regularizedZetaFunctional ν ω s (compactlySupportedRep ℂ Kˣ K ℂ a f) =
      ((ω * normalizedAbsCpowCharacter K s) a : ℂ) * regularizedZetaFunctional ν ω s f +
        (f : LocallyConstant K ℂ) 0 * regularizedZetaFunctional ν ω s
          (compactlySupportedRep ℂ Kˣ K ℂ a (indicatorInteger K)) := by
  set k := f - (f : LocallyConstant K ℂ) 0 • indicatorInteger K
  have hk : (k : LocallyConstant K ℂ) 0 = 0 := by
    simp only [k, Submodule.coe_sub, Submodule.coe_smul, LocallyConstant.coe_sub,
      LocallyConstant.coe_smul, Pi.sub_apply, Pi.smul_apply, coe_indicatorInteger,
      Set.indicator_of_mem (zero_mem 𝒪[K]), Pi.one_apply, smul_eq_mul, mul_one, sub_self]
  have hf : f = k + (f : LocallyConstant K ℂ) 0 • indicatorInteger K := by
    rw [sub_add_cancel]
  have hRf : regularizedZetaFunctional ν ω s f = regularizedZetaFunctional ν ω s k := by
    conv_lhs => rw [hf]
    rw [map_add, map_smul, regularizedZetaFunctional_indicatorInteger, smul_zero, add_zero]
  conv_lhs => rw [hf]
  rw [map_add, map_smul, map_add, map_smul, regularizedZetaFunctional_apply_rep_of_apply_zero _ _ _
    a hk, smul_eq_mul, hRf]

/-- **`R_s` under units.** Translating by `u ∈ 𝒪[K]ˣ` multiplies `R_s` by `ω(u)`: for `ω = 1` the
lift `λ₀` is `𝒪[K]ˣ`-invariant. -/
theorem regularizedZetaFunctional_apply_rep_of_mem_unitFiltration_zero {u : Kˣ}
    (hu : u ∈ unitFiltration K 0) (f : compactlySupported ℂ K ℂ) :
    regularizedZetaFunctional ν ω s (compactlySupportedRep ℂ Kˣ K ℂ u f) =
      ω u * regularizedZetaFunctional ν ω s f := by
  rw [regularizedZetaFunctional_apply_rep,
    compactlySupportedRep_indicatorInteger_of_mem_unitFiltration_zero hu,
    regularizedZetaFunctional_indicatorInteger, mul_zero, add_zero]
  simp [coe_normalizedAbsCpowCharacter_apply, normalizedAbsoluteValue_of_mem_unitFiltration_zero hu]

/-- `R_s(1_𝒪(ϖ⁻¹ ·)) = -∫_{𝒪[K]ˣ} ω dν` for a uniformizer `ϖ`. -/
private theorem regularizedZetaFunctional_rep_indicatorInteger_of_isUniformizer {ϖ : Kˣ}
    (hϖ : IsUniformizer K ϖ) :
    regularizedZetaFunctional ν ω s (compactlySupportedRep ℂ Kˣ K ℂ ϖ (indicatorInteger K)) =
      -∫ x in (unitFiltration K 0 : Set Kˣ), (ω x : ℂ) ∂ν := by
  rw [regularizedZetaFunctional_apply, localZetaIntegral_def, ← integral_neg,
    ← integral_indicator (isOpen_unitFiltration 0).measurableSet]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [compactlySupportedRep_apply_coe, smul_zero, coe_indicatorInteger,
    Set.indicator_of_mem (zero_mem 𝒪[K]), Pi.one_apply, one_mul, Units.smul_def, smul_eq_mul]
  rw [← neg_sub, indicator_integer_sub_indicator_integer_inv_mul hϖ]
  by_cases hx : x ∈ unitFiltration K 0
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply,
      normalizedAbsoluteValue_of_mem_unitFiltration_zero hx]
    simp
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    simp

/-- **Kudla's (3.13).** For unramified `ω` and a uniformizer `ϖ`, translating by `ϖ` gives
`R_s(f(ϖ⁻¹ ·)) = ω(ϖ) q ^ (-s) R_s(f) - ν(𝒪[K]ˣ) f(0)`. For `ω = 1` and `s = 0` this is
`r′(ϖ) λ₀ = λ₀ - ν(𝒪[K]ˣ) δ₀`: the lift `λ₀` of the Haar measure is not invariant. -/
theorem regularizedZetaFunctional_apply_rep_of_isUniformizer
    {ω : Kˣ →ₜ* ℂˣ} (hω : unitFiltration K 0 ≤ ω.ker) {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ)
    (f : compactlySupported ℂ K ℂ) :
    regularizedZetaFunctional ν ω s (compactlySupportedRep ℂ Kˣ K ℂ ϖ f) =
      ω ϖ * (Nat.card 𝓀[K] : ℂ) ^ (-s) * regularizedZetaFunctional ν ω s f -
        ν.real (unitFiltration K 0 : Set Kˣ) * (f : LocallyConstant K ℂ) 0 := by
  have h1 (x : Kˣ) (hx : x ∈ (unitFiltration K 0 : Set Kˣ)) : (ω x : ℂ) = 1 := by
    have hωx : ω x = 1 := hω hx
    rw [hωx, Units.val_one]
  rw [regularizedZetaFunctional_apply_rep,
    regularizedZetaFunctional_rep_indicatorInteger_of_isUniformizer _ _ _ hϖ,
    setIntegral_congr_fun (isOpen_unitFiltration 0).measurableSet h1, setIntegral_const,
    ContinuousMonoidHom.mul_apply, Units.val_mul,
    coe_normalizedAbsCpowCharacter_apply_of_isUniformizer s hϖ, Complex.real_smul, mul_one]
  ring

/-- For ramified `ω`, `R_s` vanishes on every translate of `1_𝒪`. -/
private theorem regularizedZetaFunctional_rep_indicatorInteger_of_ramified
    {ω : Kˣ →ₜ* ℂˣ} (hω : ¬ unitFiltration K 0 ≤ ω.ker) (a : Kˣ) :
    regularizedZetaFunctional ν ω s
      (compactlySupportedRep ℂ Kˣ K ℂ a (indicatorInteger K)) = 0 := by
  rw [regularizedZetaFunctional_apply]
  refine localZetaIntegral_eq_zero_of_ramified ν hω (fun v hv x ↦ ?_) s
  -- The integrand `1_𝒪(a⁻¹ x) - 1_𝒪(x)` is invariant under `𝒪[K]ˣ`.
  simp only [compactlySupportedRep_apply_coe, Units.smul_def, smul_eq_mul, smul_zero,
    coe_indicatorInteger, Set.indicator, SetLike.mem_coe,
    mem_integer_iff_normalizedAbsoluteValue_le_one, map_mul,
    normalizedAbsoluteValue_of_mem_unitFiltration_zero hv, one_mul, Pi.one_apply]

/-- **The ramified translation law.** For ramified `ω`, `R_s` is an `ω ω_s`-eigendistribution. -/
theorem regularizedZetaFunctional_mem_eigendistributions_of_ramified
    {ω : Kˣ →ₜ* ℂˣ} (hω : ¬ unitFiltration K 0 ≤ ω.ker) :
    regularizedZetaFunctional ν ω s ∈
      eigendistributions ((ω * normalizedAbsCpowCharacter K s : Kˣ →ₜ* ℂˣ) : Kˣ →* ℂˣ) := by
  refine mem_eigendistributions_iff.2 fun a f ↦ ?_
  rw [regularizedZetaFunctional_apply_rep,
    regularizedZetaFunctional_rep_indicatorInteger_of_ramified ν s hω, mul_zero, add_zero,
    MonoidHom.coe_ofClass]

/-! ### The Haar measure on `Kˣ` does not extend to an invariant distribution -/

/-- **`d^×x` has no invariant extension.** No `Kˣ`-invariant distribution `T` on `S(K)` restricts
to the Haar measure `ν` on `C_c^∞(Kˣ)`: `T` vanishes on the extension by zero of the indicator of
`𝒪[K]ˣ`, which is `1_𝒪 - 1_𝒪(ϖ⁻¹ ·)`, while `ν(𝒪[K]ˣ) > 0`. -/
theorem exists_apply_extendByZeroUnits_ne_integral {T : Module.Dual ℂ (compactlySupported ℂ K ℂ)}
    (hT : T ∈ eigendistributions (1 : Kˣ →* ℂˣ)) :
    ∃ f : compactlySupported ℂ Kˣ ℂ,
      T (extendByZeroUnits ℂ K ℂ f) ≠ ∫ x, (f : LocallyConstant Kˣ ℂ) x ∂ν := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
  set U : TopologicalSpace.CompactOpens Kˣ :=
    ⟨⟨unitFiltration K 0, isCompact_unitFiltration 0⟩, isOpen_unitFiltration 0⟩
  have hUmem (x : Kˣ) : x ∈ U ↔ x ∈ unitFiltration K 0 := Iff.rfl
  refine ⟨⟨compactOpenIndicator U (1 : ℂ), compactOpenIndicator_mem_compactlySupported U 1⟩, ?_⟩
  have hext : extendByZeroUnits ℂ K ℂ
      ⟨compactOpenIndicator U (1 : ℂ), compactOpenIndicator_mem_compactlySupported U 1⟩ =
      indicatorInteger K - compactlySupportedRep ℂ Kˣ K ℂ ϖ (indicatorInteger K) := by
    refine compactlySupported.ext fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · rw [extendByZeroUnits_apply_of_not_isUnit _ not_isUnit_zero]
      simp only [Submodule.coe_sub, LocallyConstant.coe_sub, Pi.sub_apply,
        compactlySupportedRep_apply_coe, smul_zero, sub_self]
    · lift x to Kˣ using isUnit_iff_ne_zero.2 hx
      rw [extendByZeroUnits_apply_val]
      simp only [Submodule.coe_sub, LocallyConstant.coe_sub, Pi.sub_apply,
        compactlySupportedRep_apply_coe,
        Units.smul_def, smul_eq_mul, coe_indicatorInteger]
      rw [indicator_integer_sub_indicator_integer_inv_mul hϖ]
      by_cases hxU : x ∈ unitFiltration K 0
      · rw [compactOpenIndicator_of_mem ((hUmem x).2 hxU), Set.indicator_of_mem hxU,
          Pi.one_apply]
      · rw [compactOpenIndicator_of_notMem (mt (hUmem x).1 hxU), Set.indicator_of_notMem hxU]
  rw [hext, map_sub, (mem_eigendistributions_iff.1 hT) ϖ, MonoidHom.one_apply, Units.val_one,
    one_mul, sub_self]
  have hU : ∫ x, (compactOpenIndicator U (1 : ℂ)) x ∂ν =
      ν.real (unitFiltration K 0 : Set Kˣ) := by
    rw [← integral_indicator_one (isOpen_unitFiltration 0).measurableSet,
      ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    by_cases hxU : x ∈ unitFiltration K 0
    · rw [compactOpenIndicator_of_mem ((hUmem x).2 hxU), Set.indicator_of_mem hxU,
        Pi.one_apply, ofReal_one]
    · rw [compactOpenIndicator_of_notMem (mt (hUmem x).1 hxU), Set.indicator_of_notMem hxU,
        ofReal_zero]
  rw [hU]
  exact fun h ↦ (measureReal_unitFiltration_pos ν 0).ne' (ofReal_eq_zero.1 h.symm)

/-! ### The normalized zeta distribution -/

/-- **Kudla's normalized zeta distribution** `z₀(s, ω)`, for every `s ∈ ℂ`. For ramified `ω` it is
the regularized distribution `R_s : f ↦ z(s, ω; f - f(0) 1_𝒪)`; for unramified `ω` it is
Kudla's (3.5) `f ↦ z(s, ω; f - f(ϖ⁻¹ ·))`, computed with a chosen uniformizer `ϖ`, on which it
does not depend (`TauCeti.TateZeta.normalizedZetaFunctional_apply_of_unramified`). On the
half-plane of convergence it is `L(s, ω)⁻¹ z(s, ω)`. -/
def normalizedZetaFunctional : Module.Dual ℂ (compactlySupported ℂ K ℂ) :=
  open Classical in
  if unitFiltration K 0 ≤ ω.ker then
    regularizedZetaFunctional ν ω s ∘ₗ
      (LinearMap.id - compactlySupportedRep ℂ Kˣ K ℂ (exists_isUniformizer K).choose)
  else regularizedZetaFunctional ν ω s

variable {ω}

/-- **Ramified `z₀`.** For ramified `ω`, `z₀(s, ω) = R_s`. -/
theorem normalizedZetaFunctional_of_ramified (hω : ¬ unitFiltration K 0 ≤ ω.ker) :
    normalizedZetaFunctional ν ω s = regularizedZetaFunctional ν ω s := by
  simp only [normalizedZetaFunctional, hω, ↓reduceIte]

/-- **Unramified `z₀`.** For unramified `ω` and any uniformizer `ϖ`,
`z₀(s, ω) = (1 - ω(ϖ) q ^ (-s)) R_s + ν(𝒪[K]ˣ) δ₀`. -/
theorem normalizedZetaFunctional_of_unramified (hω : unitFiltration K 0 ≤ ω.ker) {ϖ : Kˣ}
    (hϖ : IsUniformizer K ϖ) :
    normalizedZetaFunctional ν ω s =
      (1 - ω ϖ * (Nat.card 𝓀[K] : ℂ) ^ (-s)) • regularizedZetaFunctional ν ω s +
        (ν.real (unitFiltration K 0 : Set Kˣ) : ℂ) • compactlySupported.evalₗ ℂ ℂ (0 : K) := by
  set ϖ₀ := (exists_isUniformizer K).choose
  have hϖ₀ : IsUniformizer K ϖ₀ := (exists_isUniformizer K).choose_spec
  -- An unramified character takes the same value at all uniformizers.
  have hωϖ : ω ϖ₀ = ω ϖ := by
    exact (apply_eq_unramifiedCharacter_of_isUniformizer (δ := ω.toMonoidHom)
      (fun u hu ↦ hω ((mem_unitFiltration_zero u).2 hu)) hϖ ϖ₀).trans
      (unramifiedCharacter_apply_of_isUniformizer _ hϖ₀)
  ext f
  simp only [normalizedZetaFunctional, hω, ↓reduceIte]
  rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
    regularizedZetaFunctional_apply_rep_of_isUniformizer ν s hω hϖ₀, hωϖ]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, compactlySupported.evalₗ_apply,
    smul_eq_mul]
  ring

/-- **Kudla's (3.5).** For unramified `ω` and any uniformizer `ϖ`,
`z₀(s, ω)(f) = z(s, ω; f - f(ϖ⁻¹ ·))`: the integrand vanishes near `0`. -/
theorem normalizedZetaFunctional_apply_of_unramified (hω : unitFiltration K 0 ≤ ω.ker)
    {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) (f : compactlySupported ℂ K ℂ) :
    normalizedZetaFunctional ν ω s f = 𝔷[ν] ω (fun x ↦ (f : LocallyConstant K ℂ) x -
      (f : LocallyConstant K ℂ) ((ϖ⁻¹ : Kˣ) * x)) s := by
  have h0 : ((f - compactlySupportedRep ℂ Kˣ K ℂ ϖ f : compactlySupported ℂ K ℂ) :
      LocallyConstant K ℂ) 0 = 0 := by
    simp only [Submodule.coe_sub, LocallyConstant.coe_sub, Pi.sub_apply,
      compactlySupportedRep_apply_coe, smul_zero, sub_self]
  have hfun : ⇑((f - compactlySupportedRep ℂ Kˣ K ℂ ϖ f : compactlySupported ℂ K ℂ) :
      LocallyConstant K ℂ) = fun x ↦ (f : LocallyConstant K ℂ) x -
        (f : LocallyConstant K ℂ) ((ϖ⁻¹ : Kˣ) * x) := by
    ext x
    simp only [Submodule.coe_sub, LocallyConstant.coe_sub, Pi.sub_apply,
      compactlySupportedRep_apply_coe, Units.smul_def, smul_eq_mul]
  rw [← hfun, ← regularizedZetaFunctional_apply_of_apply_zero ν ω s h0, map_sub,
    regularizedZetaFunctional_apply_rep_of_isUniformizer ν s hω hϖ,
    normalizedZetaFunctional_of_unramified ν s hω hϖ]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, compactlySupported.evalₗ_apply,
    smul_eq_mul]
  ring

/-- **`z₀(s, ω)` is an `ω ω_s`-eigendistribution** for every `s ∈ ℂ`. -/
theorem normalizedZetaFunctional_mem_eigendistributions (ω : Kˣ →ₜ* ℂˣ) :
    normalizedZetaFunctional ν ω s ∈
      eigendistributions ((ω * normalizedAbsCpowCharacter K s : Kˣ →ₜ* ℂˣ) : Kˣ →* ℂˣ) := by
  by_cases hω : unitFiltration K 0 ≤ ω.ker
  · refine mem_eigendistributions_iff.2 fun a f ↦ ?_
    set ϖ₀ := (exists_isUniformizer K).choose
    -- `f ↦ f - f(ϖ₀⁻¹ ·)` commutes with translation and lands in the test functions vanishing
    -- at `0`, on which `R_s` is an eigenvector.
    have hk : ((f - compactlySupportedRep ℂ Kˣ K ℂ ϖ₀ f : compactlySupported ℂ K ℂ) :
        LocallyConstant K ℂ) 0 = 0 := by
      simp only [Submodule.coe_sub, LocallyConstant.coe_sub, Pi.sub_apply,
        compactlySupportedRep_apply_coe, smul_zero, sub_self]
    have hcomm : compactlySupportedRep ℂ Kˣ K ℂ ϖ₀ (compactlySupportedRep ℂ Kˣ K ℂ a f) =
        compactlySupportedRep ℂ Kˣ K ℂ a (compactlySupportedRep ℂ Kˣ K ℂ ϖ₀ f) :=
      compactlySupported.ext fun x ↦ by
        simp only [compactlySupportedRep_apply_coe, smul_smul, mul_comm a⁻¹]
    simp only [normalizedZetaFunctional, hω, ↓reduceIte]
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.id_apply, hcomm,
      ← map_sub, regularizedZetaFunctional_apply_rep_of_apply_zero ν ω s a hk,
      MonoidHom.coe_ofClass]
  · rw [normalizedZetaFunctional_of_ramified ν s hω]
    exact regularizedZetaFunctional_mem_eigendistributions_of_ramified ν s hω

/-- **`z₀` is holomorphic**: `s ↦ z₀(s, ω)(f)` is entire, for every test function `f`. -/
theorem differentiable_normalizedZetaFunctional_apply (ω : Kˣ →ₜ* ℂˣ)
    (f : compactlySupported ℂ K ℂ) :
    Differentiable ℂ fun s ↦ normalizedZetaFunctional ν ω s f := by
  by_cases hω : unitFiltration K 0 ≤ ω.ker
  · obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
    simp_rw [normalizedZetaFunctional_of_unramified ν _ hω hϖ]
    have hq : (Nat.card 𝓀[K] : ℂ) ≠ 0 := natCard_residueField_ne_zero K
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    exact (((differentiable_const _).sub ((differentiable_neg.const_cpow (Or.inl hq)).const_mul
      _)).mul (differentiable_regularizedZetaFunctional_apply ν ω f)).add_const _
  · simp_rw [normalizedZetaFunctional_of_ramified ν _ hω]
    exact differentiable_regularizedZetaFunctional_apply ν ω f

/-- **Ramified local theory (3.16).** For ramified `ω` and `re s + r > 0`, `z(s, ω) = z₀(s, ω)`:
the local `L`-factor is `1`. -/
theorem localZetaFunctional_eq_normalizedZetaFunctional_of_ramified
    (hω : ¬ unitFiltration K 0 ≤ ω.ker) {s : ℂ} (hs : 0 < s.re + characterExponent K ω) :
    localZetaFunctional ν ω hs = normalizedZetaFunctional ν ω s := by
  rw [localZetaFunctional_eq_regularizedZetaFunctional_add,
    localZetaIntegral_indicator_integer_of_ramified ν hω, zero_smul, add_zero,
    normalizedZetaFunctional_of_ramified ν s hω]

/-- **Unramified local theory (3.6).** For unramified `ω`, a uniformizer `ϖ` and
`re s + r > 0`, `(1 - ω(ϖ) q ^ (-s)) z(s, ω) = z₀(s, ω)`, that is `z(s, ω) = L(s, ω) z₀(s, ω)`. -/
theorem smul_localZetaFunctional_eq_normalizedZetaFunctional_of_unramified
    (hω : unitFiltration K 0 ≤ ω.ker) {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) {s : ℂ}
    (hs : 0 < s.re + characterExponent K ω) :
    (1 - ω ϖ * (Nat.card 𝓀[K] : ℂ) ^ (-s)) • localZetaFunctional ν ω hs =
      normalizedZetaFunctional ν ω s := by
  have hX := one_sub_apply_mul_natCard_cpow_ne_zero hϖ hs
  rw [localZetaFunctional_eq_regularizedZetaFunctional_add,
    localZetaIntegral_indicator_integer_of_unramified ν hω hϖ hs,
    normalizedZetaFunctional_of_unramified ν s hω hϖ, smul_add, smul_smul, mul_left_comm,
    mul_inv_cancel₀ hX, mul_one]

/-- **Kudla's (3.8).** For unramified `ω`, `z₀(s, ω)(1_𝒪) = ν(𝒪[K]ˣ)` for every `s`; with the
Haar measure `TauCeti.unitsHaar K` this is `1`. -/
theorem normalizedZetaFunctional_indicatorInteger_of_unramified
    (hω : unitFiltration K 0 ≤ ω.ker) :
    normalizedZetaFunctional ν ω s (indicatorInteger K) = ν.real (unitFiltration K 0 : Set Kˣ) := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
  rw [normalizedZetaFunctional_of_unramified ν s hω hϖ, LinearMap.add_apply, LinearMap.smul_apply,
    regularizedZetaFunctional_indicatorInteger, smul_zero, zero_add, LinearMap.smul_apply,
    compactlySupported.evalₗ_apply, coe_indicatorInteger, Set.indicator_of_mem (zero_mem _),
    Pi.one_apply, smul_eq_mul, mul_one]

/-- **`z₀(s, ω)` is nonzero** for every `s ∈ ℂ`: it takes the value `ν(𝒪[K]ˣ)` at `1_𝒪` for
unramified `ω`, and the value `ν(U(K, c(ω)))` at Tate's test vector for ramified `ω`. -/
theorem normalizedZetaFunctional_ne_zero (ω : Kˣ →ₜ* ℂˣ) : normalizedZetaFunctional ν ω s ≠ 0 := by
  intro h
  by_cases hω : unitFiltration K 0 ≤ ω.ker
  · have := normalizedZetaFunctional_indicatorInteger_of_unramified ν s hω
    rw [h, LinearMap.zero_apply] at this
    exact (measureReal_unitFiltration_pos ν 0).ne' (ofReal_eq_zero.1 this.symm)
  · set f₀ : compactlySupported ℂ K ℂ :=
      ⟨⟨gammaTestFunction ω, isLocallyConstant_gammaTestFunction ω⟩,
        mem_compactlySupported.2 (hasCompactSupport_gammaTestFunction ω)⟩
    have h0 : gammaTestFunction ω 0 = 0 := by
      rw [gammaTestFunction_def, Set.indicator_of_notMem]
      rintro ⟨u, -, hu⟩
      exact u.ne_zero hu
    have := LinearMap.congr_fun h f₀
    rw [normalizedZetaFunctional_of_ramified ν s hω, regularizedZetaFunctional_apply_of_apply_zero
      ν ω s (f := f₀) h0, LinearMap.zero_apply] at this
    exact (measureReal_unitFiltration_pos ν _).ne' (ofReal_eq_zero.1
      ((localZetaIntegral_gammaTestFunction ω ν s).symm.trans this))

/-- **Every quasi-character has a nonzero eigendistribution**: `z₀(0, ω)` is a nonzero element of
`S′(ω)`. -/
theorem eigendistributions_ne_bot (ω : Kˣ →ₜ* ℂˣ) :
    eigendistributions (G₀ := K) (ω : Kˣ →* ℂˣ) ≠ ⊥ := by
  have hz := normalizedZetaFunctional_mem_eigendistributions (unitsHaar K) 0 ω
  have h1 : ω * normalizedAbsCpowCharacter K 0 = ω := by
    ext x
    simp
  rw [h1] at hz
  exact fun h ↦ normalizedZetaFunctional_ne_zero (unitsHaar K) 0 ω
    ((Submodule.eq_bot_iff _).1 h _ hz)

/-- **`z₀` at the poles of `L(s, ω)`.** If `ω ω_s = 1`, then `z₀(s, ω) = ν(𝒪[K]ˣ) δ₀`; for
instance `z₀(0, 1) = δ₀` with the Haar measure `TauCeti.unitsHaar K`. -/
theorem normalizedZetaFunctional_eq_smul_evalₗ_zero
    (h : ω * normalizedAbsCpowCharacter K s = 1) :
    normalizedZetaFunctional ν ω s =
      (ν.real (unitFiltration K 0 : Set Kˣ) : ℂ) • compactlySupported.evalₗ ℂ ℂ (0 : K) := by
  have hωx (x : Kˣ) : (ω x : ℂ) * (normalizedAbsCpowCharacter K s x : ℂ) = 1 := by
    rw [← Units.val_mul, ← ContinuousMonoidHom.mul_apply, h, ContinuousMonoidHom.coe_one,
      Pi.one_apply, Units.val_one]
  have hω : unitFiltration K 0 ≤ ω.ker := fun u hu ↦ by
    have h1 := hωx u
    rw [coe_normalizedAbsCpowCharacter_apply, normalizedAbsoluteValue_of_mem_unitFiltration_zero hu,
      NNRat.cast_one, ofReal_one, one_cpow, mul_one] at h1
    exact Units.ext h1
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
  have h1 := hωx ϖ
  rw [coe_normalizedAbsCpowCharacter_apply_of_isUniformizer s hϖ] at h1
  rw [normalizedZetaFunctional_of_unramified ν s hω hϖ, h1, sub_self, zero_smul, zero_add]

end TauCeti.TateZeta
