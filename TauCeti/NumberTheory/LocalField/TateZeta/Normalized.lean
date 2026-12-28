/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.TateZeta.Continuation
public import TauCeti.NumberTheory.LocalField.TateZeta.Eigendistribution
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.NumberTheory.LocalField.Topology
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
* `TauCeti.TateZeta.regularizedZetaFunctional_compactlySupportedRep`: the translation law
  `R_s(f(a⁻¹ ·)) = ω(a) |a| ^ s R_s(f) + f(0) R_s(1_𝒪(a⁻¹ ·))` of the regularized distribution.
* `TauCeti.TateZeta.regularizedZetaFunctional_compactlySupportedRep_of_mem_unitFiltration_zero`,
  `TauCeti.TateZeta.regularizedZetaFunctional_compactlySupportedRep_of_isUniformizer`: its
  special cases (3.13) under units and uniformizers.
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
* `TauCeti.TateZeta.normalizedZetaFunctional_mul_normalizedAbsCpowCharacter`:
  `z₀(s, ω ω_t) = z₀(s + t, ω)`.
* `TauCeti.TateZeta.normalizedZetaFunctional_eq_haarScalarFactor_smul`: rescaling the Haar measure
  on `Kˣ` by `c` rescales `z₀(s, ω)` by `c`.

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
  rw [coe_compactlySupportedRep_units, coe_indicatorInteger]
  exact indicator_integer_mul_of_mem_unitFiltration_zero (inv_mem hu) x

omit [MeasurableSpace K] [BorelSpace K] in
/-- `f - f(a⁻¹ ·)` vanishes at `0`. -/
private theorem sub_compactlySupportedRep_apply_zero (a : Kˣ) (f : compactlySupported ℂ K ℂ) :
    ((f - compactlySupportedRep ℂ Kˣ K ℂ a f : compactlySupported ℂ K ℂ) :
      LocallyConstant K ℂ) 0 = 0 := by
  simp only [Submodule.coe_sub, FunLike.coe_sub, Pi.sub_apply,
    compactlySupportedRep_apply_coe, smul_zero, sub_self]

/-! ### The regularized zeta distribution -/

variable (ν : Measure Kˣ) [ν.IsHaarMeasure] (ω : Kˣ →ₜ* ℂˣ) (s : ℂ)

omit [MeasurableSpace K] [BorelSpace K] in
/-- `f - f(0) 1_𝒪` is continuous and vanishes on all but finitely many valuation shells. -/
private theorem continuous_sub_indicator_and_exists_forall_valuationShell
    (f : compactlySupported ℂ K ℂ) :
    Continuous (fun x ↦ (f : LocallyConstant K ℂ) x -
        (f : LocallyConstant K ℂ) 0 * (𝒪[K] : Set K).indicator 1 x) ∧
      ∃ a b : ℤ, ∀ n, n < a ∨ b ≤ n → ∀ x ∈ valuationShell K n,
        (f : LocallyConstant K ℂ) x - (f : LocallyConstant K ℂ) 0 *
          (𝒪[K] : Set K).indicator 1 x = 0 :=
  ⟨(f : LocallyConstant K ℂ).continuous.sub
      (continuous_const.mul (continuous_indicator_integer K)),
    exists_forall_valuationShell_sub_indicator_eq_zero
      (f : LocallyConstant K ℂ).isLocallyConstant (mem_compactlySupported.1 f.property)⟩

/-- The integrand of `z(s, ω; f - f(0) 1_𝒪)` is integrable for every `s`. -/
private theorem integrable_sub_indicator (f : compactlySupported ℂ K ℂ) :
    Integrable (fun x : Kˣ ↦ ((f : LocallyConstant K ℂ) x - (f : LocallyConstant K ℂ) 0 *
      (𝒪[K] : Set K).indicator 1 (x : K)) * (ω x : ℂ) *
        ((normalizedAbsoluteValue K x : ℝ) : ℂ) ^ s) ν := by
  obtain ⟨hc, a, b, hab⟩ := continuous_sub_indicator_and_exists_forall_valuationShell f
  exact integrable_of_forall_valuationShell ν ω hc hab s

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
    simp only [Submodule.coe_add, FunLike.coe_add, Pi.add_apply]
    ring
  map_smul' c f := by
    rw [RingHom.id_apply, smul_eq_mul, ← localZetaIntegral_const_mul]
    congr 1
    ext x
    simp only [Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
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
  obtain ⟨hc, a, b, hab⟩ := continuous_sub_indicator_and_exists_forall_valuationShell f
  exact differentiable_localZetaIntegral_of_forall_valuationShell ν ω hc hab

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
theorem regularizedZetaFunctional_compactlySupportedRep_of_apply_zero (a : Kˣ)
    {f : compactlySupported ℂ K ℂ} (hf : (f : LocallyConstant K ℂ) 0 = 0) :
    regularizedZetaFunctional ν ω s (compactlySupportedRep ℂ Kˣ K ℂ a f) =
      ((ω * normalizedAbsCpowCharacter K s) a : ℂ) * regularizedZetaFunctional ν ω s f := by
  have hf' : (compactlySupportedRep ℂ Kˣ K ℂ a f : LocallyConstant K ℂ) 0 = 0 := by
    rw [compactlySupportedRep_apply_coe, smul_zero]
    exact hf
  rw [regularizedZetaFunctional_apply_of_apply_zero _ _ _ hf',
    regularizedZetaFunctional_apply_of_apply_zero _ _ _ hf, coe_compactlySupportedRep_units,
    localZetaIntegral_comp_inv_mul]

/-- **The translation law of `R_s`.** Translating a test function `f` by `a ∈ Kˣ` multiplies
`R_s(f)` by `ω(a) |a| ^ s`, up to the defect `f(0) R_s(1_𝒪(a⁻¹ ·))`. -/
theorem regularizedZetaFunctional_compactlySupportedRep (a : Kˣ) (f : compactlySupported ℂ K ℂ) :
    regularizedZetaFunctional ν ω s (compactlySupportedRep ℂ Kˣ K ℂ a f) =
      ((ω * normalizedAbsCpowCharacter K s) a : ℂ) * regularizedZetaFunctional ν ω s f +
        (f : LocallyConstant K ℂ) 0 * regularizedZetaFunctional ν ω s
          (compactlySupportedRep ℂ Kˣ K ℂ a (indicatorInteger K)) := by
  set k := f - (f : LocallyConstant K ℂ) 0 • indicatorInteger K
  have hk : (k : LocallyConstant K ℂ) 0 = 0 := by
    simp only [k, Submodule.coe_sub, Submodule.coe_smul, FunLike.coe_sub,
      FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, coe_indicatorInteger,
      Set.indicator_of_mem (zero_mem 𝒪[K]), Pi.one_apply, smul_eq_mul, mul_one, sub_self]
  have hf : f = k + (f : LocallyConstant K ℂ) 0 • indicatorInteger K := by
    rw [sub_add_cancel]
  have hRf : regularizedZetaFunctional ν ω s f = regularizedZetaFunctional ν ω s k := by
    conv_lhs => rw [hf]
    rw [map_add, map_smul, regularizedZetaFunctional_indicatorInteger, smul_zero, add_zero]
  conv_lhs => rw [hf]
  rw [map_add, map_smul, map_add, map_smul,
    regularizedZetaFunctional_compactlySupportedRep_of_apply_zero _ _ _ a hk, smul_eq_mul, hRf]

/-- **`R_s` under units.** Translating by `u ∈ 𝒪[K]ˣ` multiplies `R_s` by `ω(u)`: for `ω = 1` the
lift `λ₀` is `𝒪[K]ˣ`-invariant. -/
theorem regularizedZetaFunctional_compactlySupportedRep_of_mem_unitFiltration_zero {u : Kˣ}
    (hu : u ∈ unitFiltration K 0) (f : compactlySupported ℂ K ℂ) :
    regularizedZetaFunctional ν ω s (compactlySupportedRep ℂ Kˣ K ℂ u f) =
      ω u * regularizedZetaFunctional ν ω s f := by
  rw [regularizedZetaFunctional_compactlySupportedRep,
    compactlySupportedRep_indicatorInteger_of_mem_unitFiltration_zero hu,
    regularizedZetaFunctional_indicatorInteger, mul_zero, add_zero]
  simp [coe_normalizedAbsCpowCharacter_apply, normalizedAbsoluteValue_of_mem_unitFiltration_zero hu]

/-- `R_s(1_𝒪(ϖ⁻¹ ·)) = -∫_{𝒪[K]ˣ} ω dν` for a uniformizer `ϖ`. -/
private theorem regularizedZetaFunctional_compactlySupportedRep_indicatorInteger_of_isUniformizer
    {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) :
    regularizedZetaFunctional ν ω s (compactlySupportedRep ℂ Kˣ K ℂ ϖ (indicatorInteger K)) =
      -∫ x in (unitFiltration K 0 : Set Kˣ), (ω x : ℂ) ∂ν := by
  rw [regularizedZetaFunctional_apply, localZetaIntegral_def, ← integral_neg,
    ← integral_indicator (isOpen_unitFiltration 0).measurableSet]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [coe_compactlySupportedRep_units, mul_zero, coe_indicatorInteger,
    Set.indicator_of_mem (zero_mem 𝒪[K]), Pi.one_apply, one_mul]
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
theorem regularizedZetaFunctional_compactlySupportedRep_of_isUniformizer
    {ω : Kˣ →ₜ* ℂˣ} (hω : unitFiltration K 0 ≤ ω.ker) {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ)
    (f : compactlySupported ℂ K ℂ) :
    regularizedZetaFunctional ν ω s (compactlySupportedRep ℂ Kˣ K ℂ ϖ f) =
      ω ϖ * (Nat.card 𝓀[K] : ℂ) ^ (-s) * regularizedZetaFunctional ν ω s f -
        ν.real (unitFiltration K 0 : Set Kˣ) * (f : LocallyConstant K ℂ) 0 := by
  have h1 (x : Kˣ) (hx : x ∈ (unitFiltration K 0 : Set Kˣ)) : (ω x : ℂ) = 1 := by
    have hωx : ω x = 1 := MonoidHom.mem_ker.1 (hω hx)
    rw [hωx, Units.val_one]
  rw [regularizedZetaFunctional_compactlySupportedRep,
    regularizedZetaFunctional_compactlySupportedRep_indicatorInteger_of_isUniformizer _ _ _ hϖ,
    setIntegral_congr_fun (isOpen_unitFiltration 0).measurableSet h1, setIntegral_const,
    mul_apply, Units.val_mul,
    coe_normalizedAbsCpowCharacter_apply_of_isUniformizer s hϖ, Complex.real_smul, mul_one]
  ring

/-- For ramified `ω`, `R_s` vanishes on every translate of `1_𝒪`. -/
private theorem regularizedZetaFunctional_compactlySupportedRep_indicatorInteger_of_ramified
    {ω : Kˣ →ₜ* ℂˣ} (hω : ¬ unitFiltration K 0 ≤ ω.ker) (a : Kˣ) :
    regularizedZetaFunctional ν ω s
      (compactlySupportedRep ℂ Kˣ K ℂ a (indicatorInteger K)) = 0 := by
  rw [regularizedZetaFunctional_apply]
  refine localZetaIntegral_eq_zero_of_ramified ν hω (fun v hv x ↦ ?_) s
  -- The integrand `1_𝒪(a⁻¹ x) - 1_𝒪(x)` is invariant under `𝒪[K]ˣ`.
  simp only [coe_compactlySupportedRep_units, coe_indicatorInteger, mul_left_comm _ (v : K),
    indicator_integer_mul_of_mem_unitFiltration_zero hv]

/-- **The ramified translation law.** For ramified `ω`, `R_s` is an `ω ω_s`-eigendistribution. -/
theorem regularizedZetaFunctional_mem_eigendistributions_of_ramified
    {ω : Kˣ →ₜ* ℂˣ} (hω : ¬ unitFiltration K 0 ≤ ω.ker) :
    regularizedZetaFunctional ν ω s ∈
      eigendistributions ((ω * normalizedAbsCpowCharacter K s : Kˣ →ₜ* ℂˣ) : Kˣ →* ℂˣ) := by
  refine mem_eigendistributions_iff.2 fun a f ↦ ?_
  rw [regularizedZetaFunctional_compactlySupportedRep,
    regularizedZetaFunctional_compactlySupportedRep_indicatorInteger_of_ramified ν s hω, mul_zero,
    add_zero, MonoidHom.coe_ofClass]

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
  have hU1 : ⇑(compactOpenIndicator U (1 : ℂ)) = (unitFiltration K 0 : Set Kˣ).indicator 1 := by
    simp only [U, coe_compactOpenIndicator, TopologicalSpace.CompactOpens.coe_mk,
      TopologicalSpace.Compacts.coe_mk, Pi.one_def]
  refine ⟨⟨compactOpenIndicator U (1 : ℂ), compactOpenIndicator_mem_compactlySupported U 1⟩, ?_⟩
  have hext : extendByZeroUnits ℂ K ℂ
      ⟨compactOpenIndicator U (1 : ℂ), compactOpenIndicator_mem_compactlySupported U 1⟩ =
      indicatorInteger K - compactlySupportedRep ℂ Kˣ K ℂ ϖ (indicatorInteger K) := by
    refine compactlySupported.ext fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · rw [extendByZeroUnits_apply_of_not_isUnit _ not_isUnit_zero]
      exact (sub_compactlySupportedRep_apply_zero ϖ (indicatorInteger K)).symm
    · lift x to Kˣ using isUnit_iff_ne_zero.2 hx
      rw [extendByZeroUnits_apply_val]
      simp only [Submodule.coe_sub, FunLike.coe_sub, Pi.sub_apply,
        coe_compactlySupportedRep_units, coe_indicatorInteger]
      rw [indicator_integer_sub_indicator_integer_inv_mul hϖ]
      exact congrFun hU1 x
  rw [hext, map_sub, (mem_eigendistributions_iff.1 hT) ϖ, one_apply, Units.val_one,
    one_mul, sub_self]
  have hU : ∫ x, (compactOpenIndicator U (1 : ℂ)) x ∂ν =
      ν.real (unitFiltration K 0 : Set Kˣ) := by
    rw [hU1, integral_indicator (isOpen_unitFiltration 0).measurableSet]
    simp [Complex.real_smul]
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

/-- The unramified branch of `z₀(s, ω)`, unfolded at the chosen uniformizer `ϖ₀`:
`z₀(s, ω) f = R_s (f - f(ϖ₀⁻¹ ·))`. -/
private theorem normalizedZetaFunctional_apply_of_unramified_choose
    (hω : unitFiltration K 0 ≤ ω.ker) (f : compactlySupported ℂ K ℂ) :
    normalizedZetaFunctional ν ω s f = regularizedZetaFunctional ν ω s
      (f - compactlySupportedRep ℂ Kˣ K ℂ (exists_isUniformizer K).choose f) := by
  simp only [normalizedZetaFunctional, hω, ↓reduceIte, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply]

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
      (fun u hu ↦ MonoidHom.mem_ker.1 (hω ((mem_unitFiltration_zero u).2 hu))) hϖ ϖ₀).trans
      (unramifiedCharacter_apply_of_isUniformizer _ hϖ₀)
  ext f
  rw [normalizedZetaFunctional_apply_of_unramified_choose ν s hω, map_sub,
    regularizedZetaFunctional_compactlySupportedRep_of_isUniformizer ν s hω hϖ₀, hωϖ]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, compactlySupported.evalₗ_apply,
    smul_eq_mul]
  ring

/-- **Kudla's (3.5).** For unramified `ω` and any uniformizer `ϖ`,
`z₀(s, ω)(f) = z(s, ω; f - f(ϖ⁻¹ ·))`: the integrand vanishes near `0`. -/
theorem normalizedZetaFunctional_apply_of_unramified (hω : unitFiltration K 0 ≤ ω.ker)
    {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) (f : compactlySupported ℂ K ℂ) :
    normalizedZetaFunctional ν ω s f = 𝔷[ν] ω (fun x ↦ (f : LocallyConstant K ℂ) x -
      (f : LocallyConstant K ℂ) ((ϖ⁻¹ : Kˣ) * x)) s := by
  have hfun : ⇑((f - compactlySupportedRep ℂ Kˣ K ℂ ϖ f : compactlySupported ℂ K ℂ) :
      LocallyConstant K ℂ) = fun x ↦ (f : LocallyConstant K ℂ) x -
        (f : LocallyConstant K ℂ) ((ϖ⁻¹ : Kˣ) * x) := by
    ext x
    rw [Submodule.coe_sub, FunLike.coe_sub, Pi.sub_apply, coe_compactlySupportedRep_units]
  rw [← hfun, ← regularizedZetaFunctional_apply_of_apply_zero ν ω s
    (sub_compactlySupportedRep_apply_zero ϖ f), map_sub,
    regularizedZetaFunctional_compactlySupportedRep_of_isUniformizer ν s hω hϖ,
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
    have hcomm : compactlySupportedRep ℂ Kˣ K ℂ ϖ₀ (compactlySupportedRep ℂ Kˣ K ℂ a f) =
        compactlySupportedRep ℂ Kˣ K ℂ a (compactlySupportedRep ℂ Kˣ K ℂ ϖ₀ f) :=
      compactlySupported.ext fun x ↦ by
        simp only [compactlySupportedRep_apply_coe, smul_smul, mul_comm a⁻¹]
    rw [normalizedZetaFunctional_apply_of_unramified_choose ν s hω,
      normalizedZetaFunctional_apply_of_unramified_choose ν s hω, hcomm, ← map_sub,
      regularizedZetaFunctional_compactlySupportedRep_of_apply_zero ν ω s a
        (sub_compactlySupportedRep_apply_zero ϖ₀ f), MonoidHom.coe_ofClass]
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
  rw [normalizedZetaFunctional_of_unramified ν s hω hϖ]
  simp [regularizedZetaFunctional_indicatorInteger, coe_indicatorInteger]

/-- **Kudla's (3.8) for `TauCeti.unitsHaar K`.** For unramified `ω`, `z₀(s, ω)(1_𝒪) = 1` for every
`s`, when `z₀` is built from the Haar measure giving `𝒪[K]ˣ` volume `1`. -/
theorem normalizedZetaFunctional_unitsHaar_indicatorInteger_of_unramified
    (hω : unitFiltration K 0 ≤ ω.ker) :
    normalizedZetaFunctional (unitsHaar K) ω s (indicatorInteger K) = 1 := by
  rw [normalizedZetaFunctional_indicatorInteger_of_unramified _ _ hω, measureReal_def,
    unitsHaar_unitFiltration_zero, ENNReal.toReal_one, ofReal_one]

/-- **`z₀(s, ω)` is nonzero** for every `s ∈ ℂ`: it takes the value `ν(𝒪[K]ˣ)` at `1_𝒪` for
unramified `ω`, and the value `ν(U(K, c(ω)))` at Tate's test vector for ramified `ω`. -/
theorem normalizedZetaFunctional_ne_zero (ω : Kˣ →ₜ* ℂˣ) : normalizedZetaFunctional ν ω s ≠ 0 := by
  intro h
  by_cases hω : unitFiltration K 0 ≤ ω.ker
  · have := normalizedZetaFunctional_indicatorInteger_of_unramified ν s hω
    rw [h, LinearMap.zero_apply] at this
    exact (measureReal_unitFiltration_pos ν 0).ne' (ofReal_eq_zero.1 this.symm)
  · have := LinearMap.congr_fun h (gammaTestVector ω)
    rw [normalizedZetaFunctional_of_ramified ν s hω, regularizedZetaFunctional_apply_of_apply_zero
      ν ω s (gammaTestVector_apply_zero ω), coe_gammaTestVector, LinearMap.zero_apply] at this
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
    simpa using congr((($h : Kˣ →ₜ* ℂˣ) x : ℂ))
  have hω : unitFiltration K 0 ≤ ω.ker := fun u hu ↦ MonoidHom.mem_ker.2 <| Units.ext <| by
    simpa [coe_normalizedAbsCpowCharacter_apply,
      normalizedAbsoluteValue_of_mem_unitFiltration_zero hu]
      using hωx u
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
  have h1 := hωx ϖ
  rw [coe_normalizedAbsCpowCharacter_apply_of_isUniformizer s hϖ] at h1
  rw [normalizedZetaFunctional_of_unramified ν s hω hϖ, h1, sub_self, zero_smul, zero_add]

/-! ### Twisting and rescaling `z₀` -/

/-- **Twisting `z₀` by a norm power translates `s`**: `z₀(s, ω ω_t) = z₀(s + t, ω)`, where
`ω_t = |·| ^ t`. -/
@[simp]
theorem normalizedZetaFunctional_mul_normalizedAbsCpowCharacter (ω : Kˣ →ₜ* ℂˣ) (t : ℂ) :
    normalizedZetaFunctional ν (ω * normalizedAbsCpowCharacter K t) s =
      normalizedZetaFunctional ν ω (s + t) := by
  have hR : regularizedZetaFunctional ν (ω * normalizedAbsCpowCharacter K t) s =
      regularizedZetaFunctional ν ω (s + t) := by
    ext f
    rw [regularizedZetaFunctional_apply, regularizedZetaFunctional_apply]
    exact localZetaIntegral_of_twist ν _ ω (fun x ↦ by simp) _ s
  -- `ω_t` is trivial on `𝒪[K]ˣ`, so `ω ω_t` is unramified exactly when `ω` is.
  have hker : unitFiltration K 0 ≤ (ω * normalizedAbsCpowCharacter K t).ker ↔
      unitFiltration K 0 ≤ ω.ker := by
    rw [← ClassFieldTheory.characterConductorExp_eq_zero_iff,
      characterConductorExp_mul_normalizedAbsCpowCharacter,
      ClassFieldTheory.characterConductorExp_eq_zero_iff]
  simp only [normalizedZetaFunctional, hR]
  open Classical in exact if_congr hker rfl rfl

/-- **Rescaling the multiplicative measure rescales `z₀`**: for Haar measures `ν, ν'` on `Kˣ`,
`z₀(s, ω)` computed with `ν` is `c` times the one computed with `ν'`, where `ν = c ν'`. -/
theorem normalizedZetaFunctional_eq_haarScalarFactor_smul (ν' : Measure Kˣ) [ν'.IsHaarMeasure]
    (ω : Kˣ →ₜ* ℂˣ) :
    normalizedZetaFunctional ν ω s =
      ((Measure.haarScalarFactor ν ν' : ℝ) : ℂ) • normalizedZetaFunctional ν' ω s := by
  have := (Units.isEmbedding_val₀ (G₀ := K)).secondCountableTopology
  have hρ := Measure.isMulLeftInvariant_eq_smul ν ν'
  set c := Measure.haarScalarFactor ν ν'
  have hR : regularizedZetaFunctional ν ω s =
      ((c : ℝ) : ℂ) • regularizedZetaFunctional ν' ω s := by
    ext f
    rw [regularizedZetaFunctional_apply, LinearMap.smul_apply, regularizedZetaFunctional_apply,
      hρ, localZetaIntegral_def, localZetaIntegral_def, integral_smul_nnreal_measure,
      NNReal.smul_def, Complex.real_smul, smul_eq_mul]
  unfold normalizedZetaFunctional
  split_ifs <;> simp only [hR, LinearMap.smul_comp]

end TauCeti.TateZeta
