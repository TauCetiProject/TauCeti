/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.TateZeta.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.HalfPlane.Identity
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# The local epsilon factor at a nonarchimedean place

Let `K` be a nonarchimedean local field with residue field of cardinality `q`, `ψ` a nontrivial
continuous additive character of `K`, `ω` a quasi-character of `Kˣ` and `ω_s = |·| ^ s`. Write

`f̂(y) = ∫ f(x) ψ(x y) dx`

for the Fourier transform of `S(K) = C_c^∞(K, ℂ)` with Tate's positive kernel and the self-dual
measure of `ψ`. It is `AddChar.fourierCompactlySupported` for `ψ⁻¹`, whose kernel is
`ψ⁻¹(-(x y)) = ψ(x y)` and whose self-dual measure is that of `ψ`.

The transform `z₀(1 - s, ω⁻¹) ∘ 𝓕` of Kudla's normalized zeta distribution is nonzero and lies in
the line `S′(ω ω_s)` spanned by `z₀(s, ω)` (local uniqueness). The **local epsilon factor**
`ε(s, ω, ψ) ≠ 0` is the constant with (Kudla (3.23))

`z₀(1 - s, ω⁻¹) ∘ 𝓕 = ε(s, ω, ψ) z₀(s, ω)`.

It does not depend on the Haar measure on `Kˣ` used for `z₀`, as both sides scale by the same
factor. This file defines `ε(s, ω, ψ)` and proves its basic laws:

* evaluation on a test vector (3.27): `ε(s, ω, ψ) = z₀(1 - s, ω⁻¹)(𝓕 f) / z₀(s, ω)(f)` whenever
  `z₀(s, ω)(f) ≠ 0`. For unramified `ω` and the Haar measure giving `𝒪[K]ˣ` volume `1`, `f = 1_𝒪`
  gives `ε(s, ω, ψ) = z₀(1 - s, ω⁻¹)(𝓕 1_𝒪)`; for ramified `ω`, Tate's test vector
  `f₀ = 1_{U(K, c(ω))}` gives `ε(s, ω, ψ) = z₀(1 - s, ω⁻¹)(𝓕 f₀) / ν(U(K, c(ω)))`. In particular
  `s ↦ ε(s, ω, ψ)` is entire;
* the twist law (3.28) `ε(s, ω ω_t, ψ) = ε(s + t, ω, ψ)`;
* the dependence on `ψ` (3.29): `ε(s, ω, ψ_β) = ω(β) |β| ^ (s - 1/2) ε(s, ω, ψ)` for
  `ψ_β(x) = ψ(β x)`;
* the product formula `ε(s, ω, ψ) ε(1 - s, ω⁻¹, ψ) = ω(-1)`, from Fourier inversion
  `𝓕 (𝓕 f) = f (-·)`;
* for unramified `ω` and `ψ` of conductor exponent `0`, `ε(s, ω, ψ) = 1`, as `𝓕 1_𝒪 = 1_𝒪`;
* the gamma factor of Tate's local functional equation (`TauCeti.TateZeta.gammaFactor`, computed
  with the self-dual measure) is `γ(s, ω, ψ) = ε(s, ω, ψ) L(1 - s, ω⁻¹) / L(s, ω)` on the
  half-plane `re s + r < 1` where it is defined, `r` the exponent of `ω` (Kudla (3.26)). It is
  `ε(s, ω, ψ)` for ramified `ω`, and `ε(s, ω, ψ) (1 - ω(ϖ) q ^ (-s)) / (1 - ω(ϖ)⁻¹ q ^ (s - 1))`
  for unramified `ω`. This follows from (3.23) on the strip `0 < re s + r < 1`, where the zeta
  integrals converge, and from the identity theorem.

## Main definitions

* `TauCeti.TateZeta.epsilonFactor ψ ω s`: the local epsilon factor `ε(s, ω, ψ)`, defined to be `0`
  when `ψ` is discontinuous or trivial.

## Main results

* `dualMap_fourierCompactlySupported_normalizedZetaFunctional_eq_epsilonFactor_smul`, in
  `TauCeti.TateZeta`: `z₀(1 - s, ω⁻¹) ∘ 𝓕 = ε(s, ω, ψ) z₀(s, ω)`, for every Haar measure on `Kˣ`.
* `TauCeti.TateZeta.eq_epsilonFactor_of_dualMap_eq_smul`: uniqueness of `ε(s, ω, ψ)`.
* `TauCeti.TateZeta.epsilonFactor_ne_zero`: `ε(s, ω, ψ) ≠ 0`.
* `epsilonFactor_eq_div`,
  `epsilonFactor_eq_normalizedZetaFunctional_fourier_indicatorInteger_of_unramified`,
  `epsilonFactor_eq_normalizedZetaFunctional_fourier_gammaTestVector_div_of_ramified`, in
  `TauCeti.TateZeta`: Kudla's (3.27).
* `TauCeti.TateZeta.differentiable_epsilonFactor`: `ε(s, ω, ψ)` is entire in `s`.
* `TauCeti.TateZeta.epsilonFactor_mul_normalizedAbsCpowCharacter`: Kudla's (3.28).
* `TauCeti.TateZeta.epsilonFactor_mulShift`: Kudla's (3.29).
* `TauCeti.TateZeta.epsilonFactor_mul_epsilonFactor_inv`:
  `ε(s, ω, ψ) ε(1 - s, ω⁻¹, ψ) = ω(-1)`.
* `TauCeti.TateZeta.epsilonFactor_eq_one_of_unramified`: `ε = 1` in the unramified case.
* `TauCeti.TateZeta.gammaFactor_eq_epsilonFactor_of_ramified`,
  `TauCeti.TateZeta.gammaFactor_eq_epsilonFactor_mul_of_unramified`: Kudla's (3.26).

## References

* S. S. Kudla, *Tate's thesis*, in J. Bernstein and S. Gelbart, eds., *An Introduction to the
  Langlands Program*, §3, (3.23)–(3.29).
-/

public section

noncomputable section

open MeasureTheory LocallyConstant AddChar ValuativeRel

namespace TauCeti.TateZeta

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- **The local epsilon factor** `ε(s, ω, ψ)`: for a nontrivial continuous additive character `ψ`,
the unique constant with `z₀(1 - s, ω⁻¹) ∘ 𝓕 = ε(s, ω, ψ) z₀(s, ω)` (Kudla (3.23)), where `z₀` is
Kudla's normalized zeta distribution and `𝓕` the Fourier transform with kernel `ψ(x y)` and the
self-dual measure of `ψ` (see
`dualMap_fourierCompactlySupported_normalizedZetaFunctional_eq_epsilonFactor_smul`). Since that
transform is `AddChar.fourierCompactlySupported` for `ψ⁻¹`, this is the constant of
`TauCeti.TateZeta.exists_dualMap_fourierCompactlySupported_normalizedZetaFunctional_eq_smul` for
`ψ⁻¹`. It is defined to be `0` when `ψ` is discontinuous or trivial. -/
def epsilonFactor (ψ : AddChar K Circle) (ω : Kˣ →ₜ* ℂˣ) (s : ℂ) : ℂ :=
  open Classical in
  if h : Continuous ψ ∧ ψ ≠ 1 then
    ((exists_dualMap_fourierCompactlySupported_normalizedZetaFunctional_eq_smul
      (AddChar.continuous_inv h.1) (inv_ne_one.2 h.2) (unitsHaar K) ω s).choose : ℂ)
  else 0

variable {ψ : AddChar K Circle}

/-- **Outside Tate's setting the epsilon factor vanishes**: `ε(s, ω, ψ) = 0` when `ψ` is
discontinuous or trivial. -/
theorem epsilonFactor_eq_zero_of_not_continuous_or_eq_one (hψ : ¬ Continuous ψ ∨ ψ = 1)
    (ω : Kˣ →ₜ* ℂˣ) (s : ℂ) : epsilonFactor ψ ω s = 0 := by
  rw [epsilonFactor, dite_eq_right_of_eq_false (eq_false (by tauto))]

variable (hψ : Continuous ψ) (h1 : ψ ≠ 1)

/-- **Kudla's (3.23).** For a nontrivial continuous additive character `ψ` and every Haar measure
`ν` on `Kˣ`, the Fourier transform `z₀(1 - s, ω⁻¹) ∘ 𝓕`, for the kernel `ψ(x y)` and the self-dual
measure of `ψ`, is `ε(s, ω, ψ) z₀(s, ω)`. -/
theorem dualMap_fourierCompactlySupported_normalizedZetaFunctional_eq_epsilonFactor_smul
    (ν : Measure Kˣ) [ν.IsHaarMeasure] (ω : Kˣ →ₜ* ℂˣ) (s : ℂ) :
    (fourierCompactlySupported ψ⁻¹ (AddChar.continuous_inv hψ) (inv_ne_one.2 h1)).dualMap
        (normalizedZetaFunctional ν ω⁻¹ (1 - s)) =
      epsilonFactor ψ ω s • normalizedZetaFunctional ν ω s := by
  have hu : (fourierCompactlySupported ψ⁻¹ (AddChar.continuous_inv hψ) (inv_ne_one.2 h1)).dualMap
        (normalizedZetaFunctional (unitsHaar K) ω⁻¹ (1 - s)) =
      epsilonFactor ψ ω s • normalizedZetaFunctional (unitsHaar K) ω s := by
    rw [epsilonFactor, dite_eq_left_of_eq_true (eq_true ⟨hψ, h1⟩)]
    exact (exists_dualMap_fourierCompactlySupported_normalizedZetaFunctional_eq_smul
      (AddChar.continuous_inv hψ) (inv_ne_one.2 h1) (unitsHaar K) ω s).choose_spec
  -- Both sides scale by the same factor when the Haar measure is changed.
  rw [normalizedZetaFunctional_eq_haarScalarFactor_smul ν _ (unitsHaar K) ω⁻¹,
    normalizedZetaFunctional_eq_haarScalarFactor_smul ν _ (unitsHaar K) ω, map_smul, hu,
    smul_comm]

/-- **Uniqueness of the epsilon factor.** A constant `c` with `z₀(1 - s, ω⁻¹) ∘ 𝓕 = c z₀(s, ω)` is
`ε(s, ω, ψ)`. -/
theorem eq_epsilonFactor_of_dualMap_eq_smul (ν : Measure Kˣ) [ν.IsHaarMeasure]
    {ω : Kˣ →ₜ* ℂˣ} {s c : ℂ}
    (h : (fourierCompactlySupported ψ⁻¹ (AddChar.continuous_inv hψ) (inv_ne_one.2 h1)).dualMap
        (normalizedZetaFunctional ν ω⁻¹ (1 - s)) = c • normalizedZetaFunctional ν ω s) :
    c = epsilonFactor ψ ω s :=
  smul_left_injective ℂ (normalizedZetaFunctional_ne_zero ν s ω) <| h.symm.trans <|
    dualMap_fourierCompactlySupported_normalizedZetaFunctional_eq_epsilonFactor_smul hψ h1 ν ω s

include hψ h1 in
/-- **The epsilon factor is nonzero** for a nontrivial continuous additive character `ψ`. -/
theorem epsilonFactor_ne_zero (ω : Kˣ →ₜ* ℂˣ) (s : ℂ) : epsilonFactor ψ ω s ≠ 0 := by
  rw [epsilonFactor, dite_eq_left_of_eq_true (eq_true ⟨hψ, h1⟩)]
  exact Units.ne_zero _

/-- **Kudla's (3.27).** The epsilon factor is read off at any test function `f` on which
`z₀(s, ω)` does not vanish: `ε(s, ω, ψ) = z₀(1 - s, ω⁻¹)(𝓕 f) / z₀(s, ω)(f)`. -/
theorem epsilonFactor_eq_div (ν : Measure Kˣ) [ν.IsHaarMeasure] {ω : Kˣ →ₜ* ℂˣ} {s : ℂ}
    {f : compactlySupported ℂ K ℂ} (hf : normalizedZetaFunctional ν ω s f ≠ 0) :
    epsilonFactor ψ ω s = normalizedZetaFunctional ν ω⁻¹ (1 - s)
        (fourierCompactlySupported ψ⁻¹ (AddChar.continuous_inv hψ) (inv_ne_one.2 h1) f) /
      normalizedZetaFunctional ν ω s f := by
  rw [eq_div_iff hf, ← smul_eq_mul, ← LinearMap.smul_apply,
    ← dualMap_fourierCompactlySupported_normalizedZetaFunctional_eq_epsilonFactor_smul hψ h1 ν,
    LinearEquiv.dualMap_apply]

/-- **Kudla's (3.27) for unramified `ω`.** With the Haar measure `TauCeti.unitsHaar K` giving
`𝒪[K]ˣ` volume `1`, `z₀(s, ω)(1_𝒪) = 1`, so `ε(s, ω, ψ) = z₀(1 - s, ω⁻¹)(𝓕 1_𝒪)`. -/
theorem epsilonFactor_eq_normalizedZetaFunctional_fourier_indicatorInteger_of_unramified
    {ω : Kˣ →ₜ* ℂˣ} (hω : unitFiltration K 0 ≤ ω.ker) (s : ℂ) :
    epsilonFactor ψ ω s = normalizedZetaFunctional (unitsHaar K) ω⁻¹ (1 - s)
      (fourierCompactlySupported ψ⁻¹ (AddChar.continuous_inv hψ) (inv_ne_one.2 h1)
        (indicatorInteger K)) := by
  have h := normalizedZetaFunctional_unitsHaar_indicatorInteger_of_unramified s hω
  rw [epsilonFactor_eq_div hψ h1 (unitsHaar K) (h ▸ one_ne_zero), h, div_one]

/-- **Kudla's (3.27) for ramified `ω`.** At Tate's test vector `f₀ = 1_{U(K, c(ω))}`,
`z₀(s, ω)(f₀) = ν(U(K, c(ω)))` for every `s`, so
`ε(s, ω, ψ) = z₀(1 - s, ω⁻¹)(𝓕 f₀) / ν(U(K, c(ω)))`. -/
theorem epsilonFactor_eq_normalizedZetaFunctional_fourier_gammaTestVector_div_of_ramified
    (ν : Measure Kˣ) [ν.IsHaarMeasure] {ω : Kˣ →ₜ* ℂˣ} (hω : ¬ unitFiltration K 0 ≤ ω.ker)
    (s : ℂ) :
    epsilonFactor ψ ω s = normalizedZetaFunctional ν ω⁻¹ (1 - s)
        (fourierCompactlySupported ψ⁻¹ (AddChar.continuous_inv hψ) (inv_ne_one.2 h1)
          (gammaTestVector ω)) /
      ν.real (unitFiltration K (ClassFieldTheory.characterConductorExp K ω)) := by
  have h : normalizedZetaFunctional ν ω s (gammaTestVector ω) =
      ν.real (unitFiltration K (ClassFieldTheory.characterConductorExp K ω)) := by
    rw [normalizedZetaFunctional_of_ramified _ s hω,
      regularizedZetaFunctional_apply_of_apply_zero _ _ _ (gammaTestVector_apply_zero ω),
      coe_gammaTestVector, localZetaIntegral_gammaTestFunction]
  rw [epsilonFactor_eq_div hψ h1 ν (h ▸ Complex.ofReal_ne_zero.2
    (measureReal_unitFiltration_pos ν _).ne'), h]

/-- **The epsilon factor is entire**: `s ↦ ε(s, ω, ψ)` is holomorphic on `ℂ`. By (3.27) at `1_𝒪`
for unramified `ω` and at Tate's test vector for ramified `ω`, it is a value of the entire family
`s ↦ z₀(1 - s, ω⁻¹)`, up to a constant. -/
theorem differentiable_epsilonFactor (ψ : AddChar K Circle) (ω : Kˣ →ₜ* ℂˣ) :
    Differentiable ℂ (epsilonFactor ψ ω) := by
  by_cases h : Continuous ψ ∧ ψ ≠ 1
  · obtain ⟨hψ, h1⟩ := h
    have hd (f : compactlySupported ℂ K ℂ) :
        Differentiable ℂ fun s ↦ normalizedZetaFunctional (unitsHaar K) ω⁻¹ (1 - s) f :=
      (differentiable_normalizedZetaFunctional_apply _ ω⁻¹ f).comp
        ((differentiable_const 1).sub differentiable_id)
    by_cases hω : unitFiltration K 0 ≤ ω.ker
    · rw [funext (epsilonFactor_eq_normalizedZetaFunctional_fourier_indicatorInteger_of_unramified
        hψ h1 hω)]
      exact hd _
    · rw [funext (epsilonFactor_eq_normalizedZetaFunctional_fourier_gammaTestVector_div_of_ramified
        hψ h1 (unitsHaar K) hω)]
      exact (hd _).div_const _
  · rw [funext (epsilonFactor_eq_zero_of_not_continuous_or_eq_one (by tauto) ω)]
    exact differentiable_const 0

include hψ h1 in
/-- **The product formula** `ε(s, ω, ψ) ε(1 - s, ω⁻¹, ψ) = ω(-1)`: the double transform of the
`ω⁻¹ ω_{1 - s}`-eigendistribution `z₀(1 - s, ω⁻¹)` is `ω(-1)⁻¹ z₀(1 - s, ω⁻¹)` by Fourier inversion,
and `ω(-1)⁻¹ = ω(-1)`. -/
theorem epsilonFactor_mul_epsilonFactor_inv (ω : Kˣ →ₜ* ℂˣ) (s : ℂ) :
    epsilonFactor ψ ω s * epsilonFactor ψ ω⁻¹ (1 - s) = ω (-1) := by
  have hdd := dualMap_fourierCompactlySupported_dualMap_of_mem_eigendistributions
    (AddChar.continuous_inv hψ) (inv_ne_one.2 h1)
    (normalizedZetaFunctional_mem_eigendistributions (unitsHaar K) (1 - s) ω⁻¹)
  have h₂ := dualMap_fourierCompactlySupported_normalizedZetaFunctional_eq_epsilonFactor_smul
    hψ h1 (unitsHaar K) ω⁻¹ (1 - s)
  rw [_root_.inv_inv ω, sub_sub_cancel] at h₂
  rw [dualMap_fourierCompactlySupported_normalizedZetaFunctional_eq_epsilonFactor_smul hψ h1,
    map_smul, h₂, smul_smul] at hdd
  -- `|-1| = 1`, so the eigencharacter `ω⁻¹ ω_{1 - s}` takes the value `ω(-1)⁻¹ = ω(-1)` at `-1`.
  have hχ : (((ω⁻¹ * normalizedAbsCpowCharacter K (1 - s) : Kˣ →ₜ* ℂˣ) : Kˣ →* ℂˣ) (-1) : ℂ) =
      ω (-1) := by
    simp [← map_inv]
  rw [hχ] at hdd
  exact smul_left_injective ℂ (normalizedZetaFunctional_ne_zero (unitsHaar K) (1 - s) ω⁻¹) hdd

/-- **Kudla's (3.28)**: `ε(s, ω ω_t, ψ) = ε(s + t, ω, ψ)` for `ω_t = |·| ^ t`. -/
@[simp]
theorem epsilonFactor_mul_normalizedAbsCpowCharacter (ω : Kˣ →ₜ* ℂˣ) (s t : ℂ) :
    epsilonFactor ψ (ω * normalizedAbsCpowCharacter K t) s = epsilonFactor ψ ω (s + t) := by
  by_cases h : Continuous ψ ∧ ψ ≠ 1
  · refine (eq_epsilonFactor_of_dualMap_eq_smul h.1 h.2 (unitsHaar K) ?_).symm
    -- `(ω ω_t)⁻¹ = ω⁻¹ ω_{-t}`, so both sides are those of (3.23) at `s + t`.
    rw [_root_.mul_inv ω (normalizedAbsCpowCharacter K t), ← normalizedAbsCpowCharacter_neg,
      normalizedZetaFunctional_mul_normalizedAbsCpowCharacter,
      normalizedZetaFunctional_mul_normalizedAbsCpowCharacter, ← sub_eq_add_neg, sub_sub]
    exact dualMap_fourierCompactlySupported_normalizedZetaFunctional_eq_epsilonFactor_smul
      h.1 h.2 (unitsHaar K) ω (s + t)
  · rw [epsilonFactor_eq_zero_of_not_continuous_or_eq_one (by tauto),
      epsilonFactor_eq_zero_of_not_continuous_or_eq_one (by tauto)]

include hψ h1 in
/-- **The unramified epsilon factor.** For unramified `ω` and `ψ` of conductor exponent `0`,
`ε(s, ω, ψ) = 1`: `1_𝒪` is its own Fourier transform and `z₀(s, ω)(1_𝒪) = 1`. -/
theorem epsilonFactor_eq_one_of_unramified (hψ0 : ψ.conductorExponent = 0) {ω : Kˣ →ₜ* ℂˣ}
    (hω : unitFiltration K 0 ≤ ω.ker) (s : ℂ) : epsilonFactor ψ ω s = 1 := by
  have hF : fourierCompactlySupported ψ⁻¹ (AddChar.continuous_inv hψ) (inv_ne_one.2 h1)
      (indicatorInteger K) = indicatorInteger K := by
    refine compactlySupported.ext fun x ↦ ?_
    rw [coe_fourierCompactlySupported_apply, coe_indicatorInteger,
      fourierIntegral_indicator_integer (AddChar.continuous_inv hψ) (inv_ne_one.2 h1)
        (by rw [conductorExponent_inv, hψ0])]
    simp [hψ0]
  have hω' : unitFiltration K 0 ≤ (ω⁻¹).ker := by rwa [ContinuousMonoidHom.ker_inv]
  rw [epsilonFactor_eq_normalizedZetaFunctional_fourier_indicatorInteger_of_unramified hψ h1 hω, hF,
    normalizedZetaFunctional_unitsHaar_indicatorInteger_of_unramified _ hω']

omit [MeasurableSpace K] [BorelSpace K] in
/-- The scalar of Kudla's (3.29): `|b| ^ (1/2) (ω⁻¹ ω_{1 - s})(b⁻¹) = ω(b) |b| ^ (s - 1/2)`, where
`ω⁻¹ ω_{1 - s}` is the eigencharacter of `z₀(1 - s, ω⁻¹)`. -/
private theorem sqrt_mul_inv_mul_normalizedAbsCpowCharacter_apply_inv (ω : Kˣ →ₜ* ℂˣ) (s : ℂ)
    (b : Kˣ) :
    ((NNReal.sqrt (normalizedAbsoluteValue K (b : K)) : ℝ) : ℂ) *
        (((ω⁻¹ * normalizedAbsCpowCharacter K (1 - s) : Kˣ →ₜ* ℂˣ) : Kˣ →* ℂˣ) b⁻¹ : ℂ) =
      ω b * ((normalizedAbsoluteValue K (b : K) : ℝ) : ℂ) ^ (s - 1 / 2) := by
  set a : ℝ := ((normalizedAbsoluteValue K (b : K) : ℚ≥0) : ℝ)
  have ha : 0 < a := by
    simp only [a, NNRat.cast_pos, pos_iff_ne_zero, ne_eq, map_eq_zero, Units.ne_zero,
      not_false_eq_true]
  have hsq : ((NNReal.sqrt (normalizedAbsoluteValue K (b : K)) : ℝ) : ℂ) = ((√a : ℝ) : ℂ) := by
    rw [Real.coe_sqrt]
    norm_cast
  rw [map_inv, Units.val_inv_eq_inv_val]
  simp only [MonoidHom.coe_ofClass, _root_.mul_apply, _root_.inv_apply, Units.val_mul,
    coe_normalizedAbsCpowCharacter_apply, Units.val_inv_eq_inv_val, mul_inv, inv_inv]
  rw [hsq, ← Complex.cpow_neg, Real.sqrt_eq_rpow, Complex.ofReal_cpow ha.le, mul_left_comm,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 ha.ne')]
  congr 2
  push_cast
  ring

/-- **Kudla's (3.29)**: for `β ∈ Kˣ` and `ψ_β(x) = ψ(β x)`,
`ε(s, ω, ψ_β) = ω(β) |β| ^ (s - 1/2) ε(s, ω, ψ)`. -/
theorem epsilonFactor_mulShift (ω : Kˣ →ₜ* ℂˣ) (s : ℂ) (β : Kˣ) :
    epsilonFactor (ψ.mulShift (β : K)) ω s =
      ω β * ((normalizedAbsoluteValue K (β : K) : ℝ) : ℂ) ^ (s - 1 / 2) * epsilonFactor ψ ω s := by
  by_cases h : Continuous ψ ∧ ψ ≠ 1
  · obtain ⟨hψ, h1⟩ := h
    have hψb := continuous_mulShift hψ (β : K)
    have h1b : ψ.mulShift (β : K) ≠ 1 := (mulShift_unit_eq_one_iff _ β.isUnit).not.2 h1
    refine (eq_epsilonFactor_of_dualMap_eq_smul hψb h1b (unitsHaar K) ?_).symm
    -- The transform for `ψ_β` is `|β| ^ (1/2)` times the translate by `β⁻¹` of the one for `ψ`.
    have hF (f : compactlySupported ℂ K ℂ) :
        fourierCompactlySupported (ψ.mulShift (β : K))⁻¹ (AddChar.continuous_inv hψb)
            (inv_ne_one.2 h1b) f =
          ((NNReal.sqrt (normalizedAbsoluteValue K (β : K)) : ℝ) : ℂ) •
            compactlySupportedRep ℂ Kˣ K ℂ β⁻¹
              (fourierCompactlySupported ψ⁻¹ (AddChar.continuous_inv hψ) (inv_ne_one.2 h1) f) := by
      have hinv : (ψ.mulShift (β : K))⁻¹ = ψ⁻¹.mulShift (β : K) := by
        ext x
        simp
      convert fourierCompactlySupported_mulShift (AddChar.continuous_inv hψ) (inv_ne_one.2 h1) β
        (hinv ▸ AddChar.continuous_inv hψb) (hinv ▸ inv_ne_one.2 h1b) f using 3
    ext f
    have hT := mem_eigendistributions_iff.1
      (normalizedZetaFunctional_mem_eigendistributions (unitsHaar K) (1 - s) ω⁻¹) β⁻¹
      (fourierCompactlySupported ψ⁻¹ (AddChar.continuous_inv hψ) (inv_ne_one.2 h1) f)
    have hε := LinearMap.congr_fun
      (dualMap_fourierCompactlySupported_normalizedZetaFunctional_eq_epsilonFactor_smul hψ h1
        (unitsHaar K) ω s) f
    rw [LinearEquiv.dualMap_apply] at hε
    rw [LinearEquiv.dualMap_apply, hF, map_smul, hT, hε, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul,
      ← sqrt_mul_inv_mul_normalizedAbsCpowCharacter_apply_inv ω s β]
    ring
  · have h' : ¬ (Continuous (ψ.mulShift (β : K)) ∧ ψ.mulShift (β : K) ≠ 1) := by
      rwa [continuous_mulShift_iff β, Ne, mulShift_unit_eq_one_iff _ β.isUnit]
    rw [epsilonFactor_eq_zero_of_not_continuous_or_eq_one (by tauto),
      epsilonFactor_eq_zero_of_not_continuous_or_eq_one (by tauto), mul_zero]

/-! ### The gamma factor -/

include hψ h1 in
/-- For `f ∈ S(K)` on the strip `0 < re s + r < 1`, `r` the exponent of `ω`, the two sides of
Tate's local functional equation are values of normalized zeta distributions, up to `L`-factors:
if `a z(s, ω; f) = z₀(s, ω)(f)` and `b z(1 - s, ω⁻¹; 𝓕f) = z₀(1 - s, ω⁻¹)(𝓕f)`, then
`b z(1 - s, ω⁻¹; 𝓕f) = ε(s, ω, ψ) a z(s, ω; f)`. -/
private theorem mul_localZetaIntegral_fourierIntegral_eq {ω : Kˣ →ₜ* ℂˣ} {s a b : ℂ}
    (hs₀ : 0 < s.re + characterExponent K ω) (hs₁ : s.re + characterExponent K ω < 1)
    (ha : a • localZetaFunctional (unitsHaar K) ω hs₀ = normalizedZetaFunctional (unitsHaar K) ω s)
    (hb : b • localZetaFunctional (unitsHaar K) ω⁻¹ (one_sub_re_add_characterExponent_inv_pos hs₁) =
      normalizedZetaFunctional (unitsHaar K) ω⁻¹ (1 - s))
    {f : K → ℂ} (hf : IsLocallyConstant f) (hfc : HasCompactSupport f) :
    b * localZetaIntegral (unitsHaar K) (fun x ↦ (normalizedAbsoluteValue _ x : ℝ)) ω⁻¹
        (Fourier.fourierIntegral ψ⁻¹ ψ.selfDualMeasure f) (1 - s) =
      epsilonFactor ψ ω s * (a * localZetaIntegral (unitsHaar K)
        (fun x ↦ (normalizedAbsoluteValue _ x : ℝ)) ω f s) := by
  set F : compactlySupported ℂ K ℂ := ⟨⟨f, hf⟩, mem_compactlySupported.2 hfc⟩
  have hε := LinearMap.congr_fun
    (dualMap_fourierCompactlySupported_normalizedZetaFunctional_eq_epsilonFactor_smul hψ h1
      (unitsHaar K) ω s) F
  rw [← ha, ← hb] at hε
  simp only [F, LinearEquiv.dualMap_apply, LinearMap.smul_apply, smul_eq_mul,
    localZetaFunctional_apply, coe_fourierCompactlySupported_apply, selfDualMeasure_inv,
    LocallyConstant.coe_mk] at hε
  exact hε

include hψ h1 in
/-- Kudla's (3.26) for ramified `ω`, on the strip `0 < re s + r < 1`. -/
private theorem gammaFactor_eq_epsilonFactor_of_ramified_of_pos {ω : Kˣ →ₜ* ℂˣ}
    (hω : ¬ unitFiltration K 0 ≤ ω.ker) {s : ℂ} (hs₀ : 0 < s.re + characterExponent K ω)
    (hs₁ : s.re + characterExponent K ω < 1) :
    gammaFactor ω ψ.selfDualMeasure ψ s = epsilonFactor ψ ω s := by
  have hω' : ¬ unitFiltration K 0 ≤ (ω⁻¹).ker := by rwa [ContinuousMonoidHom.ker_inv]
  refine (eq_gammaFactor_of_forall ω ψ.selfDualMeasure (unitsHaar K) fun f hf hfc ↦ ?_).symm
  have h := mul_localZetaIntegral_fourierIntegral_eq hψ h1 (a := 1) (b := 1) hs₀ hs₁
    (by rw [one_smul, localZetaFunctional_eq_normalizedZetaFunctional_of_ramified _ hω])
    (by rw [one_smul, localZetaFunctional_eq_normalizedZetaFunctional_of_ramified _ hω']) hf hfc
  rwa [one_mul, one_mul] at h

include hψ h1 in
/-- Kudla's (3.26) for unramified `ω`, on the strip `0 < re s + r < 1`. -/
private theorem gammaFactor_eq_epsilonFactor_mul_of_unramified_of_pos {ω : Kˣ →ₜ* ℂˣ}
    (hω : unitFiltration K 0 ≤ ω.ker) {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) {s : ℂ}
    (hs₀ : 0 < s.re + characterExponent K ω) (hs₁ : s.re + characterExponent K ω < 1) :
    gammaFactor ω ψ.selfDualMeasure ψ s = epsilonFactor ψ ω s *
      ((1 - ω ϖ * (Nat.card 𝓀[K] : ℂ) ^ (-s)) *
        (1 - (ω ϖ : ℂ)⁻¹ * (Nat.card 𝓀[K] : ℂ) ^ (-(1 - s)))⁻¹) := by
  have hω' : unitFiltration K 0 ≤ (ω⁻¹).ker := by rwa [ContinuousMonoidHom.ker_inv]
  have hs' := one_sub_re_add_characterExponent_inv_pos hs₁
  have hb := one_sub_apply_mul_natCard_cpow_ne_zero hϖ hs'
  rw [_root_.inv_apply, Units.val_inv_eq_inv_val] at hb
  refine (eq_gammaFactor_of_forall ω ψ.selfDualMeasure (unitsHaar K) fun f hf hfc ↦ ?_).symm
  have h := mul_localZetaIntegral_fourierIntegral_eq hψ h1 hs₀ hs₁
    (smul_localZetaFunctional_eq_normalizedZetaFunctional_of_unramified _ hω hϖ hs₀)
    (smul_localZetaFunctional_eq_normalizedZetaFunctional_of_unramified _ hω' hϖ hs') hf hfc
  rw [_root_.inv_apply, Units.val_inv_eq_inv_val] at h
  set B := 1 - (ω ϖ : ℂ)⁻¹ * (Nat.card 𝓀[K] : ℂ) ^ (-(1 - s))
  calc _ = B⁻¹ * (B * _) := (inv_mul_cancel_left₀ hb _).symm
    _ = _ := by rw [h]; ring

omit [MeasurableSpace K] [BorelSpace K] in
/-- The continuation step of Kudla's (3.26): functions holomorphic on the half-plane
`re t + r < 1`, `r` the exponent of `ω`, that agree on the strip `0 < re t + r < 1` agree on the
whole half-plane. -/
private theorem eqOn_of_eqOn_strip {ω : Kˣ →ₜ* ℂˣ} {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {t | t.re + characterExponent K ω < 1})
    (hg : DifferentiableOn ℂ g {t | t.re + characterExponent K ω < 1})
    (hfg : ∀ t : ℂ, 0 < t.re + characterExponent K ω → t.re + characterExponent K ω < 1 →
      f t = g t) {s : ℂ} (hs : s.re + characterExponent K ω < 1) : f s = g s := by
  set r := characterExponent K ω
  have hU : {t : ℂ | t.re + r < 1} = {t | t.re < 1 - r} :=
    Set.ext fun _ ↦ (lt_sub_iff_add_lt (b := r)).symm
  exact DifferentiableOn.eqOn_of_eqOn_re_lt (a := 1 - r) (b := -r) (by linarith) (hU ▸ hf)
    (hU ▸ hg) (fun t ht ↦ hfg t (by linarith [ht.1]) (by linarith [ht.2]))
    (show s.re < 1 - r by linarith)

/-- **Kudla's (3.26), ramified case.** For ramified `ω` (nontrivial on `𝒪[K]ˣ`), the gamma factor
of Tate's local functional equation, for the self-dual measure of `ψ`, is the epsilon factor on
the half-plane `re s + r < 1`, `r` the exponent of `ω`, where the gamma factor is defined: both
`L`-factors are `1`. -/
theorem gammaFactor_eq_epsilonFactor_of_ramified {ω : Kˣ →ₜ* ℂˣ}
    (hω : ¬ unitFiltration K 0 ≤ ω.ker) {s : ℂ} (hs : s.re + characterExponent K ω < 1) :
    gammaFactor ω ψ.selfDualMeasure ψ s = epsilonFactor ψ ω s := by
  by_cases h : Continuous ψ ∧ ψ ≠ 1
  swap
  · rw [gammaFactor_eq_zero_of_not_continuous_or_eq_one ω _ ψ (by tauto) hs,
      epsilonFactor_eq_zero_of_not_continuous_or_eq_one (by tauto)]
  obtain ⟨hψ, h1⟩ := h
  -- Both sides are holomorphic on the half-plane and agree on the strip `0 < re s + r < 1`.
  exact eqOn_of_eqOn_strip (differentiableOn_gammaFactor ω _ ψ)
    (differentiable_epsilonFactor ψ ω).differentiableOn
    (fun _ ht₀ ht₁ ↦ gammaFactor_eq_epsilonFactor_of_ramified_of_pos hψ h1 hω ht₀ ht₁) hs

/-- **Kudla's (3.26), unramified case.** For unramified `ω` and a uniformizer `ϖ`, the gamma
factor of Tate's local functional equation, for the self-dual measure of `ψ`, is
`ε(s, ω, ψ) L(1 - s, ω⁻¹) / L(s, ω)` on the half-plane `re s + r < 1`, `r` the exponent of `ω`,
where the gamma factor is defined; here `L(s, ω) = (1 - ω(ϖ) q ^ (-s))⁻¹`. -/
theorem gammaFactor_eq_epsilonFactor_mul_of_unramified {ω : Kˣ →ₜ* ℂˣ}
    (hω : unitFiltration K 0 ≤ ω.ker) {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) {s : ℂ}
    (hs : s.re + characterExponent K ω < 1) :
    gammaFactor ω ψ.selfDualMeasure ψ s = epsilonFactor ψ ω s *
      ((1 - ω ϖ * (Nat.card 𝓀[K] : ℂ) ^ (-s)) *
        (1 - (ω ϖ : ℂ)⁻¹ * (Nat.card 𝓀[K] : ℂ) ^ (-(1 - s)))⁻¹) := by
  by_cases h : Continuous ψ ∧ ψ ≠ 1
  swap
  · rw [gammaFactor_eq_zero_of_not_continuous_or_eq_one ω _ ψ (by tauto) hs,
      epsilonFactor_eq_zero_of_not_continuous_or_eq_one (by tauto), zero_mul]
  obtain ⟨hψ, h1⟩ := h
  -- Both sides are holomorphic on the half-plane and agree on the strip `0 < re s + r < 1`.
  have hq : (Nat.card 𝓀[K] : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  set G : ℂ → ℂ := fun t ↦ epsilonFactor ψ ω t * ((1 - ω ϖ * (Nat.card 𝓀[K] : ℂ) ^ (-t)) *
    (1 - (ω ϖ : ℂ)⁻¹ * (Nat.card 𝓀[K] : ℂ) ^ (-(1 - t)))⁻¹)
  have hG : DifferentiableOn ℂ G {t | t.re + characterExponent K ω < 1} := by
    refine (differentiable_epsilonFactor ψ ω).differentiableOn.mul
      (.mul (by fun_prop (disch := exact Or.inl hq))
        (.inv (by fun_prop (disch := exact Or.inl hq)) fun t ht ↦ ?_))
    simpa using one_sub_apply_mul_natCard_cpow_ne_zero (ω := ω⁻¹) hϖ
      (one_sub_re_add_characterExponent_inv_pos ht)
  exact eqOn_of_eqOn_strip (g := G) (differentiableOn_gammaFactor ω _ ψ) hG
    (fun _ ht₀ ht₁ ↦ gammaFactor_eq_epsilonFactor_mul_of_unramified_of_pos hψ h1 hω hϖ ht₀ ht₁) hs

end TauCeti.TateZeta
