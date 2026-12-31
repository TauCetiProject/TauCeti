/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.TateZeta.Fourier

/-!
# Local uniqueness of eigendistributions at a nonarchimedean place

Let `K` be a nonarchimedean local field, `S(K) = C_c^∞(K, ℂ)` its space of test functions and,
for a quasi-character `ω : Kˣ → ℂˣ`, `S′(ω)` the space of `ω`-eigendistributions on `S(K)`
(`TauCeti.TateZeta.eigendistributions`). This file proves Kudla's **local uniqueness theorem**:
`S′(ω)` is a line for every quasi-character `ω`.

The proof runs through Kudla's left exact sequence `0 → S′(ω)₀ → S′(ω) → C_c^∞(Kˣ)′(ω)` (3.2),
whose last term is the line spanned by `ω(x) d^×x`.

* For `ω ≠ 1` no eigendistribution is supported at `0`, so restriction to `C_c^∞(Kˣ)` embeds
  `S′(ω)` in a line, and `S′(ω) ≠ 0` because it contains Kudla's normalized zeta distribution.
* For `ω = 1` an invariant distribution `T` restricts to `c d^×x` on `C_c^∞(Kˣ)`. If `c ≠ 0`, then
  `c⁻¹ T` would be an invariant extension of the Haar measure `d^×x` to `S(K)`, which does not exist
  (Kudla (3.13)). So `c = 0`, `T` is supported at `0`, and `T` is a multiple of `δ₀`: the invariant
  distributions form the line `ℂ δ₀` (Kudla's discussion of (3.11)–(3.14)), although the exact
  sequence alone only bounds their dimension by `2`.

Consequently `S′(ω ω_s)` is spanned by Kudla's normalized zeta distribution `z₀(s, ω)` for every
`s ∈ ℂ`, where `ω_s = |·| ^ s`. As the Fourier transform `z₀(1 - s, ω⁻¹) ∘ 𝓕` lies
in the same space, it is a nonzero multiple of `z₀(s, ω)`. For
`𝓕 = AddChar.fourierCompactlySupported ψ`, with kernel `ψ(-(x y))`, this constant is
`ε(s, ω, ψ⁻¹)`, where `ε(s, ω, ψ)` is the local epsilon factor of Kudla's (3.23) for Tate's
positive kernel `ψ(x y)`; applying the theorem to `ψ⁻¹` gives `ε(s, ω, ψ)`
(`TauCeti.TateZeta.epsilonFactor`).

## Main results

* `TauCeti.TateZeta.eigendistributions_one_eq_span`: the invariant distributions are
  `S′(1) = ℂ δ₀`.
* `TauCeti.TateZeta.finrank_eigendistributions`: `dim S′(ω) = 1` for every continuous
  `ω : Kˣ → ℂˣ`.
* `TauCeti.TateZeta.eigendistributions_eq_span_normalizedZetaFunctional`:
  `S′(ω ω_s) = ℂ z₀(s, ω)`.
* `TauCeti.TateZeta.exists_dualMap_fourierCompactlySupported_normalizedZetaFunctional_eq_smul`:
  `z₀(1 - s, ω⁻¹) ∘ 𝓕 = c z₀(s, ω)` for some `c ∈ ℂˣ`.

## References

* S. S. Kudla, *Tate's thesis*, in J. Bernstein and S. Gelbart, eds., *An Introduction to the
  Langlands Program*, §3, (3.2), (3.11)–(3.14) and (3.23).
-/

public section

noncomputable section

open MeasureTheory LocallyConstant

namespace TauCeti.TateZeta

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **The invariant distributions form the line `ℂ δ₀`.** On a nonarchimedean local field, every
`Kˣ`-invariant distribution on `S(K)` is a multiple of evaluation at `0`. On `C_c^∞(Kˣ)` such a
distribution is a multiple `c d^×x` of the Haar measure, and `c = 0` because `d^×x` has no
invariant extension to `S(K)`. -/
theorem eigendistributions_one_eq_span :
    eigendistributions (1 : Kˣ →* ℂˣ) = ℂ ∙ compactlySupported.evalₗ ℂ ℂ (0 : K) := by
  borelize K
  refine le_antisymm (fun T hT ↦ ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).2 evalₗ_zero_mem_eigendistributions_one)
  rw [← eigendistributionsSupportedAtZero_one, mem_eigendistributionsSupportedAtZero_iff]
  refine ⟨hT, fun f ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_apply_extendByZeroUnits_eq_mul_integral (unitsHaar K) 1 hT
  obtain rfl : c = 0 := by
    by_contra hc0
    -- Otherwise `c⁻¹ T` is an invariant distribution restricting to `d^×x`.
    obtain ⟨g, hg⟩ := exists_apply_extendByZeroUnits_ne_integral (unitsHaar K)
      (Submodule.smul_mem _ c⁻¹ hT)
    refine hg ?_
    rw [LinearMap.smul_apply, smul_eq_mul, hc, inv_mul_cancel_left₀ hc0]
    simp
  simpa using hc f

/-- **Local uniqueness at a nonarchimedean place**: for every quasi-character `ω` of a
nonarchimedean local field `K`, the space `S′(ω)` of `ω`-eigendistributions on `S(K)` has
dimension `1`. -/
theorem finrank_eigendistributions (ω : Kˣ →ₜ* ℂˣ) :
    Module.finrank ℂ (eigendistributions (G₀ := K) (ω : Kˣ →* ℂˣ)) = 1 := by
  borelize K
  by_cases hω : (ω : Kˣ →* ℂˣ) = 1
  · -- `δ₀ ≠ 0`, as `δ₀(1_𝒪) = 1`.
    rw [hω, eigendistributions_one_eq_span, finrank_span_singleton fun h ↦ by
      simpa [coe_indicatorInteger] using LinearMap.congr_fun h (indicatorInteger K)]
  -- For `ω ≠ 1`, restriction to `C_c^∞(Kˣ)` embeds `S′(ω)` in the line spanned by `ω d^×x`.
  have h1 : Module.finrank ℂ
      ((compactlySupportedRep ℂ Kˣ Kˣ ℂ).dual.charEigenspace (ω : Kˣ →* ℂˣ)⁻¹) = 1 := by
    rw [charEigenspace_dual_compactlySupportedRep_eq_span_charIntegral (unitsHaar K) ω,
      finrank_span_singleton (charIntegral_ne_zero (unitsHaar K) ω)]
  have : Module.Finite ℂ _ := Module.finite_of_finrank_eq_succ h1
  have hinj : Function.Injective (restrictUnits (G₀ := K) (ω : Kˣ →* ℂˣ)) :=
    LinearMap.ker_eq_bot.1 (ker_restrictUnits_of_ne_one hω)
  have : Module.Finite ℂ (eigendistributions (G₀ := K) (ω : Kˣ →* ℂˣ)) :=
    Module.Finite.of_injective _ hinj
  refine le_antisymm ((LinearMap.finrank_le_finrank_of_injective hinj).trans h1.le) ?_
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  exact eigendistributions_ne_bot ω

section Normalized

variable [MeasurableSpace K] [BorelSpace K]

/-- **`S′(ω ω_s)` is spanned by `z₀(s, ω)`**: for every quasi-character `ω`, every `s ∈ ℂ` and every
Haar measure `ν` on `Kˣ`, the `ω ω_s`-eigendistributions are the multiples of Kudla's normalized
zeta distribution `z₀(s, ω)`, where `ω_s = |·| ^ s`. -/
theorem eigendistributions_eq_span_normalizedZetaFunctional (ν : Measure Kˣ) [ν.IsHaarMeasure]
    (ω : Kˣ →ₜ* ℂˣ) (s : ℂ) :
    eigendistributions ((ω * normalizedAbsCpowCharacter K s : Kˣ →ₜ* ℂˣ) : Kˣ →* ℂˣ) =
      ℂ ∙ normalizedZetaFunctional ν ω s :=
  eq_span_singleton_of_mem_of_finrank_eq_one (finrank_eigendistributions _)
    (normalizedZetaFunctional_mem_eigendistributions ν s ω)
    (normalizedZetaFunctional_ne_zero ν s ω)

variable {ψ : AddChar K Circle}

/-- **The transform of `z₀(1 - s, ω⁻¹)` is a nonzero multiple of `z₀(s, ω)`.** For a nontrivial
continuous additive character `ψ`, the Fourier transform `z₀(1 - s, ω⁻¹) ∘ 𝓕` for
the self-dual measure of `ψ` is `c z₀(s, ω)` for some `c ∈ ℂˣ`: both are nonzero and lie in the line
`S′(ω ω_s)`. -/
theorem exists_dualMap_fourierCompactlySupported_normalizedZetaFunctional_eq_smul
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) (ν : Measure Kˣ) [ν.IsHaarMeasure] (ω : Kˣ →ₜ* ℂˣ)
    (s : ℂ) :
    ∃ c : ℂˣ,
      (AddChar.fourierCompactlySupported ψ hψ h1).dualMap (normalizedZetaFunctional ν ω⁻¹ (1 - s)) =
        (c : ℂ) • normalizedZetaFunctional ν ω s := by
  have hmem := dualMap_fourierCompactlySupported_normalizedZetaFunctional_mem_eigendistributions
    hψ h1 ν ω s
  rw [eigendistributions_eq_span_normalizedZetaFunctional ν ω s] at hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  refine ⟨Units.mk0 c fun h0 ↦ normalizedZetaFunctional_ne_zero ν (1 - s) ω⁻¹ ?_, hc.symm⟩
  rw [h0, zero_smul, eq_comm, LinearEquiv.map_eq_zero_iff] at hc
  exact hc

end Normalized

end TauCeti.TateZeta
