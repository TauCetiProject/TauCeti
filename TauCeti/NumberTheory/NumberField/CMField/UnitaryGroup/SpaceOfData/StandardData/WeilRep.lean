/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Valued.NormedValued
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.StandardData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.PadicNorm

/-!
# Stability of standard data under the finite Weil representation

Let `W` be Weil data of a CM field `E` containing primitive fourth and seventh roots of unity,
`v` a valuation of `ℂ`, `δ ∈ 𝒪_E`, `S` a set of finite places of `E`, and `c ∈ ℂ`. If a finite
adelic unitary point `g ∈ G_f` has entries integral outside `S` (`sIntegralAdeles (𝓞 E) E S`) and
its inverse finite multiplier satisfies `v (Δ_f(g⁻¹)⁻¹) ≤ 1`, then the finite Weil operator
`ω_V(1, g)` maps the standard data `𝒟(V, δ)` into itself
(`TauCeti.WeilData.dataWeilRep_ofFinite_mem_standardData`).

When `v` is the pullback of the ultrametric valuation of a normed `ℚ_[p]`-algebra field `F` along
`ι : ℂ →+* F` and `S` is the set of places not above `p`, every `g ∈ G_f` integral at the places
above `p` has `‖ι (Δ_f(g⁻¹))‖ = 1` (`TauCeti.WeilData.norm_map_finMultiplier_eq_one`), so
`ω_V(1, g)` stabilizes the standard data of level `δ` at `p`
(`TauCeti.WeilData.dataWeilRep_ofFinite_mem_standardData_padic`).

## Main results

* `TauCeti.WeilData.dataWeilRep_ofFinite_mem_standardData`: stability of `standardData` under
  `ω_V(1, g)` for any valuation `v`, any set of places `S`, and `g ∈ G_f` with entries in
  `sIntegralAdeles (𝓞 E) E S` and `v (Δ_f(g⁻¹)⁻¹) ≤ 1`.
* `TauCeti.WeilData.dataWeilRep_ofFinite_mem_standardData_padic`: stability of the `p`-adic
  standard data under `ω_V(1, g)` for every `g ∈ G_f` integral above `p`.

## Provenance

Adapted from `New.Parameters.omega_mem_standardData` in
`grh/src/New/Derivatives/Vacuum/JetIntegrality.lean` of
[grh-lean at `72fead1`](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026
Anthropic, PBC), generalized from `ℂ_[p]` to any valuation `v` of `ℂ` and any ultrametric normed
`ℚ_[p]`-algebra field `F`, from `δ ∈ 𝒪_K` to `δ ∈ 𝒪_E`, and from the integral vacuum to any
multiple of the vacuum.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- **Stability of standard data under the finite Weil representation.** For any valuation `v` of
`ℂ`, if every entry of `g ∈ G_f` is integral outside `S` and `v (Δ_f(g⁻¹)⁻¹) ≤ 1`, then `ω_V(1, g)`
maps `W.standardData v s δ S c` into itself. -/
theorem dataWeilRep_ofFinite_mem_standardData {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation ℂ Γ₀} {δ : 𝓞 E} {S : Set (HeightOneSpectrum (𝓞 E))} {c : ℂ}
    {g : finiteAdelicUnitaryGroup E n}
    (hg : ∀ i j, ((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) i j ∈ sIntegralAdeles (𝓞 E) E S)
    (hΔ : v (W.finMultiplier (g : GL n 𝔸ᶠ[E])⁻¹)⁻¹ ≤ 1)
    {f : W.spaceOfData s} (hf : f ∈ W.standardData v s δ S c) :
    W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) f ∈ W.standardData v s δ S c := by
  have hsmul : ∀ {x : n → 𝔸ᶠ[E]}, x ∈ integralAfter (𝓞 E) E n δ S →
      g • x ∈ integralAfter (𝓞 E) E n δ S := fun hx ↦ by
    rw [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec]
    exact mulVec_mem_integralAfter hg hx
  induction hf using W.standardData_induction with
  | mem x hx =>
    rw [W.dataWeilRep_ofFinite_finHeisenbergOp_smul_dataVacuum_eq_finsum h₄ h₇ g x c
      (r := Quotient.out) fun q ↦ Quotient.out_eq q]
    refine W.smul_mem_standardData hΔ (W.finHeisenbergOp_mem_standardData (hsmul hx) ?_)
    exact finsum_induction (· ∈ W.standardData v s δ S c) (zero_mem _) (fun _ _ ↦ add_mem) fun q ↦
      W.finHeisenbergOp_smul_dataVacuum_mem_standardData
        (hsmul (piIntegralAdeles_le_integralAfter (𝓞 E) E n δ S q.out.property))
  | zero => simpa only [map_zero] using zero_mem _
  | add f₁ f₂ _ _ hf₁ hf₂ => simpa only [map_add] using add_mem hf₁ hf₂
  | smul a f₁ _ hf₁ =>
    simpa only [ContinuousLinearMap.map_smul_of_tower] using Submodule.smul_mem _ a hf₁

/-- **Stability of `p`-adic standard data under the finite Weil representation.** For a prime `p`,
an ultrametric normed `ℚ_[p]`-algebra field `F`, and `ι : ℂ →+* F`, every finite unitary point
`g ∈ G_f` integral at the places above `p` stabilizes the standard data of level `δ` at `p`. -/
theorem dataWeilRep_ofFinite_mem_standardData_padic {F : Type*} [NormedField F]
    [IsUltrametricDist F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    {δ : 𝓞 E} {c : ℂ} {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ finiteAdelicUnitaryGroup.integralOn E n
      {w : HeightOneSpectrum (𝓞 E) | (p : 𝓞 E) ∈ w.asIdeal})
    {f : W.spaceOfData s}
    (hf : f ∈ W.standardData ((NormedField.valuation (K := F)).comap ι) s δ
      {w : HeightOneSpectrum (𝓞 E) | (p : 𝓞 E) ∉ w.asIdeal} c) :
    W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) f ∈
      W.standardData ((NormedField.valuation (K := F)).comap ι) s δ
        {w : HeightOneSpectrum (𝓞 E) | (p : 𝓞 E) ∉ w.asIdeal} c := by
  have hgM : ∀ i j, ((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) i j ∈
      sIntegralAdeles (𝓞 E) E {w : HeightOneSpectrum (𝓞 E) | (p : 𝓞 E) ∉ w.asIdeal} :=
    fun i j ↦ mem_sIntegralAdeles.2 fun w hw ↦
      finiteAdelicUnitaryGroup.entry_mem_adicCompletionIntegers_of_mem_integralOn hg
        (not_not.1 hw) i j
  have hΔ : ((NormedField.valuation (K := F)).comap ι)
      (W.finMultiplier (g : GL n 𝔸ᶠ[E])⁻¹)⁻¹ ≤ 1 := by
    have hnorm : ‖ι (W.finMultiplier (g : GL n 𝔸ᶠ[E])⁻¹)‖ = 1 :=
      W.norm_map_finMultiplier_eq_one p ι fun v hv i j ↦ by
        simpa only [Subgroup.coe_inv] using
          finiteAdelicUnitaryGroup.entry_mem_adicCompletionIntegers_of_mem_integralOn
            (inv_mem hg) hv i j
    rw [Valuation.comap_apply, map_inv₀, map_inv₀, NormedField.valuation_apply]
    simp only [← NNReal.coe_le_coe, NNReal.coe_inv, coe_nnNorm, NNReal.coe_one, hnorm, inv_one,
      le_refl]
  exact W.dataWeilRep_ofFinite_mem_standardData h₄ h₇ hgM hΔ hf

end TauCeti.WeilData
