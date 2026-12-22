/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import TauCeti.RepresentationTheory.Automorphic.Bessel.Average

/-!
# Bessel averages of matrix coefficients of an isometric representation

Let `τ` be an isometric representation of `G` on a complex inner product space `H`. For `ξ ∈ H`,
`v ∈ E` and `x ∈ G`, the **Bessel map** (`TauCeti.besselModelMap`) is

`𝔟_x(w) = ∫ ⟪ξ, τ(x⁻¹ j(s)) w⟫ • ρ(s)⁻¹ v dν(s)`,

a map from `H` to `E`, where `j : S →* G` and `ρ` is an isometric action of `S` on `E`. As `τ` is
isometric, `⟪ξ, τ(x⁻¹ j(s)) w⟫ = ⟪τ(j(s)⁻¹ x) ξ, w⟫`. A divergent integral is `0` by convention,
so `𝔟_x` is defined on all of `H` but is an honest integral only where the integrand is
integrable. For every `η ∈ H`, the **Bessel function** `y ↦ 𝔟_x(τ(y) η)` is the Bessel average
(`TauCeti.besselAverage`) of the matrix coefficient `g ↦ ⟪ξ, τ(g) η⟫`.

## Main results

* `TauCeti.besselModelMap_apply_eq_besselAverage`: `𝔟_x(τ(y) w)` is the Bessel average of the
  matrix coefficient `g ↦ ⟪ξ, τ(g) w⟫` at `y`; for `y = 1` this is
  `TauCeti.besselModelMap_eq_besselAverage`.
* `TauCeti.besselModelMap_map`: for a right-invariant measure `ν`, the Bessel map is equivariant,
  `𝔟_x(τ(j r) w) = ρ(r) 𝔟_x(w)`, for every `w ∈ H` (both sides are `0` when the integrals
  diverge).
* `TauCeti.integrable_besselModelMap_integrand_of_mem_span`: if every orbital integral of the
  matrix coefficient `g ↦ ⟪ξ, τ(g) η⟫` converges absolutely, the integral defining `𝔟_x(w)`
  converges absolutely for every `w` in the span of the vectors `τ(g) η`.
* `TauCeti.besselModelLinearMap`: under the same hypothesis, `𝔟_x` is linear on that span.
* `TauCeti.besselModelLinearMap_eq_zero_iff`: this linear map is zero exactly when the Bessel
  average of `g ↦ ⟪ξ, τ(g) η⟫` vanishes identically.
* `TauCeti.inner_besselModelMap_map`: for a right-invariant `ν`, the sesquilinear form
  `(w, z) ↦ ⟪z, 𝔟_x(w)⟫` is invariant under `(w, z) ↦ (τ(j r) w, ρ(r) z)`.

## References

The normalization of the average follows `New.DiscreteSeries.besselIntegrand` and
`New.DiscreteSeries.besselAverage` in `src/New/Spanning/Bessel/Average.lean` of
[leanprover-community/riemann-hypothesis][rh] at `bc0e48a9c6` (Apache 2.0, Copyright 2026
Anthropic, PBC; adapted from lsernau/grh-lean at `72fead1`). The comparison with a unitary
representation is not part of that source.

[rh]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c6
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace TauCeti

variable {G S H E : Type*} [Group G] [Group S] [MeasurableSpace S]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Bessel map `w ↦ ∫ ⟪ξ, τ(x⁻¹ j(s)) w⟫ • ρ(s)⁻¹ v dν(s)` from `H` to `E`, for an
isometric representation `τ` of `G` on `H`, an isometric action `ρ` of `S` on `E` and
`j : S →* G`. Where the integral diverges, its value is `0` by convention. -/
noncomputable def besselModelMap (ν : Measure S) (j : S →* G) (τ : G →* H ≃ₗᵢ[ℂ] H)
    (ρ : S →* E ≃ₗᵢ[ℂ] E) (ξ : H) (v : E) (x : G) (w : H) : E :=
  ∫ s, ⟪ξ, τ (x⁻¹ * j s) w⟫_ℂ • ρ s⁻¹ v ∂ν

/-- The integral formula for the Bessel map. -/
theorem besselModelMap_def (ν : Measure S) (j : S →* G) (τ : G →* H ≃ₗᵢ[ℂ] H)
    (ρ : S →* E ≃ₗᵢ[ℂ] E) (ξ : H) (v : E) (x : G) (w : H) :
    besselModelMap ν j τ ρ ξ v x w = ∫ s, ⟪ξ, τ (x⁻¹ * j s) w⟫_ℂ • ρ s⁻¹ v ∂ν :=
  (rfl)

variable {ν : Measure S} {j : S →* G} {τ : G →* H ≃ₗᵢ[ℂ] H} {ρ : S →* E ≃ₗᵢ[ℂ] E}
  {ξ η : H} {v : E} {x : G}

/-- At `τ(y) w`, the Bessel map is the Bessel average of the matrix coefficient
`g ↦ ⟪ξ, τ(g) w⟫` at `y`. -/
theorem besselModelMap_apply_eq_besselAverage (y : G) (w : H) :
    besselModelMap ν j τ ρ ξ v x (τ y w) =
      besselAverage ν j ρ (fun g ↦ ⟪ξ, τ g w⟫_ℂ) v x y := by
  simp only [besselModelMap_def, besselAverage_def, map_mul, LinearIsometryEquiv.coe_mul,
    Function.comp_apply]

/-- The Bessel map at `w` is the Bessel average of the matrix coefficient `g ↦ ⟪ξ, τ(g) w⟫`
at `1`. -/
theorem besselModelMap_eq_besselAverage (w : H) :
    besselModelMap ν j τ ρ ξ v x w = besselAverage ν j ρ (fun g ↦ ⟪ξ, τ g w⟫_ℂ) v x 1 := by
  simpa only [map_one, LinearIsometryEquiv.coe_one, id] using
    besselModelMap_apply_eq_besselAverage (ν := ν) (ρ := ρ) (ξ := ξ) (v := v) (x := x) 1 w

/-- The Bessel map vanishes at `0`. -/
@[simp] theorem besselModelMap_zero : besselModelMap ν j τ ρ ξ v x 0 = 0 := by
  simp [besselModelMap_def]

/-- The Bessel map is homogeneous, with no integrability needed. -/
@[simp] theorem besselModelMap_smul (a : ℂ) (w : H) :
    besselModelMap ν j τ ρ ξ v x (a • w) = a • besselModelMap ν j τ ρ ξ v x w := by
  rw [besselModelMap_eq_besselAverage, besselModelMap_eq_besselAverage,
    ← besselAverage_smul_coeff]
  congr 1
  ext g
  simp only [map_smul, inner_smul_right, Pi.smul_apply, smul_eq_mul]

/-- For the Dirac measure at `1`, the Bessel map is `w ↦ ⟪ξ, τ(x⁻¹) w⟫ • v`. -/
@[simp] theorem besselModelMap_dirac [CompleteSpace E] [MeasurableSingletonClass S] (w : H) :
    besselModelMap (Measure.dirac 1) j τ ρ ξ v x w = ⟪ξ, τ x⁻¹ w⟫_ℂ • v := by
  rw [besselModelMap_def, integral_dirac, map_one, mul_one, inv_one, map_one,
    LinearIsometryEquiv.coe_one, id]

/-- The Bessel map is additive where the scalar integrands `s ↦ ⟪ξ, τ(x⁻¹ j(s)) w_i⟫` are
integrable. The orbit of `v` need only be a.e. strongly measurable. -/
theorem besselModelMap_add {w₁ w₂ : H} (hv : AEStronglyMeasurable (fun s : S ↦ ρ s⁻¹ v) ν)
    (h₁ : Integrable (fun s ↦ ⟪ξ, τ (x⁻¹ * j s) w₁⟫_ℂ) ν)
    (h₂ : Integrable (fun s ↦ ⟪ξ, τ (x⁻¹ * j s) w₂⟫_ℂ) ν) :
    besselModelMap ν j τ ρ ξ v x (w₁ + w₂) =
      besselModelMap ν j τ ρ ξ v x w₁ + besselModelMap ν j τ ρ ξ v x w₂ := by
  simp only [besselModelMap_eq_besselAverage]
  rw [← besselAverage_add_coeff x 1 (integrable_besselAverage_integrand x 1 hv
    (by simpa only [mul_one] using h₁)) (integrable_besselAverage_integrand x 1 hv
    (by simpa only [mul_one] using h₂))]
  congr 1
  ext g
  simp only [map_add, inner_add_right, Pi.add_apply]

/-- If every orbital integral of the matrix coefficient `g ↦ ⟪ξ, τ(g) η⟫` converges absolutely,
then so does the scalar integrand `s ↦ ⟪ξ, τ(x⁻¹ j(s)) w⟫` of `𝔟_x(w)` for every `w` in the
span of the vectors `τ(g) η`. -/
theorem integrable_besselModelMap_coeff_of_mem_span
    (horbit : ∀ y, Integrable (fun s ↦ ⟪ξ, τ (x⁻¹ * j s * y) η⟫_ℂ) ν) {w : H}
    (hw : w ∈ Submodule.span ℂ (Set.range fun g ↦ τ g η)) :
    Integrable (fun s ↦ ⟪ξ, τ (x⁻¹ * j s) w⟫_ℂ) ν := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨y, rfl⟩ := hw
    simpa only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply] using horbit y
  | zero => simp
  | add w₁ w₂ _ _ h₁ h₂ => simpa only [map_add, inner_add_right, Pi.add_def] using h₁.add h₂
  | smul a w _ h => simpa only [map_smul, inner_smul_right] using h.const_mul a

/-- If every orbital integral of the matrix coefficient `g ↦ ⟪ξ, τ(g) η⟫` converges absolutely,
then the integral defining `𝔟_x(w)` converges absolutely for every `w` in the span of the
vectors `τ(g) η`. -/
theorem integrable_besselModelMap_integrand_of_mem_span
    (hv : AEStronglyMeasurable (fun s : S ↦ ρ s⁻¹ v) ν)
    (horbit : ∀ y, Integrable (fun s ↦ ⟪ξ, τ (x⁻¹ * j s * y) η⟫_ℂ) ν) {w : H}
    (hw : w ∈ Submodule.span ℂ (Set.range fun g ↦ τ g η)) :
    Integrable (fun s ↦ ⟪ξ, τ (x⁻¹ * j s) w⟫_ℂ • ρ s⁻¹ v) ν := by
  simpa only [mul_one] using integrable_besselAverage_integrand (c := fun g ↦ ⟪ξ, τ g w⟫_ℂ) x 1
    hv (by simpa only [mul_one] using integrable_besselModelMap_coeff_of_mem_span horbit hw)

/-- The Bessel map as a linear map on the span of the vectors `τ(g) η`, when every orbital
integral of the matrix coefficient `g ↦ ⟪ξ, τ(g) η⟫` converges absolutely. -/
noncomputable def besselModelLinearMap (hv : AEStronglyMeasurable (fun s : S ↦ ρ s⁻¹ v) ν)
    (horbit : ∀ y, Integrable (fun s ↦ ⟪ξ, τ (x⁻¹ * j s * y) η⟫_ℂ) ν) :
    Submodule.span ℂ (Set.range fun g ↦ τ g η) →ₗ[ℂ] E where
  toFun w := besselModelMap ν j τ ρ ξ v x (w : H)
  map_add' w₁ w₂ := besselModelMap_add hv
    (integrable_besselModelMap_coeff_of_mem_span horbit w₁.property)
    (integrable_besselModelMap_coeff_of_mem_span horbit w₂.property)
  map_smul' a w := besselModelMap_smul a (w : H)

/-- The linear map `TauCeti.besselModelLinearMap` is `TauCeti.besselModelMap` on the span. -/
@[simp] theorem besselModelLinearMap_apply (hv : AEStronglyMeasurable (fun s : S ↦ ρ s⁻¹ v) ν)
    (horbit : ∀ y, Integrable (fun s ↦ ⟪ξ, τ (x⁻¹ * j s * y) η⟫_ℂ) ν)
    (w : Submodule.span ℂ (Set.range fun g ↦ τ g η)) :
    besselModelLinearMap hv horbit w = besselModelMap ν j τ ρ ξ v x (w : H) :=
  (rfl)

/-- The Bessel map vanishes on the span of the vectors `τ(g) η` exactly when the Bessel average
of the matrix coefficient `g ↦ ⟪ξ, τ(g) η⟫`, the Bessel function `y ↦ 𝔟_x(τ(y) η)`, vanishes
identically. -/
theorem besselModelLinearMap_eq_zero_iff
    (hv : AEStronglyMeasurable (fun s : S ↦ ρ s⁻¹ v) ν)
    (horbit : ∀ y, Integrable (fun s ↦ ⟪ξ, τ (x⁻¹ * j s * y) η⟫_ℂ) ν) :
    besselModelLinearMap hv horbit = 0 ↔
      ∀ y, besselAverage ν j ρ (fun g ↦ ⟪ξ, τ g η⟫_ℂ) v x y = 0 := by
  refine ⟨fun h y ↦ ?_, fun h ↦ LinearMap.ext_on Submodule.span_span_coe_preimage ?_⟩
  · simpa [besselModelMap_apply_eq_besselAverage] using
      LinearMap.congr_fun h ⟨τ y η, Submodule.subset_span ⟨y, rfl⟩⟩
  · rintro ⟨w, hw⟩ ⟨y, rfl⟩
    simpa [besselModelMap_apply_eq_besselAverage] using h y

/-- For a right-invariant measure `ν`, the Bessel map is equivariant:
`𝔟_x(τ(j r) w) = ρ(r) 𝔟_x(w)` for every `w`, without any integrability (where the integrals
diverge, both sides are `0`). -/
@[simp] theorem besselModelMap_map [MeasurableMul S] [ν.IsMulRightInvariant] (r : S) (w : H) :
    besselModelMap ν j τ ρ ξ v x (τ (j r) w) = ρ r (besselModelMap ν j τ ρ ξ v x w) := by
  rw [besselModelMap_apply_eq_besselAverage, besselModelMap_eq_besselAverage, ← mul_one (j r),
    besselAverage_mul]

/-- For a right-invariant measure `ν` and an inner product space `E`, the sesquilinear form
`(w, z) ↦ ⟪z, 𝔟_x(w)⟫` is invariant under `(w, z) ↦ (τ(j r) w, ρ(r) z)`. -/
theorem inner_besselModelMap_map {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ρ : S →* E ≃ₗᵢ[ℂ] E} {v : E} [MeasurableMul S] [ν.IsMulRightInvariant] (r : S) (w : H)
    (z : E) :
    ⟪ρ r z, besselModelMap ν j τ ρ ξ v x (τ (j r) w)⟫_ℂ =
      ⟪z, besselModelMap ν j τ ρ ξ v x w⟫_ℂ := by
  rw [besselModelMap_map, LinearIsometryEquiv.inner_map_map]

end TauCeti
