/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import TauCeti.RepresentationTheory.Automorphic.Bessel.Average
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Bessel averages of matrix coefficients of an isometric representation

Let `τ` be an isometric representation of `G` on a complex inner product space `H`, and let
`c(g) = ⟪ξ, τ(g) η⟫` be one of its matrix coefficients. Averaging `c` along `j : S →* G` against
the inverse of an isometric action `ρ` of `S` on `E` (`TauCeti.besselAverage`) is the Bessel
function of the single vector `η` for the map (`TauCeti.besselModelMap`)

`𝔟_x(w) = ∫ ⟪τ(j(s)⁻¹ x) ξ, w⟫ • ρ(s)⁻¹ v dν(s)`

from `H` to `E`, which does not depend on `η`.

## Main results

* `TauCeti.besselModelMap_apply_map_eq_besselAverage`: `𝔟_x(τ(y) η)` is the Bessel average of
  the matrix coefficient `c` at `y`.
* `TauCeti.besselModelMap_map`: for a right-invariant measure `ν`, the map `𝔟_x` is equivariant,
  `𝔟_x(τ(j r) w) = ρ(r) 𝔟_x(w)`, for every `w ∈ H`.
* `TauCeti.besselModelLinearMap`: if every orbital integral of `c` converges absolutely, then on
  the span of the vectors `τ(g) η` the integrals defining `𝔟_x` converge absolutely
  (`TauCeti.integrable_besselModelMap_integrand_of_mem_span`) and `𝔟_x` is linear.
* `TauCeti.besselModelLinearMap_eq_zero_iff`: this linear map is zero exactly when the Bessel
  average of `c` vanishes identically.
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

/-- The Bessel function of one vector: `w ↦ ∫ ⟪τ(j(s)⁻¹ x) ξ, w⟫ • ρ(s)⁻¹ v dν(s)`, for an
isometric representation `τ` of `G` on `H`, an isometric action `ρ` of `S` on `E` and
`j : S →* G`. -/
noncomputable def besselModelMap (ν : Measure S) (j : S →* G) (τ : G →* H ≃ₗᵢ[ℂ] H)
    (ρ : S →* E ≃ₗᵢ[ℂ] E) (ξ : H) (v : E) (x : G) (w : H) : E :=
  ∫ s, ⟪τ (j s⁻¹ * x) ξ, w⟫_ℂ • ρ s⁻¹ v ∂ν

/-- The integral formula for the Bessel function of one vector. -/
theorem besselModelMap_def (ν : Measure S) (j : S →* G) (τ : G →* H ≃ₗᵢ[ℂ] H)
    (ρ : S →* E ≃ₗᵢ[ℂ] E) (ξ : H) (v : E) (x : G) (w : H) :
    besselModelMap ν j τ ρ ξ v x w = ∫ s, ⟪τ (j s⁻¹ * x) ξ, w⟫_ℂ • ρ s⁻¹ v ∂ν :=
  (rfl)

variable {ν : Measure S} {j : S →* G} {τ : G →* H ≃ₗᵢ[ℂ] H} {ρ : S →* E ≃ₗᵢ[ℂ] E}
  {ξ η : H} {v : E} {x : G}

omit [MeasurableSpace S] in
/-- For an isometric representation, `⟪τ(g) ξ, τ(h) η⟫` is the matrix coefficient
`⟪ξ, τ(g⁻¹ h) η⟫`. -/
theorem inner_map_map_eq_inner_inv_mul (τ : G →* H ≃ₗᵢ[ℂ] H) (g h : G) (ξ η : H) :
    ⟪τ g ξ, τ h η⟫_ℂ = ⟪ξ, τ (g⁻¹ * h) η⟫_ℂ := by
  rw [← LinearIsometryEquiv.inner_map_map (τ g) ξ, ← Function.comp_apply (f := τ g),
    ← LinearIsometryEquiv.coe_mul, ← map_mul, mul_inv_cancel_left]

/-- At `τ(y) η`, the Bessel function of one vector is the Bessel average of the matrix
coefficient `g ↦ ⟪ξ, τ(g) η⟫` at `y`. -/
theorem besselModelMap_apply_map_eq_besselAverage (y : G) :
    besselModelMap ν j τ ρ ξ v x (τ y η) =
      besselAverage ν j ρ (fun g ↦ ⟪ξ, τ g η⟫_ℂ) v x y := by
  simp only [besselModelMap_def, besselAverage_def, inner_map_map_eq_inner_inv_mul, mul_inv_rev,
    inv_inv, map_inv, mul_assoc]

@[simp] theorem besselModelMap_zero : besselModelMap ν j τ ρ ξ v x 0 = 0 := by
  simp [besselModelMap_def]

@[simp] theorem besselModelMap_smul (a : ℂ) (w : H) :
    besselModelMap ν j τ ρ ξ v x (a • w) = a • besselModelMap ν j τ ρ ξ v x w := by
  simp only [besselModelMap_def, inner_smul_right, mul_smul, integral_smul]

/-- For the Dirac measure at `1`, the Bessel function of one vector is `⟪τ(x) ξ, w⟫ • v`. -/
@[simp] theorem besselModelMap_dirac [CompleteSpace E] [MeasurableSingletonClass S] (w : H) :
    besselModelMap (Measure.dirac 1) j τ ρ ξ v x w = ⟪τ x ξ, w⟫_ℂ • v := by
  rw [besselModelMap_def, integral_dirac, inv_one, map_one, one_mul, map_one,
    LinearIsometryEquiv.coe_one, id]

/-- If the scalar integrand `s ↦ ⟪τ(j(s)⁻¹ x) ξ, w⟫` is integrable, so is the integrand of
`𝔟_x(w)`. The orbit of `v` need only be a.e. strongly measurable. -/
theorem integrable_besselModelMap_integrand {w : H}
    (hv : AEStronglyMeasurable (fun s : S ↦ ρ s⁻¹ v) ν)
    (h : Integrable (fun s ↦ ⟪τ (j s⁻¹ * x) ξ, w⟫_ℂ) ν) :
    Integrable (fun s ↦ ⟪τ (j s⁻¹ * x) ξ, w⟫_ℂ • ρ s⁻¹ v) ν :=
  h.smul_bdd ‖v‖ hv (.of_forall fun s ↦ (LinearIsometryEquiv.norm_map (ρ s⁻¹) v).le)

/-- The Bessel function of one vector is additive where the scalar integrands are integrable. -/
theorem besselModelMap_add {w₁ w₂ : H} (hv : AEStronglyMeasurable (fun s : S ↦ ρ s⁻¹ v) ν)
    (h₁ : Integrable (fun s ↦ ⟪τ (j s⁻¹ * x) ξ, w₁⟫_ℂ) ν)
    (h₂ : Integrable (fun s ↦ ⟪τ (j s⁻¹ * x) ξ, w₂⟫_ℂ) ν) :
    besselModelMap ν j τ ρ ξ v x (w₁ + w₂) =
      besselModelMap ν j τ ρ ξ v x w₁ + besselModelMap ν j τ ρ ξ v x w₂ := by
  simpa only [besselModelMap_def, inner_add_right, add_smul] using
    integral_add (integrable_besselModelMap_integrand hv h₁)
      (integrable_besselModelMap_integrand hv h₂)

/-- The span of the vectors `τ(g) η` is stable under `τ`. -/
theorem map_mem_span_range {w : H} (hw : w ∈ Submodule.span ℂ (Set.range fun g ↦ τ g η))
    (g : G) : τ g w ∈ Submodule.span ℂ (Set.range fun g ↦ τ g η) := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨h, rfl⟩ := hw
    refine Submodule.subset_span ⟨g * h, ?_⟩
    change τ (g * h) η = τ g (τ h η)
    rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
  | zero => simp
  | add w₁ w₂ _ _ h₁ h₂ => simpa only [map_add] using Submodule.add_mem _ h₁ h₂
  | smul a w _ h => simpa only [map_smul] using Submodule.smul_mem _ a h

/-- If every orbital integral of the matrix coefficient `g ↦ ⟪ξ, τ(g) η⟫` converges absolutely,
then so does the scalar integrand of `𝔟_x(w)` for every `w` in the span of the vectors
`τ(g) η`. -/
theorem integrable_inner_map_of_mem_span
    (horbit : ∀ y, Integrable (fun s ↦ ⟪ξ, τ (x⁻¹ * j s * y) η⟫_ℂ) ν) {w : H}
    (hw : w ∈ Submodule.span ℂ (Set.range fun g ↦ τ g η)) :
    Integrable (fun s ↦ ⟪τ (j s⁻¹ * x) ξ, w⟫_ℂ) ν := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨y, rfl⟩ := hw
    simpa only [inner_map_map_eq_inner_inv_mul, mul_inv_rev, inv_inv, map_inv, mul_assoc]
      using horbit y
  | zero => simp
  | add w₁ w₂ _ _ h₁ h₂ => simpa only [inner_add_right, Pi.add_def] using h₁.add h₂
  | smul a w _ h => simpa only [inner_smul_right] using h.const_mul a

/-- If every orbital integral of the matrix coefficient `g ↦ ⟪ξ, τ(g) η⟫` converges absolutely,
then the integral defining `𝔟_x(w)` converges absolutely for every `w` in the span of the
vectors `τ(g) η`. -/
theorem integrable_besselModelMap_integrand_of_mem_span
    (hv : AEStronglyMeasurable (fun s : S ↦ ρ s⁻¹ v) ν)
    (horbit : ∀ y, Integrable (fun s ↦ ⟪ξ, τ (x⁻¹ * j s * y) η⟫_ℂ) ν) {w : H}
    (hw : w ∈ Submodule.span ℂ (Set.range fun g ↦ τ g η)) :
    Integrable (fun s ↦ ⟪τ (j s⁻¹ * x) ξ, w⟫_ℂ • ρ s⁻¹ v) ν :=
  integrable_besselModelMap_integrand hv (integrable_inner_map_of_mem_span horbit hw)

/-- The Bessel function of one vector as a linear map on the span of the vectors `τ(g) η`, when
every orbital integral of the matrix coefficient `g ↦ ⟪ξ, τ(g) η⟫` converges absolutely. -/
noncomputable def besselModelLinearMap (hv : AEStronglyMeasurable (fun s : S ↦ ρ s⁻¹ v) ν)
    (horbit : ∀ y, Integrable (fun s ↦ ⟪ξ, τ (x⁻¹ * j s * y) η⟫_ℂ) ν) :
    Submodule.span ℂ (Set.range fun g ↦ τ g η) →ₗ[ℂ] E where
  toFun w := besselModelMap ν j τ ρ ξ v x (w : H)
  map_add' w₁ w₂ := besselModelMap_add hv (integrable_inner_map_of_mem_span horbit w₁.property)
    (integrable_inner_map_of_mem_span horbit w₂.property)
  map_smul' a w := besselModelMap_smul a (w : H)

@[simp] theorem besselModelLinearMap_apply (hv : AEStronglyMeasurable (fun s : S ↦ ρ s⁻¹ v) ν)
    (horbit : ∀ y, Integrable (fun s ↦ ⟪ξ, τ (x⁻¹ * j s * y) η⟫_ℂ) ν)
    (w : Submodule.span ℂ (Set.range fun g ↦ τ g η)) :
    besselModelLinearMap hv horbit w = besselModelMap ν j τ ρ ξ v x (w : H) :=
  (rfl)

/-- The Bessel function of one vector vanishes on the span of the vectors `τ(g) η` exactly when
the Bessel average of the matrix coefficient `g ↦ ⟪ξ, τ(g) η⟫` vanishes identically. -/
theorem besselModelLinearMap_eq_zero_iff
    (hv : AEStronglyMeasurable (fun s : S ↦ ρ s⁻¹ v) ν)
    (horbit : ∀ y, Integrable (fun s ↦ ⟪ξ, τ (x⁻¹ * j s * y) η⟫_ℂ) ν) :
    besselModelLinearMap hv horbit = 0 ↔
      ∀ y, besselAverage ν j ρ (fun g ↦ ⟪ξ, τ g η⟫_ℂ) v x y = 0 := by
  refine ⟨fun h y ↦ ?_, fun h ↦ LinearMap.ext fun ⟨w, hw⟩ ↦ ?_⟩
  · have hy : τ y η ∈ Submodule.span ℂ (Set.range fun g ↦ τ g η) :=
      Submodule.subset_span ⟨y, rfl⟩
    simpa [besselModelMap_apply_map_eq_besselAverage] using
      LinearMap.congr_fun h ⟨τ y η, hy⟩
  · induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨y, rfl⟩ := hw
      simpa [besselModelMap_apply_map_eq_besselAverage] using h y
    | zero => exact map_zero _
    | add w₁ w₂ hw₁ hw₂ h₁ h₂ =>
      rw [LinearMap.zero_apply] at h₁ h₂ ⊢
      exact (map_add (besselModelLinearMap hv horbit) ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩).trans
        (by rw [h₁, h₂, add_zero])
    | smul a w hw h =>
      rw [LinearMap.zero_apply] at h ⊢
      exact (map_smul (besselModelLinearMap hv horbit) a ⟨w, hw⟩).trans (by rw [h, smul_zero])

/-- For a right-invariant measure `ν`, the Bessel function of one vector is equivariant:
`𝔟_x(τ(j r) w) = ρ(r) 𝔟_x(w)` for every `w`, without any integrability. -/
theorem besselModelMap_map [MeasurableMul S] [ν.IsMulRightInvariant] (r : S) (w : H) :
    besselModelMap ν j τ ρ ξ v x (τ (j r) w) = ρ r (besselModelMap ν j τ ρ ξ v x w) := by
  let f (s : S) := ⟪τ (j s⁻¹ * x) ξ, τ (j r) w⟫_ℂ • ρ s⁻¹ v
  calc
    besselModelMap ν j τ ρ ξ v x (τ (j r) w) = ∫ s, f s ∂ν := besselModelMap_def ..
    _ = ∫ s, f (s * r⁻¹) ∂ν := (integral_mul_right_eq_self (μ := ν) f r⁻¹).symm
    _ = ∫ s, ρ r (⟪τ (j s⁻¹ * x) ξ, w⟫_ℂ • ρ s⁻¹ v) ∂ν := by
      congr with s
      simp only [f, mul_inv_rev, inv_inv, map_mul, LinearIsometryEquiv.coe_mul,
        Function.comp_apply, LinearIsometryEquiv.inner_map_map, map_smul]
    _ = ρ r (besselModelMap ν j τ ρ ξ v x w) := by
      rw [besselModelMap_def, ← LinearIsometryEquiv.coe_toContinuousLinearEquiv (ρ r),
        ContinuousLinearEquiv.integral_comp_comm]

/-- For a right-invariant measure `ν` and an inner product space `E`, the sesquilinear form
`(w, z) ↦ ⟪z, 𝔟_x(w)⟫` is invariant under `(w, z) ↦ (τ(j r) w, ρ(r) z)`. -/
theorem inner_besselModelMap_map {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ρ : S →* E ≃ₗᵢ[ℂ] E} {v : E} [MeasurableMul S] [ν.IsMulRightInvariant] (r : S) (w : H)
    (z : E) :
    ⟪ρ r z, besselModelMap ν j τ ρ ξ v x (τ (j r) w)⟫_ℂ =
      ⟪z, besselModelMap ν j τ ρ ξ v x w⟫_ℂ := by
  rw [besselModelMap_map, LinearIsometryEquiv.inner_map_map]

end TauCeti
