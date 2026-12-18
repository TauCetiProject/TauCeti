/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Integral
import TauCeti.Analysis.Convex.Subdifferential.Nonempty

/-!
# The equality case of Jensen's inequality

Let `μ` be a probability measure, `s` an open convex set in a real Banach space `E`, `φ` a convex
function on `s`, and `f` an integrable function with values almost everywhere in `s` such that
`φ ∘ f` is integrable. Then the mean `m = ∫ f` lies in `s` (`Convex.integral_mem_of_isOpen`), and
Jensen's inequality says `φ m ≤ ∫ φ ∘ f`. This file characterises the equality case: equality
holds exactly when some affine function `y ↦ φ m + ℓ (y - m)` with continuous linear slope `ℓ`
lies below `φ` on `s` and agrees with `φ ∘ f` almost everywhere. In other words, equality holds
exactly when almost all values of `f` lie in the set where `φ` touches one of its supporting
affine functions at `m`.

In the general statement `φ` is assumed continuous at `m`, which guarantees a supporting affine
function at `m`; on the real line (more generally, in finite dimensions) this is automatic for a
convex function on an open set. On `ℝ` the slope `ℓ` is multiplication by a real number `c`.

## Main results

* `ConvexOn.map_integral_eq_integral_comp_iff_of_continuousAt`: the equality case of Jensen's
  inequality on an open convex subset of a real Banach space, for `φ` continuous at the mean.
* `ConvexOn.map_integral_eq_integral_comp_iff`: the equality case for real functions: for `φ`
  convex on an open convex `s ⊆ ℝ`, `φ (∫ f) = ∫ φ ∘ f` exactly when there is a slope `c` such
  that the line through `(∫ f, φ (∫ f))` of slope `c` lies below `φ` on `s` and agrees with
  `φ ∘ f` almost everywhere.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, 2nd ed., Cambridge University
  Press, 1952, Theorem 90, p. 74.
-/

public section

open MeasureTheory Set

variable {α E : Type*} {m0 : MeasurableSpace α} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {μ : Measure α} [IsProbabilityMeasure μ] {s : Set E} {f : α → E}
  {φ : E → ℝ}

/-- **Equality case of Jensen's inequality.** Let `φ` be convex on an open convex set `s` of a
real Banach space and continuous at the mean `m = ∫ f` of an integrable function `f` with values
almost everywhere in `s`, for a probability measure `μ`, and let `φ ∘ f` be integrable. Then
`φ m = ∫ φ ∘ f` if and only if there is a continuous linear `ℓ` such that the affine function
`y ↦ φ m + ℓ (y - m)` lies below `φ` on `s` and agrees with `φ ∘ f` almost everywhere. -/
theorem ConvexOn.map_integral_eq_integral_comp_iff_of_continuousAt (hφ : ConvexOn ℝ s φ)
    (hso : IsOpen s) (hφc : ContinuousAt φ (∫ a, f a ∂μ)) (hfs : ∀ᵐ a ∂μ, f a ∈ s)
    (hf : Integrable f μ) (hφf : Integrable (φ ∘ f) μ) :
    φ (∫ a, f a ∂μ) = ∫ a, φ (f a) ∂μ ↔
      ∃ ℓ : E →L[ℝ] ℝ, (∀ y ∈ s, φ (∫ a, f a ∂μ) + ℓ (y - ∫ a, f a ∂μ) ≤ φ y) ∧
        ∀ᵐ a ∂μ, φ (f a) = φ (∫ a, f a ∂μ) + ℓ (f a - ∫ a, f a ∂μ) := by
  set m := ∫ a, f a ∂μ
  -- Every affine function `y ↦ φ m + ℓ (y - m)` has integral `φ m` along `f`.
  have hint (ℓ : E →L[ℝ] ℝ) : Integrable (fun a ↦ φ m + ℓ (f a - m)) μ ∧
      ∫ a, (φ m + ℓ (f a - m)) ∂μ = φ m := by
    have hfm : Integrable (fun a ↦ f a - m) μ := hf.sub (integrable_const m)
    refine ⟨(integrable_const _).add (ℓ.integrable_comp hfm), ?_⟩
    rw [integral_add (integrable_const _) (ℓ.integrable_comp hfm), ℓ.integral_comp_comm hfm,
      integral_sub hf (integrable_const m)]
    simp [m]
  refine ⟨fun h ↦ ?_, fun ⟨ℓ, _, hℓ⟩ ↦ by rw [integral_congr_ae hℓ, (hint ℓ).2]⟩
  obtain ⟨ℓ, hℓ⟩ := hφ.exists_continuousLinearMap_add_le
    (hso.mem_nhds (hφ.1.integral_mem_of_isOpen hso hfs hf)) hφc
  -- The gap between `φ ∘ f` and the supporting affine function is nonnegative with integral
  -- `∫ φ ∘ f - φ m = 0`, so it vanishes almost everywhere.
  have hgap : ∀ᵐ a ∂μ, 0 ≤ φ (f a) - (φ m + ℓ (f a - m)) :=
    hfs.mono fun a ha ↦ sub_nonneg.2 (hℓ _ ha)
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hgap (hφf.sub (hint ℓ).1)).1 (by
    rw [integral_sub (f := fun a ↦ φ (f a)) hφf (hint ℓ).1, (hint ℓ).2, h, sub_self])
  exact ⟨ℓ, hℓ, hzero.mono fun a ha ↦ sub_eq_zero.1 ha⟩

/-- **Equality case of Jensen's inequality** on the real line. Let `φ` be convex on an open convex
set `s ⊆ ℝ`, `μ` a probability measure, and `f` an integrable function with values almost
everywhere in `s` such that `φ ∘ f` is integrable. Then `φ (∫ f) = ∫ φ ∘ f` if and only if there
is a slope `c` such that the line through `(∫ f, φ (∫ f))` of slope `c` lies below `φ` on `s` and
agrees with `φ ∘ f` almost everywhere. -/
theorem ConvexOn.map_integral_eq_integral_comp_iff {s : Set ℝ} {φ : ℝ → ℝ} {f : α → ℝ}
    (hφ : ConvexOn ℝ s φ) (hso : IsOpen s) (hfs : ∀ᵐ a ∂μ, f a ∈ s) (hf : Integrable f μ)
    (hφf : Integrable (φ ∘ f) μ) :
    φ (∫ a, f a ∂μ) = ∫ a, φ (f a) ∂μ ↔
      ∃ c : ℝ, (∀ y ∈ s, φ (∫ a, f a ∂μ) + c * (y - ∫ a, f a ∂μ) ≤ φ y) ∧
        ∀ᵐ a ∂μ, φ (f a) = φ (∫ a, f a ∂μ) + c * (f a - ∫ a, f a ∂μ) := by
  rw [hφ.map_integral_eq_integral_comp_iff_of_continuousAt hso
    ((hφ.continuousOn hso).continuousAt
      (hso.mem_nhds (hφ.1.integral_mem_of_isOpen hso hfs hf))) hfs hf hφf]
  -- A continuous linear map `ℓ : ℝ →L[ℝ] ℝ` is multiplication by `ℓ 1`.
  constructor
  · rintro ⟨ℓ, h⟩
    rw [show ℓ = ContinuousLinearMap.mul ℝ ℝ (ℓ 1) from ContinuousLinearMap.ext_ring (by simp)]
      at h
    exact ⟨ℓ 1, by simpa only [ContinuousLinearMap.mul_apply'] using h⟩
  · rintro ⟨c, h⟩
    exact ⟨ContinuousLinearMap.mul ℝ ℝ c, by simpa only [ContinuousLinearMap.mul_apply'] using h⟩
