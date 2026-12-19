/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Orthonormal families of functions in `L²`

A family `φ : ι → E → 𝕜` of real or complex functions is orthonormal on a set `I` of indices with
respect to a measure `μ` (`TauCeti.IsOrthonormalOn φ I μ`) when the functions `φ k`, `k ∈ I`, are
measurable and orthonormal in `L²(μ)`. Nothing is asked of `φ k` for `k ∉ I`. The predicate speaks
about functions rather than classes in `Lp`, so it can be used for kernels that are evaluated at
points.

## Main definitions

* `TauCeti.IsOrthonormalOn φ I μ`: the `φ k`, `k ∈ I`, are measurable and orthonormal in `L²(μ)`.

## Main results

* `TauCeti.isOrthonormalOn_iff`: the defining properties.
* `TauCeti.IsOrthonormalOn.mono`: orthonormality passes to smaller index sets.
* `TauCeti.IsOrthonormalOn.integral_mul_star_self`: `∫ φ k * star (φ k) = 1` for `k ∈ I`.
-/

public section

open MeasureTheory ComplexConjugate

namespace TauCeti

variable {ι E 𝕜 : Type*} [DecidableEq ι] [RCLike 𝕜] [MeasurableSpace E]

/-- The functions `φ k`, `k ∈ I`, are measurable and orthonormal in `L²(μ)`; nothing is asked of
`φ k` for `k ∉ I`. -/
def IsOrthonormalOn (φ : ι → E → 𝕜) (I : Set ι) (μ : Measure E) : Prop :=
  (∀ k ∈ I, Measurable (φ k)) ∧ (∀ k ∈ I, MemLp (φ k) 2 μ) ∧
    ∀ i ∈ I, ∀ j ∈ I, ∫ x, conj (φ i x) * φ j x ∂μ = if i = j then 1 else 0

/-- The defining properties of an orthonormal family. -/
theorem isOrthonormalOn_iff {φ : ι → E → 𝕜} {I : Set ι} {μ : Measure E} :
    IsOrthonormalOn φ I μ ↔ (∀ k ∈ I, Measurable (φ k)) ∧ (∀ k ∈ I, MemLp (φ k) 2 μ) ∧
      ∀ i ∈ I, ∀ j ∈ I, ∫ x, conj (φ i x) * φ j x ∂μ = if i = j then 1 else 0 :=
  Iff.rfl

/-- An orthonormal family stays orthonormal on a smaller index set. -/
theorem IsOrthonormalOn.mono {φ : ι → E → 𝕜} {I J : Set ι} {μ : Measure E}
    (h : IsOrthonormalOn φ I μ) (hJI : J ⊆ I) : IsOrthonormalOn φ J μ :=
  ⟨fun k hk ↦ h.1 k (hJI hk), fun k hk ↦ h.2.1 k (hJI hk),
    fun i hi j hj ↦ h.2.2 i (hJI hi) j (hJI hj)⟩

/-- The functions of an orthonormal family have unit norm, in the form `∫ φ k * star (φ k) = 1`. -/
theorem IsOrthonormalOn.integral_mul_star_self {φ : ι → E → 𝕜} {I : Set ι} {μ : Measure E}
    (h : IsOrthonormalOn φ I μ) {k : ι} (hk : k ∈ I) : ∫ x, φ k x * star (φ k x) ∂μ = 1 := by
  simpa [mul_comm] using h.2.2 k hk k hk

end TauCeti
