/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski
public import TauCeti.Geometry.Manifold.Lorentzian.Null.Bicharacteristic.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Legendre.Constant

/-!
# Null bicharacteristics of Minkowski space

On Minkowski space `ℝ × E`, with metric `-dt² + ⟪dx, dx⟫`, write a covector as
`(s, y) ↦ τ s + ⟪ξ, y⟫`. The kinetic Hamiltonian is `½ (-τ² + ‖ξ‖²)`, and Hamilton's equations read

`t' = -τ`, `x' = ξ`, `τ' = 0`, `ξ' = 0`.

So the integral curves are the straight lines with constant covector and velocity
`(-τ, ξ) = (τ, ξ)^♯`, and the null bicharacteristics are those with `‖ξ‖² = τ²` and `(τ, ξ) ≠ 0`.

## Main results

In the namespace `TauCeti.Manifold`:

* `kineticHamiltonian_minkowskiMetric_of_forall_apply_eq`: the Hamiltonian `½ (-τ² + ‖ξ‖²)`.
* `hamiltonianVectorField_kineticHamiltonian_minkowskiMetric_of_forall_apply_eq`: Hamilton's
  equations.
* `isMIntegralCurveOn_kineticHamiltonian_minkowskiMetric_iff`: the integral curves are the straight
  lines with velocity `(-τ, ξ)`.
* `isNullBicharacteristicOn_minkowskiMetric_iff`: the null bicharacteristics are the lines of this
  kind with `‖ξ‖² = τ²` and `(τ, ξ) ≠ 0`.

## References

* C. Bär, N. Ginoux, F. Pfäffle, *Wave Equations on Lorentzian Manifolds and Quantization*, 2007,
  Chapter 1.
-/

public section

open Bundle TauCeti.CotangentBundle
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.Manifold

open ContMDiffNondegenerateMetric LorentzianMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ∞ω} {τ : ℝ} {ξ : E}
  {δ : ℝ → CotangentBundle 𝓘(ℝ, ℝ × E) (ℝ × E)} {s : Set ℝ} {t₀ : ℝ}

/-- The kinetic Hamiltonian of Minkowski space at the covector `(s, y) ↦ τ s + ⟪ξ, y⟫` is
`½ (-τ² + ‖ξ‖²)`. -/
theorem kineticHamiltonian_minkowskiMetric_of_forall_apply_eq
    {p : CotangentBundle 𝓘(ℝ, ℝ × E) (ℝ × E)}
    (hp : ∀ v : ℝ × E, p.snd v = τ * v.1 + ⟪ξ, v.2⟫_ℝ) :
    (minkowskiMetric E k).val.kineticHamiltonian p = 2⁻¹ * (-τ ^ 2 + ‖ξ‖ ^ 2) := by
  rw [kineticHamiltonian_eq_apply_sharp, sharp_minkowskiMetric_of_forall_apply_eq hp]
  refine (congrArg _ (hp (-τ, ξ))).trans ?_
  rw [real_inner_self_eq_norm_sq]
  ring

/-- **Hamilton's equations on Minkowski space**: at the covector `(s, y) ↦ τ s + ⟪ξ, y⟫` the
Hamiltonian vector field of `½ (-τ² + ‖ξ‖²)` is `t' = -τ`, `x' = ξ`, `τ' = 0`, `ξ' = 0`. -/
theorem hamiltonianVectorField_kineticHamiltonian_minkowskiMetric_of_forall_apply_eq
    {p : CotangentBundle 𝓘(ℝ, ℝ × E) (ℝ × E)}
    (hp : ∀ v : ℝ × E, p.snd v = τ * v.1 + ⟪ξ, v.2⟫_ℝ) :
    (symplecticForm 𝓘(ℝ, ℝ × E) (ℝ × E)).hamiltonianVectorField
        (minkowskiMetric E k).val.kineticHamiltonian p =
      (((-τ, ξ), 0) : (ℝ × E) × (ℝ × E →L[ℝ] ℝ)) := by
  rw [hamiltonianVectorField_kineticHamiltonian_of_forall_apply_eq
    val_minkowskiMetric_apply, sharp_minkowskiMetric_of_forall_apply_eq hp]

/-- **The bicharacteristics of Minkowski space are straight lines.** Let `δ` be a curve in
`T*(ℝ × E)` with covector `(s, y) ↦ τ s + ⟪ξ, y⟫` at a time `t₀` of a preconnected set of times,
such as an interval. It is an integral curve there of the Hamiltonian vector field of
`½ (-τ² + ‖ξ‖²)` exactly when its covector is constant and its position moves on the line with
velocity `(-τ, ξ)`. -/
theorem isMIntegralCurveOn_kineticHamiltonian_minkowskiMetric_iff (hs : IsPreconnected s)
    (ht₀ : t₀ ∈ s) (hδ : ∀ v : ℝ × E, (δ t₀).snd v = τ * v.1 + ⟪ξ, v.2⟫_ℝ) :
    IsMIntegralCurveOn δ ((symplecticForm 𝓘(ℝ, ℝ × E) (ℝ × E)).hamiltonianVectorField
        (minkowskiMetric E k).val.kineticHamiltonian) s ↔
      ∀ t ∈ s, δ t = TotalSpace.mk' (ℝ × E →L[ℝ] ℝ)
        ((δ t₀).proj + (t - t₀) • ((-τ, ξ) : ℝ × E)) (δ t₀).snd :=
  isMIntegralCurveOn_kineticHamiltonian_iff_of_forall_apply_eq val_minkowskiMetric_apply hs ht₀
    (sharp_minkowskiMetric_of_forall_apply_eq hδ)

/-- **The null bicharacteristics of Minkowski space** on a preconnected set of times, such as an
interval, are the straight lines `r ↦ ((t - r τ, x + r ξ), (τ, ξ))` with `‖ξ‖² = τ²` and
`(τ, ξ) ≠ 0`. -/
theorem isNullBicharacteristicOn_minkowskiMetric_iff (hs : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (hδ : ∀ v : ℝ × E, (δ t₀).snd v = τ * v.1 + ⟪ξ, v.2⟫_ℝ) :
    (minkowskiMetric E k).val.IsNullBicharacteristicOn δ s ↔
      (∀ t ∈ s, δ t = TotalSpace.mk' (ℝ × E →L[ℝ] ℝ)
        ((δ t₀).proj + (t - t₀) • ((-τ, ξ) : ℝ × E)) (δ t₀).snd) ∧
        ‖ξ‖ ^ 2 = τ ^ 2 ∧ (τ, ξ) ≠ 0 := by
  -- Nullity of a covector `(τ, ξ)`.
  have hnull {p : CotangentBundle 𝓘(ℝ, ℝ × E) (ℝ × E)}
      (hp : ∀ v : ℝ × E, p.snd v = τ * v.1 + ⟪ξ, v.2⟫_ℝ) :=
    calc _ ↔ _ := isNull_dualForm_snd_iff (minkowskiMetric E k).val p
      _ ↔ ‖ξ‖ ^ 2 = τ ^ 2 ∧ (τ, ξ) ≠ 0 := by
        rw [kineticHamiltonian_minkowskiMetric_of_forall_apply_eq hp,
          mul_eq_zero_iff_left (by norm_num), neg_add_eq_zero, eq_comm]
        refine and_congr_right fun _ ↦ not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have hz (v : ℝ × E) : 0 = τ * v.1 + ⟪ξ, v.2⟫_ℝ :=
            (DFunLike.congr_fun h v).symm.trans (hp v)
          exact Prod.ext (by simpa using (hz (1, 0)).symm)
            (by simpa using (hz (0, ξ)).symm)
        · obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.1 h
          exact ContinuousLinearMap.ext fun v ↦ (hp v).trans (by simp)
  rw [isNullBicharacteristicOn_iff,
    isMIntegralCurveOn_kineticHamiltonian_minkowskiMetric_iff hs ht₀ hδ]
  exact ⟨fun h ↦ ⟨h.1, (hnull hδ).1 (h.2 t₀ ht₀)⟩, fun h ↦ ⟨h.1, fun t ht ↦
    (hnull (p := δ t) (by rw [h.1 t ht]; exact hδ)).2 h.2⟩⟩

end TauCeti.Manifold
