/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.Units

/-!
# A frame turning a variable complex structure into the standard one

Let `V` be a real normed space and `J : X → V →L[ℝ] V` a field of real-linear maps, over any
parameter space `X`: a domain in `ℂ` for a linear Cauchy–Riemann equation, or `V` itself for an
almost complex structure in coordinates. For a base point `z₀` and a real-linear automorphism `Φ₁`
of `V`, consider the frame `Φ(z) = ½(1 - J(z) J(z₀)) Φ₁`. It is an affine function of `J`, so as
regular as `J`. If `J(z₀)² = -1`, it equals `Φ₁` at `z₀`, so it is invertible near `z₀` when `J` is
continuous at `z₀` and `V` is complete.

If `V` is a complex normed space and `J(z₀) Φ₁ = Φ₁ i`, then `J(z₀)² = -1`, and the frame satisfies
`J(z) Φ(z) = Φ(z) i` wherever `J(z)² = -1`, since
`J(z)(1 - J(z) J(z₀)) = J(z) + J(z₀) = (1 - J(z) J(z₀)) J(z₀)`.

## Main declarations

* `TauCeti.standardFrame`: the frame `½(1 - J(z) J(z₀)) Φ₁`.
* `TauCeti.comp_standardFrame`: `J(z) Φ(z) = Φ(z) i`.
* `TauCeti.standardFrame_self`: the frame is `Φ₁` at `z₀`.
* `ContinuousAt.eventually_isUnit_standardFrame`, `ContinuousAt.exists_ball_isUnit_standardFrame`:
  the frame is invertible near `z₀`.
* `ContinuousWithinAt.standardFrame`, `ContDiffWithinAt.standardFrame`, with their versions at a
  point and on a set: the frame is continuous, respectively `Cⁿ`, with `J`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 2.3 (Theorem 2.3.5).
-/

public noncomputable section

open Complex ContinuousLinearMap Filter Metric Set
open scoped Topology

namespace TauCeti

section Real

variable {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The frame `Φ(z) = ½(1 - J(z) J(z₀)) Φ₁`, for a field `J` of real-linear maps, a base point
`z₀` and a real-linear automorphism `Φ₁`. On a complex space it is intended with
`J(z₀) Φ₁ = Φ₁ i`; then `J(z) Φ(z) = Φ(z) i` where `J(z)² = -1` (`TauCeti.comp_standardFrame`). It
equals `Φ₁` at `z₀` if `J(z₀)² = -1`, and it is an affine function of `J(z)`, so as regular as
`J`. -/
def standardFrame (J : X → V →L[ℝ] V) (z₀ : X) (Φ₁ : V ≃L[ℝ] V) (z : X) : V →L[ℝ] V :=
  ((2 : ℝ)⁻¹ • (1 - J z ∘L J z₀)) ∘L (Φ₁ : V →L[ℝ] V)

variable {J : X → V →L[ℝ] V} {z₀ z : X} {Φ₁ : V ≃L[ℝ] V}

/-- `Φ(z) v = ½(Φ₁ v - J(z) J(z₀) Φ₁ v)`. -/
theorem standardFrame_apply (v : V) :
    standardFrame J z₀ Φ₁ z v = (2 : ℝ)⁻¹ • (Φ₁ v - J z (J z₀ (Φ₁ v))) := by
  simp [standardFrame]

/-- The standard frame equals `Φ₁` at the base point. -/
theorem standardFrame_self (h₀ : J z₀ ∘L J z₀ = -ContinuousLinearMap.id ℝ V) :
    standardFrame J z₀ Φ₁ z₀ = Φ₁ := by
  have h₀' (v : V) : J z₀ (J z₀ v) = -v := congr($h₀ v)
  ext v
  rw [standardFrame_apply, h₀', sub_neg_eq_add, ← two_smul ℝ, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul, ContinuousLinearEquiv.coe_coe]

/-- The standard frame is invertible at the base point. -/
theorem isUnit_standardFrame_self (h₀ : J z₀ ∘L J z₀ = -ContinuousLinearMap.id ℝ V) :
    IsUnit (standardFrame J z₀ Φ₁ z₀) := by
  rw [standardFrame_self h₀]
  exact Φ₁.toUnit.isUnit

end Real

/-- **The intertwining identity** `J(z) Φ(z) = Φ(z) i` in a complex space, wherever `J(z)² = -1`,
given `J(z₀) Φ₁ = Φ₁ i`. Both sides are `½(J(z) + J(z₀)) Φ₁`, as `J(z₀)² = Φ₁ i² Φ₁⁻¹ = -1`. -/
theorem comp_standardFrame {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {J : X → V →L[ℝ] V} {z₀ z : X} {Φ₁ : V ≃L[ℝ] V}
    (hz : J z ∘L J z = -ContinuousLinearMap.id ℝ V)
    (hΦ₁ : J z₀ ∘L (Φ₁ : V →L[ℝ] V) = (Φ₁ : V →L[ℝ] V) ∘L (I • ContinuousLinearMap.id ℝ V)) :
    J z ∘L standardFrame J z₀ Φ₁ z =
      standardFrame J z₀ Φ₁ z ∘L (I • ContinuousLinearMap.id ℝ V) := by
  have hz' (v : V) : J z (J z v) = -v := congr($hz v)
  have hΦ₁' (v : V) : Φ₁ (I • v) = J z₀ (Φ₁ v) := (congr($hΦ₁ v)).symm
  have h₀ (v : V) : J z₀ (J z₀ (Φ₁ v)) = -Φ₁ v := by
    rw [← hΦ₁', ← hΦ₁', smul_smul, I_mul_I, neg_one_smul, map_neg]
  ext v
  simp only [comp_apply, standardFrame_apply, smul_apply, id_apply, hΦ₁', map_smul, map_sub, hz',
    h₀, map_neg, sub_neg_eq_add, add_comm]

end TauCeti

/-! ### Regularity of the standard frame -/

section Regularity

open TauCeti

variable {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : X → V →L[ℝ] V} {z₀ z : X}
  {Φ₁ : V ≃L[ℝ] V} {U : Set X}

/-- The standard frame is continuous within a set at the points where `J` is. -/
theorem ContinuousWithinAt.standardFrame [TopologicalSpace X] (hJ : ContinuousWithinAt J U z) :
    ContinuousWithinAt (TauCeti.standardFrame J z₀ Φ₁) U z :=
  ((continuousWithinAt_const.sub (hJ.clm_comp continuousWithinAt_const)).const_smul
    ((2 : ℝ)⁻¹)).clm_comp (continuousWithinAt_const (b := (Φ₁ : V →L[ℝ] V)))

/-- The standard frame is continuous at the points where `J` is. -/
theorem ContinuousAt.standardFrame [TopologicalSpace X] (hJ : ContinuousAt J z) :
    ContinuousAt (TauCeti.standardFrame J z₀ Φ₁) z :=
  (continuousWithinAt_univ _ _).1 hJ.continuousWithinAt.standardFrame

/-- The standard frame is continuous on the sets where `J` is. -/
theorem ContinuousOn.standardFrame [TopologicalSpace X] (hJ : ContinuousOn J U) :
    ContinuousOn (TauCeti.standardFrame J z₀ Φ₁) U :=
  fun z hz ↦ (hJ z hz).standardFrame

section ContDiff

variable [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}

/-- The standard frame is `Cⁿ` within a set at the points where `J` is, being an affine function
of `J`. -/
theorem ContDiffWithinAt.standardFrame (hJ : ContDiffWithinAt ℝ n J U z) :
    ContDiffWithinAt ℝ n (TauCeti.standardFrame J z₀ Φ₁) U z :=
  ((contDiffWithinAt_const.sub (hJ.clm_comp contDiffWithinAt_const)).const_smul
    ((2 : ℝ)⁻¹)).clm_comp contDiffWithinAt_const

/-- The standard frame is `Cⁿ` at the points where `J` is. -/
theorem ContDiffAt.standardFrame (hJ : ContDiffAt ℝ n J z) :
    ContDiffAt ℝ n (TauCeti.standardFrame J z₀ Φ₁) z :=
  contDiffWithinAt_univ.1 hJ.contDiffWithinAt.standardFrame

/-- The standard frame is `Cⁿ` on the sets where `J` is. -/
theorem ContDiffOn.standardFrame (hJ : ContDiffOn ℝ n J U) :
    ContDiffOn ℝ n (TauCeti.standardFrame J z₀ Φ₁) U :=
  fun z hz ↦ (hJ z hz).standardFrame

end ContDiff

/-- **Invertibility near the base point.** For `J` continuous at `z₀` with `J(z₀)² = -1`, the
standard frame is invertible near `z₀`. -/
theorem ContinuousAt.eventually_isUnit_standardFrame [CompleteSpace V] [TopologicalSpace X]
    (hJ : ContinuousAt J z₀) (h₀ : J z₀ ∘L J z₀ = -ContinuousLinearMap.id ℝ V) :
    ∀ᶠ z in 𝓝 z₀, IsUnit (TauCeti.standardFrame J z₀ Φ₁ z) :=
  hJ.standardFrame.eventually (Units.isOpen.mem_nhds (isUnit_standardFrame_self h₀))

/-- **Invertibility on a ball.** For `J` continuous at `z₀` with `J(z₀)² = -1`, the standard frame
is invertible on a ball about `z₀` inside a given neighbourhood `Ω` of `z₀`. -/
theorem ContinuousAt.exists_ball_isUnit_standardFrame [CompleteSpace V] [PseudoMetricSpace X]
    (hJ : ContinuousAt J z₀) (h₀ : J z₀ ∘L J z₀ = -ContinuousLinearMap.id ℝ V) {Ω : Set X}
    (hΩ : Ω ∈ 𝓝 z₀) :
    ∃ r > 0, ball z₀ r ⊆ Ω ∧ ∀ z ∈ ball z₀ r, IsUnit (TauCeti.standardFrame J z₀ Φ₁ z) := by
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1
    (inter_mem (hJ.eventually_isUnit_standardFrame h₀) hΩ)
  exact ⟨r, hr, fun z hz ↦ (hrs hz).2, fun z hz ↦ (hrs hz).1⟩

end Regularity
