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

Let `V` be a complex normed space and `J : X → V →L[ℝ] V` a field of real-linear maps with
`J² = -1`, over any parameter space `X`: a domain in `ℂ` for a linear Cauchy–Riemann equation, or
`V` itself for an almost complex structure in coordinates. Given a real-linear automorphism `Φ₁`
with `J(z₀) Φ₁ = Φ₁ i`, the frame `Φ(z) = ½(1 - J(z) J(z₀)) Φ₁` satisfies `J(z) Φ(z) = Φ(z) i`
wherever `J(z)² = -1`, since `J(z)(1 - J(z) J(z₀)) = J(z) + J(z₀) = (1 - J(z) J(z₀)) J(z₀)`. It
equals `Φ₁` at `z₀`, so it is invertible near `z₀` when `J` is continuous and `V` is complete, and
it is an affine function of `J`, so as regular as `J`.

## Main declarations

* `TauCeti.standardFrame`: the frame `½(1 - J(z) J(z₀)) Φ₁`.
* `TauCeti.comp_standardFrame`: `J(z) Φ(z) = Φ(z) i`.
* `TauCeti.standardFrame_self`, `TauCeti.exists_ball_isUnit_standardFrame`: the frame is `Φ₁` at
  `z₀`, and invertible near `z₀`.
* `TauCeti.continuousOn_standardFrame`, `TauCeti.contDiffOn_standardFrame`,
  `TauCeti.contDiffAt_standardFrame`: the frame is continuous, respectively `Cⁿ`, with `J`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 2.3 (Theorem 2.3.5).
-/

public noncomputable section

open Complex ContinuousLinearMap Filter Metric Set

namespace TauCeti

variable {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-! ### The standard frame -/

/-- The frame `Φ(z) = ½(1 - J(z) J(z₀)) Φ₁`, for a field `J` of real-linear maps, a base point
`z₀` and a real-linear automorphism `Φ₁`, intended with `J(z₀) Φ₁ = Φ₁ i`. Where `J(z)² = -1` it
satisfies `J(z) Φ(z) = Φ(z) i` (`TauCeti.comp_standardFrame`); it equals `Φ₁` at `z₀`; and it is
an affine function of `J(z)`, so as regular as `J`. -/
def standardFrame (J : X → V →L[ℝ] V) (z₀ : X) (Φ₁ : V ≃L[ℝ] V) (z : X) : V →L[ℝ] V :=
  ((2 : ℝ)⁻¹ • (1 - J z ∘L J z₀)) ∘L (Φ₁ : V →L[ℝ] V)

variable {J : X → V →L[ℝ] V} {z₀ z : X} {Φ₁ : V ≃L[ℝ] V}

/-- `Φ(z) v = ½(Φ₁ v - J(z) J(z₀) Φ₁ v)`. -/
theorem standardFrame_apply (v : V) :
    standardFrame J z₀ Φ₁ z v = (2 : ℝ)⁻¹ • (Φ₁ v - J z (J z₀ (Φ₁ v))) := by
  simp [standardFrame]

/-- **The intertwining identity** `J(z) Φ(z) = Φ(z) i`, wherever `J(z)² = -1`, given
`J(z₀)² = -1` and `J(z₀) Φ₁ = Φ₁ i`. Both sides are `½(J(z) + J(z₀)) Φ₁`. -/
theorem comp_standardFrame (hz : J z ∘L J z = -ContinuousLinearMap.id ℝ V)
    (h₀ : J z₀ ∘L J z₀ = -ContinuousLinearMap.id ℝ V)
    (hΦ₁ : J z₀ ∘L (Φ₁ : V →L[ℝ] V) = (Φ₁ : V →L[ℝ] V) ∘L (I • ContinuousLinearMap.id ℝ V)) :
    J z ∘L standardFrame J z₀ Φ₁ z =
      standardFrame J z₀ Φ₁ z ∘L (I • ContinuousLinearMap.id ℝ V) := by
  have hz' (v : V) : J z (J z v) = -v := congr($hz v)
  have h₀' (v : V) : J z₀ (J z₀ v) = -v := congr($h₀ v)
  have hΦ₁' (v : V) : Φ₁ (I • v) = J z₀ (Φ₁ v) := (congr($hΦ₁ v)).symm
  ext v
  simp only [comp_apply, standardFrame_apply, smul_apply, id_apply, hΦ₁', map_smul, map_sub, hz',
    h₀', map_neg, sub_neg_eq_add, add_comm]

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

/-- The standard frame is continuous where `J` is. -/
theorem continuousOn_standardFrame [TopologicalSpace X] {U : Set X} (hJ : ContinuousOn J U) :
    ContinuousOn (standardFrame J z₀ Φ₁) U :=
  ((continuousOn_const.sub (hJ.clm_comp continuousOn_const)).const_smul ((2 : ℝ)⁻¹)).clm_comp
    (continuousOn_const (c := (Φ₁ : V →L[ℝ] V)))

/-- The standard frame is `Cⁿ` where `J` is, being an affine function of `J`. -/
theorem contDiffOn_standardFrame [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}
    {U : Set X} (hJ : ContDiffOn ℝ n J U) :
    ContDiffOn ℝ n (standardFrame J z₀ Φ₁) U :=
  ((contDiffOn_const.sub (hJ.clm_comp contDiffOn_const)).const_smul ((2 : ℝ)⁻¹)).clm_comp
    contDiffOn_const

/-- The standard frame is `Cⁿ` at the points where `J` is. -/
theorem contDiffAt_standardFrame [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}
    (hJ : ContDiffAt ℝ n J z) : ContDiffAt ℝ n (standardFrame J z₀ Φ₁) z := by
  rw [← contDiffWithinAt_univ] at hJ ⊢
  exact ((contDiffWithinAt_const.sub (hJ.clm_comp contDiffWithinAt_const)).const_smul
    ((2 : ℝ)⁻¹)).clm_comp contDiffWithinAt_const

/-- **Invertibility near the base point.** For `J` continuous on an open set `Ω ∋ z₀` with
`J(z₀)² = -1`, the standard frame is invertible on a ball about `z₀` inside `Ω`. -/
theorem exists_ball_isUnit_standardFrame [CompleteSpace V] [PseudoMetricSpace X] {Ω : Set X}
    (hΩ : IsOpen Ω) (hz₀ : z₀ ∈ Ω) (hJ : ContinuousOn J Ω)
    (h₀ : J z₀ ∘L J z₀ = -ContinuousLinearMap.id ℝ V) :
    ∃ r > 0, ball z₀ r ⊆ Ω ∧ ∀ z ∈ ball z₀ r, IsUnit (standardFrame J z₀ Φ₁ z) := by
  have hc : ContinuousAt (standardFrame J z₀ Φ₁) z₀ :=
    (continuousOn_standardFrame hJ).continuousAt (hΩ.mem_nhds hz₀)
  have hu := hc.preimage_mem_nhds (Units.isOpen.mem_nhds (isUnit_standardFrame_self h₀))
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (inter_mem hu (hΩ.mem_nhds hz₀))
  exact ⟨r, hr, fun z hz => (hrs hz).2, fun z hz => (hrs hz).1⟩

end TauCeti
