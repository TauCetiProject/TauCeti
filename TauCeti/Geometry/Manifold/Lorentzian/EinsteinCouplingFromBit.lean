/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!

# Einstein coupling from the horizon bit

Defines the Einstein gravitational coupling `8π ℓ²`, proves the common bit-area scale
identity `2π a² = 8π ℓ² log 2 ↔ a² = 4 ℓ² log 2`, and packages the `SoftCouplingClosure`
closing interface.

## Main results

* `TauCeti.Manifold.einsteinCoupling`: `8π ℓ²`.
* `TauCeti.Manifold.common_bit_scale_iff`: `2π a² = 8π ℓ² log 2 ↔ a² = 4 ℓ² log 2`.
* `TauCeti.Manifold.einsteinCoupling_pos`: positivity for `0 < ℓ`.
* `TauCeti.Manifold.einsteinCoupling_mul_log_two`: `8π ℓ² log 2 = 2π a²`.
* `TauCeti.Manifold.SoftCouplingClosure`: soft-coupling closure interface.
* `TauCeti.Manifold.tightBindingAlphaModel_closing`: constructor for `SoftCouplingClosure`.

## References

* T. Jacobson, *Thermodynamics of Spacetime: The Einstein Equation of State*,
  Phys. Rev. Lett. 75, 1260–1263 (1995), DOI `10.1103/PhysRevLett.75.1260`,
  <https://arxiv.org/abs/gr-qc/9504004> (Abstract, p. 1; Eq. (1), p. 4).
-/

@[expose] public section

open Real

namespace TauCeti.Manifold

/-! ## Einstein coupling and bit-area scale -/

/-- Einstein gravitational coupling `8π ℓ²` emerging from Clausius with Planck length `ℓ`. -/
noncomputable def einsteinCoupling (ℓ : ℝ) : ℝ := 8 * Real.pi * ℓ ^ 2

/-- Bit-area scale identity: `2π a² = 8π ℓ² log 2 ↔ a² = 4 ℓ² log 2`. -/
lemma common_bit_scale_iff (a ℓ : ℝ) :
    2 * Real.pi * a ^ 2 = einsteinCoupling ℓ * log 2 ↔ a ^ 2 = 4 * ℓ ^ 2 * log 2 := by
  unfold einsteinCoupling
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  constructor
  · intro h; nlinarith
  · intro h; rw [h]; ring

/-- Positivity of `einsteinCoupling ℓ` for `0 < ℓ`. -/
lemma einsteinCoupling_pos {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < einsteinCoupling ℓ := by
  unfold einsteinCoupling
  have := Real.pi_pos
  positivity

/-- Exact ratio between `einsteinCoupling ℓ` and the single-bit lattice area `2π a²`
under `a² = 4 ℓ² log 2`: `einsteinCoupling ℓ * log 2 = 2π a²`. -/
lemma einsteinCoupling_mul_log_two {a ℓ : ℝ} (ha : a ^ 2 = 4 * ℓ ^ 2 * log 2) :
    einsteinCoupling ℓ * log 2 = 2 * Real.pi * a ^ 2 :=
  ((common_bit_scale_iff a ℓ).mpr ha).symm

/-- Soft-coupling closing plug: bundles positivity of the total lattice gap, positivity
of the boundary-bit cosmological constant, positivity of the Einstein coupling `8π ℓ²`,
the common bit-area scale, and the soft-coupling window `α ∈ (0, 1)`. -/
structure SoftCouplingClosure (gap lam ℓ a α : ℝ) : Prop where
  gap_pos : 0 < gap
  lam_pos : 0 < lam
  einstein_pos : 0 < einsteinCoupling ℓ
  bit_scale : einsteinCoupling ℓ * log 2 = 2 * Real.pi * a ^ 2
  alpha_pos : 0 < α
  alpha_lt_one : α < 1

/-- Construct the soft-coupling closing plug from verified supplier hypotheses. -/
lemma tightBindingAlphaModel_closing {gap lam ℓ a α : ℝ}
    (hgap : 0 < gap) (hlam : 0 < lam) (hℓ : 0 < ℓ)
    (hscale : a ^ 2 = 4 * ℓ ^ 2 * log 2)
    (hα0 : 0 < α) (hα1 : α < 1) :
    SoftCouplingClosure gap lam ℓ a α where
  gap_pos := hgap
  lam_pos := hlam
  einstein_pos := einsteinCoupling_pos hℓ
  bit_scale := einsteinCoupling_mul_log_two hscale
  alpha_pos := hα0
  alpha_lt_one := hα1

end TauCeti.Manifold
