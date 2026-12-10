/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitalMajorant

/-!
# Decay majorants

Let `G` be a monoid with a measure `μq`, standing for the measure of a quotient `S \ G` computed on
`G`, where a group `S` acts on `G` by left multiplication through `j : S →* G`. Let `w : G → [0, ∞]`
be a weight, such as a power of a length function on `S \ G`, and let `W t` (`t : ι`) be a family
of functions on `G`. A *decay majorant* of the family with bound `C` is a measurable left
`S`-invariant function `A : G → [0, ∞]` that dominates every `w * ‖W t‖`, is bounded by a finite
number `a`, and has `a * ∫ A ≤ C` (`TauCeti.IsDecayMajorant`).

A decay majorant controls the weighted `L²` norm: `∫ (w * ‖W t‖)² ≤ a * ∫ A ≤ C`
(`TauCeti.IsDecayMajorant.lintegral_sq_le`), and where `1 ≤ w` it bounds `‖W t‖` by `a`
(`TauCeti.IsDecayMajorant.enorm_le`). An orbital bound for a single function, normalised to a
prescribed energy, gives a decay majorant of the normalised function
(`TauCeti.exists_smul_isDecayMajorant_of_orbital`).

## Main definitions

* `TauCeti.IsDecayMajorant j μq w C W A a`: `A ≤ a` is a decay majorant of the family `W` for the
  weight `w`, with `a * ∫ A ≤ C`.

## Main results

* `TauCeti.IsDecayMajorant.lintegral_sq_le`: the weighted `L²` bound.
* `TauCeti.IsDecayMajorant.enorm_le`: the pointwise bound where the weight is at least one.
* `TauCeti.exists_smul_isDecayMajorant_of_orbital`: decay majorants from orbital bounds.

## References

* For a cut pair `(W, W♭)` of Bessel functions on `G₁`, with `μq` the measure of `𝖴 \ G₁`, the
  weight `ℓ_b ^ (3 r³ f)` and the bound `b ^ (400 r²) · #I`, this is `New.IsDecayMajorant` in
  [lsernau/grh-lean, `New/Spanning/Bessel/Basic.lean`][short-proof], with `S` the Bessel subgroup.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/Basic.lean
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {G S ι E : Type*} [Monoid G] [Group S] [MeasurableSpace G] [ENorm E]

/-- `A` is a *decay majorant* of the family `W` for the weight `w`, with bound `C`: it is
measurable and invariant under left multiplication by `j s`, it dominates `w * ‖W t‖` for every
`t`, it is bounded by a finite number `a`, and `a * ∫ A ∂μq ≤ C`. -/
structure IsDecayMajorant (j : S →* G) (μq : Measure G) (w : G → ℝ≥0∞) (C : ℝ≥0∞)
    (W : ι → G → E) (A : G → ℝ≥0∞) (a : ℝ≥0∞) : Prop where
  /-- The majorant is measurable. -/
  measurable : Measurable A
  /-- The majorant is invariant under left multiplication by `S`. -/
  apply_mul_left (s : S) (y : G) : A (j s * y) = A y
  /-- The majorant dominates every weighted function of the family. -/
  mul_enorm_le (t : ι) (y : G) : w y * ‖W t y‖ₑ ≤ A y
  /-- The majorant is bounded by `a`. -/
  le_bound (y : G) : A y ≤ a
  /-- The bound is finite. -/
  bound_ne_top : a ≠ ∞
  /-- The bound times the integral of the majorant is at most `C`. -/
  bound_mul_lintegral_le : a * ∫⁻ y, A y ∂μq ≤ C

namespace IsDecayMajorant

variable {j : S →* G} {μq : Measure G} {w : G → ℝ≥0∞} {C : ℝ≥0∞} {W : ι → G → E}
  {A : G → ℝ≥0∞} {a : ℝ≥0∞}

/-- A decay majorant for a bound `C` is one for every larger bound. -/
theorem mono_bound (h : IsDecayMajorant j μq w C W A a) {C' : ℝ≥0∞} (hC : C ≤ C') :
    IsDecayMajorant j μq w C' W A a :=
  { h with bound_mul_lintegral_le := h.bound_mul_lintegral_le.trans hC }

/-- A decay majorant for a weight is one for every smaller weight. -/
theorem mono_weight (h : IsDecayMajorant j μq w C W A a) {w' : G → ℝ≥0∞} (hw : w' ≤ w) :
    IsDecayMajorant j μq w' C W A a :=
  { h with mul_enorm_le := fun t y ↦ le_trans (by gcongr; exact hw y) (h.mul_enorm_le t y) }

/-- Where the weight is at least one, every function of the family is bounded by `a`. -/
theorem enorm_le (h : IsDecayMajorant j μq w C W A a) (t : ι) {y : G} (hy : 1 ≤ w y) :
    ‖W t y‖ₑ ≤ a :=
  calc ‖W t y‖ₑ = 1 * ‖W t y‖ₑ := (one_mul _).symm
    _ ≤ w y * ‖W t y‖ₑ := by gcongr
    _ ≤ a := (h.mul_enorm_le t y).trans (h.le_bound y)

/-- **The weighted `L²` bound.** The squared weighted functions of the family have integral at
most `C`, since `(w * ‖W t‖)² ≤ A * A ≤ a * A`. -/
theorem lintegral_sq_le (h : IsDecayMajorant j μq w C W A a) (t : ι) :
    ∫⁻ y, (w y * ‖W t y‖ₑ) ^ 2 ∂μq ≤ C :=
  calc ∫⁻ y, (w y * ‖W t y‖ₑ) ^ 2 ∂μq ≤ ∫⁻ y, a * A y ∂μq := lintegral_mono fun y ↦ by
        rw [sq]
        exact mul_le_mul' ((h.mul_enorm_le t y).trans (h.le_bound y)) (h.mul_enorm_le t y)
    _ = a * ∫⁻ y, A y ∂μq := lintegral_const_mul a h.measurable
    _ ≤ C := h.bound_mul_lintegral_le

end IsDecayMajorant

/-- **Decay majorants from orbital bounds.** Suppose orbit multiplication unfolds `μq × ν` to `μ`,
and a weighted function `W` of finite nonzero energy is bounded by orbital integrals of a
measurable kernel `φ ≥ 0`, each at most `B` times the energy of `W`. Then for every `N` some
multiple `c • W` has energy `N` and a decay majorant with bound `B * N * ∫ φ ∂μ`. -/
theorem exists_smul_isDecayMajorant_of_orbital {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace S] [MeasurableMul S] {μq μ : Measure G} {ν : Measure S}
    [SFinite ν] [ν.IsMulRightInvariant] {j : S →* G}
    (hunfold : MeasurePreserving (fun p : G × S ↦ j p.2 * p.1) (μq.prod ν) μ)
    {φ : G → ℝ≥0∞} (hφ : Measurable φ) {W : G → E} {w : G → ℝ≥0∞} {B : ℝ≥0} (N : ℝ≥0)
    (hzero : (∫⁻ y, ‖W y‖ₑ ^ 2 ∂μq) ≠ 0) (hfinite : (∫⁻ y, ‖W y‖ₑ ^ 2 ∂μq) ≠ ∞)
    (hdecay : ∀ y, w y * ‖W y‖ₑ ≤ ∫⁻ s, φ (j s * y) ∂ν)
    (hbound : ∀ y, (∫⁻ s, φ (j s * y) ∂ν) ≤ B * ∫⁻ z, ‖W z‖ₑ ^ 2 ∂μq) :
    ∃ (c : ℝ) (A : G → ℝ≥0∞) (a : ℝ≥0∞), (∫⁻ y, ‖c • W y‖ₑ ^ 2 ∂μq) = N ∧
      IsDecayMajorant j μq w (B * N * ∫⁻ g, φ g ∂μ) (fun _ : Unit ↦ fun y ↦ c • W y) A a := by
  obtain ⟨c, A, a, hN, hA, hinv, hdom, hle, ha, hint⟩ :=
    hunfold.exists_smul_lintegral_orbital_majorant hφ N hzero hfinite hdecay hbound
  exact ⟨c, A, a, hN, hA, hinv, fun _ ↦ hdom, hle, ha, hint⟩

end TauCeti
