/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Zeta
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Finite
public import TauCeti.MeasureTheory.Measure.HermitianPlace.NormFiber
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.HyperbolicBasis
import TauCeti.MeasureTheory.Measure.Haar.ResidueClass
import TauCeti.MeasureTheory.Measure.HermitianPlace.ClassDensity

/-!
# Masses of boxes on the spheres of the standard form at a finite place

At a finite place `A` with integers `O`, the norm fibre measures of `A^κ`
(`TauCeti.HermitianPlace.normFiberMeasure`) live on the spheres `x*x = δ⁻¹β`. This file bounds the
mass that they give to a box `{x | u x ∈ O^κ}`, for a unit `u`. The bound is the volume
`|u|^(-#κ)` of the box, times `|u|` for the one condition `x*x = δ⁻¹β`, times the ideal zeta sum
`ζ_O(m)`, for `2m + 1 ≤ #κ`. It is the same for all spheres. Together with the disintegration of
the Haar measure by these measures, it is the input at finite places for estimates of theta series.

## Main results

* `TauCeti.HermitianPlace.IsFinitePlace.normFiberMeasure_box_le`: the bound for the norm fibre
  measures.
* `TauCeti.HermitianPlace.IsFinitePlace.exists_kernel_isDisintegration_le`: some s-finite kernel
  disintegrates the Haar measure along `x ↦ x*x` and satisfies the bound.

## Attribution

Adapted from the riemann-hypothesis project
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0),
file `src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean`, declaration
`New.Floors.IntegralPlace.exists_kernel_isDisintegration_le`, which descends from grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). There the bound is
proved for `2m + 3 ≤ r` with a basis of hyperbolic pairs and the content index. Here it follows from
the bound for residue classes on the quadrics of a unimodular form, for `2m ≤ r`.
-/

public section

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal

namespace TauCeti.HermitianPlace

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] {P : HermitianPlace A} [ContinuousStar A] [T2Space A]
  [SecondCountableTopology A] [BorelSpace A] {O : Subring A} {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- **The mass of a box on a sphere.** At a finite place, let `ψ` be trivial on the traces
`x + star x`, let `#κ = r + 1 ≥ 2` and `2m ≤ r`. For a unit `u`, the norm fibre measure of every
skew `β` gives the box `{x | u x ∈ O^κ}` mass at most `ζ_O(m) |u|^(-r)`. -/
theorem IsFinitePlace.normFiberMeasure_box_le (h : P.IsFinitePlace O)
    (hψ : ∀ x, P.ψ (x + star x) = 1) {m r : ℕ} (h_card : Fintype.card κ = r + 1) (hr : 1 ≤ r)
    (hm : 2 * m ≤ r) (β : skewAdjoint A) (u : Aˣ) :
    P.normFiberMeasure κ β {x | ∀ i, u * x i ∈ O} ≤
      Module.submoduleZeta O O m * (distribHaarChar A u : ℝ≥0∞)⁻¹ ^ r := by
  obtain ⟨c, _, hc⟩ := h.exists_star_mul_self_eq_neg_one
  have h_box : {x : κ → A | ∀ i, u * x i ∈ O} = O.residueClass u⁻¹ 0 := by
    ext x
    simp [Subring.mem_residueClass]
  have h_pos : (distribHaarChar A u : ℝ≥0∞) ≠ 0 := by simpa using distribHaarChar_pos.ne'
  have h_mass := (P.isDisintegration_normFiberMeasure (κ := κ) (by omega)
    hc).measure_residueClass_le_submoduleZeta h hψ isHermitian_one (K := 1) (m := m)
      (fun i j ↦ by rw [Matrix.one_apply]; split_ifs <;> simp) (one_mul 1) (by omega) u⁻¹ 0 β
  rw [h_box]
  refine h_mass.trans_eq ?_
  rw [map_inv, ENNReal.coe_inv distribHaarChar_pos.ne', inv_inv, h_card, pow_succ',
    ENNReal.mul_inv_cancel_left h_pos ENNReal.coe_ne_top]

/-- **A disintegration with bounded masses of boxes.** At a finite place, let `ψ` be trivial on the
traces `x + star x`, let `#κ = r + 1 ≥ 2` and `2m ≤ r`. Some s-finite kernel `(l_β)` disintegrates
the Haar measure of `A^κ` along `x ↦ x*x`, and for every skew `β` and every unit `u` the measure
`l_β` gives the box `{x | u x ∈ O^κ}` mass at most `ζ_O(m) |u|^(-r)`. -/
theorem IsFinitePlace.exists_kernel_isDisintegration_le (h : P.IsFinitePlace O)
    (hψ : ∀ x, P.ψ (x + star x) = 1) {m r : ℕ} (h_card : Fintype.card κ = r + 1) (hr : 1 ≤ r)
    (hm : 2 * m ≤ r) :
    ∃ l : Kernel (skewAdjoint A) (κ → A), IsSFiniteKernel l ∧
      P.IsDisintegration (1 : Matrix κ κ A) volume l ∧
      ∀ (β : skewAdjoint A) (u : Aˣ), l β {x | ∀ i, u * x i ∈ O} ≤
        Module.submoduleZeta O O m * (distribHaarChar A u : ℝ≥0∞)⁻¹ ^ r := by
  obtain ⟨c, _, hc⟩ := h.exists_star_mul_self_eq_neg_one
  have hκ : 2 ≤ Fintype.card κ := by omega
  obtain ⟨F⟩ := nonempty_hyperbolicBasis_one hκ hc P.τ_add_star
  obtain ⟨l, hl_fin, hl⟩ := F.exists_kernel_isDisintegration_one P
  refine ⟨l, hl_fin, hl, fun β u ↦ ?_⟩
  rw [← hl.normFiberMeasure_eq]
  exact h.normFiberMeasure_box_le hψ h_card hr hm β u

end TauCeti.HermitianPlace
