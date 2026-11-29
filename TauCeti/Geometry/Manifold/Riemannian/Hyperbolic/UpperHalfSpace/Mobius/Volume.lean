/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Mobius.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Volume
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The hyperbolic volume of `ℍ³` and the Möbius action

On hyperbolic three-space `ℍ³ = UpperHalfSpace ℂ`, the measure `volume` is the Riemannian volume
of the hyperbolic metric `(|dw|² + dt²) / t²`. In the coordinates `(w, t)`, `w = x + y i`, it is

`dV = t⁻³ dx dy dt`,

and it is invariant under the Möbius action of `SL(2, ℂ)` and `PSL(2, ℂ)`, since that action is
by Riemannian isometries. This is the measure against which fundamental domains and covolumes of
Kleinian groups, the discrete subgroups of `PSL(2, ℂ)`, are computed, in the setting of Mathlib's
`MeasureTheory.IsFundamentalDomain` and `MeasureTheory.covolume`. The remaining hypotheses of that
setting are existing instances: `PSL(2, ℂ)` is second countable
(`Matrix.SpecialLinearGroup.instSecondCountableTopology` and
`QuotientGroup.instSecondCountableTopology`), `ℍ³` is proper, hence locally compact
(`TauCeti.UpperHalfSpace.instProperSpace`), and each `g • ·` is an isometry, hence continuous and
measurable (`IsIsometricSMul PSL(2, ℂ) (UpperHalfSpace ℂ)`).

## Main results

* `TauCeti.UpperHalfSpace.volume_eq_withDensity`: the volume of `ℍ³` is the pullback of
  Lebesgue measure of `ℂ × ℝ` with density `t⁻³`.
* `SMulInvariantMeasure SL(2, ℂ) (UpperHalfSpace ℂ) volume` and
  `SMulInvariantMeasure PSL(2, ℂ) (UpperHalfSpace ℂ) volume`: the Möbius action preserves volume.
* `TauCeti.UpperHalfSpace.volume_setOf_fst_mem_reProdIm_and_height_mem_Icc`: the box
  `[x₀, x₁] × [y₀, y₁] × [t₀, t₁]`, `0 < t₀ ≤ t₁`, has volume
  `(x₁ - x₀)(y₁ - y₀)(t₀⁻² - t₁⁻²) / 2`.
* `TauCeti.UpperHalfSpace.volume_setOf_fst_mem_reProdIm_and_le_height`: the cusp box
  `[x₀, x₁] × [y₀, y₁] × [t₀, ∞)`, `0 < t₀`, has volume `(x₁ - x₀)(y₁ - y₀) t₀⁻² / 2`; for the unit
  square above height `1` this is `1 / 2`.

## References

* J. Elstrodt, F. Grunewald, J. Mennicke, *Groups Acting on Hyperbolic Space*, Springer (1998),
  Chapter 1, §1 (the hyperbolic volume of `ℍ³` and its invariance under `PSL(2, ℂ)`).
* J. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 3rd ed., Springer GTM 149 (2019), §4.6
  (the hyperbolic volume element of the upper half-space model).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped MatrixGroups

namespace TauCeti.UpperHalfSpace

/-- **The volume form of hyperbolic three-space**: the volume of `ℍ³` is the pullback of Lebesgue
measure of `ℂ × ℝ` with density `t⁻³`. -/
theorem volume_eq_withDensity :
    (volume : Measure (UpperHalfSpace ℂ)) =
      (volume.comap coe).withDensity fun p ↦ ENNReal.ofReal (height p ^ 3)⁻¹ := by
  rw [volume_eq_riemannianVolume, riemannianVolume_eq_withDensity, Complex.finrank_real_complex]

/-- The Möbius action of `SL(2, ℂ)` on `ℍ³` preserves volume, since each matrix acts by a
Riemannian isometry. -/
instance : SMulInvariantMeasure SL(2, ℂ) (UpperHalfSpace ℂ) volume where
  measure_preimage_smul A s hs := by
    have h := (slToIsom A).measurePreserving_riemannianVolume
    rw [show ⇑(slToIsom A) = (A • ·) from funext (slToIsom_apply A),
      ← volume_eq_riemannianVolume] at h
    exact h.measure_preimage hs.nullMeasurableSet

/-- The Möbius action of `PSL(2, ℂ)` on `ℍ³` preserves volume, since each element acts by a
Riemannian isometry. -/
instance : SMulInvariantMeasure PSL(2, ℂ) (UpperHalfSpace ℂ) volume where
  measure_preimage_smul g s hs := by
    have h := (pslToIsom g).measurePreserving_riemannianVolume
    rw [show ⇑(pslToIsom g) = (g • ·) from funext (pslToIsom_apply g),
      ← volume_eq_riemannianVolume] at h
    exact h.measure_preimage hs.nullMeasurableSet

/-- **The volume of a box in `ℍ³`**: for `0 < t₀` and `0 < t₁`, the points `(x + y i, t)` with
`x ∈ [x₀, x₁]`, `y ∈ [y₀, y₁]` and `t ∈ [t₀, t₁]` have volume
`(x₁ - x₀)(y₁ - y₀)(t₀⁻² - t₁⁻²) / 2`, where a negative factor counts as `0`. -/
theorem volume_setOf_fst_mem_reProdIm_and_height_mem_Icc {x₀ x₁ y₀ y₁ t₀ t₁ : ℝ} (ht₀ : 0 < t₀)
    (ht₁ : 0 < t₁) :
    volume {p : UpperHalfSpace ℂ |
        (p : WithLp 2 (ℂ × ℝ)).fst ∈ Icc x₀ x₁ ×ℂ Icc y₀ y₁ ∧ height p ∈ Icc t₀ t₁} =
      ENNReal.ofReal (x₁ - x₀) * ENNReal.ofReal (y₁ - y₀) *
        ENNReal.ofReal (((t₀ ^ 2)⁻¹ - (t₁ ^ 2)⁻¹) / 2) := by
  rw [volume_eq_riemannianVolume, riemannianVolume_setOf_fst_mem_and_height_mem_Icc (by simp)
    (measurableSet_Icc.reProdIm measurableSet_Icc) ht₀ ht₁, Complex.volume_reProdIm,
    Real.volume_Icc, Real.volume_Icc, Complex.finrank_real_complex, Nat.cast_ofNat]

/-- **The volume of a cusp box in `ℍ³`**: for `0 < t₀`, the points `(x + y i, t)` with
`x ∈ [x₀, x₁]`, `y ∈ [y₀, y₁]` and `t₀ ≤ t` have volume `(x₁ - x₀)(y₁ - y₀) t₀⁻² / 2`. -/
theorem volume_setOf_fst_mem_reProdIm_and_le_height {x₀ x₁ y₀ y₁ t₀ : ℝ} (ht₀ : 0 < t₀) :
    volume {p : UpperHalfSpace ℂ |
        (p : WithLp 2 (ℂ × ℝ)).fst ∈ Icc x₀ x₁ ×ℂ Icc y₀ y₁ ∧ t₀ ≤ height p} =
      ENNReal.ofReal (x₁ - x₀) * ENNReal.ofReal (y₁ - y₀) * ENNReal.ofReal ((t₀ ^ 2)⁻¹ / 2) := by
  rw [volume_eq_riemannianVolume, riemannianVolume_setOf_fst_mem_and_le_height (by simp)
    (measurableSet_Icc.reProdIm measurableSet_Icc) ht₀, Complex.volume_reProdIm,
    Real.volume_Icc, Real.volume_Icc, Complex.finrank_real_complex, Nat.cast_ofNat]

end TauCeti.UpperHalfSpace
