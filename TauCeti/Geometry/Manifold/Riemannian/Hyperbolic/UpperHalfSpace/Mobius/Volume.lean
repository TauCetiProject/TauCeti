/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Mobius.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Volume
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry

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

* `SMulInvariantMeasure SL(2, ℂ) (UpperHalfSpace ℂ) volume` and
  `SMulInvariantMeasure PSL(2, ℂ) (UpperHalfSpace ℂ) volume`: the Möbius action preserves volume.

The density formula `TauCeti.UpperHalfSpace.volume_eq_withDensity` and the box volumes
`TauCeti.UpperHalfSpace.volume_setOf_fst_mem_reProdIm_and_height_mem_Icc` and
`TauCeti.UpperHalfSpace.volume_setOf_fst_mem_reProdIm_and_le_height` do not involve the action;
they are in `TauCeti/Geometry/Manifold/Riemannian/Hyperbolic/UpperHalfSpace/Volume.lean`.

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

/-- The Möbius action of `SL(2, ℂ)` on `ℍ³` preserves volume, since each matrix acts by a
Riemannian isometry. -/
instance : SMulInvariantMeasure SL(2, ℂ) (UpperHalfSpace ℂ) volume where
  measure_preimage_smul A s hs := by
    have h := (slToIsom A).measurePreserving_riemannianVolume
    have hA : ⇑(slToIsom A) = (A • ·) := funext (slToIsom_apply A)
    rw [hA, ← volume_eq_riemannianVolume] at h
    exact h.measure_preimage hs.nullMeasurableSet

/-- The Möbius action of `PSL(2, ℂ)` on `ℍ³` preserves volume, since each element acts by a
Riemannian isometry. -/
instance : SMulInvariantMeasure PSL(2, ℂ) (UpperHalfSpace ℂ) volume where
  measure_preimage_smul g s hs := by
    have h := (pslToIsom g).measurePreserving_riemannianVolume
    have hg : ⇑(pslToIsom g) = (g • ·) := funext (pslToIsom_apply g)
    rw [hg, ← volume_eq_riemannianVolume] at h
    exact h.measure_preimage hs.nullMeasurableSet

end TauCeti.UpperHalfSpace
