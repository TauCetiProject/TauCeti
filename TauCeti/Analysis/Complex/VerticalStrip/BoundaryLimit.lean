/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
public import TauCeti.Analysis.Complex.VerticalStrip.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Log

/-!
# Boundary limits of the logarithmic disc coordinate

For a pole `z` in the upper half-plane, the inverse disc coordinate is
`w ↦ (z - conj z * w) / (1 - w)`. Its principal logarithm, divided by `π i`, maps
the open disc into the vertical unit strip. At every boundary point except `1`
and `z / conj z` it converges from inside the disc to its boundary value.

This includes points mapped to the negative real axis: the logarithm is approached
from the upper half-plane, so its argument tends to `π`, rather than `-π`.
Continuous functions on the closed strip therefore have the expected boundary
traces after this change of coordinates, without limits at the two strip ends.
For bounded holomorphic functions, these traces allow the disc Poisson formula
to recover interior strip values from boundary data.

The inverse half-plane coordinate is that of
`UpperHalfPlane.discCoordinateHomeomorph`. The one-sided logarithm limit uses
`Filter.Tendsto.clog_of_im_nonneg`, and `TauCeti.bijOn_log_upperHalfPlaneSet`
gives the logarithm's open-strip image before rescaling.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Springer,
  1976, §4.3, pp. 93–94 (Poisson kernels), and §4.5, p. 99 (the centred conformal map
  and its two omitted points).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Lemma C.2.9, p. 544.
-/

public section

open Complex Complex.HadamardThreeLines Filter Metric Set Topology
open scoped ComplexConjugate Real Complex.UnitDisc

namespace UpperHalfPlane

/-- The rescaled logarithm of the inverse disc coordinate maps the open unit disc
into the open vertical strip. -/
theorem mapsTo_log_discCoordinateHomeomorph_symm_div_pi_mul_I (z : ℍ) :
    MapsTo (fun v : ℂ ↦ log (((z : ℂ) - conj (z : ℂ) * v) / (1 - v)) / (π * I))
      (ball 0 1) (Complex.HadamardThreeLines.verticalStrip 0 1) := by
  intro v hv
  have him := z.im_discCoordinateInv_pos
    (Complex.UnitDisc.mk v (mem_ball_zero_iff.1 hv))
  simp only [discCoordinateInv_apply, Complex.UnitDisc.coe_mk] at him
  have hlog := TauCeti.bijOn_log_upperHalfPlaneSet.mapsTo him
  rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]
  have hre (a : ℂ) : (a / ((π : ℂ) * I)).re = a.im / π := by
    simp [div_mul_eq_div_div, Complex.div_I, div_ofReal_im]
  rw [hre]
  exact ⟨div_pos hlog.1 Real.pi_pos, (div_lt_one Real.pi_pos).2 hlog.2⟩

/-- As the input tends to `w` within the open disc, the rescaled logarithmic
coordinate tends to its value at `w` within the open vertical strip. -/
theorem tendsto_log_discCoordinateHomeomorph_symm_div_pi_mul_I (z : ℍ) {w : ℂ}
    (hw₁ : w ≠ 1) (hw₀ : w ≠ (z : ℂ) / conj (z : ℂ)) :
    Tendsto (fun v : ℂ ↦ log (((z : ℂ) - conj (z : ℂ) * v) / (1 - v)) / (π * I))
      (𝓝[ball 0 1] w)
      (𝓝[Complex.HadamardThreeLines.verticalStrip 0 1]
        (log (((z : ℂ) - conj (z : ℂ) * w) / (1 - w)) / (π * I))) := by
  exact tendsto_nhdsWithin_iff.2 ⟨
    ((z.continuousWithinAt_log_discCoordinateHomeomorph_symm hw₁ hw₀).div_const _).tendsto,
    eventually_nhdsWithin_of_forall z.mapsTo_log_discCoordinateHomeomorph_symm_div_pi_mul_I⟩

/-- Continuity within the open strip at the limiting coordinate gives continuous
pullback from inside the disc away from the two strip ends.
The target may be any topological space. -/
theorem continuousWithinAt_comp_log_discCoordinateHomeomorph_symm_div_pi_mul_I
    (z : ℍ) {E : Type*} [TopologicalSpace E] {f : ℂ → E} {w : ℂ}
    (hf : ContinuousWithinAt f (Complex.HadamardThreeLines.verticalStrip 0 1)
      (log (((z : ℂ) - conj (z : ℂ) * w) / (1 - w)) / (π * I)))
    (hw₁ : w ≠ 1) (hw₀ : w ≠ (z : ℂ) / conj (z : ℂ)) :
    ContinuousWithinAt
      (fun v : ℂ ↦ f (log (((z : ℂ) - conj (z : ℂ) * v) / (1 - v)) / (π * I)))
      (ball 0 1) w := by
  exact hf.tendsto.comp (z.tendsto_log_discCoordinateHomeomorph_symm_div_pi_mul_I hw₁ hw₀)

end UpperHalfPlane
