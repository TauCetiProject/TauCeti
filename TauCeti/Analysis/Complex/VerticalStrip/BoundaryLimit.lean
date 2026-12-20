/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
public import TauCeti.Analysis.Complex.VerticalStrip.Basic
import TauCeti.Analysis.Complex.UpperLogContinuity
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
These traces allow the disc Poisson formula to recover strip boundary values.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Springer,
  1976, §4.3.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Lemma C.2.9, p. 544.
-/

public section

open Complex Complex.HadamardThreeLines Filter Metric Set Topology
open scoped ComplexConjugate Real Complex.UnitDisc

namespace UpperHalfPlane

/-- The principal logarithm of the inverse disc coordinate is continuous from
inside the disc away from the two points corresponding to the strip ends. -/
theorem continuousWithinAt_log_discCoordinateInv (z : ℍ) {w : ℂ}
    (hw₁ : w ≠ 1) (hw₀ : w ≠ (z : ℂ) / conj (z : ℂ)) :
    ContinuousWithinAt (fun v : ℂ ↦ log (((z : ℂ) - conj (z : ℂ) * v) / (1 - v)))
      (ball 0 1) w := by
  have hz : conj (z : ℂ) ≠ 0 := by
    simpa using z.ne_zero
  have hnum : (z : ℂ) - conj (z : ℂ) * w ≠ 0 := by
    intro h
    apply hw₀
    exact (eq_div_iff hz).2 (by simpa [mul_comm] using (sub_eq_zero.mp h).symm)
  have hc : ContinuousAt (fun v : ℂ ↦ ((z : ℂ) - conj (z : ℂ) * v) / (1 - v)) w := by
    fun_prop (disch := exact sub_ne_zero.mpr hw₁.symm)
  apply hc.continuousWithinAt.tendsto.clog_of_im_nonneg _
    (div_ne_zero hnum (sub_ne_zero.mpr hw₁.symm))
  refine eventually_nhdsWithin_of_forall fun v hv ↦ ?_
  let u : 𝔻 := Complex.UnitDisc.mk v (mem_ball_zero_iff.1 hv)
  simpa only [← coe_im, coe_discCoordinateHomeomorph_symm_apply, u, Complex.UnitDisc.coe_mk] using
    ((discCoordinateHomeomorph z).symm u).im_pos.le

/-- Approaching a nonexceptional point from inside the disc in the logarithmic
coordinate approaches its boundary value from inside the open vertical strip. -/
theorem tendsto_log_discCoordinateInv_div_pi_mul_I (z : ℍ) {w : ℂ}
    (hw₁ : w ≠ 1) (hw₀ : w ≠ (z : ℂ) / conj (z : ℂ)) :
    Tendsto (fun v : ℂ ↦ log (((z : ℂ) - conj (z : ℂ) * v) / (1 - v)) / (π * I))
      (𝓝[ball 0 1] w)
      (𝓝[Complex.HadamardThreeLines.verticalStrip 0 1]
        (log (((z : ℂ) - conj (z : ℂ) * w) / (1 - w)) / (π * I))) := by
  refine tendsto_nhdsWithin_iff.2 ⟨
    ((z.continuousWithinAt_log_discCoordinateInv hw₁ hw₀).div_const _).tendsto, ?_⟩
  refine eventually_nhdsWithin_of_forall fun v hv ↦ ?_
  let u : 𝔻 := Complex.UnitDisc.mk v (mem_ball_zero_iff.1 hv)
  have him : 0 < (((z : ℂ) - conj (z : ℂ) * v) / (1 - v)).im := by
    simpa only [← coe_im, coe_discCoordinateHomeomorph_symm_apply, u, Complex.UnitDisc.coe_mk] using
      ((discCoordinateHomeomorph z).symm u).im_pos
  have hlog := TauCeti.bijOn_log_upperHalfPlaneSet.mapsTo him
  rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]
  have hre (a : ℂ) : (a / ((π : ℂ) * I)).re = a.im / π := by
    simp [div_mul_eq_div_div, Complex.div_I, div_ofReal_im]
  rw [hre]
  exact ⟨div_pos hlog.1 Real.pi_pos, (div_lt_one Real.pi_pos).2 hlog.2⟩

/-- A continuous function on the closed strip has continuous pullback from
inside the disc at every point of the closed disc other than the two strip ends.
The target may be any topological space. -/
theorem continuousWithinAt_comp_log_discCoordinateInv_div_pi_mul_I
    (z : ℍ) {E : Type*} [TopologicalSpace E] {f : ℂ → E}
    (hf : ContinuousOn f (Complex.HadamardThreeLines.verticalClosedStrip 0 1))
    {w : ℂ} (hw : w ∈ closedBall 0 1)
    (hw₁ : w ≠ 1) (hw₀ : w ≠ (z : ℂ) / conj (z : ℂ)) :
    ContinuousWithinAt
      (fun v : ℂ ↦ f (log (((z : ℂ) - conj (z : ℂ) * v) / (1 - v)) / (π * I)))
      (ball 0 1) w := by
  have : NeBot (𝓝[ball (0 : ℂ) 1] w) := mem_closure_iff_nhdsWithin_neBot.1
    (by rwa [closure_ball (0 : ℂ) one_ne_zero])
  have ht := z.tendsto_log_discCoordinateInv_div_pi_mul_I hw₁ hw₀
  have hmem : log (((z : ℂ) - conj (z : ℂ) * w) / (1 - w)) / (π * I) ∈
      closure (Complex.HadamardThreeLines.verticalStrip 0 1) :=
    mem_closure_of_tendsto (ht.mono_right nhdsWithin_le_nhds)
      (ht.eventually_mem self_mem_nhdsWithin)
  rw [TauCeti.Complex.HadamardThreeLines.closure_verticalStrip zero_lt_one] at hmem
  exact (hf _ hmem).tendsto.comp (ht.mono_right (nhdsWithin_mono _
    (TauCeti.Complex.HadamardThreeLines.verticalStrip_subset_verticalClosedStrip 0 1)))

end UpperHalfPlane
