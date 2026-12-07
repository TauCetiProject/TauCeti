/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Restriction
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Transfer

/-!
# Reading sections of a PSS plane along its end lift

The linearized Floer operator of a PSS plane is realized on the Sobolev space `W^{1,2}(ℂ, V)` of
the metric that is Euclidean near the pole and cylindrical on the end
(`TauCeti.ConformalSobolev.H1 V univ ρ` for the cylindrical weight
`ρ = TauCeti.Floer.PSSPlane.cylindricalWeight`), and the operators of the Floer cylinders glued
to its end on `W^{1,2}(ℝ × S¹, V)` (`TauCeti.CylinderSobolev.H1`). The far-end transfer
(`TauCeti.Floer.PSSPlane.farEndTransfer`) moves sections of the cylinder to the plane. In the other
direction, a section `ξ` of the plane is read along the end lift
`φ(s, t) = exp (2π (s + i t))` (`TauCeti.Floer.PSSPlane.endLiftBandChart`) and cut off by a
cutoff `χ(s)` supported in `[0, ∞)`, through the restriction along a conformal band chart with a
cutoff (`TauCeti.ConformalBandChart.restrictH1`).

Unlike an end chart of the pair of pants, whose center is a puncture, the end lift sends
`s → -∞` to the pole `0` of the plane, which lies in the domain: a section of the plane read along
the end lift does not decay as `s → -∞`, and the weighted conformal scale `r √ρ` tends to `0`
there. The cutoff removes the part `s < 0`, which covers the open unit disc, and beyond the
height `0` the weighted conformal scale is at least `1`
(`TauCeti.Floer.PSSPlane.one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight`). So
`TauCeti.ConformalBandChart.restrictH1` applies with the constant `c = 1`. Its remaining hypotheses
are that the end lift is smooth (`TauCeti.Floer.PSSPlane.contDiff_endLiftBandChart_chart`) and
leaves every compact subset of the plane as `s → +∞`, since `|φ(s, t)| = exp (2π s)`
(`TauCeti.Floer.PSSPlane.exists_forall_le_fst_endLiftBandChart_chart_notMem`), so that far out on
the cylinder either the cutoff vanishes or the end lift misses a given compact set
(`TauCeti.Floer.PSSPlane.exists_forall_le_abs_eq_zero_or_endLiftBandChart_chart_notMem`).

The cutting operation of linear gluing at the end of a PSS plane reads sections in this way. An
element of the kernel of an operator glued from a plane operator and a cylinder operator along a
long neck is cut into a piece on the plane and the piece on the cylinder read along the end lift
and cut off by the slowly varying cutoff `TauCeti.slowCutoff R`, which vanishes below `R / 2`. The
cut is carried out for every band chart in
`TauCeti.ConformalBandChart.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le`, which
reads sections with `TauCeti.ConformalBandChart.restrictH1`, for a fixed slow cutoff vanishing near
the start of the band; the end lift of the plane is an instance of it in
`TauCeti.Floer.PSSPlane.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on linear gluing and the kernel of the glued operator through cutting.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
-/

public section

noncomputable section

open Set

namespace TauCeti.Floer.PSSPlane

/-- For a cutoff `χ` supported in `[0, ∞)`, far out on the cylinder either `χ(s)` vanishes or the
end lift misses a given compact subset of the plane: for `s < 0` the cutoff vanishes, and for `s`
large the end lift leaves every compact set. -/
theorem exists_forall_le_abs_eq_zero_or_endLiftBandChart_chart_notMem {χ : ℝ → ℝ}
    (hχ0 : tsupport χ ⊆ Ici 0) (K : Set (ℝ × ℝ)) (hK : IsCompact K) :
    ∃ N, ∀ ζ : ℝ × ℝ, N ≤ |ζ.1| → χ ζ.1 = 0 ∨ endLiftBandChart.chart ζ ∉ K := by
  obtain ⟨N, hN⟩ := exists_forall_le_fst_endLiftBandChart_chart_notMem K hK
  refine ⟨N, fun ζ hζ ↦ ?_⟩
  rcases le_or_gt 0 ζ.1 with h0 | h0
  · exact Or.inr (hN ζ (by rwa [abs_of_nonneg h0] at hζ))
  · exact Or.inl (image_eq_zero_of_notMem_tsupport fun h ↦ (not_le.2 h0) (hχ0 h))

end TauCeti.Floer.PSSPlane
