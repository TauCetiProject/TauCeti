/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
public import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# The Cauchy–Riemann linearization in manifold charts and the Nijenhuis tensor

Let `f : M → X` be pseudoholomorphic at `x` for smooth almost complex structures `j` and `J`, with
coordinate expression `u` in the charts at `x` and at `f x`, and let `J'` be `J` read in the chart
at `f x`. For a vector field `ξ` along `u` differentiable at the chart centre, the Cauchy–Riemann
linearization of `u` in the direction `z ↦ J' (u z) (ξ z)` is, at the chart centre,
`J (L ξ) + N_J (df v, ξ c)`, where `L ξ` is the linearization in the direction `ξ` and `N_J` the
Nijenhuis tensor of `J` at `f x`
(`TauCeti.IsPseudoholomorphicAt.cauchyRiemannLinearization_writtenInExtChartAt_clm_apply`). This is
the coordinate identity `TauCeti.cauchyRiemannLinearization_clm_apply` combined with the Nijenhuis
tensor read in the chart
(`TauCeti.SmoothAlmostComplexStructure.nijenhuis_apply_eq_fderivWithin_inChart`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 (the linearized operator, its complex antilinear part and the Nijenhuis tensor).
-/

public section

open Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E V H H' M X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ V H'} [I.Boundaryless] [I'.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {j : SmoothAlmostComplexStructure I M} {J : SmoothAlmostComplexStructure I' X} {f : M → X}

omit [FiniteDimensional ℝ V] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The structure `J` read in the chart at `f x` is differentiable at the coordinate expression of
`f` at the centre of the chart at `x`. -/
theorem SmoothAlmostComplexStructure.differentiableAt_inChart_writtenInExtChartAt
    (J : SmoothAlmostComplexStructure I' X) (f : M → X) (x : M) :
    DifferentiableAt ℝ (J.inChart (f x)) (writtenInExtChartAt I I' x f (extChartAt I x x)) := by
  rw [writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)]
  exact (J.contDiffAt_inChart (f x) (mem_extChartAt_target (f x))).differentiableAt (by simp)

/-- **The linearization in a chart on `J ξ`.** Let `f` be pseudoholomorphic at `x`, with
coordinate expression `u` in the charts at `x` and at `f x`, let `J'` be `J` read in the chart at
`f x`, and `ξ` a vector field along `u` differentiable at the chart centre `c`. Then the
Cauchy–Riemann linearization of `u` in the direction `z ↦ J' (u z) (ξ z)` is, at `c`,
`J (L ξ) + N_J (df v, ξ c)`, where `L ξ` is the linearization in the direction `ξ` and `N_J` the
Nijenhuis tensor of `J` at `f x`. -/
theorem IsPseudoholomorphicAt.cauchyRiemannLinearization_writtenInExtChartAt_clm_apply {x : M}
    (hfx : IsPseudoholomorphicAt j J f x) {ξ : E → V}
    (hξ : DifferentiableAt ℝ ξ (extChartAt I x x)) (v : E) :
    cauchyRiemannLinearization (j.inChart x (extChartAt I x x)) (J.inChart (f x))
        (writtenInExtChartAt I I' x f) (fun z ↦ J.inChart (f x) (writtenInExtChartAt I I' x f z)
          (ξ z)) (extChartAt I x x) v =
      J (f x) (cauchyRiemannLinearization (j.inChart x (extChartAt I x x)) (J.inChart (f x))
        (writtenInExtChartAt I I' x f) ξ (extChartAt I x x) v) +
        J.nijenhuis (f x) (mfderiv I I' f x v) (ξ (extChartAt I x x)) := by
  have hfxd : MDifferentiableAt I I' f x := hfx.mdifferentiableAt
  rw [cauchyRiemannLinearization_clm_apply hfxd.differentiableAt_writtenInExtChartAt hξ
    (J.differentiableAt_inChart_writtenInExtChartAt f x)
    hfx.cauchyRiemannOperator_writtenInExtChartAt_eq_zero v, hfxd.fderiv_writtenInExtChartAt,
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x), J.inChart_extChartAt_self]
  set A := fderiv ℝ (J.inChart (f x)) (extChartAt I' (f x) (f x))
  -- Read `J (f x)` and the Nijenhuis tensor on the model space `V = TangentSpace I' (f x)`.
  set J₀ : V →L[ℝ] V := J.toEndomorphism (f x)
  let NK : V →L[ℝ] V →L[ℝ] V := J.nijenhuis (f x)
  -- `A d` anticommutes with `J (f x)`, since `J'² = -1` near the chart point.
  have hA (d w : V) : A d (J₀ w) = -J₀ (A d w) := by
    have h := J.fderivWithin_inChart_apply_apply (f x) d w
    rw [I'.range_eq_univ, fderivWithin_univ, J.inChart_extChartAt_self] at h
    exact h
  have hN (a b : V) : NK a b = A (J₀ a) b + A a (J₀ b) - A (J₀ b) a - A b (J₀ a) := by
    have h := J.nijenhuis_apply_eq_fderivWithin_inChart (f x) a b
    rw [I'.range_eq_univ, fderivWithin_univ] at h
    exact h
  have key (w a b : V) : J₀ w + (A (J₀ a) b - A (J₀ b) a + J₀ (A b a) - J₀ (A a b)) =
      J₀ w + NK a b := by
    rw [hN, hA, hA]
    abel
  exact key _ _ _

end TauCeti
