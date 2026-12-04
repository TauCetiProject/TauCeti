/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Jet
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv

/-!
# Chart derivatives of a function and of its differential

Let `f` be a vector-valued `C^n` map on a manifold `M`, `n ≥ 1`, and let `φ` be the extended chart
at a point `x`. Read in this chart, the one-form `d f` becomes its coordinate expression
`(d f).inChartAt x` (`TauCeti.RoughForm.inChartAt`), the pullback of `d f` along `φ⁻¹`, a map from
the chart target to the one-forms of the model space. It is the derivative of the coordinate
expression `f ∘ φ⁻¹` within the chart target
(`TauCeti.RoughForm.inChartAt_mextDeriv_ofFunction`). This file deduces that the coordinate
derivative of order `m + 1` of `f`, `ContMDiffMap.chartIteratedFDeriv`, has the norm of the
derivative of order `m` of the coordinate expression of `d f`
(`ContMDiffMap.norm_chartIteratedFDeriv_succ`).

So the compact chart `C^(k+1)` seminorms of `f` above order zero are the compact chart `C^k`
sizes of `d f`. This is the finite-chart derivative comparison by which a `C⁰` bound on a
primitive and a `C^k` bound on its differential bound the primitive in `C^(k+1)`, as for the
mean-zero primitives of exact one-forms in
`TauCeti.Geometry.Manifold.DeRham.MeanZeroPrimitive.Estimate`. As for the chart derivatives
themselves, everything is read within the chart target, so the statements hold on manifolds with
boundary and corners.
-/

public section

open Set
open scoped Manifold

namespace ContMDiffMap

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞} [IsManifold I n M]

/-- **Chart derivatives of a map and of its differential.** For a `C^n` map `f` and
`m + 1 ≤ n`, the coordinate derivative of order `m + 1` of `f` in the extended chart at `x` has
the norm of the derivative of order `m`, within the chart target, of the coordinate expression
of its differential `d f`. -/
theorem norm_chartIteratedFDeriv_succ (f : C^n⟮I, M; 𝓘(ℝ, F), F⟯) (x : M) (m : ℕ)
    (hm : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ n) (z : (extChartAt I x).target) :
    ‖chartIteratedFDeriv f x (m + 1) hm z‖ =
      ‖iteratedFDerivWithin ℝ m
        ((TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I f)).inChartAt x)
        (extChartAt I x).target z‖ := by
  have hn : 1 ≤ n := le_trans (by exact_mod_cast Nat.le_add_left 1 m) hm
  have : IsManifold I 1 M := IsManifold.of_le hn
  have hU := uniqueDiffOn_extChartAt_target (I := I) x
  set g := f ∘ (extChartAt I x).symm
  -- The coordinate expression of `d f` is the derivative of `g` composed with the linear
  -- isometry `ofSubsingletonLIE`, which does not change the norms of iterated derivatives.
  have hcomp : (fun w ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1)
      (fderivWithin ℝ g (extChartAt I x).target w)) =
      ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) ∘
        fderivWithin ℝ g (extChartAt I x).target :=
    funext fun w ↦ (ContinuousAlternatingMap.ofSubsingletonLIE_apply _ _).symm
  have hwritten : writtenInExtChartAt I 𝓘(ℝ, F) x f = g := by
    simp only [g, writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp]
  rw [iteratedFDerivWithin_congr (fun w hw ↦ TauCeti.RoughForm.inChartAt_mextDeriv_ofFunction hw
      ((f.contMDiff.mdifferentiable (zero_lt_one.trans_le hn).ne') _)) z.property, hcomp,
    LinearIsometryEquiv.norm_iteratedFDerivWithin_comp_left _ _ hU z.property,
    norm_iteratedFDerivWithin_fderivWithin hU z.property, ← hwritten]
  exact congrArg norm (chartIteratedFDeriv_apply f x (m + 1) hm z)

end ContMDiffMap
