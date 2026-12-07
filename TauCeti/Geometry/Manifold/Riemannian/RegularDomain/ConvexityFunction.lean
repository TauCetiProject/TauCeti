/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.ConcaveLevelSet.Basic
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Geometry.Manifold.ExtChartAt.ClosedBall
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.ConcaveLevelSet.Stability

/-!
# Convexity functions near a strictly convex boundary point

Let `N` be a boundaryless Riemannian manifold and `ρ : N → ℝ` a smooth function vanishing at `q`
such that the level set of `-ρ` through `q` is strictly concave from the superlevel sets
(`TauCeti.IsStrictlyConcaveLevelSetAt`); for the regular domain `{ρ ≥ 0}` this is strict convexity
of its boundary at `q`. This file builds the convexity functions of Uhlmann and Vasy at `q`.

Strict concavity of level sets from the superlevel sets survives `C²`-small perturbations
uniformly near `q` (`TauCeti.IsStrictlyConcaveLevelSetAt.exists_pos_eventually_add_mul`). Hence
the perturbation `x = -ρ - ε |z|²`, with `z` the chart coordinates centred at `q` measured in a
Euclidean norm (`TauCeti.Manifold.exists_euclideanChart`), is a convexity function at `q`
(`TauCeti.exists_convexityFunction`): it is smooth on an open `U ∋ q`, vanishes at `q` with
`dx_q = -dρ_q`, has level sets strictly concave from the superlevel sets on `U`, and the pieces
`{y ∈ U : x y ≥ -c, ρ y ≥ 0}` are compact for small `c ≥ 0`. The term `-ε |z|²` is what makes
them compact: for the parabola epigraph `{(s, t) : t ≥ s²}` of the Euclidean plane, `-ρ` itself has
noncompact pieces on every neighbourhood of the vertex.

## Main results

* `TauCeti.exists_convexityFunction`: existence of a convexity function at a point where the level
  set of `-ρ` is strictly concave from the superlevel sets.

## References

* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent. Math.
  205 (2016), Section 3.
* P. Stefanov, G. Uhlmann, A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. 194 (2021), Section 1.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

open TauCeti.Manifold

section ConvexityFunction

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

/-- The pieces `{y ∈ U | x y ≥ -c, ρ y ≥ 0}` of `x = -ρ - a ‖f‖²` are compact for
`0 ≤ c ≤ a (r / 2)²`, where `U` is the set of points of `V` with `‖f y‖ < r` and `g` is a
continuous right inverse of `f` on the ball of radius `r`, with values in `V`. -/
private theorem isCompact_convexityFunction_piece {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ρ : N → ℝ} (hρ : Continuous ρ) {V : Set N}
    {f : N → E} {g : E → N} (hgf : ∀ y ∈ V, g (f y) = y) {r : ℝ}
    (hg : ContinuousOn g (Metric.ball 0 r))
    (hgV : ∀ w, ‖w‖ < r → g w ∈ V ∧ f (g w) = w) {a c : ℝ}
    (hx : ContinuousOn (fun z ↦ -ρ z + -a * ‖f z‖ ^ 2) V) (ha : 0 < a)
    (hr : 0 < r) (hc : c ∈ Icc 0 (a * (r / 2) ^ 2)) :
    IsCompact {y ∈ V ∩ f ⁻¹' Metric.ball 0 r | -c ≤ -ρ y + -a * ‖f y‖ ^ 2 ∧ 0 ≤ ρ y} := by
  set B := Metric.closedBall (0 : E) (r / 2)
  have hBr {w} (hw : w ∈ B) : ‖w‖ < r := by
    rw [mem_closedBall_zero_iff] at hw
    linarith
  have hgU {w} (hw : w ∈ B) : g w ∈ V ∩ f ⁻¹' Metric.ball 0 r :=
    ⟨(hgV w (hBr hw)).1, by simpa [(hgV w (hBr hw)).2] using hBr hw⟩
  have hgB : ContinuousOn g B := hg.mono fun w hw ↦ mem_ball_zero_iff.2 (hBr hw)
  -- The piece is the image under `g` of a closed subset of the closed ball of radius `r / 2`.
  set S := {w ∈ B | -c ≤ -ρ (g w) + -a * ‖f (g w)‖ ^ 2 ∧ 0 ≤ ρ (g w)}
  have hS : IsCompact S := by
    refine (isCompact_closedBall 0 (r / 2)).of_isClosed_subset ?_ fun w hw ↦ hw.1
    have h1 := (hx.comp hgB fun w hw ↦ (hgU hw).1).preimage_isClosed_of_isClosed
      Metric.isClosed_closedBall (isClosed_Ici (a := -c))
    have h2 := (hρ.comp_continuousOn hgB).preimage_isClosed_of_isClosed
      Metric.isClosed_closedBall (isClosed_Ici (a := (0 : ℝ)))
    convert h1.inter h2 using 1
    ext w
    simp only [S, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici, Function.comp_apply]
    tauto
  convert hS.image_of_continuousOn (hgB.mono fun w hw ↦ hw.1) using 1
  ext y
  constructor
  · rintro ⟨hyU, hxy, hρy⟩
    -- On the piece, `a ‖f y‖² ≤ c - ρ y ≤ a (r / 2)²`.
    have hfy : ‖f y‖ ≤ r / 2 := by
      have h : a * ‖f y‖ ^ 2 ≤ a * (r / 2) ^ 2 := by linarith [hc.2]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (le_of_mul_le_mul_left h ha)
    refine ⟨f y, ⟨mem_closedBall_zero_iff.2 hfy, ?_⟩, hgf y hyU.1⟩
    rw [hgf y hyU.1]
    exact ⟨hxy, hρy⟩
  · rintro ⟨w, ⟨hw, hxw, hρw⟩, rfl⟩
    exact ⟨hgU hw, hxw, hρw⟩

variable [RiemannianBundle (fun y : N ↦ TangentSpace 𝓘(ℝ, F) y)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) 1 F (fun y : N ↦ TangentSpace 𝓘(ℝ, F) y)]

/-- **Convexity functions near a strictly convex boundary point.** Let `ρ` be smooth on a
boundaryless Riemannian manifold `N` and `q` a zero of `ρ` at which the level set of `-ρ` is
strictly concave from the superlevel sets; for the regular domain `{ρ ≥ 0}` this is strict
convexity of its boundary at `q`. Then there is a convexity function at `q` for `ρ`: an open
`U ∋ q` and a function `x`, smooth on `U`, with `x q = 0`, `dx_q = -dρ_q`, level sets strictly
concave from the superlevel sets on `U`, and `{y ∈ U | x y ≥ -c, ρ y ≥ 0}` compact for every
`c ∈ [0, c₀]`, for some `c₀ > 0`. -/
theorem exists_convexityFunction {ρ : N → ℝ} (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ ρ) {q : N}
    (hq : ρ q = 0) (hconv : IsStrictlyConcaveLevelSetAt 𝓘(ℝ, F) (fun y ↦ -ρ y) q) :
    ∃ U : Set N, IsOpen U ∧ q ∈ U ∧ ∃ x : N → ℝ, ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ) ∞ x U ∧ x q = 0 ∧
      mvfderiv 𝓘(ℝ, F) x q = -mvfderiv 𝓘(ℝ, F) ρ q ∧
      IsStrictlyConcaveLevelSetOn 𝓘(ℝ, F) x U ∧
      ∃ c₀ > 0, ∀ c ∈ Icc 0 c₀, IsCompact {y ∈ U | -c ≤ x y ∧ 0 ≤ ρ y} := by
  obtain ⟨f, g, hf, hf0, hgf, hloc⟩ := exists_euclideanChart (F := F) q
  set V := (chartAt F q).source
  have hV : V ∈ 𝓝 q := chart_source_mem_nhds F q
  -- `x = -ρ - a ‖f‖²` for `a` small enough that `x` stays a perturbation of `-ρ` near `q`.
  have hφs : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ) ∞ (fun y ↦ ‖f y‖ ^ 2) V :=
    (contDiff_norm_sq ℝ).contMDiff.comp_contMDiffOn hf
  have hφq : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) 2 (fun y ↦ ‖f y‖ ^ 2) q :=
    (hφs.contMDiffAt hV).of_le (by simp)
  have hρq : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) 2 (fun y ↦ -ρ y) q := (hρ.neg q).of_le (by simp)
  obtain ⟨ε₀, hε₀, hev⟩ := hconv.exists_pos_eventually_add_mul hρq hφq
  obtain ⟨W, hW, hWev⟩ := hev.exists_mem
  obtain ⟨r, hr, hg, hgW⟩ := hloc W hW
  set a := ε₀ / 2
  have ha : 0 < a := half_pos hε₀
  set x : N → ℝ := fun z ↦ -ρ z + -a * ‖f z‖ ^ 2
  have hxs : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ) ∞ x V := hρ.neg.contMDiffOn.add (contMDiffOn_const.mul hφs)
  set U := V ∩ f ⁻¹' Metric.ball 0 r
  have hUV : U ⊆ V := inter_subset_left
  have hUW {y} (hy : y ∈ U) : y ∈ W := by
    simpa [hgf y hy.1] using (hgW (f y) (mem_ball_zero_iff.1 hy.2)).1
  refine ⟨U, hf.continuousOn.isOpen_inter_preimage (chartAt F q).open_source Metric.isOpen_ball,
    ⟨mem_chart_source F q, by simp [hf0, hr]⟩, x, hxs.mono hUV, by simp [x, hq, hf0],
    ?_, isStrictlyConcaveLevelSetOn_iff.2 fun y hy ↦
      hWev y (hUW hy) (-a) (by rw [abs_neg, abs_of_pos ha]; exact half_lt_self hε₀),
    a * (r / 2) ^ 2, by positivity, fun c hc ↦ ?_⟩
  · -- `d‖f‖²_q = 0`, since `f q = 0`.
    have hdφ : mvfderiv 𝓘(ℝ, F) (fun y ↦ ‖f y‖ ^ 2) q = 0 :=
      mvfderiv_norm_sq_comp_eq_zero_of_eq_zero
        ((hf.contMDiffAt hV).mdifferentiableAt (by simp)) hf0
    have hfun : x = (fun y ↦ -ρ y) + (-a) • fun y ↦ ‖f y‖ ^ 2 := by
      funext z
      simp [x]
    rw [hfun, mvfderiv_add (hρq.mdifferentiableAt two_ne_zero)
      ((hφq.const_smul (-a)).mdifferentiableAt two_ne_zero), mvfderiv_const_smul_field, hdφ,
      smul_zero, add_zero, mvfderiv_fun_neg]
  · exact isCompact_convexityFunction_piece hρ.continuous hgf hg (fun w hw ↦ (hgW w hw).2)
      hxs.continuousOn ha hr hc

end ConvexityFunction

end TauCeti
