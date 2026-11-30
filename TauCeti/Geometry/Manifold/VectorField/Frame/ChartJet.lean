/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.Frame.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Chart jets under iterated differentiation along vector fields

In a chart, a vector field differentiates a function by evaluating its Fréchet
derivative on the pullback of the field. The Leibniz bound then shows that
pointwise convergence to zero of all chart-jet components persists after
differentiation by any word of smooth vector fields.
-/

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι A : Type*} {l : Filter A} {x : M} {y : E}

private theorem tendsto_chartJet_frameDeriv
    {W : ι → Π z : M, TangentSpace I z}
    (hW : ∀ j, ContMDiff I I.tangent ∞ fun z ↦ (W j z : TangentBundle I M))
    {f : A → M → F} (hf : ∀ a, ContMDiff I 𝓘(ℝ, F) ∞ (f a))
    (hy : y ∈ (extChartAt I x).target)
    (h : ∀ n : ℕ, Tendsto (fun a ↦ ‖iteratedFDerivWithin ℝ n
      (f a ∘ (extChartAt I x).symm) (extChartAt I x).target y‖) l (𝓝 0)) (j : ι) (n : ℕ) :
    Tendsto (fun a ↦ ‖iteratedFDerivWithin ℝ n (frameDeriv I W j (f a) ∘ (extChartAt I x).symm)
      (extChartAt I x).target y‖) l (𝓝 0) := by
  let T := (extChartAt I x).target
  let g a := f a ∘ (extChartAt I x).symm
  let Z := VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I x).symm (W j)
  have hT : IsOpen T := isOpen_extChartAt_target x
  have hTD : UniqueDiffOn ℝ T := hT.uniqueDiffOn
  have hZ : ContDiffOn ℝ ∞ Z T := by
    simpa only [T, Z, preimage_univ, inter_univ, hT.interior_eq] using
      (hW j).contMDiffOn.contDiffOn_mpullback_extChartAt_symm
        (x := x) (U := univ) (by simp : ∞ + 1 ≤ ∞)
  have hg (a : A) : ContDiffOn ℝ ∞ (g a) T :=
    ((hf a).comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
  have hb (a : A) : ‖iteratedFDerivWithin ℝ n
      (frameDeriv I W j (f a) ∘ (extChartAt I x).symm) T y‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ (i + 1) (g a) T y‖ *
        ‖iteratedFDerivWithin ℝ (n - i) Z T y‖ := by
    have he : EqOn (frameDeriv I W j (f a) ∘ (extChartAt I x).symm)
        (fun z ↦ fderivWithin ℝ (g a) T z (Z z)) T := by
      intro z hz
      dsimp only [Function.comp_apply, g, Z]
      rw [fderivWithin_of_isOpen hT hz,
        fderiv_comp_extChartAt_symm_mpullback_eq_frameDeriv W j hz
          ((hf a).mdifferentiableAt (by simp))]
    rw [iteratedFDerivWithin_congr he hy]
    simpa only [norm_iteratedFDerivWithin_fderivWithin hTD hy] using
      norm_iteratedFDerivWithin_clm_apply
        ((hg a).fderivWithin hTD (by simp : ∞ + 1 ≤ ∞)) hZ
        hTD hy (by simp : (n : ℕ∞ω) ≤ ∞)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hb ?_
  rw [show (0 : ℝ) = ∑ _ ∈ Finset.range (n + 1), (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun i _ ↦ ?_
  have hi : Tendsto (fun a ↦ ‖iteratedFDerivWithin ℝ (i + 1) (g a) T y‖) l (𝓝 0) :=
    h (i + 1)
  simpa only [mul_zero, zero_mul] using
    ((tendsto_const_nhds (x := (n.choose i : ℝ))).mul hi).mul
      (tendsto_const_nhds (x := ‖iteratedFDerivWithin ℝ (n - i) Z T y‖))

/-- If every component of the chart jet of a net of smooth functions tends to zero in norm
at a point, the same holds after differentiating by a word of smooth vector fields. -/
public theorem tendsto_chartJet_frameDerivWord
    {W : ι → Π z : M, TangentSpace I z}
    (hW : ∀ j, ContMDiff I I.tangent ∞ fun z ↦ (W j z : TangentBundle I M))
    {f : A → M → F} (hf : ∀ a, ContMDiff I 𝓘(ℝ, F) ∞ (f a))
    (hy : y ∈ (extChartAt I x).target)
    (h : ∀ n : ℕ, Tendsto (fun a ↦ ‖iteratedFDerivWithin ℝ n
      (f a ∘ (extChartAt I x).symm) (extChartAt I x).target y‖) l (𝓝 0)) (w : List ι) :
    ∀ n : ℕ, Tendsto (fun a ↦ ‖iteratedFDerivWithin ℝ n
      (frameDerivWord I W w (f a) ∘ (extChartAt I x).symm)
      (extChartAt I x).target y‖) l (𝓝 0) := by
  induction w with
  | nil => simpa only [frameDerivWord_nil] using h
  | cons j w ih =>
    simpa only [frameDerivWord_cons] using
      tendsto_chartJet_frameDeriv hW (fun a ↦ (hf a).frameDerivWord hW w) hy ih j

end TauCeti
