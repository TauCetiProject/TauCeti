/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Derivatives along the fibres of the tangent bundle, read in charts

The chart of the tangent bundle `TM` at a point `w₀` reads a tangent vector `w ∈ T_x M`, over a
point `x` of the source of the extended chart `ψ` at `w₀.proj`, as the pair `(ψ x, Φ_x w)`, where
`Φ_x` is the tangent coordinate change from the chart at `x` to the chart at `w₀.proj`, a linear
map (`TangentBundle.coe_chartAt_snd`). So the fibre `T_x M` is carried linearly onto the slice
`{ψ x} × E` of the chart target, and a function `f` on `TM` restricted to that fibre reads as
`u ↦ f(Φ⁻¹(ψ x, u))`. This file shows that the derivative of this coordinate expression at the
coordinates of `v`, in the direction of the coordinates of `V`, is the derivative at `0` of `f`
along the fibre line `r ↦ v + r V`
(`TauCeti.Manifold.fderiv_comp_extChartAt_tangent_symm_eq_deriv`). In particular it does not
depend on the chart. Along a family `F` of curves, with `v` the velocity of `F 0` at `t` and `V`
the variation field, the chart coordinates of `v` and `V` are the partial derivatives of the chart
family `ψ ∘ F` (`TauCeti.Manifold.fderiv_comp_extChartAt_tangent_symm_eq_deriv_variationField`).

For a Lagrangian `f = L t`, this is the pairing `∂_v L(γ'(t))(V)` of the fibre derivative of `L`
at a velocity with a tangent vector, which appears as the endpoint term of the first variation of
the action, so that the endpoint terms computed in two overlapping charts agree.
-/

public section

open Bundle
open scoped Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **The fibre derivative read in a tangent-bundle chart.** Let `Φ` be the chart of `TM` at
`w₀`. It reads a tangent vector `w ∈ T_x M`, over a point `x` of the source of the extended chart
`ψ` at `w₀.proj`, as `(ψ x, Φ_x w)` with `Φ_x` linear. For a function `f` on `TM`, the derivative
of `u ↦ f(Φ⁻¹(ψ x, u))` at the coordinates of `v ∈ T_x M`, in the direction of the coordinates of
`V ∈ T_x M`, is the derivative at `0` of `f` along the line `r ↦ v + r V` of the fibre `T_x M`.
In particular it is the same in every chart whose source contains `x`. -/
theorem fderiv_comp_extChartAt_tangent_symm_eq_deriv [IsManifold I 1 M] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : TangentBundle I M → G) (w₀ : TangentBundle I M)
    {x : M} (hx : x ∈ (extChartAt I w₀.proj).source) (v V : E)
    (hf : DifferentiableAt ℝ
      (fun u ↦ f ((extChartAt I.tangent w₀).symm (extChartAt I w₀.proj x, u)))
      (extChartAt I.tangent w₀ ⟨x, v⟩).2) :
    fderiv ℝ (fun u ↦ f ((extChartAt I.tangent w₀).symm (extChartAt I w₀.proj x, u)))
        (extChartAt I.tangent w₀ ⟨x, v⟩).2 (extChartAt I.tangent w₀ ⟨x, V⟩).2 =
      deriv (fun r : ℝ ↦ f ⟨x, v + r • V⟩) 0 := by
  set Φ := extChartAt I.tangent w₀
  -- Over `x`, the chart is `w ↦ (ψ x, A w)` for the linear tangent coordinate change `A`.
  have hΦ (w : E) :
      Φ ⟨x, w⟩ = (extChartAt I w₀.proj x, tangentCoordChange I x w₀.proj x w) := by
    refine Prod.ext ?_ ?_
    · simp only [Φ, extChartAt_coe, Function.comp_apply, modelWithCorners_prod_coe, Prod.map_fst,
        TangentBundle.coe_chartAt_fst]
    · simp only [Φ, extChartAt_coe, Function.comp_apply, modelWithCorners_prod_coe, Prod.map_snd,
        modelWithCornersSelf_coe, id_eq, TangentBundle.coe_chartAt_snd]
  have hsrc (w : E) : (⟨x, w⟩ : TangentBundle I M) ∈ Φ.source := by
    simpa [Φ, extChartAt_source] using hx
  -- Along the line `r ↦ v + r V`, the function read in the chart is `f`.
  have hline : (fun r : ℝ ↦ f ⟨x, v + r • V⟩) =
      fun r ↦ f (Φ.symm (extChartAt I w₀.proj x, (Φ ⟨x, v⟩).2 + r • (Φ ⟨x, V⟩).2)) := by
    funext r
    have hlin : (Φ ⟨x, v + r • V⟩).2 = (Φ ⟨x, v⟩).2 + r • (Φ ⟨x, V⟩).2 := by
      simp only [hΦ, map_add, map_smul]
    have hfst : (Φ ⟨x, v + r • V⟩).1 = extChartAt I w₀.proj x := by rw [hΦ]
    rw [← hlin, ← hfst, Prod.mk.eta, Φ.left_inv (hsrc _)]
  have hd : HasDerivAt (fun r : ℝ ↦ (Φ ⟨x, v⟩).2 + r • (Φ ⟨x, V⟩).2) (Φ ⟨x, V⟩).2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Φ ⟨x, V⟩).2).const_add (Φ ⟨x, v⟩).2
  rw [hline]
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)).deriv.symm

/-- **The fibre derivative along a variation.** Let `F` be a family of curves, jointly `C¹` at
`(0, t)`, with `F 0 t` in the source of the extended chart `ψ` at `w₀.proj`, and let `f` be a
function on `TM` whose chart expression `u ↦ f(Φ⁻¹(ψ (F 0 t), u))`, for the tangent-bundle chart `Φ`
at `w₀`, is differentiable at the chart velocity `(ψ ∘ F 0)'(t)`. Then its derivative there, in the
direction of the chart image `∂_s (ψ ∘ F)(0, t)` of the variation field `V(t)`, is the derivative
of `f` at `(F 0)'(t)` along the fibre line in the direction `V(t)`. -/
theorem fderiv_comp_extChartAt_tangent_symm_eq_deriv_variationField [IsManifold I 1 M]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : TangentBundle I M → G)
    {F : ℝ → ℝ → M} {t : ℝ}
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (w₀ : TangentBundle I M) (hsrc : F 0 t ∈ (extChartAt I w₀.proj).source)
    (hf : DifferentiableAt ℝ
      (fun u ↦ f ((extChartAt I.tangent w₀).symm (extChartAt I w₀.proj (F 0 t), u)))
      (deriv (extChartAt I w₀.proj ∘ F 0) t)) :
    fderiv ℝ (fun u ↦ f ((extChartAt I.tangent w₀).symm (extChartAt I w₀.proj (F 0 t), u)))
        (deriv (extChartAt I w₀.proj ∘ F 0) t) (deriv (fun s ↦ extChartAt I w₀.proj (F s t)) 0) =
      deriv (fun r : ℝ ↦ f ⟨F 0 t, curveVelocity I (F 0) t + r • variationField I F t⟩) 0 := by
  have hF' := contMDiffAt_prod_modelWithCornersSelf_iff.2 hF
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I (F 0) t :=
    (hF'.curry_right (f := F)).mdifferentiableAt one_ne_zero
  have hmdV : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ F s t) 0 :=
    (hF'.curry_left (f := F)).mdifferentiableAt one_ne_zero
  -- The chart velocity and the chart variation are the chart images of the two tangent vectors.
  have hv : deriv (extChartAt I w₀.proj ∘ F 0) t =
      (extChartAt I.tangent w₀ ⟨F 0 t, curveVelocity I (F 0) t⟩).2 := by
    have h := extChartAt_tangent_curveVelocityLift hmd w₀ hsrc
    rw [curveVelocityLift_apply] at h
    exact (congrArg Prod.snd h).symm
  have hV : deriv (fun s ↦ extChartAt I w₀.proj (F s t)) 0 =
      (extChartAt I.tangent w₀ ⟨F 0 t, variationField I F t⟩).2 := by
    have h := extChartAt_tangent_curveVelocityLift hmdV w₀ hsrc
    rw [curveVelocityLift_apply, ← variationField_apply] at h
    exact (congrArg Prod.snd h).symm
  rw [hv] at hf
  rw [hv, hV]
  exact fderiv_comp_extChartAt_tangent_symm_eq_deriv f w₀ hsrc _ _ hf

end TauCeti.Manifold
