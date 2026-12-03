/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Action.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.DifferentialForm.ParametricIntegral
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Family
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# The first variation of the action with a flux term

Let `σ` be a two-form on a manifold `M` and `θ_t`, `t ∈ [0, 1]`, a family of one-forms, such as
the forms `θ_(X,t) = ι_(X_t) σ` of a time-dependent symplectic vector field `X` that need not be
Hamiltonian. The action of the path `u (0, ·)` measured against a map `u` of the plane is

`A_X(u) = ∫ u^* σ + ∫₀¹ ∫₀¹ θ_t(∂_s u(s, t)) ds dt`

(`TauCeti.cylinderFluxAction`), the integral along the curves `u (s, ·)`, from `u (0, ·)` to
`u (1, ·)`, of the action one-form on paths

`Y_X(γ)(ξ) = -∫₀¹ σ(γ', ξ) dt + ∫₀¹ θ_t(ξ) dt = ∫₀¹ (σ(ξ, γ') + θ_t(ξ)) dt`.

This file shows that `Y_X` is the differential of this action, with the sign that its orientation
from `u (0, ·)` to `u (1, ·)` gives.

* **Gluing.** For a continuous two-form, a family of one-forms jointly continuous in the time
  `t ∈ [0, 1]` and the point, and `C¹` maps `u` and `v` with `u (1, ·) = v (0, ·)`, the action of
  their concatenation (`TauCeti.rectangleTrans`) is the sum of their actions
  (`TauCeti.cylinderFluxAction_rectangleTrans`): both the area and the flux term add.
* **The flux swept by a variation.** For a `C¹` map `w`, the flux term of the restriction of `w`
  to `[s, s₀] × [0, 1]`, rescaled to the unit square, has derivative `-∫₀¹ θ_t(∂_s w) dt` in `s`
  at `s₀` (`TauCeti.hasDerivAt_intervalIntegral_pathIntegral_comp_prodMap_affine`). This is the
  counterpart for the flux term of `TauCeti.hasDerivAt_rectangleIntegral_comp_prodMap_affine`
  for the area.
* **The first variation formula.** Let `w` be a `C¹` variation of paths and `u` a `C¹` map
  starting along the path `w (s₀, ·)`. Measured against the map that runs along `w` from
  `w (s, ·)` to `w (s₀, ·)` and then along `u`, the action of `w (s, ·)` has derivative

  `-∫₀¹ (σ(∂_s w, ∂_t w) + θ_t(∂_s w)) dt = -Y_X(w (s₀, ·))(∂_s w)`

  in `s` at `s₀`, all terms taken at `(s₀, t)`
  (`TauCeti.hasDerivAt_cylinderFluxAction_rectangleTrans`). So the action is a primitive of
  `-Y_X`: moving the starting path along a variation changes the action by minus the action
  one-form evaluated on the variation. For a Hamiltonian family `θ_t = d H_t` and `σ`
  nondegenerate, `σ(X_{H_t}, ·) = d H_t`, and the derivative is the familiar
  `∫₀¹ σ(∂_t w - X_{H_t}(w), ∂_s w) dt` of
  `TauCeti.SmoothTwoForm.IsNondegenerate.hasDerivAt_seamedReferenceAction`.

No closedness of `σ` or `θ_t` is used: the variation is measured against the glued map itself,
so the formula holds for any forms. When `w` and `u` are smooth and satisfy the seam relation
`w (s, t + 1) = ψ (w (s, t))` of a homeomorphism `ψ` for all `s` and `t`, the glued maps are
smooth reference cylinders (`TauCeti.Floer.IsSmoothReferenceCylinder`); for closed forms with
`σ` invariant under the seam, their actions are the action with a flux term on the torus-class
cover of seamed paths at their points
(`TauCeti.Floer.IsSmoothReferenceCylinder.torusClassCoverFluxAction_toTorusClassCover`).

## Main results

* `TauCeti.cylinderFluxAction_rectangleTrans`: the action is additive under concatenation.
* `TauCeti.hasDerivAt_intervalIntegral_pathIntegral_comp_prodMap_affine`: the derivative of the
  flux swept by a variation.
* `TauCeti.hasDerivAt_cylinderFluxAction_rectangleTrans`: the first variation formula.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §3.1 (the closed action one-form of a symplectic
  vector field on the space of sections of a mapping torus).
* H. V. Lê and K. Ono, *Symplectic fixed points, the Calabi invariant and Novikov homology*,
  Topology 34 (1995), 155–176 (the action one-form of a symplectic isotopy and its flux).
-/

public section

noncomputable section

open Set Function MeasureTheory
open scoped Manifold ContDiff Interval

namespace TauCeti

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I 1 M]
  {θ : ℝ → RoughForm I M ℝ 1}

/-- The flux term of a `C¹` map is interval integrable in the time. -/
private theorem intervalIntegrable_pathIntegral
    (hθ : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 0
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (θ q.1 q.2)) (t, x))
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) :
    IntervalIntegrable (fun t ↦ pathIntegral (θ t) (fun s ↦ u (s, t)) 0 1) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le zero_le_one]
  exact continuousOn_pathIntegral_family (γ := fun t s ↦ u (s, t)) hθ
    (contMDiff_prod_modelWithCornersSelf_iff.2
      (hu.comp (contDiff_snd.prodMk contDiff_fst).contMDiff)) 0 1

/-- The flux integrand `(t, r) ↦ θ_t(∂_r w(r, t))` of a `C¹` map `w` is continuous at the times
`t ∈ [0, 1]`. -/
private theorem continuousOn_apply_curveVelocity
    (hθ : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 0
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (θ q.1 q.2)) (t, x))
    {w : ℝ × ℝ → M} (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 w) :
    ContinuousOn (uncurry fun t r ↦
        θ t (w (r, t)) fun _ ↦ Manifold.curveVelocity I (fun r ↦ w (r, t)) r)
      (Icc 0 1 ×ˢ univ) := by
  rintro ⟨t, r⟩ ⟨ht, -⟩
  exact ((hθ (w (r, t)) t ht).continuousAt_apply_curveVelocity_family_of_family
    (γ := fun t r ↦ w (r, t))
    ((contMDiff_prod_modelWithCornersSelf_iff.2
      (hw.comp (contDiff_snd.prodMk contDiff_fst).contMDiff)) (t, r))).continuousWithinAt

variable {σ : RoughForm I M ℝ 2}

/-- **Gluing.** For a continuous two-form `σ`, a family of one-forms `θ_t` jointly continuous in
the time `t ∈ [0, 1]` and the point, and `C¹` maps `u` and `v` with `u (1, ·) = v (0, ·)`, the
action with a flux term of the concatenation of `u` and `v` is the sum of their actions. -/
theorem cylinderFluxAction_rectangleTrans (hσ : IsSmoothForm I 0 σ)
    (hθ : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 0
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (θ q.1 q.2)) (t, x))
    {u v : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v)
    (h : ∀ t, u (1, t) = v (0, t)) :
    cylinderFluxAction σ θ (rectangleTrans u v) =
      cylinderFluxAction σ θ u + cylinderFluxAction σ θ v := by
  -- Along each curve crossing the concatenation, the line integral is the sum of the two.
  rw [cylinderFluxAction_def, cylinderFluxAction_def, cylinderFluxAction_def,
    rectangleIntegral_rectangleTrans hσ hu hv h,
    intervalIntegral.integral_congr (g := fun t ↦ pathIntegral (θ t) (fun s ↦ u (s, t)) 0 1 +
      pathIntegral (θ t) (fun s ↦ v (s, t)) 0 1) fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        exact pathIntegral_rectangleTrans ((isSmoothForm_def _ _).mpr fun x ↦
          (hθ x t ht).comp x (contMDiffAt_const.prodMk contMDiffAt_id)) hu hv h t,
    intervalIntegral.integral_add (intervalIntegrable_pathIntegral hθ hu)
      (intervalIntegrable_pathIntegral hθ hv)]
  ring

/-- **The flux swept by a variation.** For a family of one-forms `θ_t` jointly continuous in the
time `t ∈ [0, 1]` and the point, and a `C¹` map `w`, the flux term
`∫₀¹ ∫₀¹ θ_t(∂_r w(s + (s₀ - s) r, t)) dr dt` of the restriction of `w` to `[s, s₀] × [0, 1]`,
rescaled to the unit square in the first coordinate, has derivative `-∫₀¹ θ_t(∂_s w) dt` in `s`
at `s₀`, the integrand taken at `(s₀, t)`. -/
theorem hasDerivAt_intervalIntegral_pathIntegral_comp_prodMap_affine
    (hθ : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 0
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (θ q.1 q.2)) (t, x))
    {w : ℝ × ℝ → M} (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 w) (s₀ : ℝ) :
    HasDerivAt (fun s ↦ ∫ t in 0..1, pathIntegral (θ t) (fun r ↦ w (s + (s₀ - s) * r, t)) 0 1)
      (-∫ t in 0..1, θ t (w (s₀, t)) fun _ ↦ mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (1, 0)) s₀ := by
  set g : ℝ → ℝ → ℝ := fun t r ↦
    θ t (w (r, t)) fun _ ↦ Manifold.curveVelocity I (fun r ↦ w (r, t)) r with hg
  have hgc : ContinuousOn (uncurry g) (Icc 0 1 ×ˢ univ) := continuousOn_apply_curveVelocity hθ hw
  -- Each line integral is the integral of `g t` from `s` to `s₀`; exchanging the two integrals
  -- writes the flux term as minus the integral from `s₀` to `s` of `r ↦ ∫₀¹ g t r dt`.
  have heq : (fun s ↦ ∫ t in 0..1, pathIntegral (θ t) (fun r ↦ w (s + (s₀ - s) * r, t)) 0 1) =
      fun s ↦ -∫ r in s₀..s, ∫ t in 0..1, g t r := by
    funext s
    have hint : IntegrableOn (uncurry g) (uIoc 0 1 ×ˢ uIoc s s₀) :=
      ((hgc.mono (prod_mono (by rw [uIcc_of_le zero_le_one]) (subset_univ _))).integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
    rw [← intervalIntegral.integral_symm, ← intervalIntegral_intervalIntegral_swap hint]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have h := pathIntegral_comp_of_contDiff
      ((isSmoothForm_def _ _).mpr fun x ↦
        (hθ x t ht).comp x (contMDiffAt_const.prodMk contMDiffAt_id))
      (γ := fun r ↦ w (r, t)) (hw.comp (contDiff_id.prodMk contDiff_const).contMDiff)
      (σ := fun r ↦ s + (s₀ - s) * r) (by fun_prop) 0 1
    simp only [Function.comp_def, mul_zero, add_zero, mul_one, add_sub_cancel] at h
    rw [h, pathIntegral_def]
  have hcont : Continuous fun r ↦ ∫ t in 0..1, g t r :=
    continuousOn_univ.1 (continuousOn_parametric_intervalIntegral_of_continuousOn
      (hgc.comp continuous_swap.continuousOn fun q hq ↦ by
        rw [uIcc_of_le zero_le_one] at hq
        exact ⟨hq.2, mem_univ _⟩))
  rw [heq]
  convert (hcont.integral_hasStrictDerivAt s₀ s₀).hasDerivAt.neg using 2
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [hg]
  rw [Manifold.curveVelocity_eq_mfderiv_fst (f := fun a b ↦ w (a, b))
    ((hw (s₀, t)).mdifferentiableAt one_ne_zero)]

/-- **The first variation of the action with a flux term.** Let `σ` be a continuous two-form,
`θ_t` a family of one-forms jointly continuous in the time `t ∈ [0, 1]` and the point, `w` a `C¹`
variation of paths and `u` a `C¹` map starting along the path `w (s₀, ·)`. Measured against the
map that runs along `w` from `w (s, ·)` to `w (s₀, ·)` and then along `u`, the action
`∫ σ + ∫₀¹ ∫₀¹ θ_t(∂_s ·) ds dt` of the path `w (s, ·)` has derivative
`-∫₀¹ (σ(∂_s w, ∂_t w) + θ_t(∂_s w)) dt` in `s` at `s₀`, all terms taken at `(s₀, t)`: minus
the action one-form `Y_X(γ)(ξ) = ∫₀¹ (σ(ξ, γ') + θ_t(ξ)) dt` at `γ = w (s₀, ·)` on the variation
`ξ = ∂_s w`. -/
theorem hasDerivAt_cylinderFluxAction_rectangleTrans (hσ : IsSmoothForm I 0 σ)
    (hθ : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 0
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (θ q.1 q.2)) (t, x))
    {w u : ℝ × ℝ → M} (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 w) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    {s₀ : ℝ} (h : ∀ t, w (s₀, t) = u (0, t)) :
    HasDerivAt
      (fun s ↦ cylinderFluxAction σ θ
        (rectangleTrans (w ∘ Prod.map (fun r ↦ s + (s₀ - s) * r) id) u))
      (-∫ t in 0..1, (σ (w (s₀, t)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (0, 1)] +
        θ t (w (s₀, t)) fun _ ↦ mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (1, 0))) s₀ := by
  -- The action of the glued map is that of the restriction of `w` to `[s, s₀] × [0, 1]` plus
  -- that of `u`, which does not depend on `s`.
  have heq : (fun s ↦ cylinderFluxAction σ θ
      (rectangleTrans (w ∘ Prod.map (fun r ↦ s + (s₀ - s) * r) id) u)) = fun s ↦
        (rectangleIntegral σ (w ∘ Prod.map (fun r ↦ s + (s₀ - s) * r) id) (0, 0) (1, 1) +
          ∫ t in 0..1, pathIntegral (θ t) (fun r ↦ w (s + (s₀ - s) * r, t)) 0 1) +
        cylinderFluxAction σ θ u := by
    funext s
    rw [cylinderFluxAction_rectangleTrans hσ hθ (hw.comp (contMDiff_prodMap_affine s s₀)) hu
      fun t ↦ by simp [h], cylinderFluxAction_def]
    rfl
  -- Both integrands of the derivative are integrable, so their integrals combine.
  have hσc : IntervalIntegrable (fun t ↦ σ (w (s₀, t)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (1, 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (0, 1)]) volume 0 1 :=
    ((hσ.continuous_apply_mfderiv hw (1, 0) (0, 1)).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hθc : IntervalIntegrable (fun t ↦ θ t (w (s₀, t)) fun _ ↦
      mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (1, 0)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    refine ((continuousOn_apply_curveVelocity hθ hw).comp
      (Continuous.prodMk_left s₀).continuousOn fun t ht ↦ ⟨ht, mem_univ _⟩).congr
      fun t _ ↦ ?_
    simp only [comp_apply, uncurry_apply_pair]
    rw [Manifold.curveVelocity_eq_mfderiv_fst (f := fun a b ↦ w (a, b))
      ((hw (s₀, t)).mdifferentiableAt one_ne_zero)]
  rw [heq, intervalIntegral.integral_add hσc hθc, neg_add]
  exact ((hasDerivAt_rectangleIntegral_comp_prodMap_affine hσ hw s₀ 0 1).add
    (hasDerivAt_intervalIntegral_pathIntegral_comp_prodMap_affine hθ hw s₀)).add_const _

end TauCeti
