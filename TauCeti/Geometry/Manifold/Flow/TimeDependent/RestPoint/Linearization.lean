/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent.RestPoint
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.Flow.TimeDependent.MFDeriv

/-!
# Smoothness of the linearization along a family of rest points

Let `X` be a smooth time-dependent vector field on a finite-dimensional boundaryless Hausdorff
manifold `M`, and let `g : N → M` be a smooth map into its common rest points: `X_u(g y) = 0` for
every time `u` and every `y`. At each rest point `x = g y` the linearization of `X_u` is the
derivative `L_u(x) = DV_u` of the coordinate expression `V_u` of `X_u` in the preferred chart at
`x`, an operator on the single tangent space `T_x M`. As the chart changes with the point, the
family `(u, y) ↦ L_u(g y)` is compared across points in tangent coordinates
(`inTangentCoordinates`).

This file proves that this family is smooth in tangent coordinates
(`TauCeti.contMDiffAt_inTangentCoordinates_fderiv_mpullbackWithin_of_forall_eq_zero`). The
linearization is the time derivative at the initial time of the linearized flow: by the variational
equation at a rest point (`TauCeti.hasDerivAt_mfderiv_timeDependentFlowOf_self_of_forall_eq_zero`),
`L_t(x)` is the derivative at `u = t` of `dφ_{t,u}(x)`, where `φ_{t,u}` is the time-dependent flow
(`TauCeti.timeDependentFlowOf`). The flow is jointly smooth in its two times and the point, so its
spatial differential `dφ_{t,u}(g y)` is smooth in `(t, u, y)` in tangent coordinates
(`ContMDiffAt.mfderiv`), and so is its derivative in `u`, restricted to the diagonal `u = t`. The
coordinate changes of `inTangentCoordinates` depend on `y` alone, so they commute with this time
derivative.

The linearization also kills the tangent directions of the family of rest points
(`TauCeti.fderiv_mpullbackWithin_mfderiv_eq_zero_of_forall_eq_zero`): the flow fixes every point
`g y`, so `dφ_{t,u}(g y)` fixes the vectors `dg_y(w)`, and its derivative at `u = t` kills them.

This is the regularity needed to realize the linearized flow of one isotopy by another: in the
isotropic neighbourhood theorem of contact geometry, the linearization of Gray's isotopy along the
submanifold is the generator of the correcting contact flow.

## Main results

* `TauCeti.contMDiffAt_inTangentCoordinates_fderiv_mpullbackWithin_of_forall_eq_zero`: the
  linearization of a smooth time-dependent vector field along a smooth family of common rest points
  is smooth in time and in the parameter, read in tangent coordinates.
* `TauCeti.fderiv_mpullbackWithin_mfderiv_eq_zero_of_forall_eq_zero`: it kills the tangent
  directions of the family.
-/

public section

open Filter Set
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {X : ℝ → (x : M) → TangentSpace I x}

omit [IsManifold J ∞ N] in
/-- **The linearization along a family of rest points kills its tangent directions.** Let `X` be a
jointly `C²` time-dependent vector field and `g : N → M` a map with `X_u(g y') = 0` for every time
`u` and every `y'`, differentiable at `y`. Then the linearization `L_τ(g y)` of `X_τ` at `g y`, read
in the preferred chart at `g y`, vanishes on the tangent vectors `dg_y(w)`. -/
theorem fderiv_mpullbackWithin_mfderiv_eq_zero_of_forall_eq_zero
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun q : ℝ × M ↦ (⟨q.2, X q.1 q.2⟩ : TangentBundle I M)))
    {g : N → M} {y : N} (hg : MDifferentiableAt J I g y) (hz : ∀ u y', X u (g y') = 0) (τ : ℝ)
    (w : TangentSpace J y) :
    fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I (g y)).symm (X τ) (range I))
      (extChartAt I (g y) (g y)) (mfderiv J I g y w) = 0 := by
  have hX₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun q : ℝ × M ↦ (⟨q.2, X q.1 q.2⟩ : TangentBundle I M)) := hX.of_le (by simp)
  -- `u ↦ dφ_{τ,u}(g y) (dg_y w)` is the constant `dg_y w`, since `φ_{τ,u}` fixes `g(N)`.
  obtain ⟨A, hA⟩ : ∃ A : ℝ → E →L[ℝ] E,
      A = fun u ↦ mfderiv I I (timeDependentFlowOf X τ u) (g y) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : E, v = mfderiv J I g y w := ⟨_, rfl⟩
  have hd : HasDerivAt A (fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I
      (extChartAt I (g y)).symm (X τ) (range I)) (extChartAt I (g y) (g y))) τ := by
    subst hA
    exact hasDerivAt_mfderiv_timeDependentFlowOf_self_of_forall_eq_zero hX (fun u ↦ hz u y) τ
  have hconst (u : ℝ) : A u v = v := by
    have h := mfderiv_comp_apply (f := g) (g := timeDependentFlowOf X τ u) (x := y)
      (mdifferentiableAt_timeDependentFlowOf hX₁
        (mem_timeDependentFlowDomain_of_forall_eq_zero (fun u ↦ hz u y) τ u)) hg w
    rw [show timeDependentFlowOf X τ u ∘ g = g from funext fun y' ↦
      timeDependentFlowOf_eq_self_of_forall_eq_zero hX₁ (fun u ↦ hz u y') τ u] at h
    subst hA hv
    exact h.symm
  have h := hd.clm_apply (hasDerivAt_const τ v)
  rw [map_zero, add_zero] at h
  rw [← hv]
  exact h.unique ((hasDerivAt_const τ v).congr_of_eventuallyEq (Eventually.of_forall hconst))

/-- The linearized flow along a family of rest points, in the trivialization at `g y₀`, is smooth
in the two times and the parameter. -/
private theorem exists_contMDiffAt_comp_mfderiv_timeDependentFlowOf
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun q : ℝ × M ↦ (⟨q.2, X q.1 q.2⟩ : TangentBundle I M)))
    {g : N → M} (hg : ContMDiff J I ∞ g) (hz : ∀ u y, X u (g y) = 0) (r₀ : ℝ × ℝ × N) :
    ∃ D : ℝ × ℝ × N → E →L[ℝ] E,
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) 𝓘(ℝ, E →L[ℝ] E) ∞ D r₀ ∧
      ∀ s t y, D (s, t, y) =
        ((trivializationAt E (TangentSpace I) (g r₀.2.2)).continuousLinearMapAt ℝ (g y) :
          E →L[ℝ] E).comp ((mfderiv I I (timeDependentFlowOf X s t) (g y) : E →L[ℝ] E).comp
            ((trivializationAt E (TangentSpace I) (g r₀.2.2)).symmL ℝ (g y))) := by
  have hfix (s t : ℝ) (y : N) : timeDependentFlowOf X s t (g y) = g y :=
    timeDependentFlowOf_eq_self_of_forall_eq_zero (hX.of_le (by simp)) (fun u ↦ hz u y) s t
  refine ⟨_, ContMDiffAt.mfderiv (f := fun r : ℝ × ℝ × N ↦ timeDependentFlowOf X r.1 r.2.1)
    (g := fun r ↦ g r.2.2) (x₀ := r₀) (m := ∞) (n := ∞)
    (contMDiffAt_timeDependentFlowOf_comp (n := ⊤) le_top hX
      (σ := fun z : (ℝ × ℝ × N) × M ↦ z.1.1) (τ := fun z ↦ z.1.2.1) (c := fun z ↦ z.2)
      contMDiffAt_fst.fst contMDiffAt_fst.snd.fst contMDiffAt_snd
      (mem_timeDependentFlowDomain_of_forall_eq_zero (fun u ↦ hz u r₀.2.2) _ _))
    ((hg.comp (contMDiff_snd.comp contMDiff_snd)) r₀) (by simp), fun s t y ↦ ?_⟩
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates]
  -- The flow fixes `g y`, at which the left coordinate change is taken.
  have hT {z₀ w₀ z w : M} (h₀ : z₀ = w₀) (h : z = w) :
      ((trivializationAt E (TangentSpace I) z₀).continuousLinearMapAt ℝ z : E →L[ℝ] E) =
        (trivializationAt E (TangentSpace I) w₀).continuousLinearMapAt ℝ w := by
    subst h₀ h; rfl
  exact congrArg (fun A : E →L[ℝ] E ↦ A.comp
    ((mfderiv I I (timeDependentFlowOf X s t) (g y) : E →L[ℝ] E).comp
      ((trivializationAt E (TangentSpace I) (g r₀.2.2)).symmL ℝ (g y))))
    (hT (hfix _ _ _) (hfix s t y))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
/-- The derivative in the second variable, on the diagonal, of a smooth function of two times and
a parameter is smooth in the time and the parameter. -/
private theorem contMDiffAt_deriv_diagonal {D : ℝ × ℝ × N → E →L[ℝ] E} {p₀ : ℝ × N}
    (hD : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) 𝓘(ℝ, E →L[ℝ] E) ∞ D (p₀.1, p₀.1, p₀.2)) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun p : ℝ × N ↦ deriv (fun τ ↦ D (p.1, τ, p.2)) p.1) p₀ := by
  have h := ContMDiffAt.mfderiv (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E →L[ℝ] E))
    (f := fun (p : ℝ × N) (τ : ℝ) ↦ D (p.1, τ, p.2)) (g := fun p ↦ p.1) (x₀ := p₀) (m := ∞)
    (n := ∞) (hD.comp (p₀, p₀.1) (f := fun z : (ℝ × N) × ℝ ↦ (z.1.1, z.2, z.1.2))
      (contMDiffAt_fst.fst.prodMk (contMDiffAt_snd.prodMk contMDiffAt_fst.snd)))
    contMDiffAt_fst (by simp)
  -- `erw`: the charted-space instances of the model spaces `ℝ` and `E →L[ℝ] E` in `h` are not
  -- syntactically those of `inTangentCoordinates_model_space`.
  erw [inTangentCoordinates_model_space (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E →L[ℝ] E))] at h
  refine (h.clm_apply (contMDiffAt_const (c := (1 : ℝ)))).congr_of_eventuallyEq
    (Eventually.of_forall fun p ↦ ?_)
  simp only [mfderiv_eq_fderiv]
  -- The identifications of the tangent spaces of the model spaces with the model spaces are the
  -- identity, and `fderiv ℝ f t 1` is `deriv f t` by definition (`fderiv_apply_one_eq_deriv`).
  rfl

/-- **The linearization along a family of rest points is smooth.** Let `X` be a jointly smooth
time-dependent vector field and `g : N → M` a smooth map with `X_u(g y) = 0` for every time `u`
and every `y`. Then the linearization `L_u(g y)` of `X_u` at `g y`, the derivative at the chart
image of `g y` of the coordinate expression of `X_u` in the preferred chart at `g y`, is a smooth
function of `(u, y)` in tangent coordinates. -/
theorem contMDiffAt_inTangentCoordinates_fderiv_mpullbackWithin_of_forall_eq_zero
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun q : ℝ × M ↦ (⟨q.2, X q.1 q.2⟩ : TangentBundle I M)))
    {g : N → M} (hg : ContMDiff J I ∞ g) (hz : ∀ u y, X u (g y) = 0) (p₀ : ℝ × N) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTangentCoordinates I I (fun p : ℝ × N ↦ g p.2) (fun p ↦ g p.2)
        (fun p ↦ ((fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I (g p.2)).symm
          (X p.1) (range I)) (extChartAt I (g p.2) (g p.2)) : E →L[ℝ] E) :
            TangentSpace I (g p.2) →L[ℝ] TangentSpace I (g p.2))) p₀) p₀ := by
  -- The differentials `dφ_{s,t}(g y)`, in tangent coordinates at `(t₀, t₀, y₀)`, are smooth in
  -- `(s, t, y)`, and so is their derivative in the second time on the diagonal.
  obtain ⟨D, hD, hDeq⟩ :=
    exists_contMDiffAt_comp_mfderiv_timeDependentFlowOf hX hg hz (p₀.1, p₀.1, p₀.2)
  refine (contMDiffAt_deriv_diagonal hD).congr_of_eventuallyEq
    (Eventually.of_forall fun p ↦ ?_)
  -- The coordinate changes depend on the point alone, so they commute with the time derivative.
  set Φ : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
    (ContinuousLinearMap.compL ℝ E E E
      ((trivializationAt E (TangentSpace I) (g p₀.2)).continuousLinearMapAt ℝ (g p.2))).comp
      ((ContinuousLinearMap.compL ℝ E E E).flip
        ((trivializationAt E (TangentSpace I) (g p₀.2)).symmL ℝ (g p.2)))
  have h := Φ.hasFDerivAt.comp_hasDerivAt p.1
    (hasDerivAt_mfderiv_timeDependentFlowOf_self_of_forall_eq_zero (hX.of_le (by simp))
      (fun u ↦ hz u p.2) p.1)
  -- Beta-reduce the function given by `contMDiffAt_deriv_diagonal`.
  change _ = deriv (fun τ ↦ D (p.1, τ, p.2)) p.1
  rw [show (fun τ ↦ D (p.1, τ, p.2)) = Φ ∘ fun τ ↦
      (mfderiv I I (timeDependentFlowOf X p.1 τ) (g p.2) : E →L[ℝ] E) from
    funext fun τ ↦ hDeq p.1 τ p.2, h.deriv]
  -- Both sides are the linearization composed with the coordinate changes at `g p.2`, by the
  -- definition of `inTangentCoordinates`.
  rfl

end TauCeti
