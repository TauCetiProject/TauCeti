/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Path.Tube
public import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
public import TauCeti.Geometry.Manifold.VectorField.Suspension
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorField.Chart.Related
import TauCeti.Geometry.Manifold.VectorField.LocalDiffeomorph
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Vector fields read in a tube around a path

Let `Θ` be a tube from `x` to `y` in a manifold `N` (`TauCeti.IsPathTube`), a diffeomorphism
`(s, v) ↦ (s, θ_s v)` from a neighbourhood of `ℝ × {0}` in `ℝ × E` onto an open subset of `ℝ × N`.
Let `X s` be a vector field on `N` depending on the time `s`. The **field in the tube**
`Y = pathTubeField J Θ X` is the time-dependent field on `E` for which `Θ` carries `∂_s + Y` to
`∂_s + X`. So a map `ξ : ℝ → E` satisfies `ξ' s = Y (s, ξ s)` exactly when the path
`β s = θ_s (ξ s)` that it describes satisfies `β' s = X s (β s)`.

Suppose that near `-∞` the field `X s` is a fixed field vanishing at `x`, and near `+∞` a fixed
field vanishing at `y`; this holds for a field independent of time with zeros `x` and `y`. Then `Y`
does not depend on the time near `±∞`, and vanishes at the origin there. At these times
`Y (s, ·)` is the pullback of the field on `N` by the coordinates `θ_s` at `x` or at `y`. So if the
field is `C¹` and `N` has no boundary, the derivative of `Y (s, ·)` at the origin is conjugate to
the linearization of the field on `N` at this zero.

## Main definitions

* `TauCeti.pathTubeField`: a time-dependent vector field on a manifold, read in a tube.

## Main results

* `TauCeti.IsPathTube.contDiffOn_pathTubeField`: the field in a tube is as regular as the field on
  the manifold.
* `TauCeti.IsPathTube.hasMFDerivAt_snd_apply_iff`: the integral curves of the two fields correspond.
* `TauCeti.IsPathTube.hasDerivAt_symm_apply_snd`: a trajectory on the manifold, read in a tube
  containing its graph, is a trajectory of the field in the tube.
* `TauCeti.IsPathTube.pathTubeField_sub_pathTubeField`,
  `TauCeti.IsPathTube.hasMFDerivAt_iff_hasDerivAt_symm`: the difference of two fields in a tube, and
  the velocity of any path read in a tube.
* `TauCeti.IsPathTube.pathTubeField_transition`: the transformation law under a change of tube.
* `TauCeti.IsPathTube.exists_forall_isStationaryAtEnds_pathTubeField`: the field in a tube is
  stationary near `±∞` and vanishes at the origin there.
* `TauCeti.IsPathTube.eventually_atBot_exists_vectorFieldChartDerivative_apply_eq`,
  `TauCeti.IsPathTube.eventually_atTop_exists_vectorFieldChartDerivative_apply_eq`: its derivative
  at the origin near `±∞` is conjugate to the linearization of the field on the manifold.
* `TauCeti.IsPathTube.pathTubeField_sub_pathTubeField`: the difference of two fields in a tube is
  the difference of the fields on the manifold, in the coordinates of tangent vectors in the tube.

## References

* M. Schwarz, *Morse Homology*, Progress in Mathematics 111, Birkhäuser, 1993, Section 2.1 and
  Appendix A.
-/

public section

noncomputable section

open Filter Set VectorField
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] {x y : N}

variable (J) in
/-- A time-dependent vector field `X` on a manifold, **read in a tube** `Θ`: the space component of
the pullback by `Θ` of the suspension `(s, n) ↦ (1, X s n)`. On the domain of the tube the time
component of this pullback is `1` (`TauCeti.IsPathTube.mfderiv_apply_pathTubeField`). -/
def pathTubeField (Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N))
    (X : ℝ → (n : N) → TangentSpace J n) (z : ℝ × E) : E :=
  (mpullback (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod J) Θ (timeDependentSuspensionField X) z).2

/-- The field in a tube is the space component of the pullback of the suspension of the field on the
manifold. -/
theorem pathTubeField_def (Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N))
    (X : ℝ → (n : N) → TangentSpace J n) (z : ℝ × E) :
    pathTubeField J Θ X z =
      (mpullback (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod J) Θ (timeDependentSuspensionField X) z).2 :=
  (rfl)

namespace IsPathTube

variable {Θ Θ' : OpenPartialHomeomorph (ℝ × E) (ℝ × N)} {X : ℝ → (n : N) → TangentSpace J n}

private theorem mdifferentiableAt (h : IsPathTube J x y Θ) {z : ℝ × E} (hz : z ∈ Θ.source) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod J) Θ z :=
  (h.contMDiffOn.contMDiffAt (Θ.open_source.mem_nhds hz)).mdifferentiableAt (by simp)

/-- **The field in a tube is related to the field on the manifold by the tube**: the derivative of
the tube `Θ` at `z` sends `(1, Y z)`, for the field `Y` in the tube, to `(1, X)` at `Θ z`. -/
theorem mfderiv_apply_pathTubeField (h : IsPathTube J x y Θ) {z : ℝ × E} (hz : z ∈ Θ.source) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod J) Θ z (1, pathTubeField J Θ X z) =
      timeDependentSuspensionField X (Θ z) := by
  have h₁ := (h.isLocalDiffeomorphAt hz).mfderiv_mpullback_apply (by simp)
    (timeDependentSuspensionField X)
  have h₂ := h.mfderiv_apply_fst hz
    (mpullback (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod J) Θ (timeDependentSuspensionField X) z)
  rw [h₁, timeDependentSuspensionField_fst] at h₂
  rw [← h₁]
  congr 1
  exact Prod.ext h₂ (pathTubeField_def Θ X z)

/-- The field in a tube is determined by its image under the derivative of the tube. -/
theorem pathTubeField_eq_of_mfderiv_apply_eq (h : IsPathTube J x y Θ) {z : ℝ × E}
    (hz : z ∈ Θ.source) {t : ℝ} {v : E}
    (hv : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod J) Θ z (t, v) =
      timeDependentSuspensionField X (Θ z)) : pathTubeField J Θ X z = v := by
  have hinj := ((h.isLocalDiffeomorphAt hz).isInvertible_mfderiv (by simp)).injective
  exact congrArg Prod.snd (hinj ((h.mfderiv_apply_pathTubeField hz).trans hv.symm))

/-- **The difference of two fields in a tube** is the difference of the fields on the manifold, in
the coordinates of the tube on tangent vectors. The derivative in time of the space component of the
tube, which enters each field in the tube, does not depend on the field on the manifold, so it
cancels. -/
theorem pathTubeField_sub_pathTubeField (h : IsPathTube J x y Θ)
    (X X' : ℝ → (n : N) → TangentSpace J n) {s : ℝ} {v : E} (hv : (s, v) ∈ Θ.source) :
    pathTubeField J Θ X (s, v) - pathTubeField J Θ X' (s, v) =
      pathTubeTangentCoord J Θ s (Θ (s, v)).2 (X s (Θ (s, v)).2 - X' s (Θ (s, v)).2) := by
  have key := (map_sub (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod J) Θ (s, v))
    (1, pathTubeField J Θ X (s, v)) (1, pathTubeField J Θ X' (s, v))).trans
      (congrArg₂ (· - ·) (h.mfderiv_apply_pathTubeField hv) (h.mfderiv_apply_pathTubeField hv))
  have hz : ((0 : ℝ), pathTubeField J Θ X (s, v) - pathTubeField J Θ X' (s, v)) =
      (1, pathTubeField J Θ X (s, v)) - (1, pathTubeField J Θ X' (s, v)) := by simp
  refine (h.pathTubeTangentCoord_mfderiv_apply hv _).symm.trans (congrArg _ ?_)
  have hsnd (X : ℝ → (n : N) → TangentSpace J n) :
      (timeDependentSuspensionField X (Θ (s, v))).2 = X s (Θ (s, v)).2 := by
    rw [timeDependentSuspensionField_snd, h.fst_apply hv]
  -- The tangent space of `ℝ × N` at a point is by definition the product `ℝ × E`, so the second
  -- component of a difference of tangent vectors is the difference of their second components.
  -- `Prod.snd_sub` cannot be rewritten here, since the subtraction is that of the tangent space.
  exact (congrArg Prod.snd ((congrArg _ hz).trans key)).trans
    (congrArg₂ (· - ·) (hsnd X) (hsnd X'))

/-- **The field in a tube is as regular as the field on the manifold.** -/
theorem contDiffOn_pathTubeField [IsManifold J 1 N] {n : ℕ∞} (h : IsPathTube J x y Θ)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent n
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N)) :
    ContDiffOn ℝ n (pathTubeField J Θ X) Θ.source := by
  intro z hz
  have h₁ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).tangent n
      (fun z ↦ (⟨z, mpullback (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod J) Θ
        (timeDependentSuspensionField X) z⟩ :
          TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (ℝ × E))) z := by
    refine ((h.isLocalDiffeomorphAt hz).contMDiffAt_iff_of_related (by exact_mod_cast le_top)
      ?_).1 (contMDiff_timeDependentSuspensionField hX (Θ z))
    filter_upwards [Θ.open_source.mem_nhds hz] with w hw
    exact (h.isLocalDiffeomorphAt hw).mfderiv_mpullback_apply (by simp) _
  have h₂ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) n (pathTubeField J Θ X) z := by
    have h₃ := ((contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E) (n := n)).comp
      ((contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, E)) (n := ∞)).contMDiff_tangentMap
        (m := n) (by exact_mod_cast le_top))).contMDiffAt.comp z h₁
    refine h₃.congr_of_eventuallyEq (.of_forall fun w ↦ ?_)
    dsimp only [Function.comp, tangentMap]
    exact (pathTubeField_def Θ X w).trans (mfderiv_snd_apply w _).symm
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt] at h₂
  exact h₂.contDiffWithinAt

/-- The velocity of the path `t ↦ (Θ (t, ξ t)).2` described by a differentiable map `ξ` in a
tube. -/
private theorem hasMFDerivAt_snd_apply (h : IsPathTube J x y Θ) {ξ : ℝ → E} {s : ℝ}
    (hξ : (s, ξ s) ∈ Θ.source) {w : E} (hw : HasDerivAt ξ w s) :
    HasMFDerivAt 𝓘(ℝ, ℝ) J (fun t ↦ (Θ (t, ξ t)).2) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod J) Θ (s, ξ s) (1, w)).2) := by
  have h₁ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun t ↦ (t, ξ t)) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ), w)) :=
    HasMFDerivAt.prodMk_curve (hasDerivAt_id s).hasFDerivAt.hasMFDerivAt
      hw.hasFDerivAt.hasMFDerivAt
  exact (((h.mdifferentiableAt hξ).hasMFDerivAt.comp s h₁).congr_mfderiv
    (ContinuousLinearMap.comp_smulRight ..)).snd_curve

/-- **Integral curves in a tube.** Let `ξ : ℝ → E` have its graph in the domain of the tube near the
time `s`. The path `t ↦ (Θ (t, ξ t)).2` on the manifold has velocity `X s` at time `s` exactly when
`ξ` has as derivative the field in the tube. -/
theorem hasMFDerivAt_snd_apply_iff (h : IsPathTube J x y Θ) {ξ : ℝ → E}
    {s : ℝ} (hξ : ∀ᶠ t in 𝓝 s, (t, ξ t) ∈ Θ.source) :
    HasMFDerivAt 𝓘(ℝ, ℝ) J (fun t ↦ (Θ (t, ξ t)).2) s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (Θ (s, ξ s)).2)) ↔
      HasDerivAt ξ (pathTubeField J Θ X (s, ξ s)) s := by
  have hs := hξ.self_of_nhds
  have ht : (Θ (s, ξ s)).1 = s := h.fst_apply hs
  constructor
  · intro hβ
    -- The path `ξ` is differentiable, since it is `(Θ⁻¹ (t, β t)).2`.
    have hsymm := (h.contMDiffOn_symm.contMDiffAt (Θ.open_target.mem_nhds
      (Θ.map_source hs))).mdifferentiableAt (by simp)
    rw [h.apply_mk hs] at hsymm
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t ↦ (Θ.symm (t, (Θ (t, ξ t)).2)).2) s :=
      (hsymm.comp s (mdifferentiableAt_id.prodMk hβ.mdifferentiableAt)).snd
    have hfun : ξ =ᶠ[𝓝 s] fun t ↦ (Θ.symm (t, (Θ (t, ξ t)).2)).2 := by
      filter_upwards [hξ] with t ht
      rw [← h.apply_mk ht, Θ.left_inv ht]
    have hξ' := (hd.differentiableAt.congr_of_eventuallyEq hfun).hasDerivAt
    -- Its derivative `w` satisfies `dΘ (1, w) = (1, X)`, which characterizes the field.
    have hw := (Manifold.hasMFDerivAt_curve_iff.1 (h.hasMFDerivAt_snd_apply hs hξ')).2.unique
      (Manifold.hasMFDerivAt_curve_iff.1 hβ).2
    rwa [h.pathTubeField_eq_of_mfderiv_apply_eq hs (t := 1) (v := deriv ξ s)
      (Prod.ext ((h.mfderiv_apply_fst hs (1, deriv ξ s)).trans
          (timeDependentSuspensionField_fst X _).symm)
        (hw.trans (by rw [timeDependentSuspensionField_snd, ht])))]
  · intro hξ'
    have h₁ := h.hasMFDerivAt_snd_apply hs hξ'
    rwa [h.mfderiv_apply_pathTubeField hs, timeDependentSuspensionField_snd, ht] at h₁

/-- In a tube, a trajectory of a vector field on the manifold is a trajectory of the field read in
the tube. -/
theorem hasDerivAt_symm_apply_snd (h : IsPathTube J x y Θ) {β : ℝ → N}
    (hβΘ : ∀ s, (s, β s) ∈ Θ.target)
    (hβ : ∀ s, HasMFDerivAt 𝓘(ℝ, ℝ) J β s ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (β s)))) (s : ℝ) :
    HasDerivAt (fun t ↦ (Θ.symm (t, β t)).2)
      (pathTubeField J Θ X (s, (Θ.symm (s, β s)).2)) s := by
  have hmem (t : ℝ) : (t, (Θ.symm (t, β t)).2) ∈ Θ.source :=
    h.symm_apply_mk (hβΘ t) ▸ Θ.map_target (hβΘ t)
  have hval (t : ℝ) : (Θ (t, (Θ.symm (t, β t)).2)).2 = β t := by
    rw [← h.symm_apply_mk (hβΘ t), Θ.right_inv (hβΘ t)]
  have key : ∀ γ : ℝ → N, γ = β →
      HasMFDerivAt 𝓘(ℝ, ℝ) J γ s ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (γ s))) := by
    rintro _ rfl
    exact hβ s
  exact (h.hasMFDerivAt_snd_apply_iff (ξ := fun t ↦ (Θ.symm (t, β t)).2) (.of_forall hmem)).1
    (key _ (funext hval))

/-- **The velocity of a path, read in a tube.** Let the graph of `β : ℝ → N` lie in the image of the
tube near the time `s`, and let `X` be any time-dependent field on `N`. The path `β` has velocity
`V` at `s` exactly when its coordinate expression `t ↦ (Θ⁻¹ (t, β t)).2` has as derivative at `s`
the field `X` in the tube plus the coordinates of the tangent vector `V - X s (β s)`. -/
theorem hasMFDerivAt_iff_hasDerivAt_symm (h : IsPathTube J x y Θ)
    (X : ℝ → (n : N) → TangentSpace J n) {β : ℝ → N} {s : ℝ}
    (hβ : ∀ᶠ t in 𝓝 s, (t, β t) ∈ Θ.target) (V : TangentSpace J (β s)) :
    HasMFDerivAt 𝓘(ℝ, ℝ) J β s ((1 : ℝ →L[ℝ] ℝ).smulRight V) ↔
      HasDerivAt (fun t ↦ (Θ.symm (t, β t)).2) (pathTubeField J Θ X (s, (Θ.symm (s, β s)).2) +
        pathTubeTangentCoord J Θ s (β s) (V - X s (β s))) s := by
  classical
  have hsource : ∀ᶠ t in 𝓝 s, (t, (Θ.symm (t, β t)).2) ∈ Θ.source := by
    filter_upwards [hβ] with t ht
    simpa using (Θ.slice (fun _ hz ↦ h.fst_apply hz) t).map_target (by simpa using ht)
  have hval : (fun t ↦ (Θ (t, (Θ.symm (t, β t)).2)).2) =ᶠ[𝓝 s] β := by
    filter_upwards [hβ] with t ht
    simpa using (Θ.slice (fun _ hz ↦ h.fst_apply hz) t).right_inv (by simpa using ht)
  have hs : (Θ (s, (Θ.symm (s, β s)).2)).2 = β s := hval.self_of_nhds
  -- Apply the criterion for integral curves to a field with value `V` at the point `β s`.
  let X' : ℝ → (n : N) → TangentSpace J n := fun _ ↦ Function.update 0 (β s) V
  have hX' : X' s (β s) = V := Function.update_self ..
  have hsub := h.pathTubeField_sub_pathTubeField X' X hsource.self_of_nhds
  rw [hs, hX', sub_eq_iff_eq_add'] at hsub
  rw [← hsub, ← h.hasMFDerivAt_snd_apply_iff (X := X') hsource]
  -- The base points `(Θ (s, (Θ⁻¹ (s, β s)).2)).2` and `β s` are equal, but not by definition. The
  -- tangent spaces there are both `E` by definition, so the two velocities are compared in `E`.
  have hL : (1 : ℝ →L[ℝ] ℝ).smulRight (X' s (Θ (s, (Θ.symm (s, β s)).2)).2 : E) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (V : E) := by
    rw [hs, hX']
  -- `hL` serves here as an equality of linear maps into the tangent space at either base point.
  exact ⟨fun H ↦ (H.congr_of_eventuallyEq_abuse hval).congr_mfderiv hL.symm,
    fun H ↦ (H.congr_of_eventuallyEq_abuse hval.symm).congr_mfderiv hL⟩

/-- Where a tube does not depend on the time, the derivative of its time slice sends the field in
the tube to the field on the manifold. -/
private theorem apply_pathTubeField_of_hasMFDerivAt (h : IsPathTube J x y Θ) {s : ℝ} {v : E}
    (hv : (s, v) ∈ Θ.source)
    (hs : ∀ᶠ t in 𝓝 s, ∀ w, (t, w) ∈ Θ.source → (Θ (t, w)).2 = (Θ (s, w)).2) {L : E →L[ℝ] E}
    (hL : HasMFDerivAt 𝓘(ℝ, E) J (fun w ↦ (Θ (s, w)).2) v L) :
    L (pathTubeField J Θ X (s, v)) = X s (Θ (s, v)).2 := by
  have hsnd : (fun q ↦ (Θ q).2) =ᶠ[𝓝 (s, v)] (fun w ↦ (Θ (s, w)).2) ∘ Prod.snd := by
    filter_upwards [Θ.open_source.mem_nhds hv, hs.prod_inl_nhds v] with ⟨t, w⟩ htw ht
      using ht w htw
  have key := (h.mdifferentiableAt hv).mfderiv_snd_apply (1, pathTubeField J Θ X (s, v))
  rw [hsnd.mfderiv_eq, mfderiv_comp_snd, hL.mfderiv, h.mfderiv_apply_pathTubeField hv,
    timeDependentSuspensionField_snd, h.fst_apply hv] at key
  -- The left side of `key` is the composite `L ∘ snd` evaluated at `(1, Y (s, v))`, for the field
  -- `Y` in the tube, followed by the cast between the tangent spaces at two expressions for the
  -- point `(Θ (s, v)).2`, which is the identity by definition. The factors are typed on tangent
  -- spaces, while `L` is a map `E →L[ℝ] E`, so `ContinuousLinearMap.comp_apply` and
  -- `ContinuousLinearMap.coe_snd'` do not rewrite; the evaluation to `L (Y (s, v))` is
  -- definitional.
  exact key

omit [NormedSpace ℝ E] in
/-- A tube does not depend on the time near a time inside one of the two ends. -/
private theorem eventually_forall_snd_apply_eq {a b : ℝ}
    (hs : IsStationaryAtEnds a b Θ.source (fun z ↦ (Θ z).2)) {s : ℝ} (hsab : s < a ∨ b < s) :
    ∀ᶠ t in 𝓝 s, ∀ w, (t, w) ∈ Θ.source → (Θ (t, w)).2 = (Θ (s, w)).2 := by
  have hle := hs.le
  have : ∀ᶠ t in 𝓝 s, max a (min b t) = max a (min b s) := by
    rcases hsab with hsa | hsb
    · filter_upwards [Iio_mem_nhds hsa] with t (ht : t < a)
      grind
    · filter_upwards [Ioi_mem_nhds hsb] with t (ht : b < t)
      grind
  filter_upwards [this] with t ht w hw using hs.apply_mk_of_clamp_eq ht hw

/-- Two times in the same end give the same field in the tube, if the field on the manifold is the
same at these times. -/
private theorem pathTubeField_eq_of_clamp_eq (h : IsPathTube J x y Θ) {a b : ℝ}
    (hs : IsStationaryAtEnds a b Θ.source (fun z ↦ (Θ z).2)) {s t : ℝ} (hsab : s < a ∨ b < s)
    (htab : t < a ∨ b < t) (hst : max a (min b s) = max a (min b t)) (hX : X s = X t) {v : E}
    (hv : (s, v) ∈ Θ.source) : pathTubeField J Θ X (s, v) = pathTubeField J Θ X (t, v) := by
  have hv' : (t, v) ∈ Θ.source := (hs.mk_mem_iff_of_clamp_eq hst v).1 hv
  obtain ⟨e, he⟩ := h.exists_continuousLinearEquiv_hasMFDerivAt hv
  have he' : HasMFDerivAt 𝓘(ℝ, E) J (fun w ↦ (Θ (t, w)).2) v (e : E →L[ℝ] E) := by
    refine he.congr_of_eventuallyEq_abuse ?_
    filter_upwards [(Continuous.prodMk_right t).continuousAt.preimage_mem_nhds
      (Θ.open_source.mem_nhds hv')] with w hw using hs.apply_mk_of_clamp_eq hst.symm hw
  have h₁ := h.apply_pathTubeField_of_hasMFDerivAt (X := X) hv
    (eventually_forall_snd_apply_eq hs hsab) he
  have h₂ := h.apply_pathTubeField_of_hasMFDerivAt (X := X) hv'
    (eventually_forall_snd_apply_eq hs htab) he'
  have hval : (Θ (s, v)).2 = (Θ (t, v)).2 := hs.apply_mk_of_clamp_eq hst hv
  rw [hX, hval] at h₁
  exact e.injective (h₁.trans h₂.symm)

/-- Inside an end, the field in a tube vanishes at the origin when the field on the manifold
vanishes at the end point. -/
private theorem pathTubeField_mk_zero (h : IsPathTube J x y Θ) {a b : ℝ}
    (hs : IsStationaryAtEnds a b Θ.source (fun z ↦ (Θ z).2)) {s : ℝ} (hsab : s < a ∨ b < s)
    (hX : X s (Θ (s, 0)).2 = 0) : pathTubeField J Θ X (s, 0) = 0 := by
  obtain ⟨e, he⟩ := h.exists_continuousLinearEquiv_hasMFDerivAt (h.mk_zero_mem s)
  have h₁ := h.apply_pathTubeField_of_hasMFDerivAt (X := X) (h.mk_zero_mem s)
    (eventually_forall_snd_apply_eq hs hsab) he
  rw [hX] at h₁
  exact e.map_eq_zero_iff.1 h₁

/-- **The field in a tube is stationary near `±∞`** and vanishes at the origin there, when the field
on the manifold is near `-∞` a fixed field vanishing at `x`, and near `+∞` a fixed field vanishing
at `y`. The times past which this holds can be taken as large as wished. -/
theorem exists_forall_isStationaryAtEnds_pathTubeField (h : IsPathTube J x y Θ)
    {Xminus Xplus : (n : N) → TangentSpace J n} (hbot : ∀ᶠ s in atBot, X s = Xminus)
    (htop : ∀ᶠ s in atTop, X s = Xplus) (hx : Xminus x = 0) (hy : Xplus y = 0) :
    ∃ a b : ℝ, ∀ a' ≤ a, ∀ b', b ≤ b' →
      IsStationaryAtEnds a' b' Θ.source (pathTubeField J Θ X) ∧
        pathTubeField J Θ X (a', 0) = 0 ∧ pathTubeField J Θ X (b', 0) = 0 := by
  obtain ⟨a₀, b₀, h₀⟩ := h.exists_forall_isStationaryAtEnds
  obtain ⟨a₁, ha₁⟩ := eventually_atBot.1 hbot
  obtain ⟨b₁, hb₁⟩ := eventually_atTop.1 htop
  refine ⟨min a₀ a₁ - 1, max b₀ b₁ + 1, fun a' ha b' hb ↦ ?_⟩
  obtain ⟨hs, -, -⟩ := h₀ (min a₀ a₁) (min_le_left _ _) (max b₀ b₁) (le_max_left _ _)
  have haX : ∀ s ≤ min a₀ a₁, X s = Xminus := fun s hs ↦ ha₁ s (hs.trans (min_le_right _ _))
  have hbX : ∀ s, max b₀ b₁ ≤ s → X s = Xplus := fun s hs ↦ hb₁ s ((le_max_right _ _).trans hs)
  have hxa := (h₀ a' (by linarith [min_le_left a₀ a₁]) b' (by linarith [le_max_left b₀ b₁])).2
  have hle := hs.le
  set a := min a₀ a₁
  set b := max b₀ b₁
  have hs' := hs.mono (a' := a') (b' := b') (by linarith) (by linarith)
  refine ⟨⟨hs'.le, hs'.mk_mem_iff, fun {s v} hv ↦ ?_, hs'.left_mem, hs'.right_mem⟩, ?_, ?_⟩
  · -- The time `s` is moved only if it lies in one of the two ends.
    rcases lt_or_ge s a' with hsa | hsa
    · rw [min_eq_right (by linarith), max_eq_left hsa.le]
      exact h.pathTubeField_eq_of_clamp_eq hs (.inl (by linarith)) (.inl (by linarith))
        (by grind) (by rw [haX s (by linarith), haX a' (by linarith)]) hv
    rcases lt_or_ge b' s with hsb | hsb
    · rw [min_eq_left hsb.le, max_eq_right hs'.le]
      exact h.pathTubeField_eq_of_clamp_eq hs (.inr (by linarith)) (.inr (by linarith))
        (by grind) (by rw [hbX s (by linarith), hbX b' (by linarith)]) hv
    · rw [min_eq_right hsb, max_eq_right hsa]
  · exact h.pathTubeField_mk_zero hs (.inl (by linarith))
      (by rw [hxa.1, haX a' (by linarith), hx])
  · exact h.pathTubeField_mk_zero hs (.inr (by linarith))
      (by rw [hxa.2, hbX b' (by linarith), hy])

/-- Inside an end, the field in a tube has at the origin a derivative conjugate to the linearization
of the field on the manifold at the end point. -/
private theorem exists_vectorFieldChartDerivative_apply_eq [J.Boundaryless] [IsManifold J 1 N]
    (h : IsPathTube J x y Θ) {a b : ℝ}
    (hs : IsStationaryAtEnds a b Θ.source (fun z ↦ (Θ z).2)) {s : ℝ} (hsab : s < a ∨ b < s)
    {n : N} (hn : (Θ (s, 0)).2 = n) (hXn : X s n = 0)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N)) :
    ∃ e : E ≃L[ℝ] E, ∀ v, vectorFieldChartDerivative J (X s) n (e v) =
      e (fderiv ℝ (fun w ↦ pathTubeField J Θ X (s, w)) 0 v) := by
  subst hn
  obtain ⟨e, he⟩ := h.exists_continuousLinearEquiv_hasMFDerivAt (h.mk_zero_mem s)
  refine ⟨e, fun v ↦ ?_⟩
  have hθ : ContMDiffAt 𝓘(ℝ, E) J 1 (fun w ↦ (Θ (s, w)).2) 0 :=
    contMDiffAt_snd.comp 0 (((h.contMDiffOn.contMDiffAt (Θ.open_source.mem_nhds
      (h.mk_zero_mem s))).of_le (by simp)).comp 0
        (contMDiffAt_const.prodMk contMDiffAt_id))
  have hV : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun w ↦ (⟨w, pathTubeField (E := E) J Θ X (s, w)⟩ : TangentBundle 𝓘(ℝ, E) E)) 0 := by
    refine (contMDiffAt_vectorSpace_iff_contDiffAt.2 ?_).mdifferentiableAt one_ne_zero
    exact ((h.contDiffOn_pathTubeField hX).contDiffAt (Θ.open_source.mem_nhds
      (h.mk_zero_mem s))).comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  have hV' : MDifferentiableAt J J.tangent
      (fun n ↦ (⟨n, X s n⟩ : TangentBundle J N)) (Θ (s, 0)).2 :=
    ((hX.comp (contMDiff_const.prodMk contMDiff_id)) _).mdifferentiableAt one_ne_zero
  have key := vectorFieldChartDerivative_mfderiv_apply_of_eventually_related
    (V := fun w ↦ pathTubeField (E := E) J Θ X (s, w)) (V' := X s) hθ hV hV'
    (h.pathTubeField_mk_zero hs hsab hXn) (by
      filter_upwards [(Continuous.prodMk_right s).continuousAt.preimage_mem_nhds
        (Θ.open_source.mem_nhds (h.mk_zero_mem s))] with w hw
      obtain ⟨e', he'⟩ := h.exists_continuousLinearEquiv_hasMFDerivAt hw
      rw [he'.mfderiv]
      exact h.apply_pathTubeField_of_hasMFDerivAt hw (eventually_forall_snd_apply_eq hs hsab) he')
    v
  rw [he.mfderiv] at key
  exact key.trans (congrArg e (DFunLike.congr_fun
    (vectorFieldChartDerivative_modelSpace (𝕜 := ℝ)
      (fun w ↦ pathTubeField (E := E) J Θ X (s, w)) 0) v))

/-- **The linearization of the field in a tube near `-∞`.** At all times near `-∞`, the derivative
at the origin of the field in the tube is conjugate to the linearization at `x` of the limit field
on the manifold, a field vanishing at `x`. -/
theorem eventually_atBot_exists_vectorFieldChartDerivative_apply_eq [J.Boundaryless]
    [IsManifold J 1 N] (h : IsPathTube J x y Θ)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N))
    {Xminus : (n : N) → TangentSpace J n} (hbot : ∀ᶠ s in atBot, X s = Xminus)
    (hx : Xminus x = 0) :
    ∀ᶠ s in atBot, ∃ e : E ≃L[ℝ] E, ∀ v, vectorFieldChartDerivative J Xminus x (e v) =
      e (fderiv ℝ (fun w ↦ pathTubeField J Θ X (s, w)) 0 v) := by
  obtain ⟨a, b, h₀⟩ := h.exists_forall_isStationaryAtEnds
  filter_upwards [hbot, eventually_lt_atBot a] with s hs hsa
  have hn : (Θ (s, 0)).2 = x := by rw [(h₀ s hsa.le b le_rfl).2.1]
  exact hs ▸ h.exists_vectorFieldChartDerivative_apply_eq (h₀ a le_rfl b le_rfl).1 (.inl hsa) hn
    (by rw [hs, hx]) hX

/-- **The linearization of the field in a tube near `+∞`.** At all times near `+∞`, the derivative
at the origin of the field in the tube is conjugate to the linearization at `y` of the limit field
on the manifold, a field vanishing at `y`. -/
theorem eventually_atTop_exists_vectorFieldChartDerivative_apply_eq [J.Boundaryless]
    [IsManifold J 1 N] (h : IsPathTube J x y Θ)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N))
    {Xplus : (n : N) → TangentSpace J n} (htop : ∀ᶠ s in atTop, X s = Xplus)
    (hy : Xplus y = 0) :
    ∀ᶠ s in atTop, ∃ e : E ≃L[ℝ] E, ∀ v, vectorFieldChartDerivative J Xplus y (e v) =
      e (fderiv ℝ (fun w ↦ pathTubeField J Θ X (s, w)) 0 v) := by
  obtain ⟨a, b, h₀⟩ := h.exists_forall_isStationaryAtEnds
  filter_upwards [htop, eventually_gt_atTop b] with s hs hsb
  have hn : (Θ (s, 0)).2 = y := by rw [(h₀ a le_rfl s hsb.le).2.2]
  exact hs ▸ h.exists_vectorFieldChartDerivative_apply_eq (h₀ a le_rfl b le_rfl).1 (.inr hsb) hn
    (by rw [hs, hy]) hX

/-- **The transformation law under a change of tube.** If `τ` is the change of coordinates from the
tube `Θ` to the tube `Θ'`, then `(s, v) ↦ (s, τ (s, v))` carries `∂_s + Y` to `∂_s + Y'`, for the
fields `Y` and `Y'` in the two tubes. -/
theorem pathTubeField_transition (h : IsPathTube J x y Θ) (h' : IsPathTube J x y Θ') {s : ℝ} {v : E}
    (hv : (s, v) ∈ (Θ.trans Θ'.symm).source) :
    pathTubeField J Θ' X (s, pathTubeTransition Θ Θ' (s, v)) =
      fderiv ℝ (pathTubeTransition Θ Θ') (s, v) (1, pathTubeField J Θ X (s, v)) := by
  have hv₁ := (h.mk_mem_trans_symm_source_iff.1 hv).1
  have hT := h.trans_symm_apply_mk h' hv
  have hv' : (s, pathTubeTransition Θ Θ' (s, v)) ∈ Θ'.source := by
    rw [← hT]
    exact Θ'.map_target (by rw [OpenPartialHomeomorph.trans_source] at hv; exact hv.2)
  have hτ : DifferentiableAt ℝ (pathTubeTransition Θ Θ') (s, v) :=
    ((h.contDiffOn_pathTubeTransition h').contDiffAt
      ((Θ.trans Θ'.symm).open_source.mem_nhds hv)).differentiableAt (by simp)
  -- In coordinates the change of tubes is `(t, w) ↦ (t, τ (t, w))`, and `Θ' ∘ (Θ'⁻¹ ∘ Θ) = Θ`.
  have h₁ : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
      (fun z : ℝ × E ↦ (z.1, pathTubeTransition Θ Θ' z)) (s, v)
      ((ContinuousLinearMap.fst ℝ ℝ E).prod (fderiv ℝ (pathTubeTransition Θ Θ') (s, v))) := by
    refine (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (s, v)).prodMk ?_
    have := hτ.hasFDerivAt.hasMFDerivAt
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at this
  have h₂ : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod J) Θ (s, v)
      ((mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod J) Θ'
        (s, pathTubeTransition Θ Θ' (s, v))).comp
        ((ContinuousLinearMap.fst ℝ ℝ E).prod (fderiv ℝ (pathTubeTransition Θ Θ') (s, v)))) := by
    refine ((h'.mdifferentiableAt hv').hasMFDerivAt.comp (s, v) h₁).congr_of_eventuallyEq_abuse ?_
    filter_upwards [(Θ.trans Θ'.symm).open_source.mem_nhds hv] with ⟨t, w⟩ htw
    rw [Function.comp_apply, ← h.trans_symm_apply_mk h' htw]
    exact (Θ'.right_inv (by rw [OpenPartialHomeomorph.trans_source] at htw; exact htw.2)).symm
  have hval : Θ' (s, pathTubeTransition Θ Θ' (s, v)) = Θ (s, v) := by
    rw [← hT]
    exact Θ'.right_inv (by rw [OpenPartialHomeomorph.trans_source] at hv; exact hv.2)
  refine h'.pathTubeField_eq_of_mfderiv_apply_eq hv' (t := 1) ?_
  rw [hval, ← h.mfderiv_apply_pathTubeField hv₁, h₂.mfderiv]
  -- The right side is the composite `dΘ' ∘ (fst, dτ)` evaluated at `(1, Y (s, v))`. The outer
  -- derivative takes values in the tangent space at `Θ' (s, τ (s, v))`, while the composite is
  -- typed at `Θ (s, v)`, so `ContinuousLinearMap.comp_apply` does not rewrite here. Both tangent
  -- spaces are by definition `ℝ × E`, and evaluating the composite is definitional.
  rfl

/-! ### Varying the field -/

/-- **Varying the field on the manifold.** The difference of two fields in a tube is the difference
of the fields on the manifold, in the coordinates of tangent vectors in the tube. -/
theorem pathTubeField_sub_pathTubeField (h : IsPathTube J x y Θ)
    (X₁ X₂ : ℝ → (n : N) → TangentSpace J n) {s : ℝ} {v : E} (hv : (s, v) ∈ Θ.source) :
    pathTubeField J Θ X₁ (s, v) - pathTubeField J Θ X₂ (s, v) =
      pathTubeTangentCoord J Θ s (Θ (s, v)).2 (X₁ s (Θ (s, v)).2 - X₂ s (Θ (s, v)).2) := by
  set Φ : ℝ × N → E := fun q ↦ (Θ.symm q).2
  have hq : Θ (s, v) ∈ Θ.target := Θ.map_source hv
  have hΦ : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) Φ (Θ (s, v)) :=
    ((h.contMDiffOn_symm.contMDiffAt (Θ.open_target.mem_nhds hq)).mdifferentiableAt (by simp)).snd
  have hsnd (w : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (s, v)) :
      mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (Prod.snd : ℝ × E → E) (s, v) w = w.2 := by
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
      mfderiv_snd_apply]
  -- The space component of the inverse of the tube sends `(1, X)` to `(1, Y).2 = Y`.
  have hinv (X : ℝ → (n : N) → TangentSpace J n) : mvfderiv (𝓘(ℝ, ℝ).prod J) Φ (Θ (s, v))
      (timeDependentSuspensionField X (Θ (s, v))) = pathTubeField J Θ X (s, v) := by
    have hid : Φ ∘ Θ =ᶠ[𝓝 (s, v)] Prod.snd := by
      filter_upwards [Θ.open_source.mem_nhds hv] with z hz
      exact congrArg Prod.snd (Θ.left_inv hz)
    rw [← h.mfderiv_apply_pathTubeField hv]
    exact (mvfderiv_comp_apply (s, v) hΦ (h.mdifferentiableAt hv) _).symm.trans
      ((DFunLike.congr_fun hid.mvfderiv_eq _).trans (hsnd _))
  have hs : Θ (s, v) = (s, (Θ (s, v)).2) := h.apply_mk hv
  rw [← hinv X₁, ← hinv X₂, ← map_sub]
  generalize (Θ (s, v)).2 = n at hs ⊢
  rw [hs] at hΦ ⊢
  -- The difference of the suspensions is `(0, X₁ - X₂)`, so only the slice at time `s` matters.
  rw [hΦ.mvfderiv_prod_eq_apply_of_fst_eq_zero
      (timeDependentSuspensionField_sub_timeDependentSuspensionField_fst X₁ X₂ _),
    timeDependentSuspensionField_sub_timeDependentSuspensionField_snd, pathTubeTangentCoord_def]

/-- The coordinates in a tube of a `C^n` field on the manifold are a `C^n` function. -/
theorem contDiffOn_pathTubeTangentCoord_apply [IsManifold J 1 N] {n : ℕ∞} (h : IsPathTube J x y Θ)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent n
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N)) :
    ContDiffOn ℝ n (fun z : ℝ × E ↦ pathTubeTangentCoord J Θ z.1 (Θ z).2 (X z.1 (Θ z).2))
      Θ.source := by
  have h₀ : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent n
      fun z : ℝ × N ↦ (⟨z.2, 0⟩ : TangentBundle J N) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace J : N → Type _)).comp contMDiff_snd
  refine ((h.contDiffOn_pathTubeField hX).sub
    (h.contDiffOn_pathTubeField (X := fun _ _ ↦ 0) h₀)).congr fun z hz ↦ ?_
  rw [h.pathTubeField_sub_pathTubeField X (fun _ _ ↦ 0) hz, sub_zero]

end IsPathTube

end TauCeti
