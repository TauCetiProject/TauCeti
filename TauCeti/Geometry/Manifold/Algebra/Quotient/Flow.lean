/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import TauCeti.Geometry.Manifold.Algebra.Quotient.Tangent
public import TauCeti.Geometry.Manifold.Flow.Covering

/-!
# Lifting flows from a quotient of a normed space by a discrete subgroup

Let `N` be a discrete subgroup of a real Banach space `E`. The quotient `E ⧸ N` is a manifold
modelled on `E`, and the projection `π : E → E ⧸ N` is a covering map and a local diffeomorphism
whose differential is the identity of `E` (`AddSubgroup.mfderiv_quotientMk`). So every tangent
space of `E ⧸ N` is `E`, and a vector field `V` on `E ⧸ N` lifts to the vector field
`x ↦ V (π x)` on `E`, its pullback `VectorField.mpullback` along `π`
(`AddSubgroup.mpullback_quotientMk_apply`). The lift is as smooth as `V`
(`AddSubgroup.contMDiff_mpullback_quotientMk`) and complete when `V` is
(`AddSubgroup.isCompleteVectorField_mpullback_quotientMk`), since integral curves lift along
coverings. Its global flow lies over the global flow of `V`:

`π (ψ_t x) = φ_t (π x)`

(`AddSubgroup.quotientMk_globalFlow_mpullback`), and its trajectories are differentiable curves in
`E` with velocity `V` (`AddSubgroup.hasDerivAt_globalFlow_mpullback`). This lets dynamics on the
quotient be studied through ordinary differential equations on `E`, for instance on the quotient of
a configuration space by the diagonal integer translations.
-/

public section

open Set VectorField TauCeti
open scoped Manifold ContDiff

namespace AddSubgroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (N : AddSubgroup E)
  [DiscreteTopology N] {V : (y : E ⧸ N) → TangentSpace 𝓘(ℝ, E) y}

/-- The pullback of a vector field on `E ⧸ N` along the projection is the field read at the class
of each point, since the differential of the projection is the identity. -/
@[simp]
theorem mpullback_quotientMk_apply (x : E) :
    mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (QuotientAddGroup.mk : E → E ⧸ N) V x = V x := by
  rw [mpullback_apply, N.mfderiv_quotientMk]
  -- `ContinuousLinearMap.inverse_id` is stated on `E`, while the identity here acts between the
  -- tangent spaces at `x` and at its class, which are `E` only by definition
  exact congrArg (fun L : E →L[ℝ] E ↦ L (V x)) (ContinuousLinearMap.inverse_id (R := ℝ) (M := E))

/-- The projection relates the pulled back vector field to the original one. -/
theorem mfderiv_quotientMk_mpullback (x : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (QuotientAddGroup.mk : E → E ⧸ N) x
        (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (QuotientAddGroup.mk : E → E ⧸ N) V x) = V x := by
  rw [N.mpullback_quotientMk_apply, N.mfderiv_quotientMk]
  -- the identity acts on the tangent space at the class of `x`, which is `E` by definition
  rfl

/-- The pullback of a complete vector field on `E ⧸ N` along the projection is complete. -/
theorem isCompleteVectorField_mpullback_quotientMk (hVc : IsCompleteVectorField V) :
    IsCompleteVectorField (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (QuotientAddGroup.mk : E → E ⧸ N) V) :=
  (N.isAddQuotientCoveringMap_of_comm (isDiscrete_iff_discreteTopology.2 ‹_›)).isCoveringMap
    |>.isCompleteVectorField (fun y ↦
      ((N.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, E)) (n := 1) y).isDiffImmersionAt
        one_ne_zero).isEmbedding_mfderiv)
      N.mfderiv_quotientMk_mpullback (fun _ ↦ hVc.maximalIntegralCurveInterval_eq_univ _)

/-- The pullback of a `C^m` vector field on `E ⧸ N` along the projection is `C^m`: it is the
composite of `V`, read as a function `E ⧸ N → E`
(`AddSubgroup.contMDiffAt_vectorField_quotient_iff`), with the smooth projection. -/
theorem contMDiff_mpullback_quotientMk {m : ℕ∞ω}
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent m (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) _))) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent m (fun x ↦ (⟨x,
      mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (QuotientAddGroup.mk : E → E ⧸ N) V x⟩ :
        TangentBundle 𝓘(ℝ, E) E)) := by
  simp_rw [N.mpullback_quotientMk_apply]
  have h : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) m (fun y : E ⧸ N ↦ (V y : E)) := fun y ↦
    contMDiffAt_vectorField_quotient_iff.1 (hV y)
  exact contMDiff_vectorSpace_iff_contDiff.2 (contMDiff_iff_contDiff.1
    (h.comp (N.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, E)) (n := m)).contMDiff))

variable [CompleteSpace E]

variable (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
    (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) _)))
  (hVc : IsCompleteVectorField V)

/-- **The lifted flow lies over the flow on the quotient.** The global flow of the pullback of a
complete `C¹` vector field `V` on `E ⧸ N` projects to the global flow of `V`. -/
theorem quotientMk_globalFlow_mpullback (t : ℝ) (x : E) :
    ((TauCeti.globalFlow _ (N.contMDiff_mpullback_quotientMk hV)
      (N.isCompleteVectorField_mpullback_quotientMk hVc) t x : E) : E ⧸ N) =
        TauCeti.globalFlow V hV hVc t x :=
  (N.isAddQuotientCoveringMap_of_comm (isDiscrete_iff_discreteTopology.2 ‹_›)).isCoveringMap
    |>.apply_globalFlow (fun y ↦
      (N.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, E)) (n := 1) y).isDiffImmersionAt one_ne_zero)
      N.mfderiv_quotientMk_mpullback _ hV hVc t x

/-- **The lifted trajectories solve the differential equation of `V`.** A trajectory of the lifted
flow is a differentiable curve in `E` whose velocity at each time is the value of `V` at the class
of its position. -/
theorem hasDerivAt_globalFlow_mpullback (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ TauCeti.globalFlow _ (N.contMDiff_mpullback_quotientMk hV)
        (N.isCompleteVectorField_mpullback_quotientMk hVc) s x)
      (V (TauCeti.globalFlow _ (N.contMDiff_mpullback_quotientMk hV)
        (N.isCompleteVectorField_mpullback_quotientMk hVc) t x : E)) t := by
  have h := TauCeti.isMIntegralCurve_globalFlow (N.contMDiff_mpullback_quotientMk hV)
    (N.isCompleteVectorField_mpullback_quotientMk hVc) x t
  rw [N.mpullback_quotientMk_apply] at h
  exact hasDerivAt_iff_hasFDerivAt.2 (hasMFDerivAt_iff_hasFDerivAt.1 h)

end AddSubgroup
