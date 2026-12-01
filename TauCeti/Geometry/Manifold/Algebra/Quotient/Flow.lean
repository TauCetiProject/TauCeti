/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.Quotient.Tangent
public import TauCeti.Geometry.Manifold.Flow.Covering
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow

/-!
# Lifting vector fields and flows from a quotient of a normed space

Let `N` be a discrete subgroup of a real normed space `E`. The quotient `E ⧸ N` is a manifold
modelled on `E` whose tangent spaces are all `E` and whose projection `π : E → E ⧸ N` has
differential the identity (`AddSubgroup.mfderiv_quotientMk`). So a vector field `V` on `E ⧸ N`
lifts to the vector field `z ↦ V (π z)` on `E`, which is invariant under translation by `N`. This
file compares the two.

* The lift of a `C^n` field is `C^n` (`AddSubgroup.contMDiff_vectorField_quotientMk`), and the
  projection of an integral curve of the lift is an integral curve of `V`
  (`IsMIntegralCurve.quotientMk`).
* The lift of a complete field is complete (`AddSubgroup.isCompleteVectorField_quotientMk`), since
  `π` is a covering map, although the lift is not compactly supported.
* For complete fields, the projection carries the global flow of the lift to the global flow of
  `V` (`AddSubgroup.quotientMk_globalFlow`): `π (ψ t z) = ϕ t (π z)`.

This lets statements about flows on `E` be applied to flows on `E ⧸ N`. For instance, the exit time
of the flow of `V` from a set `P` is the exit time of the lifted flow from `π⁻¹(P)`
(`Flow.exitTime_preimage`).
-/

public section

open Bundle Set
open scoped Manifold ContDiff

namespace AddSubgroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : AddSubgroup E}
  [DiscreteTopology N] {V : (y : E ⧸ N) → TangentSpace 𝓘(ℝ, E) y}

/-- **The lift of a `C^n` vector field on `E ⧸ N` is `C^n`.** The field `z ↦ V (π z)` on `E` is
the composite of `V`, read as a function `E ⧸ N → E`
(`AddSubgroup.contMDiffAt_vectorField_quotient_iff`), with the smooth projection. -/
theorem contMDiff_vectorField_quotientMk {n : ℕ∞ω}
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent n
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) (E ⧸ N)))) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent n
      (fun z : E ↦ (⟨z, V z⟩ : TangentBundle 𝓘(ℝ, E) E)) := by
  have h : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n (fun y : E ⧸ N ↦ (V y : E)) := fun y ↦
    contMDiffAt_vectorField_quotient_iff.1 (hV y)
  exact contMDiff_vectorSpace_iff_contDiff.2 (contMDiff_iff_contDiff.1
    (h.comp (N.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, E)) (n := n)).contMDiff))

/-- **Integral curves of the lift project to integral curves.** If `γ` is an integral curve of the
lift `z ↦ V (π z)` on `E`, then `π ∘ γ` is an integral curve of `V`, since the differential of the
projection is the identity. -/
theorem _root_.IsMIntegralCurve.quotientMk {γ : ℝ → E}
    (hγ : IsMIntegralCurve (I := 𝓘(ℝ, E)) γ (fun z : E ↦ (V z : E))) :
    IsMIntegralCurve (fun t ↦ (γ t : E ⧸ N)) V := fun t ↦
  (N.hasMFDerivAt_quotientMk (𝕜 := ℝ) (γ t)).comp t (hγ t)

/-- **The lift of a complete field is complete.** The projection `π : E → E ⧸ N` is a covering
map and a local diffeomorphism whose differential is the identity, so it relates the lift
`z ↦ V (π z)` to `V`, and completeness ascends along it
(`IsCoveringMap.isCompleteVectorField_of_isLocalDiffeomorph`). -/
theorem isCompleteVectorField_quotientMk (hVc : TauCeti.IsCompleteVectorField V) :
    TauCeti.IsCompleteVectorField (I := 𝓘(ℝ, E)) (fun z : E ↦ (V z : E)) :=
  (N.isAddQuotientCoveringMap (isDiscrete_iff_discreteTopology.2 ‹_›)).isCoveringMap
    |>.isCompleteVectorField_of_isLocalDiffeomorph
      (N.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, E)) (n := 1)) one_ne_zero
      -- the differential is the identity of `E`, which is every tangent space by definition
      (fun z ↦ by rw [N.mfderiv_quotientMk]; rfl) hVc

section GlobalFlow

variable [CompleteSpace E]

/-- **The projection carries the lifted flow to the flow.** For a complete `C¹` vector field `V` on
`E ⧸ N`, whose lift `z ↦ V (π z)` is then complete (`AddSubgroup.isCompleteVectorField_quotientMk`),
the projection `π` semiconjugates the global flow of the lift to that of `V`:
`π (ψ t z) = ϕ t (π z)`. -/
theorem quotientMk_globalFlow
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) (E ⧸ N))))
    (hVc : TauCeti.IsCompleteVectorField V) (t : ℝ) (z : E) :
    (TauCeti.globalFlow (fun z : E ↦ (V z : E)) (contMDiff_vectorField_quotientMk hV)
      (isCompleteVectorField_quotientMk hVc) t z : E ⧸ N) = TauCeti.globalFlow V hV hVc t z := by
  have h := TauCeti.globalFlow_eq_of_isMIntegralCurve hV hVc (IsMIntegralCurve.quotientMk
    (TauCeti.isMIntegralCurve_globalFlow (contMDiff_vectorField_quotientMk hV)
      (isCompleteVectorField_quotientMk hVc) z)) t
  rw [Flow.map_zero_apply] at h
  exact h.symm

end GlobalFlow

end AddSubgroup
