/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.Quotient.Tangent
public import TauCeti.Geometry.Manifold.Flow.NormedSpace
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
* If `E` is finite-dimensional and `V` is `C¹` and vanishes off a compact set, the lift is bounded,
  hence complete (`AddSubgroup.isCompleteVectorField_quotientMk`), although it is not compactly
  supported.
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

section GlobalFlow

variable [CompleteSpace E] [IsClosed (N : Set E)]

/-- **The projection carries the lifted flow to the flow.** For a complete `C¹` vector field `V` on
`E ⧸ N` whose lift `z ↦ V (π z)` is complete, the projection `π` semiconjugates the global flow of
the lift to that of `V`: `π (ψ t z) = ϕ t (π z)`. -/
theorem quotientMk_globalFlow
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) (E ⧸ N))))
    (hVc : TauCeti.IsCompleteVectorField V)
    (hV' : TauCeti.IsCompleteVectorField (I := 𝓘(ℝ, E)) (fun z : E ↦ (V z : E))) (t : ℝ)
    (z : E) :
    (TauCeti.globalFlow (fun z : E ↦ (V z : E)) (contMDiff_vectorField_quotientMk hV) hV' t z :
      E ⧸ N) = TauCeti.globalFlow V hV hVc t z := by
  have h := TauCeti.globalFlow_eq_of_isMIntegralCurve hV hVc (IsMIntegralCurve.quotientMk
    (TauCeti.isMIntegralCurve_globalFlow (contMDiff_vectorField_quotientMk hV) hV' z)) t
  rw [Flow.map_zero_apply] at h
  exact h.symm

end GlobalFlow

variable [FiniteDimensional ℝ E]

/-- **The lift of a field vanishing off a compact set is complete.** If `V` is `C¹` on `E ⧸ N` and
vanishes off a compact set, its lift `z ↦ V (π z)` to the finite-dimensional space `E` is bounded,
so it is complete (`TauCeti.isCompleteVectorField_of_norm_le`). -/
theorem isCompleteVectorField_quotientMk
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) (E ⧸ N))))
    {C : Set (E ⧸ N)} (hC : IsCompact C) (hV0 : ∀ y ∉ C, V y = 0) :
    TauCeti.IsCompleteVectorField (I := 𝓘(ℝ, E)) (fun z : E ↦ (V z : E)) := by
  have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (fun y : E ⧸ N ↦ (V y : E)) := fun y ↦
    contMDiffAt_vectorField_quotient_iff.1 (hV y)
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hc.continuous.continuousOn
  refine TauCeti.isCompleteVectorField_of_norm_le (contMDiff_vectorField_quotientMk hV)
    (C := max B 0) fun z ↦ ?_
  by_cases hz : (z : E ⧸ N) ∈ C
  · exact (hB _ hz).trans (le_max_left _ _)
  · -- `V z` lives in a tangent space of the quotient, which is `E` only by definition
    have h0 : (V (z : E ⧸ N) : E) = (0 : E) := hV0 _ hz
    rw [h0, norm_zero]
    exact le_max_right _ _

end AddSubgroup
