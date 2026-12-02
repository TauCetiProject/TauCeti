/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Canonical
public import TauCeti.Geometry.Manifold.VectorBundle.Determinant

/-!
# The canonical bundle is the determinant line of the cotangent bundle

Let `M` be a manifold modelled on `I : ModelWithCorners 𝕜 E H`, with `E` of finite dimension `n`.
Its canonical bundle `K_M` is realised by `TauCeti.CanonicalBundle I M` as Mathlib's bundle of
top-degree continuous alternating forms on the tangent spaces, `x ↦ T_xM [⋀^Fin n]→L[𝕜] 𝕜`. The
top exterior power `⋀ⁿ T*M` of the cotangent bundle `x ↦ T_xM →L[𝕜] 𝕜` is its determinant line
`TauCeti.DetBundle 𝕜 (E →L[𝕜] 𝕜) (fun x ↦ TangentSpace I x →L[𝕜] 𝕜)`.

The two are the same line bundle: `TauCeti.CanonicalBundle.detCotangentDiffeomorph` is a `C^k`
diffeomorphism of total spaces over the identity of `M`, for every `k`, which sends
`dz₁ ∧ ⋯ ∧ dzₙ` to the form `v ↦ det (dzⱼ (vᵢ))`
(`TauCeti.CanonicalBundle.detCotangentDiffeomorph_ιMulti`). It is the case `V = TM` of
`TauCeti.DetBundle.dualAlternatingDiffeomorph`.

For a complex manifold, modelled on `𝓘(ℂ, E)` at regularity `∞`, the cotangent bundle is
holomorphic, so is its determinant line (`TauCeti.DetBundle.contMDiffVectorBundle`), and so is the
canonical bundle (`ContMDiffVectorBundle.continuousAlternatingMap`); taking `k = ∞`, the
identification is a biholomorphism of total spaces.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Springer, 2005, Section 2.2 (the
  canonical bundle `K_X = det Ω_X`).
* Jean-Pierre Demailly, *Complex Analytic and Differential Geometry*, Chapter VII, (3.4).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti.CanonicalBundle

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

variable (I M) in
/-- **The canonical bundle is the determinant line of the cotangent bundle.** The top exterior
power `⋀ⁿ T*M` of the cotangent bundle is identified with the canonical bundle `K_M` of top-degree
forms on the tangent spaces, `dz₁ ∧ ⋯ ∧ dzₙ` going to `v ↦ det (dzⱼ (vᵢ))`, by a `C^k`
diffeomorphism of total spaces over the identity of `M`, for every `k`. On a complex manifold with
`k = ∞` it is a biholomorphism between holomorphic line bundles. -/
def detCotangentDiffeomorph (k : ℕ∞ω) :
    TotalSpace 𝕜 (DetBundle 𝕜 (E →L[𝕜] 𝕜) (fun x : M ↦ TangentSpace I x →L[𝕜] 𝕜))
      ≃ₘ^k⟮I.prod 𝓘(𝕜, 𝕜), I.prod 𝓘(𝕜, E [⋀^Fin (finrank 𝕜 E)]→L[𝕜] 𝕜)⟯
      TotalSpace (E [⋀^Fin (finrank 𝕜 E)]→L[𝕜] 𝕜) (CanonicalBundle I M) :=
  DetBundle.dualAlternatingDiffeomorph 𝕜 E (TangentSpace I) I k

/-- `TauCeti.CanonicalBundle.detCotangentDiffeomorph` applies
`TauCeti.DetBundle.dualAlternatingEquiv` in each fibre. -/
@[simp]
theorem detCotangentDiffeomorph_apply (k : ℕ∞ω)
    (p : TotalSpace 𝕜 (DetBundle 𝕜 (E →L[𝕜] 𝕜) (fun x : M ↦ TangentSpace I x →L[𝕜] 𝕜))) :
    detCotangentDiffeomorph I M k p =
      ⟨p.proj, DetBundle.dualAlternatingEquiv 𝕜 E (TangentSpace I) p.proj p.snd⟩ :=
  DetBundle.dualAlternatingDiffeomorph_apply p

/-- The inverse of `TauCeti.CanonicalBundle.detCotangentDiffeomorph` applies the inverse of
`TauCeti.DetBundle.dualAlternatingEquiv` in each fibre. -/
@[simp]
theorem detCotangentDiffeomorph_symm_apply (k : ℕ∞ω)
    (p : TotalSpace (E [⋀^Fin (finrank 𝕜 E)]→L[𝕜] 𝕜) (CanonicalBundle I M)) :
    (detCotangentDiffeomorph I M k).symm p =
      ⟨p.proj, (DetBundle.dualAlternatingEquiv 𝕜 E (TangentSpace I) p.proj).symm p.snd⟩ :=
  DetBundle.dualAlternatingDiffeomorph_symm_apply p

/-- `TauCeti.CanonicalBundle.detCotangentDiffeomorph` sends `dz₁ ∧ ⋯ ∧ dzₙ` over `x` to the
top-degree form `v ↦ det (dzⱼ (vᵢ))` on `T_xM`. -/
theorem detCotangentDiffeomorph_ιMulti (k : ℕ∞ω) (x : M)
    (dz : Fin (finrank 𝕜 (E →L[𝕜] 𝕜)) → TangentSpace I x →L[𝕜] 𝕜)
    (v : Fin (finrank 𝕜 E) → TangentSpace I x) :
    (detCotangentDiffeomorph I M k ⟨x, exteriorPower.ιMulti 𝕜 _ dz⟩).snd v =
      (Matrix.of fun i j ↦ dz j (v (Fin.cast ContinuousLinearMap.dual_finrank_eq i))).det := by
  rw [detCotangentDiffeomorph_apply, DetBundle.dualAlternatingEquiv_ιMulti_apply]

end TauCeti.CanonicalBundle
