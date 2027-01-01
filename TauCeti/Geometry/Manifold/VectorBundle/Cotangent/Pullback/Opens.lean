/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.SubtypeVal
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Opens
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Pullback

/-!
# Pulling back sets of covectors to an open subset

The pullback of a set `Γ` of covectors of a manifold `M` along the inclusion of an open subset `U`
is the part of `Γ` over `U`, that is its preimage under the inclusion
`TauCeti.CotangentBundle.openInclusion U : T*U → T*M`
(`ContMDiffMap.covectorPullback_subtypeVal`).
-/

public section

open TauCeti TopologicalSpace
open scoped Manifold ContDiff

namespace ContMDiffMap

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] {U : Opens M} {n : ℕ∞ω}

/-- The pullback of a set of covectors along the inclusion of an open subset `U` consists of the
covectors of `U` which, viewed on `M`, belong to the set. -/
@[simp]
theorem covectorPullback_subtypeVal (Γ : Set (CotangentBundle I M)) :
    (subtypeVal U : C^n⟮I, U; I, M⟯).covectorPullback Γ =
      CotangentBundle.openInclusion U ⁻¹' Γ := by
  ext p
  rw [mem_covectorPullback, Set.mem_preimage, CotangentBundle.openInclusion_def]
  refine ⟨fun ⟨η, hη, he⟩ ↦ ?_, fun hp ↦ ⟨_, hp, ?_⟩⟩
  · have hη' : p.snd ∘L
        (Manifold.tangentSpaceOpenEquiv (I := I) p.proj).symm.toContinuousLinearMap = η := by
      ext v
      rw [← he, ContinuousLinearMap.comp_assoc]
      exact congrArg η ((Manifold.mfderiv_subtype_val_apply p.proj _).trans
        (Manifold.tangentSpaceOpenEquiv_symm_apply p.proj v))
    rw [hη']
    exact hη
  · ext v
    exact congrArg p.snd ((Manifold.tangentSpaceOpenEquiv_symm_apply p.proj _).trans
      (Manifold.mfderiv_subtype_val_apply p.proj v))

end ContMDiffMap
