/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight

/-!
# Scalar multiplication as a bilinear bundle map

Let `V` be a vector bundle over a manifold `M`. Multiplication of vectors by scalars is fibrewise a
bilinear map `𝕜 × V x → V x`. It is a `C^n` section of the bundle of bilinear maps from the trivial
line bundle and `V` to `V` (`ContMDiffSection.clmSMul`), so statements about products given by
smooth fibrewise bilinear maps apply to products of functions with sections.
-/

public section

noncomputable section

open Bundle
open scoped Manifold

namespace ContMDiffSection

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F] (n : WithTop ℕ∞) (V : M → Type*)
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- Multiplication of the vectors of `V` by scalars, as a `C^n` section of the bundle of bilinear
maps `𝕜 × V → V`, the first factor being the trivial line bundle. -/
def clmSMul : Cₛ^n⟮I; 𝕜 →L[𝕜] F →L[𝕜] F, fun x ↦ Trivial M 𝕜 x →L[𝕜] V x →L[𝕜] V x⟯ where
  toFun x := (ContinuousLinearMap.id 𝕜 𝕜).smulRight (ContinuousLinearMap.id 𝕜 (V x))
  contMDiff_toFun x :=
    (TauCeti.contMDiff_const_trivialHom (ContinuousLinearMap.id 𝕜 𝕜) x).clm_bundle_smulRight <| by
      simpa using (clmId I F n V).contMDiff x

@[simp]
theorem clmSMul_apply (x : M) (r : 𝕜) (v : V x) : clmSMul I F n V x r v = r • v := (rfl)

end ContMDiffSection
