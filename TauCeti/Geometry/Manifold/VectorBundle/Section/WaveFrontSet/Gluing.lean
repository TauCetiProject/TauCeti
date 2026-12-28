/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Gluing
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet

/-!
# Microlocal smoothness of glued functionals

Let the open sets `U i` cover a manifold `M`, and let `TauCeti.BundleTest.glue` glue real- or
complex-valued functionals `T i` on bundle tests that agree on the tests supported in every overlap.
Microlocal smoothness is local: at a point `x ∈ U i`, the glued functional is microlocally smooth at
a covector exactly when `T i` is (`TauCeti.BundleTest.isMicrolocallySmoothAt_glue_iff`). Near `x`
both agree after multiplication by a smooth cutoff at `x` supported in `U i`
(`TauCeti.BundleTest.smulLeftDualCLM_glue`), and such a multiplication does not change microlocal
smoothness at `x` (`TauCeti.BundleTest.isMicrolocallySmoothAt_smulLeftDualCLM_iff`).
-/

public section

open Bundle TopologicalSpace
open scoped ContDiff Manifold CompactConvergenceCLM

namespace TauCeti.BundleTest

variable {E H M F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]
  {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]
  {ι : Type*} {U : ι → Opens M} {T : ι → BundleTest I F V →L_c[ℝ] 𝕜}

/-- **Microlocal smoothness of a glued functional is local.** At a point `x ∈ U i`, the functional
glued from the `T j` is microlocally smooth at a covector `ξ` exactly when `T i` is. -/
theorem isMicrolocallySmoothAt_glue_iff (hU : ⨆ i, U i = ⊤)
    (hT : ∀ i j (s : BundleTest I F V), closure {x | s x ≠ 0} ⊆ U i ∩ U j → T i s = T j s)
    {i : ι} {x : M} (hx : x ∈ U i) {ξ : TangentSpace I x →L[ℝ] ℝ} :
    IsMicrolocallySmoothAt (glue hU hT) x ξ ↔ IsMicrolocallySmoothAt (T i) x ξ := by
  -- A cutoff at `x` supported in `U i`.
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    ((U i).isOpen.mem_nhds hx)
  let χ : C^∞⟮I, M; ℝ⟯ := ⟨ρ, ρ.contMDiff⟩
  have hχ : ⇑χ = ρ := ContMDiffMap.coeFn_mk _ _
  have hχx : χ x ≠ 0 := by
    rw [hχ, ρ.eventuallyEq_one.self_of_nhds]
    exact one_ne_zero
  rw [← isMicrolocallySmoothAt_smulLeftDualCLM_iff hχx, smulLeftDualCLM_glue hU hT i (hχ ▸ hρ),
    isMicrolocallySmoothAt_smulLeftDualCLM_iff hχx]

end TauCeti.BundleTest
