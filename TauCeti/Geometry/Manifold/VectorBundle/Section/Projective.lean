/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame

/-!
# Sections of a complex bundle over a compact manifold form a finite projective module

Let `M` be a compact manifold and `E` a smooth complex vector bundle over `M` of finite rank. The
smooth sections of `E` are a finitely generated projective module over the algebra `C^∞(M, ℂ)` of
complex-valued smooth functions (`ContMDiffSection.finite_of_compactSpace`,
`ContMDiffSection.projective_of_compactSpace`). This is the easy half of the Serre–Swan theorem:
finitely many cut-off frame sections with their cut-off frame coefficients
(`IsCompact.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply`) are a finite dual basis.

## References

* R. G. Swan, *Vector bundles and projective modules*, Trans. Amer. Math. Soc. **105** (1962),
  264–277.
-/

public section

open Bundle Set
open scoped ContDiff Manifold

namespace ContMDiffSection

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} {M : Type u}
  [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M] [CompactSpace M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F I]

/-- The smooth sections of a complex bundle over a compact manifold are a direct summand of a
finite free module over the complex-valued smooth functions. -/
private theorem exists_comp_eq_id :
    ∃ (κ : Type u) (_ : Fintype κ)
      (s : Cₛ^∞⟮I; W, F⟯ →ₗ[C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯] κ → C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯)
      (p : (κ → C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) →ₗ[C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯] Cₛ^∞⟮I; W, F⟯),
      p ∘ₗ s = LinearMap.id := by
  obtain ⟨ι, _, c, ρ, ψ, hρ, hψ, h⟩ :=
    isCompact_univ.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply (I := I) (F := F)
      (Module.finBasis ℂ W)
  refine ⟨ι × Fin (Module.finrank ℂ W), inferInstance, LinearMap.pi fun k ↦
    { toFun := (trivializationAt W F (c k.1)).cutoffFrameCoeff (ρ k.1) (hρ k.1)
        ((Module.finBasis ℂ W).coord k.2).toContinuousLinearMap
      map_add' := map_add _
      map_smul' := by simp },
    Fintype.linearCombination _ fun k ↦ (trivializationAt W F (c k.1)).cutoffFrameSection (ψ k.1)
      (hψ k.1) (Module.finBasis ℂ W k.2), LinearMap.ext fun u ↦ ContMDiffSection.ext fun x ↦ ?_⟩
  refine Eq.trans ?_ (h u x (mem_univ x))
  simp [Fintype.linearCombination_apply, Fintype.sum_prod_type]

/-- **Smooth sections are finitely generated.** The smooth sections of a complex vector bundle over
a compact manifold are a finite module over the complex-valued smooth functions. -/
instance finite_of_compactSpace : Module.Finite C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮I; W, F⟯ :=
  let ⟨_, _, _, p, h⟩ := exists_comp_eq_id (I := I) (F := F)
  .of_surjective p (LinearMap.surjective_of_comp_eq_id _ _ h)

/-- **Smooth sections are projective.** The smooth sections of a complex vector bundle over a
compact manifold are a projective module over the complex-valued smooth functions. -/
instance projective_of_compactSpace : Module.Projective C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮I; W, F⟯ :=
  let ⟨_, _, s, p, h⟩ := exists_comp_eq_id (I := I) (F := F)
  .of_split s p h

end ContMDiffSection
