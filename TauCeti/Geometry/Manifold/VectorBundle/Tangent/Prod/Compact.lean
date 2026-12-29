/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Topology.VectorBundle.Riemannian
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Compact sets of tangent vectors of `ℝ × M`

A tangent vector of `ℝ × M` at `(t, x)` is a pair `(α, v)` of a number and a tangent vector of `M`
at `x`. On a manifold `M` whose tangent bundle carries a continuous Riemannian metric, the tangent
vectors over a compact set of points `(t, x)` with `|α|` and `‖v‖` bounded form a compact set
(`TauCeti.Manifold.isCompact_setOf_abs_le_norm_le_tangentBundle_real_prod`). Such sets carry the
velocities of maps into `ℝ × M` over which estimates are uniform, as on the cylindrical ends of a
Riemann surface.
-/

public section

open Bundle Manifold Set
open scoped Manifold

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Bounded tangent vectors of `ℝ × M` over a compact set are compact.** The tangent vectors
`(α, v)` of `ℝ × M` at the points of a compact set `𝒦`, with `|α| ≤ A` and `‖v‖ ≤ B`, form a compact
subset of the tangent bundle of `ℝ × M`. -/
theorem isCompact_setOf_abs_le_norm_le_tangentBundle_real_prod {𝒦 : Set (ℝ × M)}
    (h𝒦 : IsCompact 𝒦) (A B : ℝ) :
    IsCompact {ζ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M) | ζ.proj ∈ 𝒦 ∧ |ζ.snd.1| ≤ A ∧
      ‖(⟨ζ.proj.2, ζ.snd.2⟩ : TangentBundle I M).snd‖ ≤ B} := by
  let g (q : (ℝ × ℝ) × TangentBundle I M) : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M) :=
    (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ I M).symm
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm q.1, q.2)
  have hg : Continuous g :=
    (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
      (((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp continuous_fst).prodMk
        continuous_snd)
  have hc := ((((h𝒦.image continuous_fst).prod (isCompact_Icc (a := -A) (b := A))).prod
    ((h𝒦.image continuous_snd).norm_le_bundle (F := E) (E := fun x : M ↦ TangentSpace I x)
      B)).inter_right
    (h𝒦.isClosed.preimage ((continuous_fst.comp continuous_fst).prodMk
      ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).comp
        continuous_snd)))).image hg
  convert hc using 1
  ext ζ
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨((ζ.proj.1, ζ.snd.1), ⟨ζ.proj.2, ζ.snd.2⟩),
      ⟨⟨⟨mem_image_of_mem _ h1, abs_le.1 h2⟩, mem_image_of_mem _ h1, h3⟩, h1⟩, ?_⟩
    rw [Equiv.symm_apply_eq, equivTangentBundleProd_apply]
    refine Prod.ext ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm_apply_eq.2 ?_) rfl
    rw [tangentBundleModelSpaceHomeomorph_coe]
    exact (TotalSpace.toProd_apply ℝ ℝ ⟨ζ.proj.1, ζ.snd.1⟩).symm
  · rintro ⟨q, ⟨⟨⟨-, h2⟩, -, h3⟩, h1⟩, rfl⟩
    simp only [mem_ofPred_eq, equivTangentBundleProd_symm_apply_proj,
      equivTangentBundleProd_symm_apply_snd, tangentBundleModelSpaceHomeomorph_coe_symm,
      TotalSpace.toProd_symm_apply_proj, TotalSpace.toProd_symm_apply_snd, g]
    exact ⟨h1, abs_le.2 h2, h3⟩

end TauCeti.Manifold
