/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import TauCeti.Geometry.Manifold.Immersion.ModelChange
import TauCeti.Geometry.Manifold.SmoothEmbedding.Graph
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph

/-!
# Smooth embeddings through partial diffeomorphisms

A smooth embedding with image in the source of a partial diffeomorphism between boundaryless
manifolds remains a smooth embedding after applying the partial diffeomorphism
(`PartialDiffeomorph.isSmoothEmbedding_comp`). In particular this holds for a smooth graph
(`PartialDiffeomorph.isSmoothEmbedding_graph`).
-/

public section

open Manifold Set TopologicalSpace
open scoped ContDiff Manifold

namespace PartialDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F G H K L P Q M : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace K] {J : ModelWithCorners 𝕜 F K} [J.Boundaryless]
  [TopologicalSpace L] {S : ModelWithCorners 𝕜 G L} [S.Boundaryless]
  [TopologicalSpace P] [ChartedSpace H P]
  [TopologicalSpace Q] [ChartedSpace K Q]
  [TopologicalSpace M] [ChartedSpace L M]
  {n : ℕ∞ω} [IsManifold J n Q] [IsManifold S n M]

/-- A `Cⁿ` embedding with image in the source of a `Cⁿ` partial diffeomorphism, with `n ≠ 0`,
is a `Cⁿ` embedding after applying the partial diffeomorphism. The two sides of the partial
diffeomorphism may have different model spaces. -/
theorem isSmoothEmbedding_comp (Φ : PartialDiffeomorph J S Q M n) {f : P → Q}
    (hf : IsSmoothEmbedding I J n f) (hn : n ≠ 0) (hmem : ∀ p, f p ∈ Φ.source) :
    IsSmoothEmbedding I S n (Φ ∘ f) := by
  let U : Opens Q := ⟨Φ.source, Φ.open_source⟩
  let V : Opens M := ⟨Φ.target, Φ.open_target⟩
  let g : P → U := fun p ↦ ⟨f p, hmem p⟩
  let ψ := Φ.toDiffeomorphSourceTarget
  have hg : IsSmoothEmbedding I J n g := hf.codRestrict U hmem
  have he : (Subtype.val : V → M) ∘ (ψ ∘ g) = Φ ∘ f :=
    funext fun p ↦ Φ.toDiffeomorphSourceTarget_apply_coe (g p)
  rw [← he]
  apply (TauCeti.isSmoothEmbedding_subtypeVal_comp_iff (U := V)).2
  refine ⟨IsImmersionOfComplement.isImmersion (F := hg.isImmersion.complement) fun p ↦ ?_,
    ψ.toHomeomorph.isEmbedding.comp hg.isEmbedding⟩
  let D : F ≃L[𝕜] G := ψ.mfderivToContinuousLinearEquiv hn (g p)
  have hD : D '' range J = range S := by
    rw [J.range_eq_univ, S.range_eq_univ]
    exact image_univ_of_surjective D.surjective
  exact TauCeti.isImmersionAtOfComplement_diffeomorph_comp_of_image_range_eq D hD ψ le_rfl
    (hg.isImmersion.isImmersionOfComplement_complement p)

variable [I.Boundaryless] [IsManifold I n P]

/-- A `Cⁿ` graph contained in the source of a `Cⁿ` partial diffeomorphism, with `n ≠ 0`,
is a `Cⁿ` embedding after applying the partial diffeomorphism. -/
theorem isSmoothEmbedding_graph (Φ : PartialDiffeomorph (I.prod J) S (P × Q) M n)
    {h : P → Q} (hh : ContMDiff I J n h) (hn : n ≠ 0)
    (hmem : ∀ p, (p, h p) ∈ Φ.source) :
    IsSmoothEmbedding I S n (fun p ↦ Φ (p, h p)) :=
  Φ.isSmoothEmbedding_comp hh.isSmoothEmbedding_graph hn hmem

end PartialDiffeomorph
