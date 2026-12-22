/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import TauCeti.Geometry.Manifold.ContMDiff.Parametrization
import TauCeti.Geometry.Manifold.Immersion.ModelChange
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph

/-!
# Euclidean parametrizations of a smooth embedding

Near any point, a smooth embedding of a `d`-manifold without boundary restricts to a smooth
embedding of `ℝᵈ`, along a local diffeomorphism of `ℝᵈ` onto an open subset of the source
(`Manifold.IsSmoothEmbedding.exists_euclideanSpace_comp`). So a local statement about the image of a
smooth embedding can be checked for embeddings of Euclidean spaces.
-/

public section

open Function Module Set Topology
open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {d : ℕ}

namespace Manifold.IsSmoothEmbedding

/-- **Euclidean parametrizations of a smooth embedding.** Let `f` be a smooth embedding of a
`d`-manifold `N` without boundary, and let `s` be a neighbourhood of a point `x` of `N`. There is
an open embedding `p` of `ℝᵈ` into `N`, a local diffeomorphism whose image contains `x` and lies in
`s`, for which `f ∘ p` is a smooth embedding of `ℝᵈ`. -/
theorem exists_euclideanSpace_comp {f : N → M} (hf : IsSmoothEmbedding J I ∞ f)
    (hd : finrank ℝ E' = d) {x : N} {s : Set N} (hs : s ∈ 𝓝 x) :
    ∃ p : EuclideanSpace ℝ (Fin d) → N, IsOpenEmbedding p ∧ IsLocalDiffeomorph (𝓡 d) J ∞ p ∧
      x ∈ range p ∧ range p ⊆ s ∧ IsSmoothEmbedding (𝓡 d) I ∞ (f ∘ p) := by
  subst hd
  obtain ⟨U, hxU, hUs, ⟨Φ⟩⟩ := TauCeti.exists_opens_subset_diffeomorph_euclideanSpace (n := ⊤)
    (BoundarylessManifold.isInteriorPoint (I := J) (x := x)) hs
  have hp : IsOpenEmbedding (Subtype.val ∘ Φ.symm : _ → N) :=
    U.isOpen.isOpenEmbedding_subtypeVal.comp Φ.symm.toHomeomorph.isOpenEmbedding
  have hrange : range (Subtype.val ∘ Φ.symm : _ → N) = U := by
    rw [EquivLike.range_comp, Subtype.range_coe]
  have hpJ : IsLocalDiffeomorph (𝓡 (finrank ℝ E')) J ∞ (Subtype.val ∘ Φ.symm : _ → N) :=
    fun y ↦ (Φ.symm.isLocalDiffeomorph y).comp J N
      (TauCeti.isLocalDiffeomorph_subtype_val (Φ.symm y))
  have hfU := (hf.comp_subtypeVal U).isImmersion.isImmersionOfComplement_complement
  have hfp : IsImmersion (𝓡 (finrank ℝ E')) I ∞ ((f ∘ Subtype.val) ∘ Φ.symm) :=
    IsImmersionOfComplement.isImmersion fun y ↦
      TauCeti.isImmersionAtOfComplement_comp_diffeomorph_of_image_range_eq
        (toEuclidean (E := E')).symm (by simp [J.range_eq_univ]) Φ.symm le_rfl (hfU _)
  exact ⟨Subtype.val ∘ Φ.symm, hp, hpJ, hrange ▸ hxU, hrange ▸ hUs, hfp,
    hf.isEmbedding.comp hp.isEmbedding⟩

end Manifold.IsSmoothEmbedding
