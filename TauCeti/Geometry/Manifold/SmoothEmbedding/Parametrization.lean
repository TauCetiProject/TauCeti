/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import TauCeti.Geometry.Manifold.ContMDiff.Parametrization
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Immersion.ModelChange
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Euclidean parametrizations of a smooth embedding

Near any point, a smooth embedding of a `d`-manifold without boundary restricts to a smooth
embedding of `ℝᵈ`, along a local diffeomorphism of `ℝᵈ` onto an open subset of the source
(`Manifold.IsSmoothEmbedding.exists_euclideanSpace_comp`). So a local statement about the image of a
smooth embedding can be checked for embeddings of Euclidean spaces.

When the target is a normed space, the restricted embedding is a smooth map `γ` between normed
spaces, and calculus in the image of `f` near a point becomes calculus for `γ`
(`Manifold.IsSmoothEmbedding.exists_contDiff_euclideanSpace`).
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

/-- **Parametrizing a submanifold of a normed space by Euclidean space.** Near `f x`, the image of a
smooth embedding `f` of a manifold without boundary into a real normed space `W` is the image of a
smooth topological embedding `γ` of `ℝᵈ` into `W`. The derivative of `γ` at the point over `f x` is
injective, and its range is the tangent space of the submanifold, the range of `mfderiv f x`. -/
theorem exists_contDiff_euclideanSpace {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : N → W} (hf : IsSmoothEmbedding J 𝓘(ℝ, W) ∞ f) (x : N) :
    ∃ γ : EuclideanSpace ℝ (Fin (finrank ℝ E')) → W, ∃ x₁, γ x₁ = f x ∧ ContDiff ℝ ∞ γ ∧
      IsEmbedding γ ∧ Injective (fderiv ℝ γ x₁) ∧
      (fderiv ℝ γ x₁).range = (mfderiv J 𝓘(ℝ, W) f x).range ∧
      ∃ O : Set W, IsOpen O ∧ f x ∈ O ∧ range γ ∩ O = range f ∩ O := by
  obtain ⟨p, hp, hpd, ⟨x₁, rfl⟩, -, hfp⟩ :=
    hf.exists_euclideanSpace_comp rfl (x := x) Filter.univ_mem
  obtain ⟨O, hO, hOp⟩ := hf.isEmbedding.isOpen_iff.1 hp.isOpen_range
  have hinj := hfp.isImmersion.mfderiv_injective (by simp) x₁
  have hrange := (hpd x₁).range_mfderiv_comp (I' := 𝓘(ℝ, W)) (g := f) (by simp)
  rw [mfderiv_eq_fderiv] at hinj hrange
  refine ⟨f ∘ p, x₁, rfl, hfp.isImmersion.contMDiff.contDiff, hfp.isEmbedding, hinj, hrange,
    O, hO, ?_, ?_⟩
  · exact (hOp ▸ mem_range_self x₁ : p x₁ ∈ f ⁻¹' O)
  · refine subset_antisymm (fun y hy ↦ ⟨range_comp_subset_range p f hy.1, hy.2⟩) ?_
    rintro _ ⟨⟨z, rfl⟩, hz⟩
    obtain ⟨t, rfl⟩ : z ∈ range p := hOp ▸ hz
    exact ⟨⟨t, rfl⟩, hz⟩

end Manifold.IsSmoothEmbedding
