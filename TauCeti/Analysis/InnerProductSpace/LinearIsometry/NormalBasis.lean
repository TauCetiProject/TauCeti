/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ayush Khaitan, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic

/-!
# Orthonormal bases of the range of a codimension-one linear isometry

An injective linear map of codimension one with nonzero normal vector `ν` has range equal to the
orthogonal complement of `ν`. For a linear isometry, an orthonormal family in that complement with
the same cardinality as the dimension of the source therefore lifts to an orthonormal basis of the
source. This identifies the transported endpoint frames in the second-variation proof of Frankel's
theorem. The lifting construction is also provided for any linear isometry and an orthonormal
family in its range.

Adapted from Ayush Khaitan's
[Frankel endpoint construction](https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/8da69b450845af4089c6a9a2e4816eb8dbc0d8d8/ForTauCeti/Geometry/Manifold/Riemannian/Immersion/MinimalHypersurface/Frankel/Basic.lean).
-/

public section

open Module
open scoped InnerProductSpace

/-- The range of an injective linear map of codimension one is the orthogonal complement of any
nonzero normal vector. -/
theorem LinearMap.range_eq_orthogonal_span_singleton_of_finrank_add_one {𝕜 V W : Type*} [RCLike 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
    (L : V →ₗ[𝕜] W) (hL : Function.Injective L) (hdim : finrank 𝕜 V + 1 = finrank 𝕜 W)
    {ν : W} (hν : ν ≠ 0) (horth : ∀ v, ⟪L v, ν⟫_𝕜 = 0) :
    LinearMap.range L = (𝕜 ∙ ν)ᗮ := by
  have : FiniteDimensional 𝕜 W := .of_finrank_pos (by omega)
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (horth v)
  · rw [LinearMap.finrank_range_of_inj hL]
    have h := Submodule.finrank_add_finrank_orthogonal (𝕜 ∙ ν)
    rw [finrank_span_singleton hν] at h
    omega

namespace LinearIsometry

variable {𝕜 V W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

/-- An orthonormal family in the range of a linear isometry lifts to an orthonormal basis
if it has the dimension of the source. -/
theorem exists_orthonormalBasis_apply_eq_of_mem_range (L : V →ₗᵢ[𝕜] W)
    [FiniteDimensional 𝕜 V] {ι : Type*} [Fintype ι] (hcard : finrank 𝕜 V = Fintype.card ι)
    {w : ι → W} (hw : Orthonormal 𝕜 w) (hwmem : ∀ i, w i ∈ LinearMap.range L.toLinearMap) :
    ∃ b : OrthonormalBasis ι 𝕜 V, ∀ i, L (b i) = w i := by
  classical
  choose v hv using hwmem
  have hvw (i : ι) : L (v i) = w i := hv i
  have hvo : Orthonormal 𝕜 v :=
    L.orthonormal_comp_iff.mp (by simpa only [Function.comp_def, hvw] using hw)
  obtain ⟨b, hb⟩ := hvo.exists_orthonormalBasis_coe_eq hcard
  exact ⟨b, fun i ↦ (congrArg L (congrFun hb i)).trans (hvw i)⟩

/-- An orthonormal family orthogonal to a nonzero normal vector of a codimension-one linear
isometry lifts to an orthonormal basis if it has the dimension of the source. -/
theorem exists_orthonormalBasis_apply_eq_of_finrank_add_one (L : V →ₗᵢ[𝕜] W)
    (hdim : finrank 𝕜 V + 1 = finrank 𝕜 W) {ν : W} (hν : ν ≠ 0)
    (horth : ∀ v, ⟪L v, ν⟫_𝕜 = 0) {ι : Type*} [Fintype ι] (hcard : finrank 𝕜 V = Fintype.card ι)
    {w : ι → W} (hw : Orthonormal 𝕜 w) (hwν : ∀ i, ⟪w i, ν⟫_𝕜 = 0) :
    ∃ b : OrthonormalBasis ι 𝕜 V, ∀ i, L (b i) = w i := by
  have : FiniteDimensional 𝕜 W := .of_finrank_pos (by omega)
  have : FiniteDimensional 𝕜 V := .of_injective L.toLinearMap L.injective
  apply L.exists_orthonormalBasis_apply_eq_of_mem_range hcard hw
  intro i
  rw [L.toLinearMap.range_eq_orthogonal_span_singleton_of_finrank_add_one L.injective hdim hν horth]
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hwν i)

end LinearIsometry
