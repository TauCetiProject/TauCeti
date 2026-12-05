/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SimplicialComplex.CommonSubdivision.Basic
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision.Map
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Finite common subdivisions in arbitrary real vector spaces

Two finite geometric simplicial complexes with the same underlying space have a
finite common subdivision, without a topology, norm or dimension bound on their
ambient real vector space. Their finitely many vertices span a finite-dimensional
subspace; linear coordinates on it extend to the ambient space, so the existing
common-subdivision construction in finite real coordinates transports back.

This concerns geometric complexes in the same vector space. It does not assert a
common subdivision through arbitrary topological triangulation homeomorphisms.
-/

public section

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem finite_complex_coordinate_models {K L : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) (hL : L.faces.Finite) :
    ∃ n : ℕ, ∃ f : E →ₗ[ℝ] (Fin n → ℝ), ∃ g : (Fin n → ℝ) →ₗ[ℝ] E,
      Function.LeftInverse f g ∧ LeftInvOn g f (K.space ∪ L.space) := by
  classical
  let S := hK.toFinset.biUnion id ∪ hL.toFinset.biUnion id
  let W := Submodule.span ℝ (S : Set E)
  have hsub (J : SimplicialComplex ℝ E) (hJ : J.faces ⊆ K.faces ∪ L.faces) :
      J.space ⊆ W := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    refine convexHull_min ?_ W.convex hxs
    intro v hv
    apply Submodule.subset_span
    rcases hJ hs with hsK | hsL
    · exact Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨s, hK.mem_toFinset.mpr hsK, hv⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨s, hL.mem_toFinset.mpr hsL, hv⟩)
  have hspaces : K.space ∪ L.space ⊆ W :=
    union_subset (hsub K subset_union_left) (hsub L subset_union_right)
  let : FiniteDimensional ℝ W := FiniteDimensional.span_finset ℝ S
  let e := (Module.finBasis ℝ W).equivFun
  obtain ⟨f, hf⟩ := e.toLinearMap.exists_extend
  let g := W.subtype.comp e.symm.toLinearMap
  have hfe (x : W) : f (x : E) = e x := DFunLike.congr_fun hf x
  refine ⟨_, f, g, ?_, ?_⟩
  · intro x
    -- Unfold g: first apply e.symm in W, then include the result into E.
    change f ((e.symm x : W) : E) = x
    rw [hfe, e.apply_symm_apply]
  · intro x hx
    have hxW := hspaces hx
    -- Unfold the same composition, so hfe can use the subtype witness ⟨x, hxW⟩.
    change (e.symm (f x) : E) = x
    rw [hfe ⟨x, hxW⟩, e.symm_apply_apply]

/-- Two finite geometric complexes with the same underlying space have a finite common
subdivision, without any topological or finite-dimensional ambient-space assumption. -/
theorem exists_finite_isSubdivision_isSubdivision {K L : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) (hL : L.faces.Finite) (h : K.space = L.space) :
    ∃ M : SimplicialComplex ℝ E, M.IsSubdivision K ∧ M.IsSubdivision L ∧ M.faces.Finite := by
  classical
  obtain ⟨n, f, g, hfg, hgf⟩ := finite_complex_coordinate_models hK hL
  have hfaff (J : SimplicialComplex ℝ E) :
      ∀ s ∈ J.faces, ∃ a : E →ᵃ[ℝ] (Fin n → ℝ),
        EqOn f a (convexHull ℝ (s : Set E)) :=
    fun _ _ ↦ ⟨f.toAffineMap, fun _ _ ↦ rfl⟩
  have hgaff (J : SimplicialComplex ℝ (Fin n → ℝ)) :
      ∀ s ∈ J.faces, ∃ a : (Fin n → ℝ) →ᵃ[ℝ] E,
        EqOn g a (convexHull ℝ (s : Set (Fin n → ℝ))) :=
    fun _ _ ↦ ⟨g.toAffineMap, fun _ _ ↦ rfl⟩
  let K₀ := K.map f (hgf.injOn.mono subset_union_left)
    (hfaff K)
  let L₀ := L.map f (hgf.injOn.mono subset_union_right)
    (hfaff L)
  have hK₀ : K₀.faces.Finite := finite_faces_map_iff.mpr hK
  have hL₀ : L₀.faces.Finite := finite_faces_map_iff.mpr hL
  have h₀ : K₀.space = L₀.space := by simp only [K₀, L₀, space_map, h]
  let := hK₀.fintype
  let := hL₀.fintype
  obtain ⟨M₀, hMK₀, hML₀, hMlf⟩ := exists_isSubdivision_isSubdivision
    (locallyFinite_of_finite _) (locallyFinite_of_finite _) h₀
  have hc : IsCompact M₀.space := by
    rw [hMK₀.space_eq]
    exact isCompact_space_of_finite hK₀
  have hM₀ := finite_faces_restrict hMlf hc
  rw [restrict_eq_self_of_space_subset Subset.rfl] at hM₀
  let M := M₀.map g hfg.injective.injOn (hgaff M₀)
  have hKback : K₀.map g hfg.injective.injOn (hgaff K₀) = K :=
    map_map_of_leftInvOn (hgf.mono subset_union_left)
  have hLback : L₀.map g hfg.injective.injOn (hgaff L₀) = L :=
    map_map_of_leftInvOn (hgf.mono subset_union_right)
  have hMK := hMK₀.map (f := g) (hf := hfg.injective.injOn)
    (haff := hgaff K₀)
  have hML := hML₀.map (f := g) (hf := hfg.injective.injOn)
    (haff := hgaff L₀)
  rw [hKback] at hMK
  rw [hLback] at hML
  exact ⟨M, hMK, hML, finite_faces_map_iff.mpr hM₀⟩

end Geometry.SimplicialComplex
