/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.LocallyFinite
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Convex.KnasterKuratowskiMazurkiewicz
import TauCeti.Analysis.Convex.StdSimplex.Faces
import TauCeti.Topology.LocallyFinite.Basic

/-!
# Lebesgue's covering theorem for the simplex

If a locally finite family of closed sets covers a simplex with `n + 1` vertices and none of the
sets meets all the facets, then some point lies in `n + 1` of the sets. This is the combinatorial
source of lower bounds for dimensions defined by covers: a locally finite cover of an
`n`-dimensional real normed space by small closed sets has multiplicity at least `n + 1`, since
such a space contains simplices so large that no small set meets all their facets.

The theorem follows from the lemma of Knaster, Kuratowski and Mazurkiewicz. Label each set of the
cover by a vertex whose opposite facet it misses. Since the family is locally finite, the unions of
the sets with a given label are closed; they satisfy the hypothesis of the lemma, so they have a
common point, which lies in a set of each label.

## Main results

* `TauCeti.exists_injective_forall_mem_of_convexHull_subset_iUnion`: the covering theorem for the
  convex hull of finitely many points of a real normed space.
* `Convexity.StdSimplex.exists_injective_forall_mem_of_iUnion_eq_univ`: the covering theorem for
  the standard simplex.
* `TauCeti.exists_affineBasis_forall_exists_disjoint`: a finite-dimensional real normed space
  contains simplices so large that no set of diameter at most `D` meets all their facets.

## References

* R. Engelking, *Dimension Theory*, North-Holland (1978), where Lebesgue's covering theorem is
  stated for the cube.
* B. Knaster, C. Kuratowski, S. Mazurkiewicz, *Ein Beweis des Fixpunktsatzes für
  n-dimensionale Simplexe*, Fund. Math. 14 (1929), 132–137.
-/

public section

open Function Set

variable {ι κ : Type*} [Finite ι] [Nonempty ι]

/-- **Lebesgue's covering theorem**, for the convex hull of finitely many points `a i` of a real
normed space. Let `C j` be a locally finite family of closed sets that covers the hull, each
disjoint from the convex hull of the points `a k`, `k ≠ i`, for some `i`. Then some point of the
hull lies in `C j` for as many indices `j` as there are points `a i`. -/
theorem TauCeti.exists_injective_forall_mem_of_convexHull_subset_iUnion {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ι → E} {C : κ → Set E}
    (hlf : LocallyFinite C) (hC : ∀ j, IsClosed (C j))
    (hcover : convexHull ℝ (range a) ⊆ ⋃ j, C j)
    (hfacet : ∀ j, ∃ i, Disjoint (C j) (convexHull ℝ (a '' {i}ᶜ))) :
    ∃ x ∈ convexHull ℝ (range a), ∃ j : ι → κ, Injective j ∧ ∀ i, x ∈ C (j i) := by
  choose l hl using hfacet
  -- `⋃ j : l ⁻¹' {i}, C j` is the union of the sets with label `i`.
  obtain ⟨x, hx, h⟩ := knaster_kuratowski_mazurkiewicz (a := a)
    (F := fun i ↦ ⋃ j : l ⁻¹' {i}, C j)
    (fun i ↦ (hlf.comp_injective Subtype.val_injective).isClosed_iUnion fun j ↦ hC j)
    fun A x hx ↦ by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover (convexHull_mono (image_subset_range _ _) hx))
      refine mem_iUnion₂.2 ⟨l j, ?_, mem_iUnion.2 ⟨⟨j, rfl⟩, hj⟩⟩
      -- Otherwise the hull of the points `a i` with `i ∈ A` lies in the facet opposite `l j`.
      by_contra hA
      exact disjoint_left.1 (hl j) hj
        (convexHull_mono (image_mono (subset_compl_singleton_iff.2 hA)) hx)
  choose j hj using fun i ↦ mem_iUnion.1 (h i)
  exact ⟨x, hx, fun i ↦ j i, LeftInverse.injective (g := l) fun i ↦ (j i).property, hj⟩

/-- **Lebesgue's covering theorem** for the standard simplex: if a locally finite family of closed
sets `F j` covers the simplex and each of them is disjoint from one of the facets
`{x | x.weights i = 0}`, then some point lies in `F j` for as many indices `j` as the simplex has
vertices. -/
theorem Convexity.StdSimplex.exists_injective_forall_mem_of_iUnion_eq_univ
    {F : κ → Set (StdSimplex ℝ ι)} (hlf : LocallyFinite F) (hF : ∀ j, IsClosed (F j))
    (hcover : ⋃ j, F j = univ) (hfacet : ∀ j, ∃ i, ∀ x ∈ F j, x.weights i ≠ 0) :
    ∃ x, ∃ j : ι → κ, Injective j ∧ ∀ i, x ∈ F (j i) := by
  classical
  have := Fintype.ofFinite ι
  let w : StdSimplex ℝ ι → ι → ℝ := fun t ↦ t.weights
  have hw : Topology.IsClosedEmbedding w := isClosedEmbedding_toFun_comp_weights ℝ ι
  let a : ι → ι → ℝ := fun i ↦ Pi.single i 1
  have hrange : convexHull ℝ (range a) ⊆ range w := TauCeti.convexHull_range_pi_single.subset
  have hlf' : LocallyFinite fun j ↦ w '' F j :=
    hlf.image_of_isClosedMap hw.isClosedMap fun _ ↦
      (subsingleton_singleton.preimage hw.injective).isCompact
  have hcover' : convexHull ℝ (range a) ⊆ ⋃ j, w '' F j := by
    rwa [← image_iUnion, hcover, image_univ]
  have hfacet' (j : κ) : ∃ i, Disjoint (w '' F j) (convexHull ℝ (a '' {i}ᶜ)) := by
    obtain ⟨i, hi⟩ := hfacet j
    refine ⟨i, disjoint_left.2 ?_⟩
    rintro _ ⟨x, hx, rfl⟩ hxi
    exact hi x hx ((TauCeti.convexHull_pi_single_compl_singleton i).subset hxi).2
  obtain ⟨_, -, j, hj, hx⟩ := TauCeti.exists_injective_forall_mem_of_convexHull_subset_iUnion
    hlf' (fun j ↦ hw.isClosedMap _ (hF j)) hcover' hfacet'
  obtain ⟨x, -, rfl⟩ := hx (Classical.arbitrary ι)
  exact ⟨x, j, hj, fun i ↦ hw.injective.mem_set_image.1 (hx i)⟩

/-- Every finite-dimensional real normed space contains simplices so large that no set of diameter
at most `D` meets all the facets. -/
theorem TauCeti.exists_affineBasis_forall_exists_disjoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (D : ℝ) :
    ∃ b : AffineBasis (Fin (Module.finrank ℝ E + 1)) ℝ E, ∀ s : Set E,
      (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) → ∃ i, Disjoint s (convexHull ℝ (b '' {i}ᶜ)) := by
  obtain ⟨b₀⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (k := ℝ) (P := E)
    (Fintype.card_fin (Module.finrank ℝ E + 1))
  choose K hK using fun i ↦ (b₀.coord i).lipschitzWith_of_finiteDimensional
  -- Dilate the simplex by a factor `R` which is large compared to the Lipschitz constants of the
  -- barycentric coordinates.
  obtain ⟨R, hR⟩ := exists_gt (max 0 (∑ i, K i * D))
  obtain ⟨hR₀, hRD⟩ := max_lt_iff.1 hR
  refine ⟨Units.mk0 R hR₀.ne' • b₀, fun s hs ↦ ?_⟩
  by_contra! h
  choose y hys hy using fun i ↦ not_disjoint_iff.1 (h i)
  have hcoord (i) : b₀.coord i (R⁻¹ • y i) = 0 := by
    let f : E →ᵃ[ℝ] ℝ := (b₀.coord i).comp (LinearMap.lsmul ℝ E R⁻¹).toAffineMap
    have hf : y i ∈ f ⁻¹' {0} := by
      refine convexHull_min ?_ ((convex_singleton 0).affine_preimage f) (hy i)
      rintro _ ⟨k, hk, rfl⟩
      simp [f, Units.smul_def, smul_smul, hR₀.ne', b₀.coord_apply_ne (Ne.symm hk)]
    simpa [f] using hf
  -- The barycentric coordinates of a point of `s` are too small to have sum `1`.
  have hsum := b₀.sum_coord_apply_eq_one (R⁻¹ • y 0)
  have hle (i) : b₀.coord i (R⁻¹ • y 0) ≤ R⁻¹ * (K i * D) := by
    calc b₀.coord i (R⁻¹ • y 0) ≤ dist (b₀.coord i (R⁻¹ • y 0)) (b₀.coord i (R⁻¹ • y i)) := by
          rw [hcoord, dist_zero_right]
          exact Real.le_norm_self _
      _ ≤ K i * dist (R⁻¹ • y 0) (R⁻¹ • y i) := (hK i).dist_le_mul _ _
      _ = R⁻¹ * (K i * dist (y 0) (y i)) := by
          rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 hR₀.le)]
          ring
      _ ≤ R⁻¹ * (K i * D) := by
          gcongr
          exact hs _ (hys 0) _ (hys i)
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hle i
  rw [hsum, ← Finset.mul_sum, ← div_eq_inv_mul, one_le_div hR₀] at this
  exact this.not_gt hRD
