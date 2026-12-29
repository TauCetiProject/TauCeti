/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.LocallyFinite
import TauCeti.Analysis.Convex.KnasterKuratowskiMazurkiewicz
import TauCeti.Topology.LocallyFinite.Basic

/-!
# Lebesgue's covering theorem for the simplex

If closed sets cover a simplex with `n + 1` vertices and none of them meets all the facets, then
some point lies in `n + 1` of the sets. This is the combinatorial source of lower bounds for
dimensions defined by covers: a cover of an `n`-dimensional space by small closed sets has
multiplicity at least `n + 1`.

The theorem follows from the lemma of Knaster, Kuratowski and Mazurkiewicz. Label each set of the
cover by a vertex whose opposite facet it misses. The unions of the sets with a given label are
closed and satisfy the hypothesis of the lemma, so they have a common point, which lies in a set of
each label.

## Main results

* `TauCeti.exists_injective_forall_mem_of_convexHull_subset_iUnion`: the covering theorem for the
  convex hull of finitely many points of a real normed space.
* `Convexity.StdSimplex.exists_injective_forall_mem_of_iUnion_eq_univ`: the covering theorem for
  the standard simplex.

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
  have hrange : convexHull ℝ (range a) ⊆ range w := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact ⟨.single i, by ext k; simp [w, a, Finsupp.coe_single]⟩
    · rw [range_toFun_comp_weights]
      refine (convex_iInter fun i ↦ convex_halfSpace_ge (LinearMap.proj i).isLinear 0).inter ?_
      simpa using convex_hyperplane (∑ i, LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).isLinear 1
  have hlf' : LocallyFinite fun j ↦ w '' F j :=
    hlf.image_of_isClosedMap hw.isClosedMap fun _ ↦
      (subsingleton_singleton.preimage hw.injective).isCompact
  have hcover' : convexHull ℝ (range a) ⊆ ⋃ j, w '' F j := by
    rwa [← image_iUnion, hcover, image_univ]
  have hfacet' (j : κ) : ∃ i, Disjoint (w '' F j) (convexHull ℝ (a '' {i}ᶜ)) := by
    obtain ⟨i, hi⟩ := hfacet j
    refine ⟨i, disjoint_left.2 ?_⟩
    rintro _ ⟨x, hx, rfl⟩ hxi
    refine hi x hx (convexHull_min (t := {y : ι → ℝ | y i = 0}) ?_ ?_ hxi)
    · rintro _ ⟨k, hk, rfl⟩
      exact Pi.single_eq_of_ne (Ne.symm hk) 1
    · exact convex_hyperplane (LinearMap.proj i).isLinear 0
  obtain ⟨_, -, j, hj, hx⟩ := TauCeti.exists_injective_forall_mem_of_convexHull_subset_iUnion
    hlf' (fun j ↦ hw.isClosedMap _ (hF j)) hcover' hfacet'
  obtain ⟨x, -, rfl⟩ := hx (Classical.arbitrary ι)
  exact ⟨x, j, hj, fun i ↦ hw.injective.mem_set_image.1 (hx i)⟩
