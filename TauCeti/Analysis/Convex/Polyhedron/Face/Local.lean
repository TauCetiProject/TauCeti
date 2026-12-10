/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.Facet
import TauCeti.Analysis.Convex.Polyhedron.Boundary
import Mathlib.LinearAlgebra.Projection

/-!
# Local half-space models at polyhedral facets

Near a relative interior point of a facet, the polyhedron in its affine span is cut out by
one affine inequality. An irredundant presentation has exactly one active row there.

Adapted from `Mei/Geometry/Convex/Polyhedron/Face/Local.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright: Mei contributors.
-/

public section

open Set Module Submodule Filter Topology

namespace TauCeti.IsConvexPolyhedron

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P F : Set V} [FiniteDimensional ℝ (vectorSpan ℝ P)]

/-- Near an intrinsic interior point of an exposed facet, a polyhedron is a closed half-space
in its affine span. The inequality is given by a continuous affine map whose linear kernel
cuts out the facet direction inside the polyhedron direction. -/
theorem exists_eventually_mem_iff_of_facet (hP : IsConvexPolyhedron P)
    (hF : IsExposed ℝ P F)
    (hd : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ P))
    {p : V} (hp : p ∈ intrinsicInterior ℝ F) :
    ∃ g : V →ᴬ[ℝ] ℝ, (∀ x ∈ P, g x ≤ 0) ∧ F = {x ∈ P | g x = 0} ∧
      vectorSpan ℝ F = vectorSpan ℝ P ⊓ g.toAffineMap.linear.ker ∧
      ∀ᶠ y in 𝓝 p, y ∈ P ↔ y ∈ affineSpan ℝ P ∧ g y ≤ 0 := by
  obtain ⟨ι, _, g, hpres, hrows⟩ := hP.exists_irredundant_presentation
  have hpF := intrinsicInterior_subset hp
  have hfront := hF.subset_intrinsicFrontier (fun he => by subst F; omega) hpF
  obtain ⟨j, _, hpP, hj⟩ :=
    Set.mem_iUnion₂.mp (intrinsicFrontier_subset_iUnion_active g hpres hfront)
  have hbound (k : ι) (x : V) (hx : x ∈ P) : g k x ≤ 0 :=
    ((Set.ext_iff.mp hpres x).mp hx).2 k
  have heq (k : ι) (hk : g k p = 0) : F = {x ∈ P | g k x = 0} :=
    hF.eq_setOf_eq_zero_of_finrank_add_one (g := (g k).toAffineMap) hd hp hk (hbound k)
      (hrows k).2.2.2
  have hstrict (k : ι) (hk : k ≠ j) : g k p < 0 := by
    refine lt_of_le_of_ne (hbound k p hpP) fun hz => ?_
    obtain ⟨x, hx, hxj, hxk⟩ := (hrows j).2.1
    have hxF : x ∈ F := (heq j hj).symm ▸ ⟨hx, hxj⟩
    exact (hxk k hk).ne ((heq k hz ▸ hxF).2)
  have hnear (k : ι) : ∀ᶠ y in 𝓝 p, k ≠ j → g k y ≤ 0 := by
    by_cases hk : k = j
    · exact Eventually.of_forall fun _ h => (h hk).elim
    · exact ((g k).continuous.continuousAt.eventually (gt_mem_nhds (hstrict k hk))).mono
        fun _ hy _ => hy.le
  refine ⟨g j, hbound j, heq j hj, (heq j hj).symm ▸ (hrows j).2.2.1, ?_⟩
  filter_upwards [eventually_all.mpr hnear] with y hy
  rw [Set.ext_iff.mp hpres y]
  exact ⟨fun h => ⟨h.1, h.2 j⟩, fun h => ⟨h.1, fun k => by
    by_cases hk : k = j
    · simpa only [hk] using h.2
    · exact hy k hk⟩⟩

end TauCeti.IsConvexPolyhedron

namespace AffineMap

private theorem linear_sub_eq_of_eq_zero {𝕜 V : Type*} [Ring 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (g : V →ᵃ[𝕜] 𝕜) {p : V} (hp : g p = 0) (y : V) : g.linear (y - p) = g y := by
  simpa only [vsub_eq_sub, hp, sub_zero] using g.linear_apply_vsub y p

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [AddCommGroup V] [Module 𝕜 V] {P F : Set V}

private theorem exists_projected_inward (g : V →ᵃ[𝕜] 𝕜) {p : V} (hp : p ∈ F)
    (hbound : ∀ x ∈ P, g x ≤ 0) (hface : F = {x ∈ P | g x = 0})
    (hker : vectorSpan 𝕜 F = vectorSpan 𝕜 P ⊓ g.linear.ker)
    (hne : F ≠ P) {T : Submodule 𝕜 V} (hT : IsCompl (vectorSpan 𝕜 F) T) :
    ∃ u ∈ T ⊓ vectorSpan 𝕜 P, g.linear u < 0 := by
  have hFP : F ⊆ P := fun _ hx => (hface ▸ hx).1
  obtain ⟨x, hx, hxF⟩ := Set.exists_of_ssubset (lt_of_le_of_ne hFP hne)
  have hgx : g x < 0 := lt_of_le_of_ne (hbound x hx) fun he => hxF (hface ▸ ⟨hx, he⟩)
  obtain ⟨a, u, hau, -⟩ := (vectorSpan 𝕜 F).existsUnique_add_of_isCompl hT (x - p)
  have ha := LinearMap.mem_ker.mp (hker ▸ a.property : (a : V) ∈
    vectorSpan 𝕜 P ⊓ g.linear.ker).2
  have hd : (u : V) = x - p - a := by rw [← hau, add_sub_cancel_left]
  refine ⟨u, ⟨u.property, ?_⟩, ?_⟩
  · rw [hd]
    exact sub_mem (vsub_mem_vectorSpan 𝕜 hx (hFP hp)) (vectorSpan_mono 𝕜 hFP a.property)
  · have hga := congrArg g.linear hau
    rw [map_add, ha, zero_add] at hga
    rw [hga, g.linear_sub_eq_of_eq_zero (hface ▸ hp).2]
    exact hgx

variable [IsStrictOrderedRing 𝕜]

/-- A complementary affine slice through a point of a facet cuts its inward half-space
in a ray. Strictly positive parameters of the ray avoid the facet. -/
theorem exists_lineMap_iff_halfspace (g : V →ᵃ[𝕜] 𝕜)
    (hg : ∀ x ∈ P, g x ≤ 0) (hface : F = {x ∈ P | g x = 0})
    (hker : vectorSpan 𝕜 F = vectorSpan 𝕜 P ⊓ g.linear.ker)
    (hne : F ≠ P) {p : V} (hpF : p ∈ F) {A : AffineSubspace 𝕜 V}
    (hpA : p ∈ A) (hA : IsCompl (vectorSpan 𝕜 F) A.direction) :
    ∃ q ∈ A, q ≠ p ∧ (∀ t : 𝕜, 0 < t → AffineMap.lineMap p q t ∉ F) ∧
      ∀ y ∈ A, (y ∈ affineSpan 𝕜 P ∧ g y ≤ 0) ↔
        ∃ t : 𝕜, 0 ≤ t ∧ AffineMap.lineMap p q t = y := by
  have hpP := subset_affineSpan 𝕜 P (hface ▸ hpF).1
  have hgp := (hface ▸ hpF).2
  obtain ⟨u, hu, hlu⟩ := exists_projected_inward g hpF hg hface hker hne hA
  have hlin := g.linear_sub_eq_of_eq_zero hgp
  have hval (t : 𝕜) : g (AffineMap.lineMap p (u + p) t) = t * g.linear u := by
    rw [← hlin, AffineMap.lineMap_apply_module', add_sub_cancel_right, add_sub_cancel_right,
      map_smul, smul_eq_mul]
  refine ⟨u + p, A.vadd_mem_of_mem_direction hu.1 hpA, ?_, ?_, ?_⟩
  · intro he
    have he' : u = 0 := add_right_cancel (he.trans (zero_add p).symm)
    exact hlu.ne (by rw [he', map_zero])
  · intro t ht hmem
    exact (mul_neg_of_pos_of_neg ht hlu).ne ((hval t).symm.trans (hface ▸ hmem).2)
  · intro y hyA
    constructor
    · rintro ⟨hyP, hgy⟩
      let t := g y / g.linear u
      have ht : 0 ≤ t := div_nonneg_of_nonpos hgy hlu.le
      have htd : t * g.linear u = g y := div_mul_cancel₀ _ hlu.ne
      have hmem : y - p - t • u ∈ vectorSpan 𝕜 F := by
        rw [hker]
        refine ⟨sub_mem (vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hyP hpP)
          (smul_mem _ _ hu.2), LinearMap.mem_ker.mpr ?_⟩
        rw [map_sub, hlin, map_smul, smul_eq_mul, htd, sub_self]
      have hmemA : y - p - t • u ∈ A.direction :=
        sub_mem (A.vsub_mem_direction hyA hpA) (smul_mem _ _ hu.1)
      have hz := Submodule.disjoint_def.mp hA.disjoint _ hmem hmemA
      refine ⟨t, ht, ?_⟩
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right]
      exact ((sub_eq_zero.mp hz).symm ▸ sub_add_cancel y p)
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, (hval t).trans_le (mul_nonpos_of_nonneg_of_nonpos ht hlu.le)⟩
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right]
      exact (affineSpan 𝕜 P).vadd_mem_of_mem_direction
        (by rw [direction_affineSpan]; exact smul_mem _ _ hu.2) hpP

end AffineMap
