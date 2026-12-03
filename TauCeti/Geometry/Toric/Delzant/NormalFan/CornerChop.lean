/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Fan.StarSubdivision
public import TauCeti.Geometry.Toric.Delzant.CornerChop
public import TauCeti.Geometry.Toric.Delzant.NormalFan

/-!
# The normal fan of a corner chop

Let `Δ = {x | c j ≤ ⟨x, u j⟩ for every j}` be a Delzant polytope in an integral lattice
`i : N →+ V`, and let `v` be a vertex of `Δ`, at which the facets indexed by `s` meet. Chopping the
corner `v` off `Δ` at a small depth `ε > 0` adds the facet `∑ j ∈ s, (⟨x, u j⟩ - c j) = ε`, with
inward normal `∑ j ∈ s, u j` (`TauCeti.Geometry.Toric.Delzant.CornerChop`). On the symplectic side
this is the toric blowup of the fixed point over `v`; on the algebraic side the toric variety of
the normal fan is blown up at the fixed point of the maximal cone `σ_v`, the normal cone at `v`.
Classically the fan of that blowup is the star subdivision of the fan along `σ_v`. This file proves
the dictionary entry: **the normal fan of the chopped polytope is the star subdivision of the
normal fan of `Δ` along the normal cone at `v`**
(`TauCeti.Toric.IsDelzant.normalFan_cornerChop`).

The normal fan of a Delzant polytope consists of the normal cones at its points, the cones spanned
by the normals of the facets through a point (`TauCeti.Toric.IsDelzant.mem_normalFan_cones_iff`).
The star subdivision of a regular fan `Φ` along `σ_v` keeps the cones of `Φ` not containing `σ_v`
and replaces the cones containing it by the cones spanned by `u_σ = ∑ j ∈ s, u j` and the
generators of `σ_v`, omitting at least one of the latter
(`TauCeti.Toric.Fan.mem_starSubdivisionAlong_cones`). The proof matches these descriptions.

* **The rays of `σ_v`.** The rays of the normal cone at `v` are indexed by the facets through `v`,
  and the primitive generator of the ray of a facet `j` is its normal `u j`. So the ray generators
  of the star subdivision of `σ_v` along all its rays are the normals of the chopped polytope at
  the facets in `s` and at the new facet, and its cones are spanned by the normals indexed by the
  sets that omit some facet in `s` and contain no old facet outside `s`.
* **Points off the new facet.** Such a point of the chopped polytope lies on the same old facets
  as before (`TauCeti.Toric.normalCone_cornerChop_of_none_notMem`). Its normal cone is a cone of the
  normal fan of `Δ`, which does not contain `σ_v`: only `v` lies on all the facets through `v`
  (`TauCeti.Toric.IsSmoothVertex.eq_of_forall_apply_eq`), and `v` was cut off.
* **Points on the new facet.** Such a point has nonnegative coordinates `⟨x, u j⟩ - c j`,
  `j ∈ s`, summing to `ε`. Since `ε` is small, no other old facet passes through it, and some
  coordinate is nonzero. So its normal cone is a cone of the star subdivision of `σ_v`.
* **Every cone is attained.** Conversely, every set of facets of the chopped polytope of the two
  shapes above is the set of facets through some point of it. Each set lies among the facets
  through a vertex of the chopped polytope: either an old vertex other than `v`, or the new vertex
  at depth `ε` on the edge from `v` leaving a facet `j₀ ∈ s`, which lies on the new facet and on the
  facets in `s` other than `j₀`. By the face dictionary of a Delzant polytope
  (`TauCeti.Toric.IsDelzant.exists_activeSet_eq`), some point of the chopped polytope lies on
  exactly those facets.

The hypotheses on `ε` are those under which `TauCeti.Toric.IsDelzant.isDelzant_cornerChop` makes
the chop Delzant; every sufficiently small depth satisfies them
(`TauCeti.Toric.IsDelzant.eventually_normalFan_cornerChop`). For the corner `0` of the standard
simplex of size `a`, the moment polytope of `ℂPⁿ`, every depth `0 < ε < a` qualifies: the normal
fan of the moment polytope of `ℂPⁿ` blown up at a point is the star subdivision of the normal fan
of the simplex along its cone at `0` (`TauCeti.Toric.normalFan_simplex_cornerChop`).

## Main results

* `TauCeti.Toric.normalCone_cornerChop_of_none_notMem`: off the new facet, a corner chop has the
  normal cones of the original presentation.
* `TauCeti.Toric.IsDelzant.normalFan_cornerChop`: the normal fan of a corner chop is the star
  subdivision of the normal fan along the normal cone at the chopped vertex.
* `TauCeti.Toric.IsDelzant.eventually_normalFan_cornerChop`: the same for every sufficiently small
  depth.
* `TauCeti.Toric.normalFan_simplex_cornerChop`: the normal fan of the moment polytope of `ℂPⁿ`
  blown up at a point.

## References

* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, Sections 1.5 and 2.4.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, Graduate Studies in Mathematics 124,
  American Mathematical Society, 2011, Proposition 3.3.15 (star subdivisions are blowups) and
  Section 2.3 (normal fans of polytopes).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 28 (corner chops and symplectic blowups).
-/

public section

noncomputable section

open Set Filter Topology

namespace TauCeti.Toric

variable {ι N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ} {s : Finset ι} {ε : ℝ} {x v : StrongDual ℝ V}

/-- **Normal cones off the new facet.** At a point off the new facet, a corner chop has the normal
cone of the original presentation. -/
theorem normalCone_cornerChop_of_none_notMem
    (hnone : none ∉
      activeSet (facetPairing i (cornerChopNormal u s)) (cornerChopSupport c s ε) x) :
    normalCone i (cornerChopNormal u s) (cornerChopSupport c s ε) x = normalCone i u c x := by
  simp only [normalCone_def, activeSet_cornerChop_of_none_notMem hnone, image_image,
    cornerChopNormal_some]

/-! ### The rays of the normal cone at a vertex -/

/-- The rays of the normal cone at a point of a Delzant polytope are indexed by the facets through
the point. -/
private def normalConeRayEquiv (hi : IsIntegralLattice i) (hΔ : IsDelzant i u c)
    (hv : v ∈ facetPolyhedron i u c) :
    ToricRay (normalCone i u c v) ≃ activeSet (facetPairing i u) c v :=
  toricRayEquivOfLinearIndependent (fun j : activeSet (facetPairing i u) c v ↦ i (u j))
    (hΔ.linearIndepOn_real_activeSet hi hv) (by rw [normalCone_def, image_eq_range])

/-- The primitive generator of the ray of the normal cone indexed by a facet is the normal of that
facet. -/
private theorem primitiveGenerator_normalCone (hi : IsIntegralLattice i)
    (hΔ : IsDelzant i u c) (hv : v ∈ facetPolyhedron i u c)
    (hσ : IsToricCone i (normalCone i u c v)) (ρ : ToricRay (normalCone i u c v)) :
    primitiveGenerator hi hσ ρ = u (normalConeRayEquiv hi hΔ hv ρ) := by
  have := hi.finiteDimensional
  refine (IsPrimitiveGenerator.eq_primitiveGenerator ?_ hi hσ).symm
  -- `normalConeRayEquiv` is by definition the ray equivalence of the active normals.
  exact isPrimitiveGenerator_iff.2
    ⟨(apply_mem_iff_toricRayEquivOfLinearIndependent
      (fun j : activeSet (facetPairing i u) c v ↦ i (u j)) _ _ ρ _).2 rfl, hΔ.isPrimitive _⟩

/-- The ray generators of the star subdivision of the normal cone at `v` along all its rays are the
normals of the polytope chopped at `v`: the normal `u j` of a facet `j` through `v` at its ray, and
the new normal `∑ j ∈ s, u j` at `none`. -/
private theorem starSubdivisionGenerator_normalCone (hi : IsIntegralLattice i)
    (hΔ : IsDelzant i u c) (hv : v ∈ facetPolyhedron i u c)
    (hs : (s : Set ι) = activeSet (facetPairing i u) c v)
    (hσ : IsToricCone i (normalCone i u c v))
    (hσσ : (normalCone i u c v).IsFaceOf (normalCone i u c v)) (hfg : (normalCone i u c v).FG)
    (k : Option (ToricRay (normalCone i u c v))) :
    starSubdivisionGenerator hi (ToricRay.faceFinset hσσ hfg) hσ k =
      cornerChopNormal u s (k.map fun ρ ↦ (normalConeRayEquiv hi hΔ hv ρ : ι)) := by
  cases k with
  | some ρ => simp [primitiveGenerator_normalCone hi hΔ hv]
  | none =>
    set e := normalConeRayEquiv hi hΔ hv
    have hmem (j : ι) (hj : j ∈ s) : j ∈ activeSet (facetPairing i u) c v := by
      rw [← hs]
      exact hj
    simp only [starSubdivisionGenerator_none, Option.map_none, cornerChopNormal_none]
    refine Finset.sum_bij' (fun ρ _ ↦ (e ρ : ι)) (fun j hj ↦ e.symm ⟨j, hmem j hj⟩)
      (fun ρ _ ↦ ?_) (fun j _ ↦ ?_) (fun ρ _ ↦ by simp) (fun j _ ↦ by simp)
      (fun ρ _ ↦ primitiveGenerator_normalCone hi hΔ hv hσ ρ)
    · rw [← Finset.mem_coe, hs]
      exact (e ρ).property
    · rw [ToricRay.mem_faceFinset]
      exact (e.symm _).val.isFaceOf.le

/-- **The cones of the star subdivision of the normal cone at a vertex.** The cones of the star
subdivision of the normal cone at `v` along all its rays are the cones spanned by the normals of the
polytope chopped at `v` indexed by the sets of facets that contain no old facet outside `s` and omit
some facet in `s`. -/
private theorem mem_starSubdivision_normalCone_cones_iff (hi : IsIntegralLattice i)
    (hΔ : IsDelzant i u c) (hv : v ∈ facetPolyhedron i u c)
    (hs : (s : Set ι) = activeSet (facetPairing i u) c v)
    (hσ : IsRegularCone i (normalCone i u c v))
    (hσσ : (normalCone i u c v).IsFaceOf (normalCone i u c v)) (hfg : (normalCone i u c v).FG)
    {C : PointedCone ℝ V} :
    C ∈ (Fan.starSubdivision hi (ToricRay.faceFinset hσσ hfg) hσ).cones ↔
      ∃ T : Set (Option ι), (∀ j, some j ∈ T → j ∈ s) ∧ (∃ j ∈ s, some j ∉ T) ∧
        PointedCone.hull ℝ ((fun o ↦ i (cornerChopNormal u s o)) '' T) = C := by
  set e := normalConeRayEquiv hi hΔ hv
  set φ : Option (ToricRay (normalCone i u c v)) → Option ι := Option.map fun ρ ↦ (e ρ : ι)
  have hφ : Function.Injective φ := Option.map_injective (Subtype.val_injective.comp e.injective)
  have hes (ρ : ToricRay (normalCone i u c v)) : (e ρ : ι) ∈ s := by
    rw [← Finset.mem_coe, hs]
    exact (e ρ).property
  have hmem (j : ι) (hj : j ∈ s) : j ∈ activeSet (facetPairing i u) c v := by
    rw [← hs]
    exact hj
  have hcone (S : Set (Option (ToricRay (normalCone i u c v)))) :
      starSubdivisionCone hi (ToricRay.faceFinset hσσ hfg) hσ.toIsToricCone S =
        PointedCone.hull ℝ ((fun o ↦ i (cornerChopNormal u s o)) '' (φ '' S)) := by
    rw [starSubdivisionCone_def, image_image, image_image]
    simp only [starSubdivisionGenerator_normalCone hi hΔ hv hs, φ, e]
  rw [Fan.mem_starSubdivision_cones]
  constructor
  · rintro ⟨S, ⟨ρ₀, -, hρ₀⟩, rfl⟩
    refine ⟨φ '' S, ?_, ⟨e ρ₀, hes ρ₀, ?_⟩, (hcone S).symm⟩
    · rintro j ⟨_ | ρ, -, hj⟩
      · cases hj
      · cases hj
        exact hes ρ
    · rintro ⟨k, hk, hkρ₀⟩
      obtain rfl : k = some ρ₀ := hφ (hkρ₀.trans (Option.map_some ..).symm)
      exact hρ₀ hk
  · rintro ⟨T, hTs, ⟨j₀, hj₀, hj₀T⟩, rfl⟩
    refine ⟨φ ⁻¹' T, ⟨e.symm ⟨j₀, hmem j₀ hj₀⟩, ?_, by simpa [φ] using hj₀T⟩, ?_⟩
    · rw [ToricRay.mem_faceFinset]
      exact (e.symm _).val.isFaceOf.le
    rw [hcone, image_preimage_eq_of_subset]
    rintro (_ | j) hj
    · exact ⟨none, rfl⟩
    · exact ⟨some (e.symm ⟨j, hmem j (hTs j hj)⟩), by simp [φ]⟩

/-! ### The normal fan of a corner chop -/

/-- **The new vertex on an edge.** For a facet `j₀` through the chopped smooth vertex `v`, some
point of the chopped polytope lies on the new facet and on the facets through `v` other than `j₀`:
the vertex of the chop on the edge of `Δ` leaving the facet `j₀`. -/
private theorem exists_insert_none_image_some_subset_activeSet [Finite ι]
    (hi : IsIntegralLattice i) (hv : IsSmoothVertex i u c v)
    (hs : (s : Set ι) = activeSet (facetPairing i u) c v) (hε0 : 0 < ε)
    (hε : ∀ x : StrongDual ℝ V, (∀ j ∈ s, c j ≤ x (i (u j))) → ∑ j ∈ s, (x (i (u j)) - c j) ≤ ε →
      ∀ k ∉ s, c k < x (i (u k))) {j₀ : ι} (hj₀ : j₀ ∈ s) :
    ∃ z ∈ facetPolyhedron i (cornerChopNormal u s) (cornerChopSupport c s ε),
      insert none (some '' ((s : Set ι) \ {j₀})) ⊆
        activeSet (facetPairing i (cornerChopNormal u s)) (cornerChopSupport c s ε) z := by
  classical
  obtain ⟨w, hw, -⟩ := hv.exists_coord hi hs
  have hvs (j : ι) (hj : j ∈ s) : v (i (u j)) = c j := by
    have hj' : j ∈ activeSet (facetPairing i u) c v := by
      rw [← hs]
      exact hj
    rwa [mem_activeSet, facetPairing_apply] at hj'
  -- The point `v + ε w j₀` has the coordinate `ε` at `j₀` and `0` at the other facets in `s`.
  have hz (k : ι) (hk : k ∈ s) :
      (v + ε • w j₀) (i (u k)) = c k + if j₀ = k then ε else 0 := by
    simp [hvs k hk, hw j₀ hj₀ k hk]
  have hzj (j : ι) (hj : j ∈ s) (hne : j ≠ j₀) : (v + ε • w j₀) (i (u j)) = c j := by
    simp [hz j hj, Ne.symm hne]
  have hzj₀ : (v + ε • w j₀) (i (u j₀)) = c j₀ + ε := by
    simp [hz j₀ hj₀]
  refine ⟨v + ε • w j₀, extremePoints_subset
    ((hv.mem_extremePoints_facetPolyhedron_cornerChop_iff hi hs hε0 hε).2
      (Or.inr ⟨j₀, hj₀, hzj₀, hzj⟩)), ?_⟩
  rintro _ (rfl | ⟨j, ⟨hj, hjj₀⟩, rfl⟩)
  · rw [none_mem_activeSet_cornerChop_iff,
      Finset.sum_eq_single_of_mem j₀ hj₀ fun k hk hkj₀ ↦ by rw [hzj k hk hkj₀, sub_self], hzj₀,
      add_sub_cancel_left]
  · rw [some_mem_activeSet_cornerChop_iff, mem_activeSet, facetPairing_apply]
    exact hzj j hj (by simpa using hjj₀)

/-- At a point on the new facet of a small corner chop, the old facets through it pass through the
chopped vertex, and some facet through the chopped vertex misses it. -/
private theorem forall_mem_and_exists_notMem_of_none_mem (hε0 : 0 < ε)
    (hε : ∀ x : StrongDual ℝ V, (∀ j ∈ s, c j ≤ x (i (u j))) → ∑ j ∈ s, (x (i (u j)) - c j) ≤ ε →
      ∀ k ∉ s, c k < x (i (u k)))
    (hx : x ∈ facetPolyhedron i (cornerChopNormal u s) (cornerChopSupport c s ε))
    (hnone : none ∈
      activeSet (facetPairing i (cornerChopNormal u s)) (cornerChopSupport c s ε) x) :
    (∀ j, some j ∈
        activeSet (facetPairing i (cornerChopNormal u s)) (cornerChopSupport c s ε) x → j ∈ s) ∧
      ∃ j ∈ s, some j ∉
        activeSet (facetPairing i (cornerChopNormal u s)) (cornerChopSupport c s ε) x := by
  have hxP := mem_facetPolyhedron.1 (facetPolyhedron_cornerChop_subset hx)
  have hsum := none_mem_activeSet_cornerChop_iff.1 hnone
  simp only [some_mem_activeSet_cornerChop_iff]
  simp only [mem_activeSet, facetPairing_apply]
  refine ⟨fun j hj ↦ by_contra fun hjs ↦ (hε x (fun k _ ↦ hxP k) hsum.le j hjs).ne' hj, ?_⟩
  -- The coordinates relative to the chopped vertex sum to `ε > 0`, so one of them is nonzero.
  by_contra! h
  rw [Finset.sum_eq_zero fun j hj ↦ by rw [h j hj, sub_self]] at hsum
  exact hε0.ne hsum

/-- Every normal cone of `Δ` not containing the normal cone at the chopped vertex `v` is a normal
cone of the chopped polytope. -/
private theorem exists_normalCone_cornerChop_eq_normalCone [Finite ι] (hi : IsIntegralLattice i)
    (hΔ : IsDelzant i u c) (hΔ' : IsDelzant i (cornerChopNormal u s) (cornerChopSupport c s ε))
    (hv : v ∈ (facetPolyhedron i u c).extremePoints ℝ)
    (hs : (s : Set ι) = activeSet (facetPairing i u) c v) (hε0 : 0 < ε)
    (hε : ∀ x : StrongDual ℝ V, (∀ j ∈ s, c j ≤ x (i (u j))) → ∑ j ∈ s, (x (i (u j)) - c j) ≤ ε →
      ∀ k ∉ s, c k < x (i (u k)))
    (hx : x ∈ facetPolyhedron i u c) (hvx : ¬normalCone i u c v ≤ normalCone i u c x) :
    ∃ y ∈ facetPolyhedron i (cornerChopNormal u s) (cornerChopSupport c s ε),
      normalCone i (cornerChopNormal u s) (cornerChopSupport c s ε) y = normalCone i u c x := by
  have := hi.finiteDimensional
  have hsv := hΔ.isSmoothVertex v hv
  rw [hΔ.normalCone_le_normalCone_iff hi (extremePoints_subset hv) hx, ← hs] at hvx
  -- Some vertex of the chopped polytope lies on the facets through `x`.
  have hne : (facetFace i (cornerChopNormal u s) (cornerChopSupport c s ε)
      (some '' activeSet (facetPairing i u) c x)).Nonempty := by
    obtain ⟨w, hw, hsub⟩ := exists_mem_extremePoints_activeSet_subset hΔ.isCompact hx
    by_cases hwv : w = v
    · -- The facets through `x` pass through `v` and miss a facet `j₀` through `v`, so the new
      -- vertex on the edge leaving `j₀` lies on them.
      subst hwv
      obtain ⟨j₀, hj₀, hj₀x⟩ := not_subset.1 hvx
      obtain ⟨z, hz, hzA⟩ := exists_insert_none_image_some_subset_activeSet hi hsv hs hε0 hε hj₀
      refine ⟨z, ?_⟩
      rw [facetFace_def]
      refine ⟨hz, ?_⟩
      rintro _ ⟨j, hj, rfl⟩
      refine hzA (Or.inr ⟨j, ⟨?_, fun h ↦ hj₀x (by rw [← mem_singleton_iff.1 h]; exact hj)⟩, rfl⟩)
      rw [hs]
      exact hsub hj
    · -- Otherwise a vertex of `Δ` other than `v` is a vertex of the chop.
      have hw' := (hsv.mem_extremePoints_facetPolyhedron_cornerChop_iff hi hs hε0 hε).2
        (Or.inl ⟨hw, hwv⟩)
      refine ⟨w, ?_⟩
      rw [facetFace_def]
      refine ⟨extremePoints_subset hw', ?_⟩
      rintro _ ⟨j, hj, rfl⟩
      exact some_mem_activeSet_cornerChop_iff.2 (hsub hj)
  obtain ⟨y, hy, hyA⟩ := hΔ'.exists_activeSet_eq hi hne
  refine ⟨y, hy, ?_⟩
  simp only [normalCone_def, hyA, image_image, cornerChopNormal_some]

/-- Every cone spanned by the normals of the chopped polytope indexed by a set `T` of its facets
that contains no old facet outside `s` and omits some facet in `s` is a normal cone of the chopped
polytope. -/
private theorem exists_normalCone_cornerChop_eq_hull [Finite ι] (hi : IsIntegralLattice i)
    (hΔ' : IsDelzant i (cornerChopNormal u s) (cornerChopSupport c s ε))
    (hv : IsSmoothVertex i u c v) (hs : (s : Set ι) = activeSet (facetPairing i u) c v)
    (hε0 : 0 < ε)
    (hε : ∀ x : StrongDual ℝ V, (∀ j ∈ s, c j ≤ x (i (u j))) → ∑ j ∈ s, (x (i (u j)) - c j) ≤ ε →
      ∀ k ∉ s, c k < x (i (u k)))
    {T : Set (Option ι)} (hTs : ∀ j, some j ∈ T → j ∈ s) (hT : ∃ j ∈ s, some j ∉ T) :
    ∃ y ∈ facetPolyhedron i (cornerChopNormal u s) (cornerChopSupport c s ε),
      normalCone i (cornerChopNormal u s) (cornerChopSupport c s ε) y =
        PointedCone.hull ℝ ((fun o ↦ i (cornerChopNormal u s o)) '' T) := by
  obtain ⟨j₀, hj₀, hj₀T⟩ := hT
  obtain ⟨z, hz, hzA⟩ := exists_insert_none_image_some_subset_activeSet hi hv hs hε0 hε hj₀
  have hne : (facetFace i (cornerChopNormal u s) (cornerChopSupport c s ε) T).Nonempty := by
    refine ⟨z, ?_⟩
    rw [facetFace_def]
    refine ⟨hz, fun o ho ↦ hzA ?_⟩
    cases o with
    | none => exact mem_insert none _
    | some j =>
      exact Or.inr ⟨j, ⟨hTs j ho, fun h ↦ hj₀T (by rw [← mem_singleton_iff.1 h]; exact ho)⟩, rfl⟩
  obtain ⟨y, hy, hyA⟩ := hΔ'.exists_activeSet_eq hi hne
  exact ⟨y, hy, by rw [normalCone_def, hyA]⟩

/-- **The normal fan of a corner chop is a star subdivision.** Let `Δ` be a Delzant polytope in an
integral lattice and `v` a vertex of `Δ`, at which the facets indexed by `s` meet. Chop the corner
`v` off `Δ` at a depth `ε > 0` for which the constraints of `Δ` inactive at `v` stay inactive on the
simplex `{y j ≥ 0, ∑ j, y j ≤ ε}` in the coordinates `y j = ⟨x, u j⟩ - c j` relative to `v`, and
suppose that the chopped polytope is Delzant. Then its normal fan is the star subdivision of the
normal fan of `Δ` along the normal cone at `v`. In toric geometry this says that the toric variety
of the chop is the blowup of that of `Δ` at the fixed point over `v`. -/
theorem IsDelzant.normalFan_cornerChop [Finite ι] (hi : IsIntegralLattice i)
    (hΔ : IsDelzant i u c) (hv : v ∈ (facetPolyhedron i u c).extremePoints ℝ)
    (hs : (s : Set ι) = activeSet (facetPairing i u) c v) (hε0 : 0 < ε)
    (hε : ∀ x : StrongDual ℝ V, (∀ j ∈ s, c j ≤ x (i (u j))) → ∑ j ∈ s, (x (i (u j)) - c j) ≤ ε →
      ∀ k ∉ s, c k < x (i (u k)))
    (hΔ' : IsDelzant i (cornerChopNormal u s) (cornerChopSupport c s ε)) :
    hΔ'.normalFan hi = (hΔ.normalFan hi).starSubdivisionAlong (hΔ.isRegular_normalFan hi)
      (hΔ.normalCone_mem_normalFan_cones hi (extremePoints_subset hv)) := by
  have hvP := extremePoints_subset hv
  have hsv := hΔ.isSmoothVertex v hv
  -- Only `v` lies on all the facets through `v`.
  have hle {y : StrongDual ℝ V} (hy : y ∈ facetPolyhedron i u c) :
      normalCone i u c v ≤ normalCone i u c y ↔ y = v := by
    rw [hΔ.normalCone_le_normalCone_iff hi hvP hy]
    refine ⟨fun h ↦ hsv.eq_of_forall_apply_eq hi hs fun j hj ↦ ?_, fun h ↦ h ▸ subset_rfl⟩
    have hj' : j ∈ activeSet (facetPairing i u) c y := h (by rw [← hs]; exact hj)
    rwa [mem_activeSet, facetPairing_apply] at hj'
  ext C
  rw [hΔ'.mem_normalFan_cones_iff hi, Fan.mem_starSubdivisionAlong_cones]
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases hnone : none ∈
        activeSet (facetPairing i (cornerChopNormal u s)) (cornerChopSupport c s ε) x
    · -- On the new facet the normal cone lies in the star subdivision of the cone at `v`.
      obtain ⟨hxs, hxs'⟩ := forall_mem_and_exists_notMem_of_none_mem hε0 hε hx hnone
      exact Or.inr ⟨_, hΔ.normalCone_mem_normalFan_cones hi hvP, le_rfl,
        (mem_starSubdivision_normalCone_cones_iff hi hΔ hvP hs _ _ _).2
          ⟨_, hxs, hxs', (normalCone_def).symm⟩⟩
    · -- Off it the normal cone is an old one, at a point other than `v`.
      have hxP := facetPolyhedron_cornerChop_subset hx
      rw [normalCone_cornerChop_of_none_notMem hnone]
      refine Or.inl ⟨hΔ.normalCone_mem_normalFan_cones hi hxP, fun h ↦ ?_⟩
      rw [hle hxP] at h
      subst h
      exact notMem_facetPolyhedron_cornerChop hs.subset hε0 hx
  · rintro (⟨hC, hvC⟩ | ⟨τ, hτ, hvτ, hC⟩)
    · obtain ⟨x, hx, rfl⟩ := (hΔ.mem_normalFan_cones_iff hi).1 hC
      exact exists_normalCone_cornerChop_eq_normalCone hi hΔ hΔ' hv hs hε0 hε hx hvC
    · -- The only cone of the normal fan containing the cone at `v` is that cone.
      obtain ⟨y, hy, rfl⟩ := (hΔ.mem_normalFan_cones_iff hi).1 hτ
      obtain rfl := (hle hy).1 hvτ
      obtain ⟨T, hTs, hT, rfl⟩ :=
        (mem_starSubdivision_normalCone_cones_iff hi hΔ hy hs _ _ _).1 hC
      exact exists_normalCone_cornerChop_eq_hull hi hΔ' hsv hs hε0 hε hTs hT

/-- **The normal fan of a small corner chop is a star subdivision.** Let `Δ` be a Delzant polytope
in an integral lattice of rank at least two and `v` a vertex of `Δ`, at which the facets indexed by
`s` meet. For every sufficiently small depth `ε > 0`, chopping the corner `v` off `Δ` gives a
Delzant polytope whose normal fan is the star subdivision of the normal fan of `Δ` along the normal
cone at `v`. -/
theorem IsDelzant.eventually_normalFan_cornerChop [Finite ι] (hi : IsIntegralLattice i)
    (hΔ : IsDelzant i u c) (hv : v ∈ (facetPolyhedron i u c).extremePoints ℝ)
    (hs : (s : Set ι) = activeSet (facetPairing i u) c v) (hV : 2 ≤ Module.finrank ℝ V) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ hΔ' : IsDelzant i (cornerChopNormal u s) (cornerChopSupport c s ε),
      hΔ'.normalFan hi = (hΔ.normalFan hi).starSubdivisionAlong (hΔ.isRegular_normalFan hi)
        (hΔ.normalCone_mem_normalFan_cones hi (extremePoints_subset hv)) := by
  filter_upwards [self_mem_nhdsWithin, hΔ.eventually_isDelzant_cornerChop hi hv hs hV,
    ((hΔ.isSmoothVertex v hv).eventually_forall_lt_apply hi (extremePoints_subset hv)
      hs).filter_mono nhdsWithin_le_nhds] with ε (hε0 : 0 < ε) hΔ' hε
  exact ⟨hΔ', hΔ.normalFan_cornerChop hi hv hs hε0 hε hΔ'⟩

/-- **The normal fan of `ℂPⁿ` blown up at a point.** For `0 < ε < a`, the normal fan of the
standard simplex of size `a` in `ℝⁿ` chopped at its corner `0` at depth `ε`, the moment polytope of
`ℂPⁿ` blown up at a fixed point, is the star subdivision of the normal fan of the simplex along its
normal cone at `0`. The chopped simplex is Delzant for `n ≥ 2`
(`TauCeti.Toric.isDelzant_simplex_cornerChop`). -/
theorem normalFan_simplex_cornerChop {n : ℕ} [NeZero n] {a : ℝ} (hε0 : 0 < ε) (hεa : ε < a)
    (hΔ' : IsDelzant ((Int.castAddHom ℝ).compLeft (Fin n))
      (cornerChopNormal (simplexNormal (Fin n)) (Finset.univ.map .some))
      (cornerChopSupport (simplexSupport a) (Finset.univ.map .some) ε)) :
    hΔ'.normalFan (isIntegralLattice_intCast n) =
      ((isDelzant_simplex (hε0.trans hεa)).normalFan
        (isIntegralLattice_intCast n)).starSubdivisionAlong
        ((isDelzant_simplex (hε0.trans hεa)).isRegular_normalFan (isIntegralLattice_intCast n))
        ((isDelzant_simplex (hε0.trans hεa)).normalCone_mem_normalFan_cones
          (isIntegralLattice_intCast n) (extremePoints_subset
            ((mem_extremePoints_facetPolyhedron_simplex_iff (hε0.trans hεa)).2 (Or.inl rfl)))) :=
  (isDelzant_simplex (hε0.trans hεa)).normalFan_cornerChop (isIntegralLattice_intCast n)
    ((mem_extremePoints_facetPolyhedron_simplex_iff (hε0.trans hεa)).2 (Or.inl rfl))
    (coe_map_some_eq_activeSet_simplex_zero (hε0.trans hεa).ne') hε0
    (lt_apply_simplex_of_sum_le hεa) hΔ'

end TauCeti.Toric
