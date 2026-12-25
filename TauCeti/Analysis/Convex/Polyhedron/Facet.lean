/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.Direction
public import Mathlib.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Polyhedron.Boundary
import TauCeti.LinearAlgebra.AffineSpace.Span
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Order.Minimal
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Facet presentations and relative frontiers

A polyhedron admits a half-space presentation within its affine span
in which every row defines a genuine facet. Its relative frontier is therefore
covered by facets. This identifies the geometric boundary used by signed facet
sums, including for unbounded and lower-dimensional polyhedra with lineality.

Adapted from `Mei/Geometry/Convex/Polyhedron/Face/Facet.lean` at
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`7f1e4c7714fb020473694755ad8748c8f15d0e7f` (Apache 2.0).

The construction uses `Convex.exists_mem_zero_iff_forall` to obtain simultaneous
strict inequalities and `TauCeti.vectorSpan_active_eq` to identify each facet direction.
Its relative dimension follows from `Module.Dual.finrank_ker_inf_add_one`.
The selected indices belong to the input family, so their original normal and offset data are
preserved. The thinning and active-row witnesses need neither a topology nor finite dimension.
The continuous irredundant presentation additionally retains exposedness, without finite
dimension. The facet dimension formulas and facet coverage assume that the parent direction is
finite-dimensional. With continuous addition and scalar multiplication, the intrinsic frontier
is the union of its nonempty exposed facets.

Conversely, for a given presentation in which every row is violated at a point satisfying all the
others, the facets are exactly the active faces of the single rows
(`TauCeti.setOf_isExposed_finrank_add_one_eq_range`), and different rows have different active
faces (`TauCeti.active_injective_of_exterior_witness`). When the affine span is the whole space, the
presentation need not mention it, and the facets are the nonempty exposed faces of codimension one
in the ambient space (`TauCeti.setOf_isExposed_finrank_add_one_eq_range_of_affineSpan_eq_top`,
`TauCeti.active_injective_of_exterior_witness_of_affineSpan_eq_top`). A point satisfying all rows
strictly is an interior point (`TauCeti.mem_interior_setOf_forall_nonpos`), which is a convenient
way to see that the affine span is the whole space.

Near a relative interior point of a facet, the polyhedron agrees locally in its affine span
with a single closed half-space. This local description is adapted from
`Mei/Geometry/Convex/Polyhedron/Face/Local.lean` at commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).

General proper-exposed boundary characterizations belong to
`TauCeti.Analysis.Convex.Polyhedron.Boundary`.
-/

public section

open Set Module AffineSubspace

namespace TauCeti

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] {P : Set V}

/-- Select a minimal finite subfamily of a relative presentation. Each retained row has a
point in the affine span violating it while satisfying every other retained inequality. -/
theorem exists_affine_subfamily_with_exterior_witness [Finite ι] (f : ι → (V →ᵃ[ℝ] ℝ))
    (hf : P = {x | x ∈ affineSpan ℝ P ∧ ∀ j, f j x ≤ 0}) :
    ∃ S : Finset ι, P = {x | x ∈ affineSpan ℝ P ∧ ∀ j ∈ S, f j x ≤ 0} ∧
      ∀ j : S, ∃ x ∈ affineSpan ℝ P, 0 < f j x ∧ ∀ l : S, l ≠ j → f l x ≤ 0 := by
  classical
  let := Fintype.ofFinite ι
  let presents (S : Finset ι) := P = {x | x ∈ affineSpan ℝ P ∧ ∀ j ∈ S, f j x ≤ 0}
  have hu : presents Finset.univ := by simpa only [presents, Finset.mem_univ, forall_const] using hf
  obtain ⟨S, hS⟩ := exists_minimal_of_wellFoundedLT presents ⟨_, hu⟩
  have hpres := hS.1
  refine ⟨S, hpres, fun j => ?_⟩
  have hw : ∃ x ∈ affineSpan ℝ P, (∀ l ∈ S.erase j.val, f l x ≤ 0) ∧ 0 < f j.val x := by
    by_contra! hn
    have herase : presents (S.erase j.val) := by
      apply Set.Subset.antisymm
      · intro x hx
        exact ⟨subset_affineSpan ℝ P hx,
          fun l hl => (hpres ▸ hx).2 l (Finset.mem_of_mem_erase hl)⟩
      · rintro x ⟨hxA, hx⟩
        rw [hpres]
        refine ⟨hxA, fun l hl => ?_⟩
        by_cases he : l = j.val
        · subst l
          exact hn x hxA hx
        · exact hx l (Finset.mem_erase.mpr ⟨he, hl⟩)
    exact hS.not_prop_of_lt (Finset.erase_ssubset j.property) herase
  obtain ⟨x, hx, hother, hj⟩ := hw
  exact ⟨x, hx, hj, fun l hl => hother l
    (Finset.mem_erase.mpr ⟨fun e => hl (Subtype.ext e), l.property⟩)⟩

/-- A set presented by affine inequalities within its affine span is convex. -/
private theorem convex_of_eq_setOf_mem_affineSpan (g : ι → (V →ᵃ[ℝ] ℝ))
    (hf : P = {x | x ∈ affineSpan ℝ P ∧ ∀ j, g j x ≤ 0}) : Convex ℝ P := by
  rw [hf, Set.ofPred_and, SetLike.setOfPred_mem_eq, Set.ofPred_forall]
  exact (affineSpan ℝ P).convex.inter
    (convex_iInter fun j => (convex_Iic (0 : ℝ)).affine_preimage (g j))

/-- For a finite relative presentation with an exterior violation witness for every
row, each row has a feasible point where only it is active. The active face direction is its
linear kernel inside the parent direction, and the row is nonzero on that direction. -/
theorem single_active_of_exterior_witness [Finite ι] (g : ι → (V →ᵃ[ℝ] ℝ))
    (hf : P = {x | x ∈ affineSpan ℝ P ∧ ∀ j, g j x ≤ 0})
    (hw : ∀ j, ∃ x ∈ affineSpan ℝ P, 0 < g j x ∧ ∀ l ≠ j, g l x ≤ 0) :
    ∀ j, (∃ p ∈ P, g j p = 0 ∧ ∀ l ≠ j, g l p < 0) ∧
      vectorSpan ℝ {p ∈ P | g j p = 0} = vectorSpan ℝ P ⊓ (g j).linear.ker ∧
      ¬ vectorSpan ℝ P ≤ (g j).linear.ker := by
  classical
  intro j
  have hne : P.Nonempty := by
    obtain ⟨x, hxA, _, _⟩ := hw j
    exact (affineSpan_nonempty ℝ).mp ⟨x, hxA⟩
  let A := affineSpan ℝ P
  have hconv := convex_of_eq_setOf_mem_affineSpan g hf
  obtain ⟨q, hq, hqzero⟩ := hconv.exists_mem_zero_iff_forall hne g
  have hqstrict (j : ι) : g j q < 0 := by
    refine lt_of_le_of_ne ((hf ▸ hq).2 j) fun hz => ?_
    obtain ⟨x, hxA, hx, _⟩ := hw j
    have heq : P.EqOn (g j) (AffineMap.const ℝ V 0) := by
      simpa only [Set.EqOn, AffineMap.const_apply] using (hqzero j).mp hz
    exact hx.ne' ((AffineMap.eqOn_affineSpan heq hxA).trans (AffineMap.const_apply _ _ _ _))
  obtain ⟨x, hxA, hxj, hxother⟩ := hw j
  obtain ⟨p, hseg, hpj, hpstrict⟩ :=
    exists_mem_openSegment_single_active g j hqstrict hxj hxother
  have hpA := A.convex.segment_subset (subset_affineSpan ℝ P hq) hxA
    (openSegment_subset_segment _ _ _ hseg)
  have hpP : p ∈ P := by
    rw [hf]
    refine ⟨hpA, fun l => ?_⟩
    by_cases he : l = j
    · simpa only [he] using hpj.le
    · exact (hpstrict l he).le
  have hspan := vectorSpan_active_eq g A j hpA hpj hpstrict
  have hset : {y | y ∈ A ∧ (∀ l, g l y ≤ 0) ∧ g j y = 0} = {y ∈ P | g j y = 0} := by
    ext y
    exact ⟨fun h => ⟨(Set.ext_iff.mp hf y).mpr ⟨h.1, h.2.1⟩, h.2.2⟩,
      fun h => ⟨((Set.ext_iff.mp hf y).mp h.1).1, ((Set.ext_iff.mp hf y).mp h.1).2, h.2⟩⟩
  rw [hset, direction_affineSpan] at hspan
  refine ⟨⟨p, hpP, hpj, hpstrict⟩, hspan, fun h => ?_⟩
  have hv := LinearMap.mem_ker.mp (h (vsub_mem_vectorSpan ℝ hpP hq))
  rw [AffineMap.linear_apply_vsub] at hv
  have hgq : g j q = 0 := by simpa [hpj] using hv
  exact (hqstrict j).ne hgq

/-- A finite subfamily `S` of `f` still presents `P` within its affine span. Each `j ∈ S`
has a point of `P` where `j` is active and every other retained row in `S` is strictly negative.
The face direction is the row kernel within the parent direction, and `vectorSpan ℝ P`
is not contained in `(f j).linear.ker`. -/
theorem exists_irredundant_affine_subfamily [Finite ι] (f : ι → (V →ᵃ[ℝ] ℝ))
    (hf : P = {x | x ∈ affineSpan ℝ P ∧ ∀ j, f j x ≤ 0}) :
    ∃ S : Finset ι, P = {x | x ∈ affineSpan ℝ P ∧ ∀ j ∈ S, f j x ≤ 0} ∧
      ∀ j : S, (∃ p ∈ P, f j p = 0 ∧ ∀ l : S, l ≠ j → f l p < 0) ∧
        vectorSpan ℝ {p ∈ P | f j p = 0} = vectorSpan ℝ P ⊓ (f j).linear.ker ∧
        ¬ vectorSpan ℝ P ≤ (f j).linear.ker := by
  obtain ⟨S, hS, hw⟩ := exists_affine_subfamily_with_exterior_witness f hf
  refine ⟨S, hS, single_active_of_exterior_witness (fun j : S => f j) ?_ hw⟩
  simpa only [Subtype.forall] using hS

/-- In an irredundant finite presentation of `P` within its affine span, distinct rows have distinct
active faces. -/
theorem active_injective_of_exterior_witness [Finite ι] (g : ι → (V →ᵃ[ℝ] ℝ))
    (hf : P = {x | x ∈ affineSpan ℝ P ∧ ∀ j, g j x ≤ 0})
    (hw : ∀ j, ∃ x ∈ affineSpan ℝ P, 0 < g j x ∧ ∀ l ≠ j, g l x ≤ 0) :
    Function.Injective fun j => {x ∈ P | g j x = 0} := by
  intro j k hjk
  obtain ⟨p, hp, hpj, hpl⟩ := (single_active_of_exterior_witness g hf hw j).1
  by_contra hne
  exact (hpl k (Ne.symm hne)).ne ((Set.ext_iff.mp hjk p).mp ⟨hp, hpj⟩).2

/-- In an irredundant finite presentation of a set with full affine span, distinct rows have
distinct active faces. -/
theorem active_injective_of_exterior_witness_of_affineSpan_eq_top [Finite ι]
    (g : ι → (V →ᵃ[ℝ] ℝ)) (hspan : affineSpan ℝ P = ⊤) (hf : P = {x | ∀ j, g j x ≤ 0})
    (hw : ∀ j, ∃ x, 0 < g j x ∧ ∀ l ≠ j, g l x ≤ 0) :
    Function.Injective fun j => {x ∈ P | g j x = 0} :=
  active_injective_of_exterior_witness g (by simpa [hspan] using hf) (by simpa [hspan] using hw)

variable [TopologicalSpace V]

/-- A point satisfying finitely many continuous affine inequalities strictly is an interior point of
their solution set. -/
theorem mem_interior_setOf_forall_nonpos [Finite ι] (g : ι → (V →ᴬ[ℝ] ℝ)) {q : V}
    (hq : ∀ j, g j q < 0) : q ∈ interior {x | ∀ j, g j x ≤ 0} := by
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [Filter.eventually_all.2 fun j =>
    (g j).continuous.continuousAt.eventually_lt continuousAt_const (hq j)] with x hx j
  exact (hx j).le

/-- A finite subfamily `S` of `f` still presents `P` within its affine span. Each `j ∈ S`
has an exposed active face and a witness `p ∈ P` where `f j p = 0` and every other selected row
`l ∈ S` is strictly negative. Its face direction is `vectorSpan ℝ P ⊓ (f j).toAffineMap.linear.ker`,
and the parent direction is not contained in `(f j).toAffineMap.linear.ker`. -/
theorem exists_irredundant_subfamily [Finite ι] (f : ι → (V →ᴬ[ℝ] ℝ))
    (hf : P = {x | x ∈ affineSpan ℝ P ∧ ∀ j, f j x ≤ 0}) :
    ∃ S : Finset ι, P = {x | x ∈ affineSpan ℝ P ∧ ∀ j ∈ S, f j x ≤ 0} ∧
      ∀ j : S, IsExposed ℝ P {x ∈ P | f j x = 0} ∧
        (∃ p ∈ P, f j p = 0 ∧ ∀ l : S, l ≠ j → f l p < 0) ∧
        vectorSpan ℝ {x ∈ P | f j x = 0} = vectorSpan ℝ P ⊓ (f j).toAffineMap.linear.ker ∧
        ¬ vectorSpan ℝ P ≤ (f j).toAffineMap.linear.ker := by
  obtain ⟨S, hS, hrows⟩ := exists_irredundant_affine_subfamily (fun j => (f j).toAffineMap)
    (by simpa only [ContinuousAffineMap.coe_toAffineMap] using hf)
  simp only [ContinuousAffineMap.coe_toAffineMap] at hS hrows
  exact ⟨S, hS, fun j => ⟨(f j).isExposed_setOf_eq_of_le
    (fun y hy => ((Set.ext_iff.mp hf y).mp hy).2 j), hrows j⟩⟩

/-- A polyhedron has an irredundant continuous presentation within its affine span.
The single chosen presentation retains strict witnesses, face kernels and non-containment,
without a finite-dimensionality assumption. -/
theorem IsConvexPolyhedron.exists_irredundant_presentation (hP : IsConvexPolyhedron P) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → (V →ᴬ[ℝ] ℝ)),
      P = {x | x ∈ affineSpan ℝ P ∧ ∀ j, g j x ≤ 0} ∧
      ∀ j, IsExposed ℝ P {x ∈ P | g j x = 0} ∧
        (∃ p ∈ P, g j p = 0 ∧ ∀ l ≠ j, g l p < 0) ∧
        vectorSpan ℝ {x ∈ P | g j x = 0} = vectorSpan ℝ P ⊓ (g j).toAffineMap.linear.ker ∧
        ¬ vectorSpan ℝ P ≤ (g j).toAffineMap.linear.ker := by
  obtain ⟨_, f, hf⟩ := isConvexPolyhedron_iff.mp hP
  have hrel := eq_setOf_mem_affineSpan_and (k := ℝ) hf
  obtain ⟨S, hS, hrows⟩ := exists_irredundant_subfamily f hrel
  exact ⟨S, inferInstance, fun j => f j, by simpa only [Subtype.forall] using hS, hrows⟩

section FiniteDimension

variable [FiniteDimensional ℝ (vectorSpan ℝ P)]

/-- **Facets of an irredundant presentation.** Let a finite family of inequalities `g j x ≤ 0`
present `P` within its affine span, and suppose that each row `j` is violated at some point of the
affine span satisfying all other rows. Then the facets of `P`, the nonempty exposed faces of
relative codimension one, are exactly the active faces of the single rows. -/
theorem setOf_isExposed_finrank_add_one_eq_range [Finite ι] (g : ι → (V →ᴬ[ℝ] ℝ))
    (hf : P = {x | x ∈ affineSpan ℝ P ∧ ∀ j, g j x ≤ 0})
    (hw : ∀ j, ∃ x ∈ affineSpan ℝ P, 0 < g j x ∧ ∀ l ≠ j, g l x ≤ 0) :
    {F | IsExposed ℝ P F ∧ F.Nonempty ∧
      finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ P)} =
      range fun j => {x ∈ P | g j x = 0} := by
  have hrows := single_active_of_exterior_witness (fun j => (g j).toAffineMap) hf hw
  have hbound (j : ι) (x : V) (hx : x ∈ P) : g j x ≤ 0 := ((Set.ext_iff.mp hf x).mp hx).2 j
  ext F
  constructor
  · rintro ⟨hF, hne, hd⟩
    obtain ⟨y, hy, hyF⟩ : ∃ y ∈ P, y ∉ F := by
      by_contra! h
      rw [hF.subset.antisymm h] at hd
      omega
    have hconv := convex_of_eq_setOf_mem_affineSpan (fun j => (g j).toAffineMap) hf
    obtain ⟨p, hp, hzero⟩ := (hF.convex hconv).exists_mem_zero_iff_forall hne
      (fun j => (g j).toAffineMap)
    obtain ⟨j, hjp, hjy⟩ := hF.exists_active_ne_zero_of_notMem g hf hp hy hyF
    refine ⟨j, (hF.eq_of_subset_of_finrank_add_one hne hd
      ((g j).isExposed_setOf_eq_of_le (hbound j))
      (fun z hz => ⟨hF.subset hz, (hzero j).mp hjp z hz⟩) fun he => hjy ?_).symm⟩
    exact (he.symm ▸ hy : y ∈ {x ∈ P | g j x = 0}).2
  · rintro ⟨j, rfl⟩
    obtain ⟨⟨p, hp, hpj, -⟩, hspan, hn⟩ := hrows j
    refine ⟨(g j).isExposed_setOf_eq_of_le (hbound j), ⟨p, hp, hpj⟩, ?_⟩
    simp only [ContinuousAffineMap.coe_toAffineMap] at hspan
    rw [hspan, inf_comm]
    exact Module.Dual.finrank_ker_inf_add_one hn

omit [FiniteDimensional ℝ (vectorSpan ℝ P)] in
/-- **Facets of a full-dimensional irredundant presentation.** Let a finite family of inequalities
`g j x ≤ 0` present a set `P` whose affine span is the whole finite-dimensional space, and suppose
that each row `j` is violated at some point satisfying all other rows. Then the facets of `P`, the
nonempty exposed faces of codimension one, are exactly the active faces of the single rows. -/
theorem setOf_isExposed_finrank_add_one_eq_range_of_affineSpan_eq_top [FiniteDimensional ℝ V]
    [Finite ι] (g : ι → (V →ᴬ[ℝ] ℝ)) (hspan : affineSpan ℝ P = ⊤)
    (hf : P = {x | ∀ j, g j x ≤ 0}) (hw : ∀ j, ∃ x, 0 < g j x ∧ ∀ l ≠ j, g l x ≤ 0) :
    {F | IsExposed ℝ P F ∧ F.Nonempty ∧ finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ V} =
      range fun j => {x ∈ P | g j x = 0} := by
  have hdim : finrank ℝ (vectorSpan ℝ P) = finrank ℝ V := by
    rw [← direction_affineSpan, hspan, direction_top, finrank_top]
  rw [← hdim]
  exact setOf_isExposed_finrank_add_one_eq_range g (by simpa [hspan] using hf)
    (by simpa [hspan] using hw)

namespace IsConvexPolyhedron

/-- Every relative frontier point lies on an exposed face of relative codimension one. -/
theorem exists_facet_of_mem_intrinsicFrontier (hP : IsConvexPolyhedron P) {x : V}
    (hx : x ∈ intrinsicFrontier ℝ P) : ∃ F, IsExposed ℝ P F ∧ x ∈ F ∧
      finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ P) := by
  obtain ⟨_, _, g, hpres, hrows⟩ := hP.exists_irredundant_presentation
  obtain ⟨j, _, hxp, hj⟩ :=
    Set.mem_iUnion₂.mp (intrinsicFrontier_subset_iUnion_active g hpres hx)
  obtain ⟨he, _, hk, hn⟩ := hrows j
  refine ⟨_, he, ⟨hxp, hj⟩, ?_⟩
  rw [hk, inf_comm]
  exact Module.Dual.finrank_ker_inf_add_one hn

variable [ContinuousAdd V] [ContinuousSMul ℝ V]

/-- The relative boundary consists precisely of the points on exposed facets. -/
theorem mem_intrinsicFrontier_iff_exists_facet (hP : IsConvexPolyhedron P) {x : V} :
    x ∈ intrinsicFrontier ℝ P ↔ ∃ F, IsExposed ℝ P F ∧ x ∈ F ∧
      finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ P) := by
  refine ⟨hP.exists_facet_of_mem_intrinsicFrontier, ?_⟩
  rintro ⟨F, hF, hxF, hd⟩
  exact hF.subset_intrinsicFrontier (fun he => by subst F; omega) hxF

/-- The relative boundary is the union of the exposed facets. -/
theorem intrinsicFrontier_eq_sUnion_facets (hP : IsConvexPolyhedron P) :
    intrinsicFrontier ℝ P = ⋃₀ {F | IsExposed ℝ P F ∧ F.Nonempty ∧
      finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ P)} := by
  ext x
  rw [hP.mem_intrinsicFrontier_iff_exists_facet]
  simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨F, hF, hxF, hd⟩ => ⟨F, ⟨hF, ⟨x, hxF⟩, hd⟩, hxF⟩,
    fun ⟨F, ⟨hF, _, hd⟩, hxF⟩ => ⟨F, hF, hxF, hd⟩⟩

end IsConvexPolyhedron

end FiniteDimension

namespace IsConvexPolyhedron

open Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P F : Set V}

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

end IsConvexPolyhedron

end TauCeti
