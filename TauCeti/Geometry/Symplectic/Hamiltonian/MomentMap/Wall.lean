/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ConvexHull.FixedComponent
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.FixedPoints
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.AffineSpan
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Isotropy

/-!
# The walls of a torus moment map

Let a torus `G`, a compact connected commutative Lie group, act smoothly on a compact boundaryless
manifold `M` modelled on a finite-dimensional space, preserving a nondegenerate two-form `σ`, with
moment map `μ : M → 𝔤*`. Write `𝔨 = {ξ | ξ_M = 0}` for the kernel of the infinitesimal action, which
lies in every isotropy algebra `𝔤_x = {ξ | ξ_M(x) = 0}`. The differential `dμ_x` has range the
annihilator of `𝔤_x`, while the image `μ(M)` affinely spans a translate of the annihilator of `𝔨`
(`TauCeti.SmoothTwoForm.IsMomentMap.vectorSpan_range`). We call `x` a *critical point* of `μ` when
`𝔤_x ≠ 𝔨`, and its image a *critical value*. For an effective action, `𝔨 = 0`, and the critical
points are the points with nontrivial isotropy algebra, exactly the points at which `dμ_x` is not
surjective (`TauCeti.SmoothTwoForm.IsMomentMap.surjective_mfderiv_toContinuousLinearMap_iff`).

This file proves that the critical values lie on finitely many *walls*, convex polytopes of
smaller dimension than the moment image:

*if `𝔤_x ≠ 𝔨`, then `μ(x)` lies in the convex hull of a set `s` of values of `μ` at fixed points
of `G` whose affine span is strictly smaller than that of `μ(M)`*

(`TauCeti.SmoothTwoForm.IsMomentMap.exists_subset_image_fixedPoints_mem_convexHull_affineSpan_lt`).
Since `μ` takes finitely many values on the fixed-point set
(`TauCeti.SmoothTwoForm.IsMomentMap.finite_image_fixedPoints`), there are finitely many such sets
`s`, so the critical values lie in a finite union of convex hulls of smaller dimension
(`TauCeti.SmoothTwoForm.IsMomentMap.image_setOf_isotropy_ne_subset_biUnion_convexHull`).

The proof is Atiyah's argument, the one used for the critical values of the norm square
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_subset_image_fixedPoints_isMinOn_convexHull`). Choose
`β ∈ 𝔤_x` outside `𝔨`. Then `x` is fixed by the closure `T_β` of the one-parameter subgroup of
`β`, and with `Z` the connected component of the fixed set of `T_β` through `x`, `μ(x)` lies in
the convex hull of `s = μ(Z ∩ M^G)`
(`TauCeti.SmoothTwoForm.IsMomentMap.mem_convexHull_image_connectedComponentIn_inter_fixedPoints`).
The component `μ^β = ⟨μ, β⟩` is constant on `Z`, so `s` lies in the affine hyperplane
`{ν | ⟨ν, β⟩ = ⟨μ(x), β⟩}`. It does not contain `μ(M)`: otherwise `μ^β` would be constant on `M`,
and then `β_M = 0` by nondegeneracy, that is, `β ∈ 𝔨`.

Consequences for the moment map read in the continuous dual `𝔤*`:

* the critical set is closed when `σ` is symplectic, since isotropy algebras can only shrink near a
  point (`TauCeti.SmoothTwoForm.IsMomentMap.eventually_isotropy_le`), so the set of critical
  values is compact
  (`TauCeti.SmoothTwoForm.IsMomentMap.isCompact_image_setOf_isotropy_ne`);
* for an effective action on a connected manifold, each wall lies in a proper affine subspace of
  `𝔤*`, so the critical values form a null set for every additive Haar measure on `𝔤*`
  (`TauCeti.SmoothTwoForm.IsMomentMap.addHaar_image_setOf_isotropy_ne_bot`), and the regular
  values are dense in `𝔤*`
  (`TauCeti.SmoothTwoForm.IsMomentMap.dense_compl_image_setOf_isotropy_ne_bot`); when `σ` is
  symplectic they form a dense open subset;
* the Duistermaat–Heckman measure gives the critical values measure zero
  (`TauCeti.SmoothTwoForm.IsMomentMap.duistermaatHeckmanMeasure_image_setOf_isotropy_ne_bot`).

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `exists_subset_image_fixedPoints_mem_convexHull_affineSpan_lt`: a critical value is in the convex
  hull of a set of fixed-point values spanning an affine subspace smaller than that of `μ(M)`.
* `image_setOf_isotropy_ne_subset_biUnion_convexHull`: the critical values lie in the union of the
  walls.
* `isCompact_image_setOf_isotropy_ne`: the set of critical values is compact.
* `addHaar_image_setOf_isotropy_ne_bot`: for an effective action the critical values are null.
* `dense_compl_image_setOf_isotropy_ne_bot`: for an effective action the regular values are dense.
* `duistermaatHeckmanMeasure_image_setOf_isotropy_ne_bot`: the Duistermaat–Heckman measure of the
  critical values is zero.

## References

* M. F. Atiyah, *Convexity and commuting Hamiltonians*, Bull. London Math. Soc. 14 (1982), 1–15.
* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping*, Invent. Math. 67
  (1982), 491–513.
* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsMomentMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsMulCommutative G] [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

open scoped IsMulCommutative in
/-- **The set of critical values of a torus moment map is compact.** Let a compact commutative
Lie group act smoothly on a compact boundaryless symplectic manifold `(M, σ)`, preserving `σ`, with
moment map `μ`. Then the values of `μ`, read in the continuous dual `𝔤*`, at the points whose
isotropy algebra is not the kernel `𝔨` of the infinitesimal action form a compact set. -/
theorem isCompact_image_setOf_isotropy_ne [I.Boundaryless]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    IsCompact ((fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ''
      {x | ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule ≠
        LinearMap.ker (InfinitesimalAction.fundamental I G I' M).toLinearMap}) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  set a := InfinitesimalAction.fundamental I G I' M
  -- These points form a closed set: near `x`, `𝔨 ≤ 𝔤_y ≤ 𝔤_x`.
  refine IsClosed.isCompact (isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx ↦ ?_))
    |>.image h.contMDiff_toContinuousLinearMap.continuous
  filter_upwards [h.eventually_isotropy_le hσ hσG x] with y hy
  simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hx ⊢
  exact le_antisymm (hx ▸ (LieSubalgebra.toSubmodule_le_toSubmodule _ _).2 hy)
    (a.ker_toLinearMap_le_isotropy y)

variable [PreconnectedSpace G]

/-- **Critical values of a torus moment map lie on walls.** Let a compact connected commutative
Lie group `G` act smoothly on a compact boundaryless manifold, preserving a nondegenerate two-form
`σ`, with moment map `μ`. If the isotropy algebra `𝔤_x` of `x` is not the kernel `𝔨` of the
infinitesimal action, then `μ(x)` lies in the convex hull of a set `s` of values of `μ` at fixed
points of `G` whose affine span is strictly contained in the affine span of `μ(M)`. -/
theorem exists_subset_image_fixedPoints_mem_convexHull_affineSpan_lt
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) {x : M}
    (hx : ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule ≠
      LinearMap.ker (InfinitesimalAction.fundamental I G I' M).toLinearMap) :
    ∃ s ⊆ μ '' MulAction.fixedPoints G M,
      μ x ∈ convexHull ℝ s ∧ affineSpan ℝ s < affineSpan ℝ (range μ) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  set a := InfinitesimalAction.fundamental I G I' M
  -- Some `β ∈ 𝔤_x` does not lie in `𝔨`.
  obtain ⟨β, hβx, hβ⟩ : ∃ β ∈ (a.isotropy x).toSubmodule, β ∉ LinearMap.ker a.toLinearMap := by
    by_contra! hle
    exact hx (le_antisymm hle (a.ker_toLinearMap_le_isotropy x))
  -- `x` is fixed by the closure `T_β` of the one-parameter subgroup of `β`.
  have hxβ : x ∈ MulAction.fixedPoints (Lie.closedOneParameterSubgroup β) M := fun g ↦
    Lie.mem_isotropy_fundamental_iff_closedOneParameterSubgroup_le.1 hβx g.property
  set Z := connectedComponentIn (MulAction.fixedPoints (Lie.closedOneParameterSubgroup β) M) x
  refine ⟨μ '' (Z ∩ MulAction.fixedPoints G M), image_mono inter_subset_right,
    h.mem_convexHull_image_connectedComponentIn_inter_fixedPoints hσ _ (fun g _ ↦ hσG g) hxβ,
    lt_of_le_of_ne (affineSpan_mono ℝ (image_subset_range _ _)) fun heq ↦ hβ ?_⟩
  -- The component `μ^β` is constant on `Z`, so the values `μ(Z ∩ M^G)` lie in the affine
  -- hyperplane `⟨ν, β⟩ = ⟨μ x, β⟩`.
  set P : AffineSubspace ℝ (Module.Dual ℝ (GroupLieAlgebra I G)) :=
    AffineSubspace.mk' (μ x) (LinearMap.ker (Module.Dual.eval ℝ _ β))
  have hmemP {ν : Module.Dual ℝ (GroupLieAlgebra I G)} : ν ∈ P ↔ ν β = μ x β := by
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker, Module.Dual.eval_apply, vsub_eq_sub,
      LinearMap.sub_apply, sub_eq_zero]
  have hP : affineSpan ℝ (μ '' (Z ∩ MulAction.fixedPoints G M)) ≤ P := by
    refine affineSpan_le.2 ?_
    rintro _ ⟨z, ⟨hzZ, -⟩, rfl⟩
    exact hmemP.2 (h.apply_apply_eq_of_isPreconnected β isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) hzZ (mem_connectedComponentIn hxβ))
  -- If the hyperplane contained `μ(M)`, `μ^β` would be constant, so `β_M = 0`.
  have hconst (y : M) : μ y β = μ x β :=
    hmemP.1 (hP (heq ▸ mem_affineSpan ℝ (mem_range_self y)))
  rw [LinearMap.mem_ker, InfinitesimalAction.coe_toLinearMap]
  exact h.eq_zero_of_forall_apply_eq hσ fun y y' ↦ (hconst y).trans (hconst y').symm

/-- **The critical values of a torus moment map lie in the union of the walls.** Let a compact
connected commutative Lie group act smoothly on a compact boundaryless manifold, preserving a
nondegenerate two-form `σ`, with moment map `μ`. The values of `μ` at the points whose isotropy
algebra is not the kernel `𝔨` of the infinitesimal action lie in the union of the convex hulls of
the sets of values of `μ` at fixed points whose affine span is strictly contained in that of
`μ(M)`. There are finitely many such sets, since `μ` takes finitely many values at fixed points
(`TauCeti.SmoothTwoForm.IsMomentMap.finite_image_fixedPoints`). -/
theorem image_setOf_isotropy_ne_subset_biUnion_convexHull
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    μ '' {x | ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule ≠
        LinearMap.ker (InfinitesimalAction.fundamental I G I' M).toLinearMap} ⊆
      ⋃ s ∈ {s | s ⊆ μ '' MulAction.fixedPoints G M ∧
        affineSpan ℝ s < affineSpan ℝ (range μ)}, convexHull ℝ s := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s, hs, hxs, hlt⟩ :=
    h.exists_subset_image_fixedPoints_mem_convexHull_affineSpan_lt hσ hσG hx
  exact mem_biUnion ⟨hs, hlt⟩ hxs

section Effective

variable [PreconnectedSpace M] [FaithfulSMul G M]

omit [IsMulCommutative G] [CompactSpace G] [CompactSpace M] [PreconnectedSpace G] in
/-- For an effective action on a connected manifold, a wall read in the continuous dual `𝔤*` lies
in a proper affine subspace: its preimage spans an affine subspace strictly smaller than the
affine span `𝔤*` of `μ(M)`. -/
private theorem affineSpan_image_toContinuousLinearMap_ne_top
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    {s : Set (Module.Dual ℝ (GroupLieAlgebra I G))} (hs : affineSpan ℝ s < affineSpan ℝ (range μ)) :
    affineSpan ℝ ((fun ν : Module.Dual ℝ (GroupLieAlgebra I G) ↦
      (LinearMap.toContinuousLinearMap ν : StrongDual ℝ E)) '' s) ≠ ⊤ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  intro htop
  rcases isEmpty_or_nonempty M with hM | hM
  · rw [range_eq_empty, AffineSubspace.span_empty] at hs
    exact not_lt_bot hs
  -- Reading a continuous covector as a linear one maps `T '' s` back onto `s`, so `s` would span
  -- all of `𝔤^*`, which is the span of `μ(M)`.
  -- `g` forgets continuity; both `g` and its composite with `T` are the identity on the underlying
  -- linear maps, by definition of `LinearMap.toContinuousLinearMap`.
  let g : StrongDual ℝ E →ₗ[ℝ] Module.Dual ℝ (GroupLieAlgebra I G) :=
    { toFun := fun φ ↦ (φ : E →ₗ[ℝ] ℝ), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hmap := AffineMap.span_eq_top_of_surjective g.toAffineMap
    (fun ν ↦ ⟨LinearMap.toContinuousLinearMap ν, rfl⟩) htop
  rw [image_image] at hmap
  exact hs.ne ((image_id s ▸ hmap).trans (h.affineSpan_range_eq_top_of_faithfulSMul hσ).symm)

/-- **The critical values of an effective torus moment map are null.** Let a compact connected
commutative Lie group `G` act smoothly and effectively on a compact connected boundaryless
manifold, preserving a nondegenerate two-form `σ`, with moment map `μ`. Then the values of `μ`,
read in the continuous dual `𝔤*`, at the points with nontrivial isotropy algebra form a null set
for every additive Haar measure on `𝔤*`. -/
theorem addHaar_image_setOf_isotropy_ne_bot [MeasurableSpace (StrongDual ℝ E)]
    [BorelSpace (StrongDual ℝ E)]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (ν : Measure (StrongDual ℝ E)) [ν.IsAddHaarMeasure] :
    ν ((fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ''
      {x | (InfinitesimalAction.fundamental I G I' M).isotropy x ≠ ⊥}) = 0 := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- `T` is `LinearMap.toContinuousLinearMap` with domain `𝔤^*`, whose module structure is not
  -- syntactically that of `E →ₗ[ℝ] ℝ`; its laws hold by definition.
  let T : Module.Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] StrongDual ℝ E :=
    { toFun := fun ν ↦ LinearMap.toContinuousLinearMap ν, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  -- Each wall `conv s` is carried into the proper affine subspace spanned by `T '' s`.
  set S := {s | s ⊆ μ '' MulAction.fixedPoints G M ∧ affineSpan ℝ s < affineSpan ℝ (range μ)}
  have hS : S.Countable :=
    (h.finite_image_fixedPoints.finite_subsets.subset fun (s : Set _) (hs : s ∈ S) ↦ hs.1).countable
  refine measure_mono_null (t := ⋃ s ∈ S, (affineSpan ℝ (T '' s) : Set (StrongDual ℝ E))) ?_
    ((measure_biUnion_null_iff hS).2 fun s hs ↦ Measure.addHaar_affineSubspace ν _
      (affineSpan_image_toContinuousLinearMap_ne_top h hσ hs.2))
  rintro _ ⟨x, hx, rfl⟩
  -- For an effective action `𝔨 = 0`, so `x` is a critical point.
  have hx' : ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule ≠
      LinearMap.ker (InfinitesimalAction.fundamental I G I' M).toLinearMap := by
    rwa [InfinitesimalAction.ker_toLinearMap_fundamental_eq_bot, ne_eq,
      LieSubalgebra.toSubmodule_eq_bot]
  obtain ⟨s, hs, hxs, hlt⟩ :=
    h.exists_subset_image_fixedPoints_mem_convexHull_affineSpan_lt hσ hσG hx'
  refine mem_biUnion (x := s) ⟨hs, hlt⟩ (convexHull_subset_affineSpan _ ?_)
  rw [← LinearMap.image_convexHull]
  exact mem_image_of_mem T hxs

/-- **The regular values of an effective torus moment map are dense.** Let a compact connected
commutative Lie group `G` act smoothly and effectively on a compact connected boundaryless
manifold, preserving a nondegenerate two-form `σ`, with moment map `μ`. Then the complement of the
set of values of `μ`, read in the continuous dual `𝔤*`, at the points with nontrivial isotropy
algebra is dense in `𝔤*`. -/
theorem dense_compl_image_setOf_isotropy_ne_bot
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    Dense ((fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ''
      {x | (InfinitesimalAction.fundamental I G I' M).isotropy x ≠ ⊥})ᶜ := by
  borelize (StrongDual ℝ E)
  -- A null set for a Haar measure has empty interior.
  exact interior_eq_empty_iff_dense_compl.1 (Measure.interior_eq_empty_of_null
    (h.addHaar_image_setOf_isotropy_ne_bot hσ hσG Measure.addHaar))

/-- **The Duistermaat–Heckman measure of the critical values is zero.** Let a compact connected
commutative Lie group `G` act smoothly and effectively on a compact connected boundaryless
manifold `M` of dimension `2 n`, preserving a nondegenerate two-form `σ`, with moment map `μ`.
Then the Duistermaat–Heckman measure `μ_* |σⁿ / n!|`, with `μ` read in the continuous dual `𝔤*`,
gives measure zero to the values of `μ` at the points with nontrivial isotropy algebra. -/
theorem duistermaatHeckmanMeasure_image_setOf_isotropy_ne_bot [MeasurableSpace E'] [BorelSpace E']
    [MeasurableSpace M] [BorelSpace M] {n : ℕ} [Fact (Module.finrank ℝ E' = 2 * n)]
    [MeasurableSpace (StrongDual ℝ E)]
    [BorelSpace (StrongDual ℝ E)]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    σ.duistermaatHeckmanMeasure n
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))
        ((fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ''
          {x | (InfinitesimalAction.fundamental I G I' M).isotropy x ≠ ⊥}) = 0 :=
  h.duistermaatHeckmanMeasure_absolutelyContinuous hσ Measure.addHaar
    (h.addHaar_image_setOf_isotropy_ne_bot hσ hσG Measure.addHaar)

end Effective

end TauCeti.SmoothTwoForm.IsMomentMap
