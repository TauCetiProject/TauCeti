/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ConvexHull.FixedComponent
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.FixedPoints
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq

/-!
# The critical values of the norm square of a torus moment map

Let a torus `G`, a compact connected commutative Lie group, act smoothly on a compact boundaryless
manifold `M` modelled on a finite-dimensional space, preserving a nondegenerate two-form `σ`, with
moment map `μ : M → 𝔤*`. Fix a symmetric positive semidefinite linear map `K : 𝔤* → 𝔤`, such as
the inverse of an inner product on `𝔤`, and write `‖ν‖² = ⟨ν, K ν⟩`, so that the norm square of `μ`
is `TauCeti.momentNormSq μ K`. Kirwan's Morse theory of `‖μ‖²` is indexed by the values of `μ` at
its critical points, and this file proves Kirwan's description of those values:

*if `x` is a critical point of `‖μ‖²`, then `μ(x)` is a point of least norm of the convex hull of
some set of values of `μ` at fixed points of `G`*

(`TauCeti.SmoothTwoForm.IsMomentMap.exists_subset_image_fixedPoints_isMinOn_convexHull`). Since `μ`
takes only finitely many values on the fixed-point set
(`TauCeti.SmoothTwoForm.IsMomentMap.finite_image_fixedPoints`), there are only finitely many such
convex hulls, so:

* `‖μ‖²` has finitely many critical values
  (`TauCeti.SmoothTwoForm.IsMomentMap.finite_image_momentNormSq_criticalPoints`);
* when `K` is positive definite, the point of least norm of a convex set is unique, so `μ` takes
  only finitely many values on the critical set of `‖μ‖²`
  (`TauCeti.SmoothTwoForm.IsMomentMap.finite_image_criticalPoints_momentNormSq`). These values,
  read in `𝔤` through `K`, lie in Kirwan's finite set `B` of closest points to `0` of the convex
  hulls of subsets of `μ(M^G)`, which indexes the critical sets `Z_β ∩ μ⁻¹(β)` and the strata of
  the norm-square stratification.

The proof starts from the critical points of `‖μ‖²`
(`TauCeti.SmoothTwoForm.IsMomentMap.criticalPoints_momentNormSq_eq_iUnion_fixedPoints`): with
`β = K (μ x)`, the point `x` is fixed by the closure `T_β` of the one-parameter subgroup of `β`.
Let `Z` be the connected component through `x` of the fixed set of `T_β`. Atiyah's argument on `Z`
(`TauCeti.SmoothTwoForm.IsMomentMap.mem_convexHull_image_connectedComponentIn_inter_fixedPoints`)
places `μ(x)` in the convex hull of `S = μ(Z ∩ M^G)`, and the component `μ^β` is constant on `Z`
(`TauCeti.SmoothTwoForm.IsMomentMap.apply_eq_of_mem_connectedComponentIn_fixedPoints`), so the
convex hull of `S` lies in the hyperplane `{ν | ⟨ν, β⟩ = ⟨μ(x), β⟩ = ‖μ(x)‖²}`. For `ν` in this
hyperplane,

`0 ≤ ‖ν - μ(x)‖² = ‖ν‖² - 2 ⟨ν, K μ(x)⟩ + ‖μ(x)‖² = ‖ν‖² - ‖μ(x)‖²`,

so `μ(x)` has the least norm on the convex hull of `S`. The hyperplane is orthogonal to `μ(x)`, so
`μ(x)` is the foot of the perpendicular from the origin: a closest point to `0` of the convex
hull of `S`.

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `exists_subset_image_fixedPoints_isMinOn_convexHull`: at a critical point `x` of `‖μ‖²`, `μ(x)`
  minimizes `‖·‖²` on the convex hull of some set of values of `μ` on `M^G`; `μ(x)` lies in that
  hull.
* `finite_image_momentNormSq_criticalPoints`: `‖μ‖²` has finitely many critical values.
* `finite_image_criticalPoints_momentNormSq`: for positive definite `K`, `μ` takes finitely many
  values on the critical set of `‖μ‖²`.

## References

* F. C. Kirwan, *Cohomology of Quotients in Symplectic and Algebraic Geometry*, Mathematical
  Notes 31, Princeton University Press, 1984, Chapter 3 (the finite set `B` of closest points to
  the origin of convex hulls of fixed-point weights).
* E. Lerman, *Gradient flow of the norm squared of a moment map*, L'Enseignement
  Mathématique 51 (2005), 117–127.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsMomentMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [IsMulCommutative G] [CompactSpace G] [PreconnectedSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {K : Module.Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] GroupLieAlgebra I G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- **A positive definite quadratic form has at most one minimum point on a convex set.** For a
symmetric linear map `K : V* → V` with `ν (K ν) > 0` for `ν ≠ 0` and a convex set `C ⊆ V*`, the
function `ν ↦ ν (K ν)` has at most one minimum point on `C`: at the midpoint `m` of two minimum
points `a` and `b`, `‖m‖² = ‖a‖² - ‖a - b‖² / 4`. -/
private theorem subsingleton_isMinOn_of_posDef {V : Type*} [AddCommGroup V] [Module ℝ V]
    {K : Module.Dual ℝ V →ₗ[ℝ] V} (hK : ∀ ν ν' : Module.Dual ℝ V, ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Module.Dual ℝ V, ν ≠ 0 → 0 < ν (K ν)) {C : Set (Module.Dual ℝ V)}
    (hC : Convex ℝ C) : {a ∈ C | IsMinOn (fun ν ↦ ν (K ν)) C a}.Subsingleton := by
  rintro a ⟨ha, hamin⟩ b ⟨hb, hbmin⟩
  have hmid : (1 / 2 : ℝ) • (a + b) ∈ C := by
    simpa [smul_add] using
      hC ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hma := hamin hmid
  have hab := hamin hb
  have hba := hbmin ha
  simp only [mem_ofPred_eq, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
    smul_eq_mul, hK b a] at hma hab hba
  by_contra hne
  have hpos := hKpos (a - b) (sub_ne_zero.2 hne)
  simp only [map_sub, LinearMap.sub_apply, hK b a] at hpos
  nlinarith

/-- **Kirwan's description of the critical points of the norm square.** Let a compact connected
commutative Lie group `G` act smoothly on a compact boundaryless manifold, preserving a
nondegenerate two-form `σ`, with moment map `μ`, and let `K : 𝔤* → 𝔤` be symmetric and positive
semidefinite. If `x` is a critical point of `‖μ‖² = ⟨μ, K μ⟩`, then for some set `s` of values of
`μ` at fixed points of `G`, `μ(x)` lies in the convex hull of `s` and minimizes `ν ↦ ⟨ν, K ν⟩`
there. -/
theorem exists_subset_image_fixedPoints_isMinOn_convexHull
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hK : ∀ ν ν' : Module.Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Module.Dual ℝ (GroupLieAlgebra I G), 0 ≤ ν (K ν)) {x : M}
    (hx : x ∈ criticalPoints I' (momentNormSq μ K)) :
    ∃ s ⊆ μ '' MulAction.fixedPoints G M,
      μ x ∈ convexHull ℝ s ∧ IsMinOn (fun ν ↦ ν (K ν)) (convexHull ℝ s) (μ x) := by
  -- `x` is fixed by the closure `T_β` of the one-parameter subgroup of `β = K (μ x)`.
  have hxβ : x ∈ MulAction.fixedPoints (Lie.closedOneParameterSubgroup (K (μ x))) M := by
    rw [h.criticalPoints_momentNormSq_eq_iUnion_fixedPoints hK hσ] at hx
    obtain ⟨ν, hν, hfix⟩ := mem_iUnion.1 hx
    rw [mem_preimage, mem_singleton_iff] at hν
    rwa [hν]
  set Z := connectedComponentIn
    (MulAction.fixedPoints (Lie.closedOneParameterSubgroup (K (μ x))) M) x
  refine ⟨μ '' (Z ∩ MulAction.fixedPoints G M), image_mono inter_subset_right,
    h.mem_convexHull_image_connectedComponentIn_inter_fixedPoints hσ _ (fun g _ ↦ hσG g) hxβ,
    fun ν hν ↦ ?_⟩
  -- The component `μ^β` is constant on `Z`, so the convex hull lies in the hyperplane
  -- `⟨ν, β⟩ = ⟨μ x, β⟩`.
  have hhyp : convexHull ℝ (μ '' (Z ∩ MulAction.fixedPoints G M)) ⊆
      Module.Dual.eval ℝ _ (K (μ x)) ⁻¹' {μ x (K (μ x))} := by
    refine convexHull_min ?_ ((convex_singleton _).linear_preimage _)
    rintro _ ⟨z, ⟨hzZ, -⟩, rfl⟩
    rw [mem_preimage, Module.Dual.eval_apply, mem_singleton_iff]
    exact h.apply_eq_of_mem_connectedComponentIn_fixedPoints _ hxβ hzZ
  have hνβ : ν (K (μ x)) = μ x (K (μ x)) := by
    simpa only [mem_preimage, Module.Dual.eval_apply, mem_singleton_iff] using hhyp hν
  -- On that hyperplane `‖ν‖² - ‖μ x‖² = ‖ν - μ x‖² ≥ 0`.
  have hsub := hKpos (ν - μ x)
  simp only [map_sub, LinearMap.sub_apply, hK (μ x) ν] at hsub
  simp only [mem_ofPred_eq]
  linarith

/-- **The norm square of a torus moment map has finitely many critical values.** Let a compact
connected commutative Lie group act smoothly on a compact boundaryless manifold, preserving a
nondegenerate two-form `σ`, with moment map `μ`, and let `K : 𝔤* → 𝔤` be symmetric and positive
semidefinite. Then `‖μ‖² = ⟨μ, K μ⟩` takes only finitely many values on its critical set. -/
theorem finite_image_momentNormSq_criticalPoints
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hK : ∀ ν ν' : Module.Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Module.Dual ℝ (GroupLieAlgebra I G), 0 ≤ ν (K ν)) :
    (momentNormSq μ K '' criticalPoints I' (momentNormSq μ K)).Finite := by
  -- Each critical value is the least value of `‖·‖²` on the convex hull of a subset of the finite
  -- set `μ(M^G)`.
  refine (h.finite_image_fixedPoints.finite_subsets.image
    fun s ↦ sInf ((fun ν ↦ ν (K ν)) '' convexHull ℝ s)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s, hs, hxs, hmin⟩ :=
    h.exists_subset_image_fixedPoints_isMinOn_convexHull hσ hσG hK hKpos hx
  refine ⟨s, hs, ?_⟩
  rw [momentNormSq_apply]
  exact IsLeast.csInf_eq
    ⟨mem_image_of_mem (fun ν ↦ ν (K ν)) hxs, forall_mem_image.2 fun _ hy ↦ hmin hy⟩

/-- **A torus moment map takes finitely many values on the critical set of its norm square.** Let
a compact connected commutative Lie group act smoothly on a compact boundaryless manifold,
preserving a nondegenerate two-form `σ`, with moment map `μ`, and let `K : 𝔤* → 𝔤` be symmetric
and positive definite. Then `μ` takes only finitely many values on the critical set of
`‖μ‖² = ⟨μ, K μ⟩`: each is the unique point of least norm of the convex hull of a set of values of
`μ` on the fixed-point set. -/
theorem finite_image_criticalPoints_momentNormSq
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hK : ∀ ν ν' : Module.Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Module.Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν)) :
    (μ '' criticalPoints I' (momentNormSq μ K)).Finite := by
  have hKnn (ν : Module.Dual ℝ (GroupLieAlgebra I G)) : 0 ≤ ν (K ν) := by
    rcases eq_or_ne ν 0 with rfl | hν
    · simp
    · exact (hKpos ν hν).le
  refine (h.finite_image_fixedPoints.finite_subsets.biUnion fun s _ ↦
    (subsingleton_isMinOn_of_posDef hK hKpos (convex_convexHull ℝ s)).finite).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s, hs, hxs, hmin⟩ :=
    h.exists_subset_image_fixedPoints_isMinOn_convexHull hσ hσG hK hKnn hx
  exact mem_biUnion hs ⟨hxs, hmin⟩

end TauCeti.SmoothTwoForm.IsMomentMap
