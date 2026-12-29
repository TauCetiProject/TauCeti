/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Interior
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Stabilizer
public import TauCeti.Geometry.Toric.Delzant.NormalFan.Basic
import TauCeti.Analysis.Convex.FeasibleDirection
import TauCeti.Analysis.Convex.Star
import TauCeti.Geometry.Lie.FundamentalVectorField.Isotropy
import TauCeti.Geometry.Manifold.GroupAction.IdentityPrinciple
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ConvexHull
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.FixedPoints

/-!
# Isotropy algebras and subtori over the faces of the moment polytope

Let a compact commutative Lie group `G` with Lie algebra `𝔤`, such as a torus, act smoothly and
effectively on a compact connected symplectic manifold `(M, σ)` without boundary, preserving `σ`,
with moment map `μ : M → 𝔤*`, and suppose that `dim M = 2 dim G`. So `(M, σ, μ)` is a symplectic
toric manifold; the results below only use `dim M ≤ 2 dim G`. Write the moment polytope
`Δ = conv μ(M)` by finitely many inequalities `c j ≤ ⟨y, i (u j)⟩` with inward normals
`i (u j) ∈ 𝔤`, as every symplectic toric moment polytope can be
(`TauCeti.SmoothTwoForm.IsMomentMap.existsUnique_isDelzant_facetPolyhedron_eq_convexHull_range`).
This file proves that **the isotropy algebra of a point is spanned by the normals of the facets
through its image**:

`𝔤_x = span {i (u j) | ⟨μ(x), i (u j)⟩ = c j}`

(`TauCeti.SmoothTwoForm.IsMomentMap.toSubmodule_isotropy_eq_span_image_activeSet`). As
stabilizers of a symplectic toric manifold are the exponentials of their isotropy algebras
(`TauCeti.SmoothTwoForm.IsMomentMap.coe_stabilizer_eq_image_mulInvariantExp`), the stabilizer of
`x` is the subtorus `exp (span {i (u j)})` spanned by these normals. For a Delzant presentation the
points over the relative interior of the face `F_s` cut out by a set `s` of facets are exactly the
points lying on the facets in `s` and no others, so all of them have the same isotropy algebra
`span {i (u j) | j ∈ s}`, of dimension `#s`, the codimension of the face. Over the interior of `Δ`
(`s = ∅`) this is the freeness of the action
(`TauCeti.SmoothTwoForm.IsMomentMap.stabilizer_eq_bot_of_mem_interior_convexHull_range`), and over
a vertex (`#s = dim G`) the point is fixed.

* **Active normals lie in `𝔤_x`.** If the facet `j` passes through `μ(x)`, the component
  `μ^{i (u j)}` attains its minimum `c j` at `x`, so `x` is a critical point of it, and
  `i (u j) ∈ 𝔤_x` (`TauCeti.SmoothTwoForm.IsMomentMap.mem_criticalPoints_iff_mem_isotropy`).
* **The linearized isotropy action is faithful.** If `ξ ∈ 𝔤_x` acts trivially on `T_x M`, every
  `exp (t ξ)` fixes `x` with derivative the identity, so by the identity principle it acts
  trivially, and effectiveness forces `ξ = 0` (`TauCeti.injective_isotropyLinearization`).
* **`𝔤_x` is spanned by minimized directions.** Since the linearized action is faithful, the
  `ξ ∈ 𝔤_x` with a positive semidefinite Hessian of `μ^ξ` at `x` span `𝔤_x`
  (`TauCeti.SmoothTwoForm.IsMomentMap.span_setOf_forall_criticalHessian_nonneg`), and for each of
  them `x` is a global minimum of `μ^ξ`. So `μ(x)` minimizes the pairing with `ξ` over `μ(M)`,
  hence over `Δ`, and `ξ` is a linear combination of the normals of the facets through `μ(x)`
  (`TauCeti.Toric.mem_span_image_activeSet_of_forall_le`).

**Two-sided directions.** When `G` is moreover connected, the image `μ(M)` is itself the convex
polytope `Δ` (`TauCeti.SmoothTwoForm.IsMomentMap.range_eq_convexHull_image_fixedPoints`), and the
isotropy algebras can also be read off `Δ` without choosing an inequality presentation.
At a point `x ∈ M`, call `v ∈ 𝔤*` a *two-sided direction* of `Δ` at `μ(x)` when
`μ(x) + ε v` and `μ(x) - ε v` both lie in `Δ` for some `ε > 0`. For a convex polytope these
directions form the direction of the face of `Δ` containing `μ(x)` in its relative interior, a
fact of polytope geometry that the statements below do not use. This file proves that they are
exactly the annihilator `𝔤_x⁰` of the isotropy algebra `𝔤_x = {ξ | ξ_M(x) = 0}`
(`TauCeti.SmoothTwoForm.IsMomentMap.mem_dualAnnihilator_isotropy_iff`). Dually, `𝔤_x` consists
of the `ξ` killed by every two-sided direction at `μ(x)`
(`TauCeti.SmoothTwoForm.IsMomentMap.mem_isotropy_iff_forall`). Together with `G_x = exp(𝔤_x)`
(`TauCeti.SmoothTwoForm.IsMomentMap.coe_stabilizer_eq_image_mulInvariantExp`), this makes the
stabilizer of every point the subtorus of `G` whose Lie algebra annihilates the two-sided
directions of `Δ` at the image of that point
(`TauCeti.SmoothTwoForm.IsMomentMap.coe_stabilizer_eq_image_mulInvariantExp_setOf_forall`).

The two inclusions use different hypotheses.

* **Every direction in `𝔤_x⁰` is two-sided.** Here neither effectiveness nor the dimension bound
  is needed, only that `G` is connected, so that `Δ = conv μ(M^G)` is the convex hull of a finite
  set. By the characterization of feasible directions of a polytope
  (`Set.Finite.exists_pos_add_smul_mem_convexHull_iff`), `v` is feasible at `μ(x)` as soon as
  `v(ξ) ≥ 0` for every `ξ` such that `ν ↦ ν(ξ)` is minimized over `Δ` at `μ(x)`. Such a `ξ` makes
  `x` a minimum, hence a critical point, of the component `μ^ξ = ⟨μ, ξ⟩`, so `ξ ∈ 𝔤_x`, and
  `v(ξ) = 0` for `v ∈ 𝔤_x⁰`
  (`TauCeti.SmoothTwoForm.IsMomentMap.exists_pos_add_smul_mem_range_of_mem_dualAnnihilator`).
* **Every two-sided direction lies in `𝔤_x⁰`.** If `μ(x) ± v ∈ Δ` and `μ^ξ` is minimized at `x`,
  then `±v(ξ) ≥ 0`, so `v(ξ) = 0`. For an effective action with `dim M ≤ 2 dim G` the `ξ` with
  `μ^ξ` minimized at `x` span `𝔤_x`
  (`TauCeti.SmoothTwoForm.IsMomentMap.span_setOf_isMinOn_eq_isotropy`), so `v` kills `𝔤_x`
  (`TauCeti.SmoothTwoForm.IsMomentMap.mem_dualAnnihilator_of_add_mem_range_of_sub_mem_range`).

Both hypotheses of the second inclusion are needed. Let the circle rotate both factors of
`S² × S²`, with moment map the sum of the two heights and image `[-2, 2]`. The point
`x = (north, south)` is fixed, so `𝔤_x⁰ = 0`, but it maps to the midpoint `0` of the segment, at
which every direction along the segment is two-sided. This action is effective, with
`dim M = 4 > 2 dim G`. Letting `G = S¹ × S¹` act through its first factor instead satisfies the
dimension bound, but is not effective, and has the same fixed point over the midpoint of the
segment `[-2, 2] × {0}`.

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `toSubmodule_isotropy_eq_span_image_activeSet`: the isotropy algebra of `x` is spanned by the
  normals of the facets through `μ(x)`.
* `coe_stabilizer_eq_image_mulInvariantExp_span_image_activeSet`: the stabilizer of `x` is the
  exponential of that span.
* `finrank_isotropy_eq_ncard_activeSet`: for a Delzant presentation, the isotropy algebra of `x`
  has dimension the number of facets through `μ(x)`.
* `toSubmodule_isotropy_eq_span_image_of_mem_intrinsicInterior_facetFace`,
  `coe_stabilizer_eq_image_mulInvariantExp_span_image_of_mem_intrinsicInterior_facetFace`: for a
  Delzant presentation, all points over the relative interior of the face `F_s` have isotropy
  algebra `span {i (u j) | j ∈ s}` and stabilizer its exponential.
* `exists_pos_add_smul_mem_range_of_mem_dualAnnihilator`: every `v ∈ 𝔤_x⁰` points into `Δ` from
  `μ(x)`.
* `mem_dualAnnihilator_of_add_mem_range_of_sub_mem_range`: if `μ(x) + v` and `μ(x) - v` lie in
  `Δ`, then `v ∈ 𝔤_x⁰`.
* `mem_dualAnnihilator_isotropy_iff`: the two-sided directions of `Δ` at `μ(x)` are `𝔤_x⁰`.
* `mem_isotropy_iff_forall`: `𝔤_x` is the annihilator of the two-sided directions of `Δ` at `μ(x)`.
* `coe_stabilizer_eq_image_mulInvariantExp_setOf_forall`: `G_x` is the image under the exponential
  map of the annihilator of the two-sided directions of `Δ` at `μ(x)`.
* `exists_forall_smul_eq_and_mem_facetFace`: every nonempty face of a compact facet presentation
  of `Δ` contains the image of a fixed point of `G`.
* `exists_activeSet_eq`: for a Delzant presentation, every nonempty face `F_s` contains the image
  of a point lying on exactly the facets in `s`.
* `exists_coe_stabilizer_eq_image_mulInvariantExp_span_image`: for a Delzant presentation, every
  nonempty face `F_s` contains the image of a point with stabilizer `exp (span {i (u j) | j ∈ s})`.
* `image_preimage_facetFace`: the moment map sends the preimage of every face onto it.

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 27–29.
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 1.
-/

public section

noncomputable section

open Module Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M] [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {ι N : Type*} [AddCommGroup N] {i : N →+ E} {u : ι → N} {c : ι → ℝ}

/-- **Isotropy algebras over the faces of the moment polytope.** Let a compact commutative Lie group
`G` act smoothly and effectively on a compact connected symplectic manifold `(M, σ)` without
boundary, preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. If the moment polytope
`conv μ(M)` is cut out by finitely many inequalities `c j ≤ ⟨y, i (u j)⟩`, then the isotropy
algebra `𝔤_x` is spanned by the normals `i (u j)` of the facets through `μ(x)`. -/
theorem toSubmodule_isotropy_eq_span_image_activeSet [FaithfulSMul G M] [Finite ι]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    (x : M) :
    ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x).toSubmodule =
      Submodule.span ℝ ((fun j ↦ i (u j)) '' activeSet (Toric.facetPairing i u) c
        (LinearMap.toContinuousLinearMap (μ x))) := by
  set f : M → StrongDual ℝ E := fun y ↦ LinearMap.toContinuousLinearMap (μ y)
  -- `ξ : GroupLieAlgebra I G` is a tangent vector at `1`, a vector of `E` by definition.
  have hf (y : M) (ξ : GroupLieAlgebra I G) : f y ξ = μ y ξ :=
    congrFun (LinearMap.coe_toContinuousLinearMap' (μ y)) ξ
  have hfΔ (y : M) : f y ∈ Toric.facetPolyhedron i u c :=
    hΔ ▸ subset_convexHull ℝ _ (mem_range_self y)
  -- A direction `ξ` whose component `μ^ξ` is minimized at `x` is minimized over the polytope at
  -- `μ(x)`, so it is spanned by the normals of the facets through `μ(x)`.
  have hspan (ξ : GroupLieAlgebra I G) (hξ : IsMinOn (fun y ↦ μ y ξ) univ x) :
      (show E from ξ) ∈
        Submodule.span ℝ ((fun j ↦ i (u j)) '' activeSet (Toric.facetPairing i u) c (f x)) := by
    refine Toric.mem_span_image_activeSet_of_forall_le (hfΔ x) fun z hz ↦ ?_
    set φ : StrongDual ℝ E →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (show E from ξ)
    have hφ (y : M) : φ (f y) = μ y ξ := (ContinuousLinearMap.apply_apply _ _).trans (hf y ξ)
    have hhull : convexHull ℝ (range f) ⊆ {ν | φ (f x) ≤ φ ν} :=
      convexHull_min (range_subset_iff.2 fun y ↦ by
        simpa only [mem_ofPred_eq, hφ] using isMinOn_univ_iff.1 hξ y)
        (convex_halfSpace_ge φ.isLinear _)
    exact hhull (hΔ ▸ hz)
  refine le_antisymm (fun ξ hξ ↦ ?_) (Submodule.span_le.2 ?_)
  -- The isotropy algebra is spanned by the `ξ` with a semidefinite Hessian of `μ^ξ` at `x`, and
  -- each of these is minimized at `x`.
  · have hmem : (⟨ξ, hξ⟩ : (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x) ∈
        Submodule.span ℝ {η : (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x |
          ∀ v, 0 ≤ criticalHessian 𝓘(ℝ, E') (fun y ↦ μ y η) x v v} := by
      rw [h.span_setOf_forall_criticalHessian_nonneg hσ hG hdim
        (injective_isotropyLinearization 𝓘(ℝ, E') I x)]
      exact Submodule.mem_top
    exact Submodule.span_induction
      (p := fun (η : (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x) _ ↦
        (show E from (η : GroupLieAlgebra I G)) ∈ Submodule.span ℝ
          ((fun j ↦ i (u j)) '' activeSet (Toric.facetPairing i u) c (f x)))
      (fun η hη ↦ hspan η (h.isMinOn_of_forall_criticalHessian_nonneg hσ hG η.property hη))
      (zero_mem _) (fun _ _ _ _ ↦ add_mem) (fun a _ _ ↦ Submodule.smul_mem _ a) hmem
  -- The normal of a facet through `μ(x)` gives a component minimized at `x`, hence critical there.
  · rintro _ ⟨j, hj, rfl⟩
    rw [mem_activeSet, Toric.facetPairing_apply] at hj
    have hmin : IsMinOn (fun y ↦ μ y (i (u j))) univ x := fun y _ ↦
      ((hf x (i (u j))).symm.trans hj).le.trans
        ((Toric.mem_facetPolyhedron.1 (hfΔ y) j).trans_eq (hf y (i (u j))))
    exact (h.mem_criticalPoints_iff_mem_isotropy
      (hσ.isNondegenerate.nondegenerate_bilinFormAt x) _).1
        (hmin.mem_criticalPoints BoundarylessManifold.isInteriorPoint)

/-- **Stabilizers over the faces of the moment polytope.** Let a compact commutative Lie group `G`
act smoothly and effectively on a compact connected symplectic manifold `(M, σ)` without boundary,
preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. If the moment polytope
`conv μ(M)` is cut out by finitely many inequalities `c j ≤ ⟨y, i (u j)⟩`, then the stabilizer of
`x` is the exponential of the span of the normals `i (u j)` of the facets through `μ(x)`. -/
theorem coe_stabilizer_eq_image_mulInvariantExp_span_image_activeSet [FaithfulSMul G M] [Finite ι]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    (x : M) :
    (MulAction.stabilizer G x : Set G) =
      mulInvariantExp (I := I) (G := G) '' (Submodule.span ℝ ((fun j ↦ i (u j)) '' activeSet
        (Toric.facetPairing i u) c (LinearMap.toContinuousLinearMap (μ x))) : Set E) := by
  rw [h.coe_stabilizer_eq_image_mulInvariantExp hσ hG hdim x,
    ← h.toSubmodule_isotropy_eq_span_image_activeSet hσ hG hdim hΔ x]
  -- The carrier of `𝔤_x`, read in `GroupLieAlgebra I G` or in its model space `E`, is the same
  -- set; `LieSubalgebra.coe_toSubmodule` cannot be rewritten across this change of type.
  rfl

/-- **Isotropy dimension over a Delzant polytope.** Let a compact commutative Lie group `G` act
smoothly and effectively on a compact connected symplectic manifold `(M, σ)` without boundary,
preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. If the moment polytope is the
Delzant polytope of a facet presentation in an integral lattice, then the isotropy algebra `𝔤_x`
has dimension the number of facets through `μ(x)`. -/
theorem finrank_isotropy_eq_ncard_activeSet [FaithfulSMul G M] [Finite ι]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) (hi : Toric.IsIntegralLattice i)
    (hD : Toric.IsDelzant i u c)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    (x : M) :
    finrank ℝ ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x) =
      (activeSet (Toric.facetPairing i u) c (LinearMap.toContinuousLinearMap (μ x))).ncard := by
  have hx : (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈
      Toric.facetPolyhedron i u c := hΔ ▸ subset_convexHull ℝ _ (mem_range_self x)
  rw [← hD.finrank_span_image_of_nonempty hi ⟨_, Toric.mem_facetFace_activeSet hx⟩,
    ← h.toSubmodule_isotropy_eq_span_image_activeSet hσ hG hdim hΔ x]
  -- `𝔤_x` and its underlying submodule are the same real vector space.
  rfl

/-- **Isotropy subalgebras over the relative interior of a face.** Let a compact commutative Lie
group `G` act smoothly and effectively on a compact connected symplectic manifold `(M, σ)` without
boundary, preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. If the moment polytope
is the Delzant polytope of a facet presentation in an integral lattice, then every point `x` with
`μ(x)` in the relative interior of the face `F_s` cut out by a set `s` of facets has isotropy
algebra `span {i (u j) | j ∈ s}`. -/
theorem toSubmodule_isotropy_eq_span_image_of_mem_intrinsicInterior_facetFace
    [FaithfulSMul G M] [Finite ι]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) (hi : Toric.IsIntegralLattice i)
    (hD : Toric.IsDelzant i u c)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    {s : Set ι} {x : M}
    (hx : (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈
      intrinsicInterior ℝ (Toric.facetFace i u c s)) :
    ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x).toSubmodule =
      Submodule.span ℝ ((fun j ↦ i (u j)) '' s) := by
  rw [h.toSubmodule_isotropy_eq_span_image_activeSet hσ hG hdim hΔ x,
    ((hD.mem_intrinsicInterior_facetFace_iff hi ⟨_, intrinsicInterior_subset hx⟩).1 hx).2]

/-- **Isotropy subtori over the relative interior of a face.** Let a compact commutative Lie group
`G` act smoothly and effectively on a compact connected symplectic manifold `(M, σ)` without
boundary, preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. If the moment polytope
is the Delzant polytope of a facet presentation in an integral lattice, then every point `x` with
`μ(x)` in the relative interior of the face `F_s` cut out by a set `s` of facets has stabilizer the
subtorus `exp (span {i (u j) | j ∈ s})`. -/
theorem coe_stabilizer_eq_image_mulInvariantExp_span_image_of_mem_intrinsicInterior_facetFace
    [FaithfulSMul G M] [Finite ι]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) (hi : Toric.IsIntegralLattice i)
    (hD : Toric.IsDelzant i u c)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    {s : Set ι} {x : M}
    (hx : (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈
      intrinsicInterior ℝ (Toric.facetFace i u c s)) :
    (MulAction.stabilizer G x : Set G) =
      mulInvariantExp (I := I) (G := G) '' (Submodule.span ℝ ((fun j ↦ i (u j)) '' s) : Set E) := by
  rw [h.coe_stabilizer_eq_image_mulInvariantExp hσ hG hdim x,
    ← h.toSubmodule_isotropy_eq_span_image_of_mem_intrinsicInterior_facetFace hσ hG hdim hi hD hΔ
      hx]
  -- As above, the two carriers of `𝔤_x` agree as sets.
  rfl

omit [IsTopologicalGroup G] in
/-- **Directions annihilating the isotropy algebra point into the moment polytope.** Let a compact
connected commutative Lie group `G` act smoothly on a compact connected symplectic manifold
`(M, σ)` without boundary, preserving `σ`, with moment map `μ`. If `v ∈ 𝔤*` vanishes on the
isotropy algebra `𝔤_x`, then `μ(x) + ε v ∈ μ(M)` for some `ε > 0`. -/
theorem exists_pos_add_smul_mem_range_of_mem_dualAnnihilator [I.Boundaryless] [PreconnectedSpace G]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) {x : M}
    {v : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hv : v ∈ Submodule.dualAnnihilator
      ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x).toSubmodule) :
    ∃ ε : ℝ, 0 < ε ∧ μ x + ε • v ∈ range μ := by
  have hrange := h.range_eq_convexHull_image_fixedPoints hσ hG
  rw [hrange]
  refine (h.finite_image_fixedPoints.exists_pos_add_smul_mem_convexHull_iff
    (hrange ▸ mem_range_self x)).2 fun f hf ↦ ?_
  -- A functional on `𝔤*` is evaluation at some `ξ ∈ 𝔤`.
  obtain ⟨ξ, rfl⟩ := (Module.evalEquiv ℝ (GroupLieAlgebra I G)).surjective f
  simp only [Module.evalEquiv_apply, Module.Dual.eval_apply] at hf ⊢
  -- The component `μ^ξ` is minimized at `x`, so `ξ ∈ 𝔤_x` and `v ξ = 0`.
  have hmin : IsMinOn (fun y ↦ μ y ξ) univ x := isMinOn_iff.2 fun y _ ↦ by
    have hy : μ y ∈ convexHull ℝ (μ '' MulAction.fixedPoints G M) := hrange ▸ mem_range_self y
    exact convexHull_min (fun ν hν ↦ hf ν hν)
      (convex_halfSpace_ge (Module.Dual.eval ℝ _ ξ).isLinear (μ x ξ)) hy
  have hξ : ξ ∈ (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x :=
    h.mem_isotropy_of_isLocalMin (hσ.isNondegenerate.nondegenerate_bilinFormAt x)
      (hmin.isLocalMin Filter.univ_mem) BoundarylessManifold.isInteriorPoint
  exact ((Submodule.mem_dualAnnihilator v).1 hv ξ hξ).ge

/-- **Two-sided directions of the moment polytope annihilate the isotropy algebra.** Let a compact
commutative Lie group `G` act smoothly and effectively on a compact connected symplectic manifold
`(M, σ)` without boundary, preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. If
`μ(x) + v` and `μ(x) - v` both lie in `μ(M)`, then `v ∈ 𝔤*` vanishes on the isotropy algebra
`𝔤_x`. -/
theorem mem_dualAnnihilator_of_add_mem_range_of_sub_mem_range [FaithfulSMul G M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) {x : M} {v : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hadd : μ x + v ∈ range μ) (hsub : μ x - v ∈ range μ) :
    v ∈ Submodule.dualAnnihilator
      ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x).toSubmodule := by
  obtain ⟨y, hy⟩ := hadd
  obtain ⟨z, hz⟩ := hsub
  -- `v` kills every `ξ` whose component `μ^ξ` is minimized at `x`, and these span `𝔤_x`.
  refine (Submodule.mem_dualAnnihilator v).2 fun ξ hξ ↦ ?_
  rw [← h.span_setOf_isMinOn_eq_isotropy hσ hG hdim x] at hξ
  refine Submodule.span_le (p := LinearMap.ker v).2 (fun η hη ↦ ?_) hξ
  have hη' : IsMinOn (fun y ↦ μ y η) univ x := hη
  have hy' := isMinOn_iff.1 hη' y (mem_univ y)
  have hz' := isMinOn_iff.1 hη' z (mem_univ z)
  simp only [hy, hz, LinearMap.add_apply, LinearMap.sub_apply] at hy' hz'
  exact le_antisymm (by linarith) (by linarith)

/-- **The two-sided directions of a moment polytope.** Let a compact connected commutative Lie
group `G`, a torus, act smoothly and effectively on a compact connected symplectic manifold
`(M, σ)` without boundary, preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. Then
`v ∈ 𝔤*` vanishes on the isotropy algebra `𝔤_x` exactly when `μ(x) + ε v` and `μ(x) - ε v` both
lie in `μ(M)` for some `ε > 0`. -/
theorem mem_dualAnnihilator_isotropy_iff [I.Boundaryless] [PreconnectedSpace G] [FaithfulSMul G M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) {x : M} {v : Module.Dual ℝ (GroupLieAlgebra I G)} :
    v ∈ Submodule.dualAnnihilator
      ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x).toSubmodule ↔
      ∃ ε : ℝ, 0 < ε ∧ μ x + ε • v ∈ range μ ∧ μ x - ε • v ∈ range μ := by
  refine ⟨fun hv ↦ ?_, fun ⟨ε, hε, hadd, hsub⟩ ↦ ?_⟩
  · obtain ⟨ε₁, hε₁, h₁⟩ := h.exists_pos_add_smul_mem_range_of_mem_dualAnnihilator hσ hG hv
    obtain ⟨ε₂, hε₂, h₂⟩ :=
      h.exists_pos_add_smul_mem_range_of_mem_dualAnnihilator hσ hG (neg_mem hv)
    -- Shrink both steps to the smaller one, inside the convex image.
    have hstar := (h.convex_range hσ hG).starConvex (mem_range_self x)
    have hm := (lt_min hε₁ hε₂).le
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂,
      hstar.add_smul_mem_of_le h₁ hm (min_le_left _ _), ?_⟩
    simpa [sub_eq_add_neg] using
      hstar.add_smul_mem_of_le h₂ hm (min_le_right _ _)
  · have h := h.mem_dualAnnihilator_of_add_mem_range_of_sub_mem_range hσ hG hdim hadd hsub
    exact (Submodule.smul_mem_iff _ hε.ne').1 h

/-- **The isotropy algebra is the annihilator of the two-sided directions of the moment
polytope.** Let a compact connected commutative Lie group `G`, a torus, act smoothly and
effectively on a compact connected symplectic manifold `(M, σ)` without boundary, preserving `σ`,
with moment map `μ`, and with `dim M ≤ 2 dim G`. Then `ξ ∈ 𝔤` lies in the isotropy algebra `𝔤_x`
exactly when `v(ξ) = 0` for every `v ∈ 𝔤*` such that `μ(x) + ε v` and `μ(x) - ε v` both lie in
`μ(M)` for some `ε > 0`. -/
theorem mem_isotropy_iff_forall [I.Boundaryless] [PreconnectedSpace G] [FaithfulSMul G M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) {x : M} {ξ : GroupLieAlgebra I G} :
    ξ ∈ (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x ↔
      ∀ v : Module.Dual ℝ (GroupLieAlgebra I G),
        (∃ ε : ℝ, 0 < ε ∧ μ x + ε • v ∈ range μ ∧ μ x - ε • v ∈ range μ) → v ξ = 0 := by
  simp_rw [← h.mem_dualAnnihilator_isotropy_iff hσ hG hdim]
  rw [← LieSubalgebra.mem_toSubmodule]
  exact (SetLike.ext_iff.1 Subspace.dualAnnihilator_dualCoannihilator_eq ξ).symm.trans
    (Submodule.mem_dualCoannihilator ξ)

/-- **Isotropy subtori over the moment polytope.** Let a compact connected commutative Lie group
`G`, a torus, act smoothly and effectively on a compact connected symplectic manifold `(M, σ)`
without boundary, preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. The stabilizer
of `x` is the image under the exponential map of the `ξ ∈ 𝔤` killed by every `v ∈ 𝔤*` such that
`μ(x) + ε v` and `μ(x) - ε v` both lie in `μ(M)` for some `ε > 0`. -/
theorem coe_stabilizer_eq_image_mulInvariantExp_setOf_forall [I.Boundaryless]
    [PreconnectedSpace G] [FaithfulSMul G M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) (x : M) :
    (MulAction.stabilizer G x : Set G) =
      mulInvariantExp '' {ξ : GroupLieAlgebra I G | ∀ v : Module.Dual ℝ (GroupLieAlgebra I G),
        (∃ ε : ℝ, 0 < ε ∧ μ x + ε • v ∈ range μ ∧ μ x - ε • v ∈ range μ) → v ξ = 0} := by
  rw [h.coe_stabilizer_eq_image_mulInvariantExp hσ hG hdim x]
  congr 1
  ext ξ
  exact h.mem_isotropy_iff_forall hσ hG hdim

/-! ### Points over a face -/

omit [PreconnectedSpace M] in
/-- **Every face contains the image of a fixed point.** Let a compact connected commutative Lie
group `G` act smoothly on a compact manifold `M` without boundary with a nondegenerate two-form
`σ`, with moment map `μ`. If the moment polytope is a compact facet polyhedron, then every nonempty
face `F_s` contains `μ(p)` for a fixed point `p` of `G`. -/
theorem exists_forall_smul_eq_and_mem_facetFace [PreconnectedSpace G] {s : Set ι}
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsNondegenerate) (hc : IsCompact (Toric.facetPolyhedron i u c))
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    (hs : (Toric.facetFace i u c s).Nonempty) :
    ∃ p : M, (∀ g : G, g • p = p) ∧
      (LinearMap.toContinuousLinearMap (μ p) : StrongDual ℝ E) ∈ Toric.facetFace i u c s := by
  set f : M → StrongDual ℝ E := fun y ↦ LinearMap.toContinuousLinearMap (μ y)
  set L : Module.Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] StrongDual ℝ E :=
    (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ E).toLinearMap
  -- `f` is `μ` followed by the linear equivalence `L` from `𝔤*` to its continuous dual.
  have hfL : f = L ∘ μ := rfl
  -- The polytope is the convex hull of the images of the fixed points, so its vertices are such
  -- images; and the face `F_s` contains a vertex.
  have hconv : convexHull ℝ (range f) = convexHull ℝ (f '' MulAction.fixedPoints G M) := by
    rw [hfL, range_comp, ← LinearMap.image_convexHull,
      h.convexHull_range_eq_convexHull_image_fixedPoints hσ, LinearMap.image_convexHull,
      image_comp]
  obtain ⟨y, hy⟩ := hs
  rw [Toric.facetFace_def] at hy
  obtain ⟨v, hv, hsub⟩ := Toric.exists_mem_extremePoints_activeSet_subset hc hy.1
  have hvs : v ∈ Toric.facetFace i u c s := by
    rw [Toric.facetFace_def]
    exact ⟨extremePoints_subset hv, hy.2.trans hsub⟩
  rw [hΔ, hconv] at hv
  obtain ⟨p, hp, rfl⟩ := extremePoints_convexHull_subset hv
  exact ⟨p, hp, hvs⟩

omit [T2Space G] [IsTopologicalGroup G] in
/-- **Every face contains the image of a point lying on exactly its facets.** Let a compact
commutative Lie group `G` act smoothly on a compact connected symplectic manifold without boundary,
preserving `σ`, with moment map `μ`. If the moment polytope is the Delzant polytope of a facet
presentation in an integral lattice, then every nonempty face `F_s` contains `μ(y)` for a point `y`
whose image lies on exactly the facets in `s`, that is, in the relative interior of `F_s`. -/
theorem exists_activeSet_eq [I.Boundaryless] [Finite ι] {s : Set ι}
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hi : Toric.IsIntegralLattice i) (hD : Toric.IsDelzant i u c)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    (hs : (Toric.facetFace i u c s).Nonempty) :
    ∃ y : M, activeSet (Toric.facetPairing i u) c
      (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) = s := by
  obtain ⟨x, hx, hxs⟩ := hD.exists_activeSet_eq hi hs
  obtain ⟨y, rfl⟩ := (h.convex_range_toContinuousLinearMap hσ hG).convexHull_eq.subset (hΔ ▸ hx)
  exact ⟨y, hxs⟩

/-- **Every face contains the image of a point with stabilizer its subtorus.** Let a compact
commutative Lie group `G` act smoothly and effectively on a compact connected symplectic manifold
`(M, σ)` without boundary, preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. If the
moment polytope is the Delzant polytope of a facet presentation in an integral lattice, then every
nonempty face `F_s` contains `μ(y)` for a point `y` whose stabilizer is the subtorus
`exp (span {i (u j) | j ∈ s})`: any point over the relative interior of `F_s` will do. -/
theorem exists_coe_stabilizer_eq_image_mulInvariantExp_span_image [I.Boundaryless]
    [FaithfulSMul G M] [Finite ι] {s : Set ι}
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) (hi : Toric.IsIntegralLattice i)
    (hD : Toric.IsDelzant i u c)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    (hs : (Toric.facetFace i u c s).Nonempty) :
    ∃ y : M, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ∈ Toric.facetFace i u c s ∧
      (MulAction.stabilizer G y : Set G) =
        mulInvariantExp (I := I) (G := G) ''
          (Submodule.span ℝ ((fun j ↦ i (u j)) '' s) : Set E) := by
  obtain ⟨y, hy⟩ := h.exists_activeSet_eq hσ hG hi hD hΔ hs
  have hyΔ : (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ∈
      Toric.facetPolyhedron i u c := hΔ ▸ subset_convexHull ℝ _ (mem_range_self y)
  exact ⟨y, hy ▸ Toric.mem_facetFace_activeSet hyΔ,
    h.coe_stabilizer_eq_image_mulInvariantExp_span_image_of_mem_intrinsicInterior_facetFace hσ hG
      hdim hi hD hΔ ((hD.mem_intrinsicInterior_facetFace_iff hi hs).2 ⟨hyΔ, hy⟩)⟩

omit [T2Space G] [IsTopologicalGroup G] in
/-- **The moment image of the preimage of a face is the face.** Let a compact commutative Lie group
`G` act smoothly on a compact connected symplectic manifold `(M, σ)` without boundary, preserving
`σ`, with moment map `μ`, and suppose that the moment polytope `conv μ(M)` is cut out by the
inequalities `c j ≤ ⟨y, i (u j)⟩`. Then `μ` maps the preimage of every face `F_s` onto `F_s`
(`TauCeti.SmoothTwoForm.IsMomentMap.image_preimage_of_subset_convexHull`). -/
theorem image_preimage_facetFace [I.Boundaryless]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    (s : Set ι) :
    (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ''
        ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
          Toric.facetFace i u c s) =
      Toric.facetFace i u c s :=
  h.image_preimage_of_subset_convexHull hσ hG (hΔ ▸ Toric.facetFace_subset_facetPolyhedron s)

end TauCeti.SmoothTwoForm.IsMomentMap
