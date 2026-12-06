/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitSpace
public import TauCeti.Geometry.Symplectic.Manifold.Invariants.FixedLocus
import Mathlib.Algebra.Module.Submodule.Union
import TauCeti.Geometry.Lie.FundamentalVectorField.FixedTangentSubspace
import TauCeti.Geometry.Lie.FundamentalVectorField.Linearization
import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.Geometry.Manifold.Riemannian.Invariant
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ConvexHull
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Critical
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Hessian
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Level
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Vertex
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Index

/-!
# Preimages of faces of a moment polytope are symplectic submanifolds

Let a compact commutative Lie group `G` with Lie algebra `𝔤`, such as a torus, act smoothly and
effectively on a compact connected symplectic manifold `(M, σ)` without boundary, preserving `σ`,
with moment map `μ : M → 𝔤*`, and suppose that `dim M = 2 dim G`, so that `(M, σ, μ)` is a
symplectic toric manifold. Write the moment polytope `Δ = conv μ(M)` as the Delzant polytope of a
facet presentation `c j ≤ ⟨y, i (u j)⟩` in an integral lattice `i : N →+ 𝔤`. For a set `s` of
facets let `F_s` be the face of `Δ` cut out by them, and `W_s = span {i (u j) | j ∈ s}`, whose
exponential is the subtorus `T_s` fixing every point over `F_s`.

This file proves that **the preimage `μ⁻¹(F_s)` of a nonempty face is an embedded symplectic
submanifold of `M` of dimension `2 (dim G - #s)`**
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_isSymplecticSubmanifoldEmbedding_preimage_facetFace`),
whose tangent space at `y` consists of the tangent vectors fixed by the differentials of the
elements of `T_s`. For a single facet `s = {j}` this is the facet divisor `μ⁻¹(F_j)`, a symplectic
submanifold of codimension two; for a vertex it is a single fixed point, and for `s = ∅` it is `M`
itself. The face `F_s` has dimension `dim G - #s`
(`TauCeti.Toric.IsDelzant.finrank_vectorSpan_facetFace_add_ncard`), so `μ⁻¹(F_s)` has twice the
dimension of its moment image, as a symplectic toric manifold should.

The preimage `μ⁻¹(F_s)` is a connected component of the fixed set of `T_s`
(`TauCeti.SmoothTwoForm.IsMomentMap.preimage_facetFace_eq_connectedComponentIn`), and components of
fixed sets of groups of symplectic isometries are symplectic submanifolds, with tangent spaces the
fixed tangent subspaces
(`IsNondegenerate.exists_isSymplecticSubmanifoldEmbedding_connectedComponentIn_fixedPoints`);
`G` preserves a Riemannian metric, the Haar average of any metric. What remains is the dimension of
the fixed tangent subspace `V_y` of `T_s` at a point `y` over `F_s`
(`TauCeti.SmoothTwoForm.IsMomentMap.finrank_fixedTangentSubspace_of_mem_facetFace`). It is the same
at all points of the connected component, and it is computed at two points of it.

* **At a fixed point over a vertex of `F_s`, `dim V_p ≤ 2 (dim G - #s)`.** Every face contains a
  vertex of `Δ` (`TauCeti.Toric.exists_mem_extremePoints_activeSet_subset`), the image of a fixed
  point `p` of `G`. In a weight chart at `p` the weights `αₖ` form a basis of `𝔤*`
  (`TauCeti.bijective_pi_of_mfderiv_eq`). For a generic `ξ ∈ W_s` the
  vectors fixed by `T_s` are fixed by the closure of `exp (ℝ ξ)`, hence lie in the null space of the
  Hessian of `μ^ξ` at `p`, of dimension twice the number of weights vanishing on `ξ`, that is, on
  all of `W_s`. As `W_s` has dimension `#s` and embeds in the coordinates of the other weights,
  at most `dim G - #s` weights vanish on it.
* **At a point over the relative interior of `F_s`, `2 (dim G - #s) ≤ dim V_y`.** The isotropy
  algebra of such a point `y` is `W_s`, so its orbit tangent space `𝔤 · y` has dimension
  `dim G - #s`. The fundamental vector fields of the commutative group `G` are fixed by `T_s`, so
  `𝔤 · y` lies in `V_y`, and it is isotropic, while `V_y` is symplectic: hence `V_y` has at least
  twice its dimension.

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `exists_forall_smul_eq_and_mem_facetFace`: every nonempty face contains the image of a fixed
  point of `G`.
* `exists_activeSet_eq`: every nonempty face `F_s` contains the image of a point lying on exactly
  the facets in `s`.
* `finrank_fixedTangentSubspace_of_mem_facetFace`: over `F_s`, the tangent vectors fixed by the
  subtorus `T_s` form a space of dimension `2 (dim G - #s)`.
* `exists_isSymplecticSubmanifoldEmbedding_preimage_facetFace`: the preimage of a nonempty face
  `F_s` is an embedded symplectic submanifold of dimension `2 (dim G - #s)`.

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

open Bundle Module Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M] [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  [FaithfulSMul G M]
  {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {ι N : Type*} [Finite ι] [AddCommGroup N] {i : N →+ E} {u : ι → N} {c : ι → ℝ} {s : Set ι}
  {K : Subgroup G}

/-! ### Points over a face -/

omit [I.Boundaryless] [PreconnectedSpace M] [FaithfulSMul G M] [Finite ι] in
/-- **Every face contains the image of a fixed point.** Let a compact commutative Lie group `G`
act smoothly on a compact connected manifold without boundary, preserving a nondegenerate two-form
`σ`, with moment map `μ`. If the moment polytope is a compact facet polyhedron, then every nonempty
face `F_s` contains `μ(p)` for a fixed point `p` of `G`. -/
theorem exists_forall_smul_eq_and_mem_facetFace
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
  -- The polytope is the convex hull of the images of the fixed points, so its vertices are such
  -- images; and the face `F_s` contains a vertex.
  have hconv : convexHull ℝ (range f) = convexHull ℝ (f '' MulAction.fixedPoints G M) := by
    rw [show range f = L '' range μ from range_comp L μ, ← LinearMap.image_convexHull,
      h.convexHull_range_eq_convexHull_image_fixedPoints hσ, LinearMap.image_convexHull,
      image_image]
    rfl
  obtain ⟨y, hy⟩ := hs
  rw [Toric.facetFace_def] at hy
  obtain ⟨v, hv, hsub⟩ := Toric.exists_mem_extremePoints_activeSet_subset hc hy.1
  have hvs : v ∈ Toric.facetFace i u c s := by
    rw [Toric.facetFace_def]
    exact ⟨extremePoints_subset hv, hy.2.trans hsub⟩
  rw [hΔ, hconv] at hv
  obtain ⟨p, hp, rfl⟩ := extremePoints_convexHull_subset hv
  exact ⟨p, hp, hvs⟩

omit [T2Space G] [IsTopologicalGroup G] [PreconnectedSpace G] [FaithfulSMul G M] in
/-- **Every face contains the image of a point lying on exactly its facets.** Let a compact
commutative Lie group `G` act smoothly on a compact connected symplectic manifold without boundary,
preserving `σ`, with moment map `μ`. If the moment polytope is the Delzant polytope of a facet
presentation in an integral lattice, then every nonempty face `F_s` contains `μ(y)` for a point `y`
whose image lies on exactly the facets in `s`, that is, in the relative interior of `F_s`. -/
theorem exists_activeSet_eq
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

/-! ### The dimension of the fixed tangent subspaces over a face -/

omit [I.Boundaryless] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M] [FaithfulSMul G M] in
/-- A point is fixed by a subgroup `K` consisting of the exponentials of the elements of a
subspace `W` exactly when it is fixed by `exp ξ` for every `ξ ∈ W`. -/
private theorem mem_fixedPoints_iff_of_coe_eq {W : Submodule ℝ E}
    (hK : (K : Set G) = mulInvariantExp (I := I) (G := G) '' (W : Set E)) {y : M} :
    y ∈ MulAction.fixedPoints K M ↔ ∀ ξ ∈ W, mulInvariantExp (I := I) (G := G) ξ • y = y := by
  refine ⟨fun hy ξ hξ ↦ ?_, fun hy ⟨g, hg⟩ ↦ ?_⟩
  · have hmem : mulInvariantExp (I := I) (G := G) ξ ∈ K := by
      rw [← SetLike.mem_coe, hK]
      exact mem_image_of_mem _ hξ
    exact hy ⟨_, hmem⟩
  · rw [← SetLike.mem_coe, hK] at hg
    obtain ⟨ξ, hξ, rfl⟩ := hg
    exact hy ξ hξ

omit [I.Boundaryless] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ M] [T2Space M] [CompactSpace M]
  [PreconnectedSpace M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M] [FaithfulSMul G M] in
/-- At a point fixed by a subgroup `K` consisting of the exponentials of the elements of a
subspace `W`, a tangent vector is fixed by `K` exactly when it is fixed by the differential of
`exp ξ` for every `ξ ∈ W`. -/
private theorem mem_fixedTangentSubspace_iff_of_coe_eq {W : Submodule ℝ E}
    (hK : (K : Set G) = mulInvariantExp (I := I) (G := G) '' (W : Set E)) {y : M}
    (hy : y ∈ MulAction.fixedPoints K M) {v : TangentSpace 𝓘(ℝ, E') y} :
    v ∈ fixedTangentSubspace 𝓘(ℝ, E') K y ↔ ∀ ξ ∈ W,
      mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (mulInvariantExp (I := I) (G := G) ξ • ·) y v = v := by
  rw [mem_fixedTangentSubspace_iff_of_mem_fixedPoints hy]
  refine ⟨fun hv ξ hξ ↦ ?_, fun hv ⟨g, hg⟩ ↦ ?_⟩
  · have hmem : mulInvariantExp (I := I) (G := G) ξ ∈ K := by
      rw [← SetLike.mem_coe, hK]
      exact mem_image_of_mem _ hξ
    exact hv ⟨_, hmem⟩
  · rw [← SetLike.mem_coe, hK] at hg
    obtain ⟨ξ, hξ, rfl⟩ := hg
    exact hv ξ hξ

omit [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ G] [T2Space G] [IsTopologicalGroup G]
  [CompactSpace G] [PreconnectedSpace G] [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  [FaithfulSMul G M] in
/-- If the functionals `α₁, …, αₙ` are the coordinates of a linear isomorphism `𝔤 ≃ ℝⁿ`, then at
most `n - #s` of them vanish on the span of the normals of the facets cutting out a nonempty face
`F_s` of a Delzant polytope: the others embed that span, of dimension `#s`. -/
private theorem ncard_setOf_forall_eq_zero_add_ncard_le (hi : Toric.IsIntegralLattice i)
    (hD : Toric.IsDelzant i u c) (hs : (Toric.facetFace i u c s).Nonempty) {n : ℕ}
    (α : Fin n → StrongDual ℝ E)
    (hbij : Function.Bijective
      (LinearMap.pi fun k ↦ (α k).toLinearMap : GroupLieAlgebra I G →ₗ[ℝ] Fin n → ℝ)) :
    s.ncard + {k | ∀ η ∈ Submodule.span ℝ ((fun j ↦ i (u j)) '' s), α k η = 0}.ncard ≤ n := by
  classical
  set W : Submodule ℝ E := Submodule.span ℝ ((fun j ↦ i (u j)) '' s)
  set S₀ : Set (Fin n) := {k | ∀ η ∈ W, α k η = 0}
  -- The weights outside `S₀` embed `W`.
  set B : W →ₗ[ℝ] ↥S₀ᶜ → ℝ :=
    (LinearMap.pi fun k : ↥S₀ᶜ ↦ ((α k).toLinearMap : E →ₗ[ℝ] ℝ)) ∘ₗ W.subtype
  have hB : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨η, hη⟩ h0
    refine Subtype.ext (hbij.1 (funext fun k ↦ ?_))
    by_cases hk : k ∈ S₀
    · exact (hk η hη).trans (map_zero (α k)).symm
    · exact (congrFun h0 ⟨k, hk⟩).trans (map_zero (α k)).symm
  have hle := LinearMap.finrank_le_finrank_of_injective hB
  rw [Module.finrank_fintype_fun_eq_card, hD.finrank_span_image_of_nonempty hi hs,
    Fintype.card_eq_nat_card, Nat.card_coe_set_eq] at hle
  have hsum := ncard_add_ncard_compl S₀
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
  omega

omit [PreconnectedSpace G] [CompactSpace M] in
/-- **The upper bound at a vertex.** At a fixed point `p` of `G` over a nonempty face `F_s`, the
tangent vectors fixed by the subtorus `T_s = exp (span {i (u j) | j ∈ s})` form a space of
dimension at most `2 (dim G - #s)`. -/
private theorem finrank_fixedTangentSubspace_le_of_forall_smul_eq
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' = 2 * finrank ℝ E) (hi : Toric.IsIntegralLattice i)
    (hD : Toric.IsDelzant i u c) (hs : (Toric.facetFace i u c s).Nonempty)
    (hK : (K : Set G) = mulInvariantExp (I := I) (G := G) ''
      (Submodule.span ℝ ((fun j ↦ i (u j)) '' s) : Set E))
    {p : M} (hp : ∀ g : G, g • p = p) :
    finrank ℝ (fixedTangentSubspace 𝓘(ℝ, E') K p) ≤ 2 * (finrank ℝ E - s.ncard) := by
  classical
  set W : Submodule ℝ E := Submodule.span ℝ ((fun j ↦ i (u j)) '' s)
  obtain ⟨n, -, α, chart, -, -, -, hpchart, hchartp, -, -, -, -, hgen, hμchart⟩ :=
    h.exists_weightModelChart hσ hG hp
  -- The weights are the coordinates of a linear isomorphism `𝔤 ≃ ℝⁿ`.
  have hbij := bijective_pi_of_mfderiv_eq hgen hpchart hdim
  have hn : finrank ℝ E = n := by
    have := (LinearEquiv.ofBijective _ hbij).finrank_eq
    rwa [Module.finrank_fin_fun] at this
  -- The weights vanishing on `W`, and a generic `ξ ∈ W` on which all the others are nonzero.
  set S₀ : Set (Fin n) := {k | ∀ η ∈ W, α k η = 0}
  obtain ⟨ξ, hξW, hξ⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists W
    (fun k : ↥S₀ᶜ ↦ ((α k).toLinearMap : Module.Dual ℝ E)) fun k ↦ by
      have hk : ¬∀ η ∈ W, α k η = 0 := k.property
      push Not at hk
      exact hk
  have hS₀ : {k | α k ξ = 0} = S₀ := by
    ext k
    refine ⟨fun hk ↦ ?_, fun hk ↦ hk ξ hξW⟩
    by_contra hk'
    exact hξ ⟨k, hk'⟩ hk
  have hcount : s.ncard + S₀.ncard ≤ n := ncard_setOf_forall_eq_zero_add_ncard_le hi hD hs α hbij
  -- The vectors fixed by `T_s` are fixed by the closure of `exp (ℝ ξ)`, so they lie in the null
  -- space of the Hessian of `μ^ξ` at the critical point `p`.
  have hfξ (y : M) (hy : y ∈ chart.source) : μ y ξ = μ p ξ + weightMomentMap α (chart y) ξ :=
    hμchart y hy ξ
  have hcrit : p ∈ criticalPoints 𝓘(ℝ, E') fun y ↦ μ y ξ := by
    rw [mem_criticalPoints_iff_weightGenerator_eq_zero hfξ hpchart, hchartp, map_zero]
  have hle : fixedTangentSubspace 𝓘(ℝ, E') K p ≤
      (criticalHessian 𝓘(ℝ, E') (fun y ↦ μ y ξ) p).ker := fun v hv ↦ by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      h.criticalHessian_apply_eq_zero_iff hσ.isNondegenerate
        (fundamentalVectorField_eq_zero_of_forall_smul_eq hp ξ)]
    refine (forall_mem_closedOneParameterSubgroup_mfderiv_smul_apply_eq_iff (fun t ↦ hp _) v).2
      fun t ↦ ?_
    have hpK : p ∈ MulAction.fixedPoints K M := fun g ↦ hp g
    exact (mem_fixedTangentSubspace_iff_of_coe_eq hK hpK).1 hv _ (W.smul_mem t hξW)
  calc finrank ℝ (fixedTangentSubspace 𝓘(ℝ, E') K p)
      ≤ finrank ℝ (criticalHessian 𝓘(ℝ, E') (fun y ↦ μ y ξ) p).ker := Submodule.finrank_mono hle
    _ = 2 * S₀.ncard := by
      rw [finrank_ker_criticalHessian_eq_two_mul_ncard_of_weightMomentMap hfξ hpchart hcrit, hS₀]
    _ ≤ 2 * (finrank ℝ E - s.ncard) := by omega

omit [PreconnectedSpace G] in
/-- The preimage of a nonempty face `F_s` is the connected component, in the fixed set of the
subtorus `T_s = exp (span {i (u j) | j ∈ s})`, of any point over `F_s`. -/
private theorem preimage_facetFace_eq_connectedComponentIn_fixedPoints
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) (hi : Toric.IsIntegralLattice i)
    (hD : Toric.IsDelzant i u c)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    (hK : (K : Set G) = mulInvariantExp (I := I) (G := G) ''
      (Submodule.span ℝ ((fun j ↦ i (u j)) '' s) : Set E))
    {p : M} (hp : (LinearMap.toContinuousLinearMap (μ p) : StrongDual ℝ E) ∈
      Toric.facetFace i u c s) :
    (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
      Toric.facetFace i u c s = connectedComponentIn (MulAction.fixedPoints K M) p := by
  rw [h.preimage_facetFace_eq_connectedComponentIn hσ hG hdim hi hD hΔ hp]
  congr 1
  ext z
  exact (mem_fixedPoints_iff_of_coe_eq hK).symm

omit [I.Boundaryless] [PreconnectedSpace G] in
/-- **The lower bound over the relative interior.** At a point `y` whose image lies on exactly
the facets in `s`, for a metric preserved by `G`, the tangent vectors fixed by the subtorus
`T_s = exp (span {i (u j) | j ∈ s})` form a space of dimension at least `2 (dim G - #s)`. -/
private theorem two_mul_le_finrank_fixedTangentSubspace
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E') x)]
    (hGiso : ∀ (g : G) (x : M) (v w : TangentSpace 𝓘(ℝ, E') x),
      inner ℝ (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (g • ·) x v)
        (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (g • ·) x w) = inner ℝ v w)
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' = 2 * finrank ℝ E) (hi : Toric.IsIntegralLattice i)
    (hD : Toric.IsDelzant i u c)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    (hK : (K : Set G) = mulInvariantExp (I := I) (G := G) ''
      (Submodule.span ℝ ((fun j ↦ i (u j)) '' s) : Set E))
    {y : M} (hy : activeSet (Toric.facetPairing i u) c
      (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) = s) :
    2 * (finrank ℝ E - s.ncard) ≤ finrank ℝ (fixedTangentSubspace 𝓘(ℝ, E') K y) := by
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  have : ContMDiffConstSMul 𝓘(ℝ, E') ∞ G M := ⟨ContMDiffSMul.contMDiff_const_smul (I := I)⟩
  set a := InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M
  set V := fixedTangentSubspace 𝓘(ℝ, E') K y
  have hyΔ : (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ∈
      Toric.facetPolyhedron i u c := hΔ ▸ subset_convexHull ℝ _ (mem_range_self y)
  have hyK : y ∈ MulAction.fixedPoints K M := (mem_fixedPoints_iff_of_coe_eq hK).2 fun ξ hξ ↦
    h.mulInvariantExp_smul_eq_of_mem_facetFace hσ hG hdim.le hΔ
      (hy ▸ Toric.mem_facetFace_activeSet hyΔ) hξ
  -- The orbit tangent space `𝔤 · y` lies in `V`, since `G` is commutative.
  have hO : a.orbitTangent y ≤ V := fun v hv ↦ by
    obtain ⟨Z, rfl⟩ := (a.mem_orbitTangent_iff y).1 hv
    rw [InfinitesimalAction.fundamental_apply]
    exact fundamentalVectorField_mem_fixedTangentSubspace K hyK fun k _ ↦ by
      rw [Lie.adjointContinuousLinearMap_eq_id, ContinuousLinearMap.id_apply]
  -- It has dimension `dim G - #s`, as the isotropy algebra of `y` has dimension `#s`.
  have hdimO : finrank ℝ (a.orbitTangent y) + s.ncard = finrank ℝ E := by
    have h1 := a.finrank_orbitTangent_add_finrank_isotropy y
    rwa [h.finrank_isotropy_eq_ncard_activeSet hσ hG hdim.le hi hD hΔ y, hy] at h1
  -- It is isotropic, and `V` is symplectic, so `V` has at least twice its dimension.
  have hiso := h.isIsotropic_orbitTangent hσ.isNondegenerate
    (h.momentCocycle_eq_zero_of_isLieAbelian hσ.isClosed y)
  have hV := hσ.isNondegenerate.isSymplectic_fixedTangentSubspace (fun k : K ↦ hGiso k)
    (fun k ↦ hG k) y
  set ωV := (hσ.isNondegenerate.symplecticFormAt y).restrict V hV.nondegenerate_restrict
  have hiso' : ωV.IsIsotropic ((a.orbitTangent y).comap V.subtype) :=
    SymplecticForm.isIsotropic_iff_le.2 fun w hw ↦ SymplecticForm.mem_orthogonal_iff.2 fun v hv ↦
      SymplecticForm.mem_orthogonal_iff.1 (SymplecticForm.isIsotropic_iff_le.1 hiso hw) v hv
  have h2 := hiso'.two_mul_finrank_le
  rw [(Submodule.comapSubtypeEquivOfLe hO).finrank_eq] at h2
  omega

/-- **The fixed tangent subspaces over a face.** Let a compact commutative Lie group `G` act
smoothly and effectively on a compact connected symplectic manifold `(M, σ)` without boundary,
preserving `σ`, with moment map `μ`, and with `dim M = 2 dim G`. Suppose that the moment polytope
is the Delzant polytope of a facet presentation `c j ≤ ⟨y, i (u j)⟩` in an integral lattice, and
let `K` be the subtorus `T_s = exp (span {i (u j) | j ∈ s})` of a set `s` of facets. At every point
`y` with `μ(y)` on the face `F_s`, the tangent vectors fixed by the differentials of the elements of
`K` form a space of dimension `2 (dim G - #s)`. -/
theorem finrank_fixedTangentSubspace_of_mem_facetFace
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' = 2 * finrank ℝ E) (hi : Toric.IsIntegralLattice i)
    (hD : Toric.IsDelzant i u c)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    (hK : (K : Set G) = mulInvariantExp (I := I) (G := G) ''
      (Submodule.span ℝ ((fun j ↦ i (u j)) '' s) : Set E))
    {y : M} (hy : (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ∈
      Toric.facetFace i u c s) :
    finrank ℝ (fixedTangentSubspace 𝓘(ℝ, E') K y) = 2 * (finrank ℝ E - s.ncard) := by
  have : ContMDiffConstSMul 𝓘(ℝ, E') ∞ G M := ⟨ContMDiffSMul.contMDiff_const_smul (I := I)⟩
  have hs : (Toric.facetFace i u c s).Nonempty := ⟨_, hy⟩
  -- A fixed point `p` of `G` and a point `y₀` over the relative interior, both over `F_s`.
  obtain ⟨p, hpG, hps⟩ := h.exists_forall_smul_eq_and_mem_facetFace hσ.isNondegenerate
    hD.isCompact hΔ hs
  obtain ⟨y₀, hy₀⟩ := h.exists_activeSet_eq hσ hG hi hD hΔ hs
  have hy₀s : (LinearMap.toContinuousLinearMap (μ y₀) : StrongDual ℝ E) ∈
      Toric.facetFace i u c s :=
    hy₀ ▸ Toric.mem_facetFace_activeSet (hΔ ▸ subset_convexHull ℝ _ (mem_range_self y₀))
  have hpK : p ∈ MulAction.fixedPoints K M := fun g ↦ hpG g
  -- The preimage of `F_s` is the connected component of `p` in the fixed set of `K`.
  have hZ :=
    preimage_facetFace_eq_connectedComponentIn_fixedPoints h hσ hG hdim.le hi hD hΔ hK hps
  -- On this component the fixed tangent subspaces of `K` all have the same dimension.
  refine of_forall_riemannianBundle_inner_mfderiv (I := 𝓘(ℝ, E')) (M := M) I G fun hGiso ↦ ?_
  have hfin : (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
      Toric.facetFace i u c s ⊆ fixedPointsOfFinrank 𝓘(ℝ, E') K M
        (finrank ℝ (fixedTangentSubspace 𝓘(ℝ, E') K p)) := by
    rw [hZ]
    exact subset_fixedPointsOfFinrank_of_isPreconnected (fun k : K ↦ hGiso k)
      isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      (mem_connectedComponentIn hpK)
  rw [(mem_fixedPointsOfFinrank.1 (hfin hy)).2]
  refine (finrank_fixedTangentSubspace_le_of_forall_smul_eq h hσ hG hdim hi hD hs hK
    hpG).antisymm ?_
  rw [← (mem_fixedPointsOfFinrank.1 (hfin hy₀s)).2]
  exact two_mul_le_finrank_fixedTangentSubspace hGiso h hσ hG hdim hi hD hΔ hK hy₀

/-! ### The symplectic submanifold over a face -/

/-- **Preimages of faces are symplectic submanifolds.** Let a compact commutative Lie group `G` act
smoothly and effectively on a compact connected symplectic manifold `(M, σ)` without boundary,
preserving `σ`, with moment map `μ`, and with `dim M = 2 dim G`. Suppose that the moment polytope
is the Delzant polytope of a facet presentation `c j ≤ ⟨y, i (u j)⟩` in an integral lattice. Then
the preimage of a nonempty face `F_s` is a smooth manifold of dimension `2 (dim G - #s)`, modelled
on any subspace `L` of the model of that dimension, whose inclusion into `M` is a symplectic
submanifold embedding. Its tangent space at `y` consists of the tangent vectors fixed by the
differential of `exp ξ` for every `ξ ∈ span {i (u j) | j ∈ s}`. -/
theorem exists_isSymplecticSubmanifoldEmbedding_preimage_facetFace
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' = 2 * finrank ℝ E) (hi : Toric.IsIntegralLattice i)
    (hD : Toric.IsDelzant i u c)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    (hs : (Toric.facetFace i u c s).Nonempty) {L : Submodule ℝ E'}
    (hL : finrank ℝ L = 2 * (finrank ℝ E - s.ncard)) :
    ∃ C : ChartedSpace L ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
        Toric.facetFace i u c s), letI := C
      IsManifold 𝓘(ℝ, L) ∞ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
        Toric.facetFace i u c s) ∧
      hσ.isNondegenerate.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, L)
        (Subtype.val : (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
          Toric.facetFace i u c s → M) ∧
      ∀ (y : (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
          Toric.facetFace i u c s) (v : TangentSpace 𝓘(ℝ, E') (y : M)),
        v ∈ LinearMap.range (mfderiv 𝓘(ℝ, L) 𝓘(ℝ, E') Subtype.val y).toLinearMap ↔
          ∀ ξ ∈ Submodule.span ℝ ((fun j ↦ i (u j)) '' s),
            mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (fun x : M ↦ mulInvariantExp (I := I) (G := G) ξ • x) y v =
              v := by
  have : ContMDiffConstSMul 𝓘(ℝ, E') ∞ G M := ⟨ContMDiffSMul.contMDiff_const_smul (I := I)⟩
  -- The subtorus `T_s` is the stabilizer of a point `y₀` over the relative interior of `F_s`.
  obtain ⟨y₀, hy₀⟩ := h.exists_activeSet_eq hσ hG hi hD hΔ hs
  set K := MulAction.stabilizer G y₀
  have hK : (K : Set G) = mulInvariantExp (I := I) (G := G) ''
      (Submodule.span ℝ ((fun j ↦ i (u j)) '' s) : Set E) :=
    h.coe_stabilizer_eq_image_mulInvariantExp_span_image_of_mem_intrinsicInterior_facetFace hσ hG
      hdim.le hi hD hΔ ((hD.mem_intrinsicInterior_facetFace_iff hi hs).2
        ⟨hΔ ▸ subset_convexHull ℝ _ (mem_range_self y₀), hy₀⟩)
  obtain ⟨p, hpG, hps⟩ := h.exists_forall_smul_eq_and_mem_facetFace hσ.isNondegenerate
    hD.isCompact hΔ hs
  have hpK : p ∈ MulAction.fixedPoints K M := fun g ↦ hpG g
  have hZ :=
    preimage_facetFace_eq_connectedComponentIn_fixedPoints h hσ hG hdim.le hi hD hΔ hK hps
  refine of_forall_riemannianBundle_inner_mfderiv (I := 𝓘(ℝ, E')) (M := M) I G fun hGiso ↦ ?_
  -- The component of `p` in the fixed set of `K` is a symplectic submanifold.
  obtain ⟨C, hman, hemb, hrange⟩ :=
    hσ.isNondegenerate.exists_isSymplecticSubmanifoldEmbedding_connectedComponentIn_fixedPoints
      (fun k : K ↦ hGiso k) (fun k ↦ hG k) hpK
      (hL.trans (h.finrank_fixedTangentSubspace_of_mem_facetFace hσ hG hdim hi hD hΔ hK hps).symm)
  rw [hZ]
  refine ⟨C, hman, hemb, fun y v ↦ ?_⟩
  rw [hrange y]
  exact mem_fixedTangentSubspace_iff_of_coe_eq hK (connectedComponentIn_subset _ _ y.property)

end TauCeti.SmoothTwoForm.IsMomentMap
