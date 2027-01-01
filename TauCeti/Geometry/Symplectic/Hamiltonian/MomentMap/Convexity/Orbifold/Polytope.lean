/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Character
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity.Orbifold
public import TauCeti.Geometry.Toric.Delzant.VertexCone
import TauCeti.Analysis.Convex.DualHull
import TauCeti.Analysis.Convex.LocalToGlobal.ExtremePoints
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Tangent.Lattice
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.AffineSpan
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Chart
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Corner
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.NormalForm

/-!
# The moment image of a symplectic toric orbifold is a rational simple polytope

Let `C` be a proper étale Lie groupoid with compact connected coarse space `|C|`, a presentation of
a compact connected orbifold, and let `σ` be a symplectic form on its objects. Let a torus `G`, a
compact connected commutative Lie group, act smoothly on the objects with finite kernel, preserving
`σ`, with a moment map `μ : C → 𝔤*` induced by a map `μ' : |C| → 𝔤*`, and suppose that
`dim C = 2 dim G`. So `(|C|, σ, μ')` is a symplectic toric orbifold. This file proves the polytope
half of the theorem of Lerman and Tolman: the image of `μ'` is a **rational simple polytope**
(`TauCeti.Toric.IsRationalSimple`), and its vertices are the values of `μ` at the objects fixed by
`G`.

The image is convex (`TauCeti.SmoothTwoForm.IsMomentMap.convex_range_isomorphismClasses`). For
smooth toric manifolds its corners are spanned by a `ℤ`-basis of the lattice
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_eventually_mem_convexHull_range_iff_of_mem_fixedPoints`),
so the polytope is Delzant. For an orbifold the normals of a corner are primitive lattice vectors
which form a basis of `𝔤` over `ℝ` but need not generate the lattice.

## The hypotheses

* As in `TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity.Orbifold`, the torus acts on
  the objects by an honest group action. A torus acting effectively on an orbifold in general acts
  on the objects of a presentation only after it is replaced by a finite cover, whose action on
  `|C|` is no longer effective. The manifold of objects is usually not connected, and an element of
  `G` may act trivially on some of its components only. This is why the kernel of the action is
  assumed finite, not trivial.
* The lattice is any integral lattice `i : N →+ 𝔤` such that `exp (2π i(n))` has finite order in
  `G` for every `n ∈ N`. The period lattice of `G` is an example, and so are the period lattices of
  the finite covers of `G` and of its quotients by finite subgroups, in particular of the torus
  acting effectively on `|C|`. The set of primitive normals depends on the lattice, the polytope
  does not.

## The proof

* **Finitely many vertices.** Near the class of an object `x`, the image of `μ'` is `μ x` plus the
  local cone `TauCeti.localCone I' μ x`, since `C → |C|` is continuous and open. So near this class
  the only possible extreme point of the image is `μ x`
  (`TauCeti.finite_extremePoints_range_of_map_nhds_eq`), and `|C|` is compact.
* **Vertices come from fixed objects.** The local cone contains the annihilator of the isotropy
  algebra `𝔤_x`. At an extreme point it contains no line, so `𝔤_x = 𝔤` and `G` fixes `x`.
* **The weights at a fixed object form a basis of `𝔤*`.** Near a fixed object, `μ` is
  `μ x - ½ Σₖ |zₖ|² αₖ` in a chart with values in `ℂⁿ`, `n = dim G`. If all the weights `αₖ` vanish
  on `ξ`, the component `μ'^ξ` is constant near the class of `x`. Local minima of the components are
  global, so `μ'^ξ` is constant, `ξ` lies in every isotropy algebra, and `ξ = 0` as the kernel of
  the action is finite
  (`TauCeti.InfinitesimalAction.ker_toLinearMap_fundamental_eq_bot_of_finite_ker`). For an
  effective action on a connected manifold, the density of the locally free points gives this
  directly (`TauCeti.bijective_pi_of_mfderiv_eq`).
* **The corner is rational.** So the image near `μ x` is the cone of the covectors `μ x + ν` with
  `ν (bₖ) ≤ 0`, for the basis `b` of `𝔤` dual to the weights. The weights are integral on the
  periods of `G`, so a sublattice of the lattice lies in the lattice spanned by `b`. Hence a
  multiple of each `bₖ` lies in the lattice
  (`TauCeti.Toric.IsIntegralLattice.exists_nsmul_mem_range`), and the inward normals are the
  negatives of the primitive vectors on the rays of the `bₖ`
  (`TauCeti.Toric.IsIntegralLattice.exists_isPrimitive_eq_smul`). This step and the previous one are
  carried out in `TauCeti.Toric.IsIntegralLattice.exists_corner_of_map_nhds_eq`.
* A compact convex set with finitely many extreme points and such corners is a rational simple
  polytope (`TauCeti.Toric.existsUnique_isRationalSimple_facetPolyhedron_eq`).

## Main results

The following declarations are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `finite_extremePoints_range_isomorphismClasses`: the image of `μ'` has finitely many extreme
  points, for every torus action.
* `mem_fixedPoints_of_mem_extremePoints_isomorphismClasses`: an object over an extreme point of the
  image is fixed by the torus, for every torus action.
* `exists_corner_of_mem_fixedPoints_isomorphismClasses`: for a toric orbifold, the image has a
  simplicial rational corner at the value of each fixed object.
* `extremePoints_range_isomorphismClasses_eq_image_fixedPoints`: for a toric orbifold, the vertices
  of the image are the values at the fixed objects.
* `existsUnique_isRationalSimple_facetPolyhedron_eq_range_isomorphismClasses`: the moment image of a
  toric orbifold is a rational simple polytope, with a unique facet set.
* `existsUnique_isRationalSimple_facetPolyhedron_eq_range_isomorphismClasses_periodLattice`: the
  same for the period lattice of `G`.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric varieties*,
  Transactions of the American Mathematical Society 349 (1997), 4201–4230.
* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*,
  Bull. Soc. Math. France 116 (1988), 315–339.
-/

public section

noncomputable section

open CategoryTheory Filter Function Module MulAction Set Topology
open scoped ContDiff Manifold Pointwise

namespace TauCeti

namespace SmoothTwoForm.IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] (J : ModelWithCorners ℝ F K) [J.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H' C] [IsManifold I' ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace K (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsProperEtaleGroupoid I' J C]
  {σ : SmoothTwoForm I' C}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
  [CommGroup G] [LieGroup I ∞ G] [CompactSpace G] [MulAction G C]
  [ContMDiffSMul I I' ∞ G C]
  {μ : C → Module.Dual ℝ (GroupLieAlgebra I G)}
  {μ' : Quotient (isIsomorphicSetoid C) → Module.Dual ℝ (GroupLieAlgebra I G)}

include J

variable [CompactSpace (Quotient (isIsomorphicSetoid C))]

omit [IsProperEtaleGroupoid I' J C] in
/-- **The moment image of a compact symplectic orbifold has finitely many extreme points.** Let `C`
be a Lie groupoid with compact coarse space and a symplectic form `σ` on its objects. Let a compact
commutative Lie group `G` act smoothly on the objects, preserving `σ`, with a moment map `μ`
induced by a map `μ'` on the coarse space. Then the image of `μ'` has finitely many extreme
points. -/
theorem finite_extremePoints_range_isomorphismClasses [IsLieGroupoid I' J C]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' C) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : C ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμ' : ∀ x : C, μ' (Quotient.mk _ x) = μ x) :
    ((range fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E)).extremePoints
      ℝ).Finite := by
  choose x hx using Quotient.mk_surjective (s := isIsomorphicSetoid C)
  refine finite_extremePoints_range_of_map_nhds_eq (C := fun q ↦ localCone I' μ (x q)) (fun q ↦ ?_)
    fun q ν hν t ht ↦ smul_mem_localCone hν ht.le
  have hq := h.map_nhds_isomorphismClasses_eq_nhdsWithin_vadd_localCone J hσ hG hμ' (x q)
  rwa [← hμ', hx] at hq

omit [IsProperEtaleGroupoid I' J C] [CompactSpace (Quotient (isIsomorphicSetoid C))] in
/-- **An object over an extreme point of the moment image is fixed by the torus.** Let `C` be a Lie
groupoid with a symplectic form `σ` on its objects. Let a compact connected commutative Lie group
`G`, a torus, act smoothly on the objects, preserving `σ`, with a moment map `μ` induced by a map
`μ'` on the coarse space. If `μ x` is an extreme point of the image of `μ'`, then `G` fixes `x`. -/
theorem mem_fixedPoints_of_mem_extremePoints_isomorphismClasses [IsLieGroupoid I' J C]
    [PreconnectedSpace G]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' C) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : C ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμ' : ∀ x : C, μ' (Quotient.mk _ x) = μ x) {x : C}
    (hx : (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈
      (range fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E)).extremePoints ℝ) :
    x ∈ fixedPoints G C := by
  have := IsLieGroupoid.t2Space_objects (I := I') (J := J) (C := C)
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  let S : Submodule ℝ E := ((InfinitesimalAction.fundamental I G I' C).isotropy x).toSubmodule
  -- The local cone contains the annihilator of the isotropy algebra.
  have hS : S = ⊤ := by
    by_contra hS
    obtain ⟨c, hc, hcS⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hS)
    refine hc (LinearMap.toContinuousLinearMap.map_eq_zero_iff.1
      (eq_zero_of_mem_extremePoints_range_of_map_nhds_eq
        (f := fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E))
        (x := Quotient.mk _ x) (C := localCone I' μ x) ?_ (by rwa [hμ']) fun t ↦
          mem_localCone_of_forall_eq_zero fun ξ hξ ↦ ?_))
    · rw [h.map_nhds_isomorphismClasses_eq_nhdsWithin_vadd_localCone J hσ hG hμ', hμ']
    · exact (congrArg (t * ·) (hcS hξ)).trans (mul_zero t)
  intro g
  obtain ⟨ξ, rfl⟩ := mulInvariantExp_surjective (I := I) (G := G) g
  -- `GroupLieAlgebra I G` is `E` by definition, so `ξ` is an element of `S`.
  have hξ : ξ ∈ (InfinitesimalAction.fundamental I G I' C).isotropy x :=
    (LieSubalgebra.mem_toSubmodule _).1 (hS.ge (Submodule.mem_top (x := (ξ : E))))
  have := Lie.mem_isotropy_fundamental_iff.1 hξ 1
  rwa [one_smul] at this

section Connected

variable [PreconnectedSpace (Quotient (isIsomorphicSetoid C))]

omit [CompactSpace (Quotient (isIsomorphicSetoid C))]
  [PreconnectedSpace (Quotient (isIsomorphicSetoid C))] in
/-- **The weights at a fixed object.** At the class of an object `x` fixed by `G`, the moment image
near `μ x` is the cone of `dim G` weights which are integral on the periods of `G`. -/
private theorem exists_weights_map_nhds_of_mem_fixedPoints [T2Space G]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' C) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : C ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμ' : ∀ x : C, μ' (Quotient.mk _ x) = μ x) (hdim : finrank ℝ E' = 2 * finrank ℝ E)
    {x : C} (hx : x ∈ fixedPoints G C) :
    ∃ α : Fin (finrank ℝ E) → StrongDual ℝ E,
      (∀ ξ : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • ξ) = 1 →
        ∀ k, ∃ z : ℤ, α k ξ = z) ∧
      map (fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E))
          (𝓝 (Quotient.mk _ x)) =
        𝓝[(LinearMap.toContinuousLinearMap (μ' (Quotient.mk _ x)) : StrongDual ℝ E) +ᵥ
          range (weightMomentMap α)]
          (LinearMap.toContinuousLinearMap (μ' (Quotient.mk _ x)) : StrongDual ℝ E) := by
  have := IsLieGroupoid.t2Space_objects (I := I') (J := J) (C := C)
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨n, χ, α, chart, r, -, hint, hxchart, -, -, -, -, -, -, hμchart⟩ :=
    h.exists_weightModelChart hσ hG (mem_fixedPoints.1 hx)
  -- The chart identifies the model `E'` of the objects with `ℂⁿ`, so `n = dim G`.
  obtain rfl : n = finrank ℝ E := by
    have := (chart.isLocalDiffeomorphAt I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n)) ∞ hxchart).finrank_eq (by simp)
    rw [Module.finrank_prod, finrank_euclideanSpace_fin] at this
    omega
  refine ⟨α, fun ξ hξ k ↦ hint k ξ hξ, ?_⟩
  rw [← (IsLieGroupoid.isOpenQuotientMap_isomorphismClassesMk I' J C).map_nhds_eq, map_map]
  simp only [comp_def, hμ']
  exact map_nhds_eq_nhdsWithin_vadd_range_weightMomentMap
    (e := chart.toOpenPartialHomeomorph)
    (f := fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E))
    (ν := (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) (α := α)
    (fun y hy ↦ ContinuousLinearMap.ext fun ξ ↦ by
      rw [add_apply]
      exact hμchart y hy ξ) hxchart

variable {N : Type*} [AddCommGroup N] {i : N →+ E}

/-- **The moment image has a simplicial rational corner at each fixed object.** Let `C` be a proper
étale Lie groupoid with compact preconnected coarse space and a symplectic form `σ` on its objects.
Let a compact commutative Lie group `G` act smoothly on the objects with finite kernel, preserving
`σ`, with a moment map `μ` induced by a map `μ'` on the coarse space, and let
`dim C = 2 dim G`. Let `i : N →+ 𝔤` be an integral lattice such that `exp (2π i(n))` has finite
order for every `n ∈ N`. At the value `v = μ x` of an object `x` fixed by `G` there is a set `s ⊆ N`
of primitive lattice vectors, forming a basis of `𝔤`, such that the image of `μ'` satisfies the
inequalities `⟨v, i(n)⟩ ≤ ⟨y, i(n)⟩` for `n ∈ s`, and is cut out by them near `v`. -/
theorem exists_corner_of_mem_fixedPoints_isomorphismClasses [T2Space G]
    [Finite (toPermHom G C).ker]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' C) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : C ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμ' : ∀ x : C, μ' (Quotient.mk _ x) = μ x) (hdim : finrank ℝ E' = 2 * finrank ℝ E)
    (hi : Toric.IsIntegralLattice i)
    (hint : ∀ n, IsOfFinOrder (mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • i n)))
    {x : C} (hx : x ∈ fixedPoints G C) :
    ∃ s : Set N, (∀ n ∈ s, IsPrimitive n) ∧ LinearIndepOn ℝ i s ∧
      Submodule.span ℝ (i '' s) = ⊤ ∧
      (∀ q, ∀ n ∈ s, μ x (i n) ≤ μ' q (i n)) ∧
      ∀ᶠ y in 𝓝 (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E),
        y ∈ range (fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E)) ↔
          ∀ n ∈ s, μ x (i n) ≤ y (i n) := by
  have := IsLieGroupoid.t2Space_objects (I := I') (J := J) (C := C)
  obtain ⟨α, hα, hmap⟩ := h.exists_weights_map_nhds_of_mem_fixedPoints J hσ hG hμ' hdim hx
  simp only [← hμ']
  -- If the component along `ξ` is constant, then `ξ` lies in the kernel of `ξ ↦ ξ_M`, which is
  -- trivial. Here and below, `GroupLieAlgebra I G` is `E` by definition, and
  -- `LinearMap.toContinuousLinearMap` does not change values.
  have hconst (ξ : E) (hξ : ∀ q, μ' q ξ = μ' (Quotient.mk _ x) ξ) : ξ = 0 := by
    have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
    have hker := ((InfinitesimalAction.fundamental I G I' C).mem_ker_toLinearMap_iff).2
      (h.eq_zero_of_forall_apply_eq hσ.isNondegenerate (Z := ξ) fun y z ↦ by
        rw [← hμ' y, ← hμ' z]
        exact (hξ _).trans (hξ _).symm)
    rw [InfinitesimalAction.ker_toLinearMap_fundamental_eq_bot_of_finite_ker] at hker
    exact (Submodule.mem_bot ℝ).1 hker
  refine hi.exists_corner_of_map_nhds_eq (fun n ↦ ?_) hmap (fun ζ hζ p ↦
    h.isMinOn_of_isLocalMin_isomorphismClasses J hσ hG hμ' hζ (mem_univ p)) hconst
  obtain ⟨m, hm, hmn⟩ := isOfFinOrder_iff_pow_eq_one.1 (hint n)
  refine ⟨m, hm, hα _ ?_⟩
  rw [map_nsmul, smul_comm]
  exact (mulInvariantExp_nsmul _ m).trans hmn

/-- **The vertices of the moment image are the images of the fixed objects.** Let `C` be a proper
étale Lie groupoid with compact preconnected coarse space and a symplectic form `σ` on its objects.
Let a compact connected commutative Lie group `G`, a torus, act smoothly on the objects with finite
kernel, preserving `σ`, with a moment map `μ` induced by a map `μ'` on the coarse space, and let
`dim C = 2 dim G`. Then the extreme points of the image of `μ'` are the values of `μ` at the objects
fixed by `G`. -/
theorem extremePoints_range_isomorphismClasses_eq_image_fixedPoints [PreconnectedSpace G]
    [Finite (toPermHom G C).ker]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' C) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : C ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμ' : ∀ x : C, μ' (Quotient.mk _ x) = μ x) (hdim : finrank ℝ E' = 2 * finrank ℝ E) :
    (range fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E)).extremePoints ℝ =
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) '' fixedPoints G C := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  refine Subset.antisymm (fun v hv ↦ ?_) ?_
  · obtain ⟨q, rfl⟩ := extremePoints_subset hv
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
    simp only [hμ'] at hv ⊢
    exact ⟨x, h.mem_fixedPoints_of_mem_extremePoints_isomorphismClasses J hσ hG hμ' hv, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s, -, -, hspan, hle, -⟩ := h.exists_corner_of_mem_fixedPoints_isomorphismClasses J hσ
    hG hμ' hdim (isIntegralLattice_periodLatticeMap I G) (fun n ↦ by
      rw [(mulInvariantExp_two_pi_smul_eq_one_iff I G _).2 (mem_range_self n)]
      exact IsOfFinOrder.one) hx
  refine Toric.mem_extremePoints_of_span_eq_top ⟨Quotient.mk _ x, by simp only [hμ']⟩ hspan ?_
  rintro _ ⟨p, rfl⟩
  exact hle p

/-- **The moment image of a symplectic toric orbifold is a rational simple polytope**
(Lerman–Tolman). Let `C` be a nonempty proper étale Lie groupoid with compact preconnected coarse
space and a symplectic form `σ` on its objects. Let a compact connected commutative Lie group `G`,
a torus, act smoothly on the objects with finite kernel, preserving `σ`, with a moment map `μ`
induced by a map `μ'` on the coarse space, and let `dim C = 2 dim G`. Let `i : N →+ 𝔤` be an
integral lattice such that `exp (2π i(n))` has finite order for every `n ∈ N`. Then there is a
unique finite set `P` of pairs (inward normal, support constant) whose presentation is rational
simple and cuts out the image of `μ'`. -/
theorem existsUnique_isRationalSimple_facetPolyhedron_eq_range_isomorphismClasses [Nonempty C]
    [T2Space G] [PreconnectedSpace G] [Finite (toPermHom G C).ker]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' C) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : C ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμ' : ∀ x : C, μ' (Quotient.mk _ x) = μ x) (hdim : finrank ℝ E' = 2 * finrank ℝ E)
    (hi : Toric.IsIntegralLattice i)
    (hint : ∀ n, IsOfFinOrder (mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • i n))) :
    ∃! P : Set (N × ℝ), P.Finite ∧
      Toric.IsRationalSimple i (fun j : P ↦ (j : N × ℝ).1) (fun j : P ↦ (j : N × ℝ).2) ∧
      Toric.facetPolyhedron i (fun j : P ↦ (j : N × ℝ).1) (fun j : P ↦ (j : N × ℝ).2) =
        range fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E) := by
  have : Nonempty (Quotient (isIsomorphicSetoid C)) := ‹Nonempty C›.map (Quotient.mk _)
  refine Toric.existsUnique_isRationalSimple_facetPolyhedron_eq hi (range_nonempty _)
    (isCompact_range (h.continuous_toContinuousLinearMap_isomorphismClasses J hμ'))
    (LinearMap.convex_range_toContinuousLinearMap_iff.2
      (h.convex_range_isomorphismClasses J hσ hG hμ'))
    (h.finite_extremePoints_range_isomorphismClasses J hσ hG hμ') fun v hv ↦ ?_
  rw [h.extremePoints_range_isomorphismClasses_eq_image_fixedPoints J hσ hG hμ' hdim] at hv
  obtain ⟨x, hx, rfl⟩ := hv
  obtain ⟨s, hs, hli, hspan, -, hloc⟩ :=
    h.exists_corner_of_mem_fixedPoints_isomorphismClasses J hσ hG hμ' hdim hi hint hx
  exact ⟨s, hs, hli, hspan, hloc⟩

/-- **The moment image of a symplectic toric orbifold is a rational simple polytope for the period
lattice** `{ξ | exp (2π ξ) = 1}` of the torus `G` (`TauCeti.periodLattice`), read in `𝔤` through the
identification of left-invariant derivations with tangent vectors at `1`. -/
theorem existsUnique_isRationalSimple_facetPolyhedron_eq_range_isomorphismClasses_periodLattice
    [Nonempty C] [T2Space G] [PreconnectedSpace G] [Finite (toPermHom G C).ker]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' C) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : C ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμ' : ∀ x : C, μ' (Quotient.mk _ x) = μ x) (hdim : finrank ℝ E' = 2 * finrank ℝ E) :
    ∃! P : Set (periodLattice I G × ℝ), P.Finite ∧
      Toric.IsRationalSimple (periodLatticeMap I G) (fun j : P ↦ (j : periodLattice I G × ℝ).1)
        (fun j : P ↦ (j : periodLattice I G × ℝ).2) ∧
      Toric.facetPolyhedron (periodLatticeMap I G) (fun j : P ↦ (j : periodLattice I G × ℝ).1)
        (fun j : P ↦ (j : periodLattice I G × ℝ).2) =
        range fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E) := by
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  refine h.existsUnique_isRationalSimple_facetPolyhedron_eq_range_isomorphismClasses J hσ hG hμ'
    hdim (isIntegralLattice_periodLatticeMap I G) fun n ↦ ?_
  rw [(mulInvariantExp_two_pi_smul_eq_one_iff I G _).2 (mem_range_self n)]
  exact IsOfFinOrder.one

end Connected

end SmoothTwoForm.IsMomentMap

end TauCeti
