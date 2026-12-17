/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Isotropy
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Slice
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Restrict
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ConvexHull
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Hessian
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Index
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.NormalForm
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Convexity of torus moment maps

Let a compact commutative Lie group `G`, such as a torus, act smoothly on a compact preconnected
symplectic manifold `(M, σ)` without boundary, preserving `σ`, with moment map `μ : M → 𝔤*`. This
file proves the convexity theorem of Atiyah and Guillemin–Sternberg, together with the
connectedness of the fibres of `μ`:

* the image of `μ` is convex (`TauCeti.SmoothTwoForm.IsMomentMap.convex_range`);
* every fibre of `μ` is connected
  (`TauCeti.SmoothTwoForm.IsMomentMap.isPreconnected_preimage_singleton`), and so is the preimage
  of every connected subset of the image
  (`TauCeti.SmoothTwoForm.IsMomentMap.isConnected_preimage`);
* a local minimum of a component `μ^ξ` of `μ` is a global minimum
  (`TauCeti.SmoothTwoForm.IsMomentMap.isMinOn_of_isLocalMin_of_commGroup`);
* if `G` is connected, the image of `μ` is the convex hull of the images of the fixed points
  (`TauCeti.SmoothTwoForm.IsMomentMap.range_eq_convexHull_image_fixedPoints`), a convex polytope
  since these images are finitely many
  (`TauCeti.SmoothTwoForm.IsMomentMap.finite_image_fixedPoints`).

No assumption on the isotropy of the action is made: the action may have points whose isotropy
algebra is neither `0` nor `𝔤`, and it need not be effective. Nor is `M` assumed nonempty: it is
only preconnected, and on the empty manifold every statement holds trivially.

The same holds inside a noncommutative group: if a Lie group `K` acts with moment map `ν : M → 𝔨*`,
and `T` is a compact commutative subgroup of `K` preserving `σ`, with Lie algebra `t ⊆ 𝔨`, then the
restrictions `(ν x)|_t` form a convex subset of `t*`
(`TauCeti.SmoothTwoForm.IsMomentMap.convex_range_domRestrict_of_isCompact`). By the
closed-subgroup theorem `T` is a compact commutative Lie group, and `x ↦ (ν x)|_t` is its moment
map, so this follows from the convexity theorem for `T`.

The global statements follow from the local-to-global principle of Condevaux–Dazord–Molino and
Hilgert–Neeb–Plank (`IsProperMap.convex_range_of_isConvexChart`) once every point of `M` lies in a
convexity chart of `μ` (`TauCeti.SmoothTwoForm.IsMomentMap.exists_isConvexChart`). Such a chart
comes from the local normal form of `μ` near the orbit of a point `x`. The stabilizer `G_x` is a
compact commutative Lie group, by the closed-subgroup theorem, whose Lie algebra is the isotropy
algebra `𝔤_x`. The weight normal form of `G_x` at its fixed point `x`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelChart`) gives symplectic coordinates
`z ∈ ℂⁿ` at `x` in which `μ` restricted to `𝔤_x` is `μ(x) + ½ Σₖ |zₖ|² βₖ`, for the weights
`βₖ ∈ 𝔤_x*` of `G_x`. For a left inverse `P` of the inclusion `ι : 𝔤_x → 𝔤`, this reads

`μ = μ(x) + a + ½ Σ_{βₖ ≠ 0} |zₖ|² (βₖ ∘ P)`, with `a = (μ - μ(x)) ∘ (1 - ι P)`

in the annihilator `𝔤_x⁰` of `𝔤_x`, which meets the span of the weights `βₖ ∘ P` trivially. The
orbit directions `ξ_M(x)` are fixed by `G_x`, since `G` is commutative, so they have no
coordinates of nonzero weight. Hence `dμ_x`, which is onto `𝔤_x⁰`, vanishes on the coordinates
of nonzero weight, and the inverse function theorem completes `(a, z_{βₖ ≠ 0})` to a chart of `M`
at `x`. In this chart `μ` is the slice model of
`TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Slice`, whose convexity charts transport to
`M` (`TauCeti.exists_isConvexChart_of_comp_eq_weightMomentMap`). The isotropy algebra `𝔤_x` is the
image of the Lie algebra of `G_x` (`TauCeti.Lie.range_groupLieAlgebraMap_subtype_stabilizer`).

The same chart computes the germ of the image of `μ` at `μ(x)`, the local cone of Hilgert, Neeb
and Plank (`TauCeti.SmoothTwoForm.IsMomentMap.map_nhds_eq_nhdsWithin_vadd_localCone`).
For `ξ ∈ 𝔤_x` the point `x` is a critical point of the component `μ^ξ`, and in the chart
`μ^ξ = μ^ξ(x) + ½ Σₖ |zₖ|² βₖ(ξ)`, so half the Hessian of `μ^ξ` at `x` on a tangent vector `v`
is the value at `ξ` of the weight model at the coordinates of `v`. Hence `μ` maps every
neighbourhood of `x` onto a neighbourhood of `μ(x)` within `μ(x) + C_x`, where the local cone
`C_x` (`TauCeti.localCone`) consists of the covectors `ν` whose values on `𝔤_x` are half the
Hessians at `x` of the components of `μ` on a single tangent vector, `ν(ξ) = ½ Hess_x(μ^ξ)(v, v)`
for every `ξ ∈ 𝔤_x`: those whose restriction to `𝔤_x` lies in the cone spanned by the weights
`βₖ` of `G_x`. Extending the weights to `𝔤` through a left inverse of the inclusion of
`𝔤_x` (`TauCeti.coe_ker_precomp_add_range_weightMomentMap`), `C_x` is the annihilator of `𝔤_x`
plus the cone of the extended weights, which remain the weights of characters of
`G_x` on `𝔤_x` (`TauCeti.SmoothTwoForm.IsMomentMap.exists_localCone_eq_add_range_weightMomentMap`).
The exponential of `G_x` is that of `G` restricted to `𝔤_x`
(`ContMDiffMonoidMorphism.map_mulInvariantExp`).
Through the Hessian formula `Hess_x(μ^ξ)(v, w) = -σ_x(A_ξ v, w)`, the values on `𝔤_x` are those
of the quadratic moment map `v ↦ (ξ ↦ ½ σ_x(v, A_ξ v))` of the linearized isotropy action `A` of
`𝔤_x` on `T_x M`
(`TauCeti.SmoothTwoForm.IsMomentMap.map_nhds_eq_nhdsWithin_vadd_isotropyLinearization`).

The convexity charts of `TauCeti.SmoothTwoForm.IsMomentMap.exists_isConvexChart` need no
compactness of `M`. So the image of `μ` is still convex, and its fibres connected, on a
preconnected noncompact `M` whenever `μ` takes its values in a convex open set `W ⊆ 𝔤*` and is
proper as a map to `W`
(`TauCeti.SmoothTwoForm.IsMomentMap.convex_range_toContinuousLinearMap_of_codRestrict`), by the
local-to-global principle for maps proper into a convex open set
(`IsProperMap.convex_range_of_codRestrict_of_isConvexChart`).

## Main results

All declarations except `TauCeti.localCone` and its membership lemmas are in the namespace
`TauCeti.SmoothTwoForm.IsMomentMap`.

* `exists_weightChart_stabilizer`: the weight chart of the stabilizer at a point, a symplectic chart
  in which the stabilizer acts through characters, the restriction of `μ` to the isotropy algebra
  is the weight model and the derivative of `μ` is onto the annihilator of the isotropy algebra.
* `exists_weightChart_comp_eq_weightMomentMap`: in that chart, the moment map read in the
  continuous dual is smooth, reads as the weight model on the isotropy algebra, and has the
  derivative of the local models of its norm square.
* `exists_isConvexChart`: every point lies in a convexity chart of a moment map of a compact
  commutative Lie group.
* `TauCeti.localCone`: the local cone `C_x` at `x`, described by the Hessians at `x` of the
  components `μ^ξ`, `ξ ∈ 𝔤_x`.
* `map_nhds_eq_nhdsWithin_vadd_localCone`,
  `map_nhds_eq_nhdsWithin_vadd_isotropyLinearization`: at every point `x`, the germ of the image of
  the moment map at `μ(x)` is the local cone `μ(x) + C_x`, described by the Hessians at `x` of the
  components `μ^ξ`, `ξ ∈ 𝔤_x`, or by the linearized isotropy action.
* `exists_localCone_eq_add_range_weightMomentMap`, `TauCeti.mem_localCone_of_forall_eq_zero`:
  `C_x` is the annihilator of `𝔤_x` plus the cone spanned by extensions to `𝔤`
  of the weights of characters of `G_x`; in particular it contains the annihilator.
* `TauCeti.smul_mem_localCone`: `C_x` is closed under multiplication by nonnegative scalars.
* `convex_range`, `isPreconnected_preimage_singleton`: the image of the moment map on a compact
  preconnected manifold is convex and its fibres are connected;
  `convex_range_toContinuousLinearMap` and `isPreconnected_preimage_singleton_toContinuousLinearMap`
  are the same facts read in the continuous dual.
* `image_preimage_of_subset_convexHull`: the moment map sends the preimage of every subset of the
  moment polytope `conv μ(M)` onto it.
* `convex_range_toContinuousLinearMap_of_codRestrict`,
  `isPreconnected_preimage_singleton_toContinuousLinearMap_of_codRestrict`: on a preconnected, not
  necessarily compact, manifold, a moment map that is proper into a convex open subset of `𝔤*` has
  convex image and connected fibres.
* `isConnected_preimage`: the preimage of a connected subset of the image is connected.
* `isMinOn_of_isLocalMin_of_commGroup`: a local minimum of a component `μ^ξ` of the moment map is
  a global minimum.
* `range_eq_convexHull_image_fixedPoints`: for a torus, the image is the convex hull of the images
  of the fixed points.
* `convex_range_domRestrict_of_isCompact`: for a compact commutative subgroup `T` of any Lie group
  `K` acting with a moment map, the restriction of the moment map to the Lie algebra of `T` has
  convex image.

## References

* M. F. Atiyah, *Convexity and commuting Hamiltonians*, Bull. London Math. Soc. 14 (1982), 1–15.
* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping*, Invent. Math. 67
  (1982), 491–513.
* J. Hilgert, K.-H. Neeb and W. Plank, *Symplectic convexity theorems and coadjoint orbits*,
  Compositio Math. 94 (1994), 129–180, Theorem 3.10 (the local-to-global principle) and
  Theorem 4.1 (the local cones of a moment map).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Theorem 27.1.
-/

public section

open Filter Function Set Topology
open scoped Manifold ContDiff Pointwise

namespace TauCeti

section LocalCone

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness ℝ 3) G]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]

/-- **The local cone** at `x` of a map `μ : M → 𝔤*`, for the action of a Lie group `G` on `M`,
translated to the origin: the covectors `ν ∈ 𝔤*` for which some tangent vector `v` at `x`
satisfies `ν(ξ) = ½ Hess_x(μ^ξ)(v, v)` for every `ξ` in the isotropy algebra `𝔤_x`, where `μ^ξ` is
the component `y ↦ μ y ξ` and `Hess_x` is `TauCeti.criticalHessian`. For a torus moment map, `μ`
maps the neighbourhoods of `x` onto the neighbourhoods of `μ(x)` within `μ(x) + localCone I' μ x`
(`TauCeti.SmoothTwoForm.IsMomentMap.map_nhds_eq_nhdsWithin_vadd_localCone`). -/
def localCone (μ : M → Module.Dual ℝ (GroupLieAlgebra I G)) (x : M) : Set (StrongDual ℝ E) :=
  {ν | ∃ v : TangentSpace I' x, ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x,
    ν ξ = criticalHessian I' (fun y ↦ μ y ξ) x v v / 2}

variable {I'}

/-- Membership in the local cone, unfolded. -/
theorem mem_localCone_iff {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {x : M}
    {ν : StrongDual ℝ E} :
    ν ∈ localCone I' μ x ↔ ∃ v : TangentSpace I' x,
      ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x,
        ν ξ = criticalHessian I' (fun y ↦ μ y ξ) x v v / 2 :=
  Iff.rfl

/-- **The local cone contains the annihilator of the isotropy algebra.** A covector `ν ∈ 𝔤*`
vanishing on the isotropy algebra `𝔤_x` lies in the local cone at `x`: its values on `𝔤_x` are
half the Hessians at `x` of the components `μ^ξ` on the zero tangent vector. -/
theorem mem_localCone_of_forall_eq_zero {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {x : M}
    {ν : StrongDual ℝ E}
    (hν : ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x, ν ξ = 0) :
    ν ∈ localCone I' μ x :=
  ⟨0, fun ξ hξ ↦ by simp [hν ξ hξ]⟩

/-- **The local cone is a cone.** A nonnegative multiple `t • ν` of a covector `ν` of the local
cone at `x` lies in the local cone: if the tangent vector `v` gives `ν`, then `√t • v` gives
`t • ν`, the Hessians being quadratic in the tangent vector. -/
theorem smul_mem_localCone {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {x : M}
    {ν : StrongDual ℝ E} (hν : ν ∈ localCone I' μ x) {t : ℝ} (ht : 0 ≤ t) :
    t • ν ∈ localCone I' μ x := by
  obtain ⟨v, hv⟩ := mem_localCone_iff.1 hν
  refine mem_localCone_iff.2 ⟨Real.sqrt t • v, fun ξ hξ ↦ ?_⟩
  have hH : criticalHessian I' (fun y ↦ μ y ξ) x (Real.sqrt t • v) (Real.sqrt t • v) =
      t * criticalHessian I' (fun y ↦ μ y ξ) x v v := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, Real.mul_self_sqrt ht]
  rw [hH, mul_div_assoc, ← hv ξ hξ]
  -- `(t • ν) ξ` is `t * ν ξ` by the definition of the pointwise action; `smul_apply` cannot be
  -- rewritten here because `ξ` lies in `GroupLieAlgebra I G`, a synonym of the domain `E` of `ν`.
  rfl

end LocalCone

namespace SmoothTwoForm.IsMomentMap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] {σ : SmoothTwoForm I' M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section WeightChart

variable {n : ℕ} {K F : Type*} [Monoid K] [MulAction K M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {χ : Fin n → K → Circle} {β : Fin n → StrongDual ℝ F} {exp : F → K}
  {chart : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    M (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞} {x : M}

omit [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ M] in
/-- A chart sending `x` to `0` sends `0` back to `x`. -/
private theorem chart_symm_zero (hx : x ∈ chart.source) (hcx : chart x = 0) :
    chart.symm 0 = x :=
  hcx ▸ chart.left_inv hx

omit [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ M] in
/-- A chart sending `x` to `0` has `0` in its target. -/
private theorem zero_mem_chart_target (hx : x ∈ chart.source) (hcx : chart x = 0) :
    (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ chart.target :=
  hcx ▸ chart.map_source hx

omit [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ M] [FiniteDimensional ℝ E]
  [I.Boundaryless] [LieGroup I ∞ G] in
/-- **Orbit directions in a weight chart.** Let `K` act on `M` fixing the orbit of `x` under `G`
pointwise, for instance the stabilizer of `x` in the commutative group `G`, and let `chart` be a
chart at `x` in which `K` acts by the rotations of characters `χⱼ` with real weights `βⱼ`. Then
the tangent vectors `ξ_M(x)` to the orbit have zero coordinates of nonzero weight. -/
theorem coord_mfderiv_fundamentalVectorField_eq_zero
    (hβ : ∀ k η, χ k (exp η) = Circle.exp (β k η)) (hx : x ∈ chart.source)
    (hequiv : ∀ h : K, ∀ y ∈ chart.source,
      chart (h • y) = weightRotation (fun j ↦ Complex.arg (χ j h)) (chart y))
    (hfix : ∀ (h : K) (g : G), h • g • x = g • x) {k : Fin n} (hk : β k ≠ 0)
    (ξ : GroupLieAlgebra I G) :
    (mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x
        (fundamentalVectorField I' ξ x)).1 k = 0 ∧
      (mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x
        (fundamentalVectorField I' ξ x)).2 k = 0 := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  -- The coordinates `(q_k, p_k)`, a continuous linear map.
  set L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × ℝ :=
    ((EuclideanSpace.proj k).comp (.fst ℝ _ _)).prod ((EuclideanSpace.proj k).comp (.snd ℝ _ _))
  -- Near `1`, the orbit `g • x` stays in the chart, where it is fixed by `K`.
  have hev : (fun g : G ↦ L (chart (g • x))) =ᶠ[𝓝 1] fun _ ↦ 0 := by
    have hc : Continuous fun g : G ↦ g • x := continuous_id.smul continuous_const
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (chart.open_source.mem_nhds (by rwa [one_smul]))] with g hg
    have hz (h : K) : weightRotation (fun j ↦ Complex.arg (χ j h)) (chart (g • x)) =
        chart (g • x) := by
      rw [← hequiv h _ hg, hfix]
    have h0 := (forall_weightRotation_apply_eq_self_iff β _).1 (fun η ↦ by
      simpa only [hβ, weightRotation_arg_circleExp] using hz (exp η)) k hk
    simp [L, h0.1, h0.2]
  have hcomp := mfderiv_comp_apply_of_eq (1 : G) (chart.mdifferentiableAt (by simp) hx)
    ((ContMDiffSMul.contMDiff_smul_const (I := I) (I' := I') (n := ∞) x).mdifferentiableAt
      (by simp)) (one_smul G x) ξ
  have hL := mfderiv_comp_apply (1 : G) L.mdifferentiableAt
    ((chart.mdifferentiableAt (by simp) ((one_smul G x).symm ▸ hx)).comp (1 : G)
      ((ContMDiffSMul.contMDiff_smul_const (I := I) (I' := I') (n := ∞) x).mdifferentiableAt
        (by simp))) ξ
  -- `L ∘ (chart ∘ (· • x))` is `fun g ↦ L (chart (g • x))` by definition of composition. Rewriting
  -- with `Function.comp_def` instead also rewrites the base points of the tangent spaces in the
  -- type of `hL`, after which `hcomp` no longer matches.
  rw [show L ∘ (chart ∘ fun g : G ↦ g • x) = fun g ↦ L (chart (g • x)) from rfl, hev.mfderiv_eq,
    mfderiv_const, L.mfderiv_eq, one_smul] at hL
  rw [ContinuousLinearMap.comp_zero, hcomp] at hL
  rw [fundamentalVectorField_apply]
  exact ⟨congrArg Prod.fst hL.symm, congrArg Prod.snd hL.symm⟩

omit [I'.Boundaryless] [I.Boundaryless] in
/-- The derivative at a point `z` of the target of a chart of the moment map read through the
inverse of the chart, `μ ∘ chart⁻¹`, is `dμ_y ∘ d(chart⁻¹)_z` for `y = chart⁻¹ z`. -/
theorem fderiv_comp_symm_apply_apply_of_mem_target
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hz : z ∈ chart.target) {y : M}
    (hzy : chart.symm z = y) (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (ξ : GroupLieAlgebra I G) :
    fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm) z
        w ξ =
      h.differential y (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) I'
        chart.symm z w) ξ := by
  subst hzy
  have hchain := (mvfderiv_eq_fderiv_apply ((fun y ↦
    (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm) z w).symm.trans
    (((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ z w).trans
      (NormedSpace.fromTangentSpace_apply _ _)).trans (mfderiv_comp_apply_of_eq z
      (h.contMDiff_toContinuousLinearMap.mdifferentiableAt (by simp))
      (chart.symm.mdifferentiableAt (by simp) hz) rfl w))
  exact congr($(hchain.trans (h.mfderiv_toContinuousLinearMap_apply _ _)) ξ)

omit [I'.Boundaryless] [I.Boundaryless] in
/-- The derivative at `0` of the moment map read through the inverse of a chart, `μ ∘ chart⁻¹`,
is `dμ_x ∘ d(chart⁻¹)_0`. -/
theorem fderiv_comp_symm_apply_apply
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hx : x ∈ chart.source)
    (hcx : chart x = 0) (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (ξ : GroupLieAlgebra I G) :
    fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm) 0
        w ξ =
      h.differential x (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) I'
        chart.symm 0 w) ξ :=
  fderiv_comp_symm_apply_apply_of_mem_target h (zero_mem_chart_target hx hcx)
    (chart_symm_zero hx hcx) w ξ

omit [I'.Boundaryless] [I.Boundaryless] in
/-- In a symplectic chart at `x` with `chart x = 0`, the derivative at `0` of the moment map read
through the chart, `μ ∘ chart⁻¹`, is `w ↦ ω₀(w, d chart (ξ_M x))`. -/
theorem fderiv_comp_symm_apply_eq_stdSymplecticForm
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hx : x ∈ chart.source)
    (hcx : chart x = 0)
    (hform : ∀ v w : TangentSpace I' x,
      σ.eval₂ x v w = stdSymplecticForm (mvfderiv I' chart x v) (mvfderiv I' chart x w))
    (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (ξ : GroupLieAlgebra I G) :
    fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm) 0
        w ξ =
      stdSymplecticForm w (mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        chart x (fundamentalVectorField I' ξ x)) := by
  have hu : mvfderiv I' chart x (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      I' chart.symm 0 w) = w := by
    have hs := chart_symm_zero hx hcx
    have h0 := zero_mem_chart_target hx hcx
    subst hs
    exact ((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ _ _).trans
      (NormedSpace.fromTangentSpace_apply _ _)).trans
      (chart.mfderiv_apply_mfderiv_symm_apply (by simp) h0 w)
  refine ((fderiv_comp_symm_apply_apply h hx hcx w ξ).trans
    ((h.differential_apply_eq_eval₂ x _ ξ).trans (hform _ _))).trans ?_
  refine (congrArg (fun u ↦ stdSymplecticForm u _) hu).trans ?_
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, InfinitesimalAction.fundamental_apply,
    NormedSpace.fromTangentSpace_apply]

omit [I'.Boundaryless] [I.Boundaryless] in
/-- The derivative of `μ ∘ chart⁻¹` at `0` vanishes on the vectors whose coordinates of weight
zero vanish: these are `σ`-orthogonal to the orbit directions, which have no coordinates of
nonzero weight. -/
private theorem fderiv_comp_symm_eq_zero
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hβ : ∀ k η, χ k (exp η) = Circle.exp (β k η)) (hx : x ∈ chart.source) (hcx : chart x = 0)
    (hequiv : ∀ h : K, ∀ y ∈ chart.source,
      chart (h • y) = weightRotation (fun j ↦ Complex.arg (χ j h)) (chart y))
    (hfix : ∀ (h : K) (g : G), h • g • x = g • x)
    (hform : ∀ v w : TangentSpace I' x,
      σ.eval₂ x v w = stdSymplecticForm (mvfderiv I' chart x v) (mvfderiv I' chart x w))
    {w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hw : ∀ k, β k = 0 → w.1 k = 0 ∧ w.2 k = 0) :
    fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm) 0
      w = 0 := by
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  rw [fderiv_comp_symm_apply_eq_stdSymplecticForm h hx hcx hform w ξ, zero_apply]
  exact stdSymplecticForm_eq_zero_of_mem_coordSubmodule (s := {k | β k ≠ 0})
    (mem_coordSubmodule.2 fun k hk ↦
      hw k (by simpa using hk))
    (mem_coordSubmodule.2 fun k hk ↦
      coord_mfderiv_fundamentalVectorField_eq_zero (G := G) hβ hx hequiv hfix (by simpa using hk) ξ)

omit [I'.Boundaryless] [I.Boundaryless] in
/-- The derivative of `μ ∘ chart⁻¹` at `0` is onto the covectors vanishing on the isotropy
algebra `𝔤_x`. -/
private theorem exists_fderiv_comp_symm_eq
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hx : x ∈ chart.source) (hcx : chart x = 0) {ν : StrongDual ℝ E}
    (hν : ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x, ν ξ = 0) :
    ∃ w, fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘
      chart.symm) 0 w = ν := by
  obtain ⟨u, hu⟩ : ν.toLinearMap ∈ LinearMap.range (h.differential x) :=
    (h.range_differential (hσ.isNondegenerate.nondegenerate_bilinFormAt x)).symm ▸
      (Submodule.mem_dualAnnihilator _).2 hν
  have hs := chart.mfderiv_symm_apply_mfderiv_apply (by simp) hx u
  rw [hcx] at hs
  have key (ξ : GroupLieAlgebra I G) : h.differential x
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) I' chart.symm 0
        (mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x u)) ξ =
        ν ξ :=
    (congrArg (fun v ↦ h.differential x v ξ) hs).trans congr($hu ξ)
  exact ⟨_, ContinuousLinearMap.ext fun ξ ↦
    (fderiv_comp_symm_apply_apply h hx hcx _ ξ).trans (key ξ)⟩

omit [FiniteDimensional ℝ E'] [IsManifold I' ∞ M] [FiniteDimensional ℝ E] [I.Boundaryless]
  [LieGroup I ∞ G] [MulAction G M] [ContMDiffSMul I I' ∞ G M] in
/-- **The Hessian of an isotropy component in a weight chart.** If `μ ∘ ι = μ(x) ∘ ι + μ_β` in a
chart at `x` with `chart x = 0`, then half the Hessian at `x` of the component `μ^(ι η)` is the
weight model component `μ_β^η`, read through the differential of the chart. -/
private theorem criticalHessian_div_two_eq_weightMomentMap {ι : F →L[ℝ] E} (hx : x ∈ chart.source)
    (hcx : chart x = 0)
    (hμ : ∀ y ∈ chart.source, ∀ η, μ y (ι η) = μ x (ι η) + weightMomentMap β (chart y) η)
    (η : F) (v : TangentSpace I' x) :
    criticalHessian I' (fun y ↦ μ y (ι η)) x v v / 2 =
      weightMomentMap β (mvfderiv I' chart x v) η := by
  have hf (y) (hy : y ∈ chart.source) := hμ y hy η
  have hcrit : x ∈ criticalPoints I' fun y ↦ μ y (ι η) := by
    rw [mem_criticalPoints_iff_weightGenerator_eq_zero hf hx, hcx, map_zero]
  have h := congr($(toQuadraticMap_toBilinForm_criticalHessian_eq_comp_of_weightMomentMap hf hx
    hcrit) v)
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
    QuadraticMap.comp_apply, ContinuousLinearMap.coe_coe,
    hessianQuadraticForm_weightMomentMap_apply] at h
  rw [h, weightMomentMap_apply]
  ring

omit [I.Boundaryless] in
/-- **The local cone in a weight chart.** Let `ι : 𝔥 → 𝔤` have image the isotropy algebra `𝔤_x`,
and let `μ ∘ ι = μ(x) ∘ ι + μ_β` in a chart at `x` with `chart x = 0`. Then the local cone at `x`
consists of the covectors `ν` with `ν ∘ ι` in the cone of the weights `βₖ`. -/
private theorem localCone_eq_of_weightChart {ι : F →L[ℝ] E}
    (hiso : ∀ ξ, ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x ↔ ∃ η, ι η = ξ)
    (hx : x ∈ chart.source) (hcx : chart x = 0)
    (hμ : ∀ y ∈ chart.source, ∀ η, μ y (ι η) = μ x (ι η) + weightMomentMap β (chart y) η) :
    localCone I' μ x = {ν | ν.comp ι ∈ range (weightMomentMap β)} := by
  -- The values of `μ_β` are the halved Hessians, read through the differential of the chart, which
  -- is bijective.
  ext ν
  rw [mem_localCone_iff]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨mvfderiv I' chart x v, ContinuousLinearMap.ext fun η ↦ ?_⟩
    rw [← criticalHessian_div_two_eq_weightMomentMap hx hcx hμ, ContinuousLinearMap.comp_apply,
      hv _ ((hiso _).2 ⟨η, rfl⟩)]
  · rintro ⟨z, hz⟩
    obtain ⟨v, rfl⟩ := (chart.bijective_mvfderiv (by simp) hx).2 z
    refine ⟨v, fun ξ hξ ↦ ?_⟩
    obtain ⟨η, rfl⟩ := (hiso ξ).1 hξ
    rw [criticalHessian_div_two_eq_weightMomentMap hx hcx hμ, hz, ContinuousLinearMap.comp_apply]

omit [I.Boundaryless] in
/-- **Convexity charts and the local cone from a weight chart.** Let `ι : 𝔥 → 𝔤` be injective with
image the isotropy algebra `𝔤_x`, and let `chart` be a chart at `x`, sending `x` to `0`, in which
`μ ∘ ι = μ(x) ∘ ι + μ_β` for weights `βⱼ ∈ 𝔥*`, and such that the derivative at `0` of
`μ ∘ chart⁻¹` is onto the covectors vanishing on `𝔤_x` and vanishes on the vectors whose
coordinates of weight zero vanish. Then `x` lies in a convexity chart of `μ`, and `μ` maps the
neighbourhood filter of `x` onto that of `μ(x)` within `μ(x)` plus the local cone at `x`. The local
cone consists of the covectors vanishing on `𝔤_x` plus the cone of the covectors
`βⱼ ∘ r ∈ 𝔤*`, for a left inverse `r` of `ι`; these extend the weights `βⱼ`. -/
private theorem exists_isConvexChart_and_map_nhds_eq_of_weightChart
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    {ι : F →L[ℝ] E} (hι : Injective ι)
    (hiso : ∀ ξ, ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x ↔ ∃ η, ι η = ξ)
    (hx : x ∈ chart.source) (hcx : chart x = 0)
    (hsurj : ∀ ν : StrongDual ℝ E, (∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x,
      ν ξ = 0) → ∃ w, fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
        StrongDual ℝ E)) ∘ chart.symm) 0 w = ν)
    (hvan : ∀ w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      (∀ k, β k = 0 → w.1 k = 0 ∧ w.2 k = 0) →
      fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘
        chart.symm) 0 w = 0)
    (hμ : ∀ y ∈ chart.source, ∀ η, μ y (ι η) = μ x (ι η) + weightMomentMap β (chart y) η) :
    (∃ U, x ∈ U ∧
      IsConvexChart (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) U) ∧
    map (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) (𝓝 x) =
      𝓝[(LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) +ᵥ localCone I' μ x]
        (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∧
    ∃ β' : Fin n → StrongDual ℝ E, (∀ k η, β' k (ι η) = β k η) ∧ localCone I' μ x =
      {ν | ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x, ν ξ = 0} +
        range (weightMomentMap β') := by
  have h0 := zero_mem_chart_target hx hcx
  -- `μ ∘ chart⁻¹` is smooth at `0`.
  have hcd : ContDiffAt ℝ ∞
      ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm) 0 :=
    contMDiffAt_iff_contDiffAt.1 ((h.contMDiff_toContinuousLinearMap (chart.symm 0)).comp 0
      ((chart.symm.contMDiffOn_toFun 0 h0).contMDiffAt (chart.open_target.mem_nhds h0)))
  have hf (y) (hy : y ∈ chart.toOpenPartialHomeomorph.source) :
      ((LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) -
        (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)).comp ι =
        weightMomentMap β (chart.toOpenPartialHomeomorph y) := by
    ext η
    exact sub_eq_iff_eq_add'.2 (hμ y hy η)
  have hrange (ν : StrongDual ℝ E) (hν : ν.comp ι = 0) :=
    hsurj ν fun ξ hξ ↦ by
      obtain ⟨η, rfl⟩ := (hiso ξ).1 hξ
      exact congr($hν η)
  -- A left inverse `r` of `ι`.
  obtain ⟨r₀, hr₀⟩ := ι.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hι)
  have hr : LeftInverse (LinearMap.toContinuousLinearMap r₀) ι := fun η ↦ congr($hr₀ η)
  rw [localCone_eq_of_weightChart hiso hx hcx hμ]
  refine ⟨exists_isConvexChart_of_comp_eq_weightMomentMap (ψ := chart.toOpenPartialHomeomorph)
    hx hcx hι hf (hcd.hasStrictFDerivAt_fderiv (by simp)) hrange hvan,
    map_nhds_eq_nhdsWithin_of_comp_eq_weightMomentMap (ψ := chart.toOpenPartialHomeomorph)
      hx hcx hι hf (hcd.hasStrictFDerivAt_fderiv (by simp)) hrange hvan,
    fun k ↦ (β k).comp (LinearMap.toContinuousLinearMap r₀), fun k η ↦ congr(β k $(hr η)), ?_⟩
  rw [← coe_ker_precomp_add_range_weightMomentMap hr]
  congr 1
  -- The covectors vanishing on the image of `ι` are those vanishing on `𝔤_x`.
  ext a
  have ha : a ∈ (ContinuousLinearMap.precomp ℝ ι : StrongDual ℝ E →L[ℝ] StrongDual ℝ F).ker ↔
      a.comp ι = 0 := by
    simp
  rw [SetLike.mem_coe, ha, mem_ofPred_eq]
  refine ⟨fun ha ξ hξ ↦ ?_, fun ha ↦ ContinuousLinearMap.ext fun η ↦ ha _ ((hiso _).2 ⟨η, rfl⟩)⟩
  obtain ⟨η, rfl⟩ := (hiso ξ).1 hξ
  exact congr($ha η)

end WeightChart

/-! ### Convexity charts and local cones at every point -/

section Stabilizer

variable [CompactSpace G] [T2Space M]

/-- **The weight chart of the stabilizer.** Let a compact commutative Lie group `G` act smoothly on
a finite-dimensional symplectic manifold `(M, σ)` without boundary, preserving `σ`, with moment
map `μ`, and let `x ∈ M`, with stabilizer `G_x` and isotropy algebra `𝔤_x`. Then there are
continuous characters `χₖ : G_x → S¹` with weights `βₖ ∈ 𝔤_x*`, `χₖ (exp ξ) = e^{i βₖ(ξ)}` for
`ξ ∈ 𝔤_x`, and a chart of `M` at `x` with values in `ℂⁿ = ℝⁿ × ℝⁿ`, sending `x` to `0`, such that:

* its source is `G_x`-invariant and `g ∈ G_x` acts in it by the rotation `zₖ ↦ χₖ(g) zₖ`;
* it pulls the standard symplectic form back to `σ`;
* `μ = μ(x) + μ_β` on `𝔤_x`, over the source of the chart, where `μ_β` is the weight model moment
  map;
* the derivative at `0` of `μ ∘ chart⁻¹`, read in the continuous dual `𝔤*`, is onto the covectors
  vanishing on `𝔤_x`;
* this derivative vanishes on the vectors whose coordinates of weight zero vanish.

Here `𝔤_x` is given as a subspace `F` of the model space of `𝔤`, the image of the Lie algebra of
`G_x`. By the first three properties the chart is a weight chart of `G_x` at its fixed point `x`:
symplectic coordinates in which `G_x` acts through the characters `χₖ`, as in the weight normal
form `TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelChart`. The other properties of that
normal form, such as the image of the chart being a ball, are not recorded here. -/
theorem exists_weightChart_stabilizer [T2Space G]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) (x : M) :
    ∃ (n : ℕ) (F : Submodule ℝ E) (β : Fin n → StrongDual ℝ F)
      (χ : Fin n → MulAction.stabilizer G x →ₜ* Circle)
      (chart : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        M (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞),
      (∀ ξ, ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x ↔ ξ ∈ F) ∧
      (∀ k (g : MulAction.stabilizer G x) (η : F),
        (g : G) = mulInvariantExp (I := I) (η : E) → χ k g = Circle.exp (β k η)) ∧
      x ∈ chart.source ∧ chart x = 0 ∧
      (∀ g : MulAction.stabilizer G x, ∀ y ∈ chart.source, (g : G) • y ∈ chart.source ∧
        chart ((g : G) • y) = weightRotation (fun k ↦ Complex.arg (χ k g)) (chart y)) ∧
      (∀ y ∈ chart.source, ∀ v w : TangentSpace I' y,
        σ.eval₂ y v w = stdSymplecticForm (mvfderiv I' chart y v) (mvfderiv I' chart y w)) ∧
      (∀ y ∈ chart.source, ∀ η : F,
        μ y (η : E) = μ x (η : E) + weightMomentMap β (chart y) η) ∧
      (∀ ν : StrongDual ℝ E, (∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x,
        ν ξ = 0) → ∃ w, fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
          StrongDual ℝ E)) ∘ chart.symm) 0 w = ν) ∧
      ∀ w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        (∀ k, β k = 0 → w.1 k = 0 ∧ w.2 k = 0) →
        fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘
          chart.symm) 0 w = 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have hH : IsClosed (MulAction.stabilizer G x : Set G) :=
    isClosed_stabilizer (continuous_id.smul continuous_const)
  -- The stabilizer `G_x` is a compact commutative Lie group fixing `x`.
  set H := (Lie.lieSubalgebraOfSubgroup (I := I) (MulAction.stabilizer G x)).toSubmodule
  set d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hH
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have : ContMDiffSMul 𝓘(ℝ, H) I' ∞ (MulAction.stabilizer G x) M := d.contMDiffSMul
  have : CompactSpace (MulAction.stabilizer G x) := isCompact_iff_compactSpace.mp hH.isCompact
  have hφ : MDifferentiableAt 𝓘(ℝ, H) I (MulAction.stabilizer G x).subtype 1 :=
    (d.contMDiff_subtypeVal 1).mdifferentiableAt (by simp)
  obtain ⟨n, χ, β, chart, r, hβ, -, hxc, hcx, -, -, hequiv, hform, -, hμc⟩ :=
    (h.comp_monoidHom _ hφ fun _ _ ↦ rfl).exists_weightModelChart hσ (fun g ↦ hG g)
      fun g ↦ g.property
  -- The differential `dι : Lie(G_x) → 𝔤` of the inclusion is injective, onto `𝔤_x`.
  set L := (MulAction.stabilizer G x).subtype.groupLieAlgebraMap 𝓘(ℝ, H) I
  have hL : Injective L := d.injective_groupLieAlgebraMap_subtype
  have hrange : L.range = ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule :=
    Lie.range_groupLieAlgebraMap_subtype_stabilizer d
  -- `dι`, read on the model spaces, and its image `F`, onto which it is a linear equivalence `e`.
  let ι : H →ₗ[ℝ] E :=
    { toFun := fun η ↦ L η
      map_add' := L.map_add
      map_smul' := L.map_smul }
  set F := LinearMap.range ι
  set e := LinearEquiv.ofInjective ι hL
  set es : F →L[ℝ] H := LinearMap.toContinuousLinearMap e.symm.toLinearMap
  have hes (η : F) : ι (es η) = η := congrArg Subtype.val (e.apply_symm_apply η)
  -- The weights, read on the model space `H` of the Lie algebra of `G_x`.
  let β' : Fin n → StrongDual ℝ H := β
  have hfix (g : MulAction.stabilizer G x) (g' : G) : g • g' • x = g' • x :=
    MulAction.le_stabilizer_smul_right g' x g.property
  refine ⟨n, F, fun k ↦ (β' k).comp es, χ, chart, fun ξ ↦ ?_, fun k g η hg ↦ ?_, hxc, hcx,
    hequiv, hform, fun y hy η ↦ ?_, fun ν hν ↦ exists_fderiv_comp_symm_eq h hσ hxc hcx hν,
    fun w hw ↦ fderiv_comp_symm_eq_zero (F := H) h hβ hxc hcx (fun g y hy ↦ (hequiv g y hy).2)
      hfix (hform x hxc) fun k hk ↦ hw k ?_⟩
  · rw [← LieSubalgebra.mem_toSubmodule, ← hrange, LinearMap.mem_range]
    exact Iff.rfl
  · -- The inclusion `G_x → G` intertwines the exponentials, so `g` is the exponential in `G_x`.
    have hexp := d.subtypeVal.map_mulInvariantExp (es η)
    simp only [Lie.EmbeddedLieSubgroupData.toMonoidHom_subtypeVal,
      Lie.EmbeddedLieSubgroupData.subtypeVal_apply] at hexp
    rw [← hes η] at hg
    obtain rfl : g = mulInvariantExp (I := 𝓘(ℝ, H)) (es η) := Subtype.ext (hg.trans hexp.symm)
    exact hβ k (es η)
  · have h : μ y (ι (es η)) = μ x (ι (es η)) + weightMomentMap β (chart y) (es η) :=
      hμc y hy (es η)
    rw [hes η] at h
    rw [h]
    simp [weightMomentMap_apply, β']
  · simp only [β', hk, ContinuousLinearMap.zero_comp]

/-- **The moment map read in the weight chart of the stabilizer.** Let a compact commutative Lie
group `G` act smoothly on a finite-dimensional symplectic manifold `(M, σ)` without boundary,
preserving `σ`, with moment map `μ`, and let `x ∈ M`, with isotropy algebra `𝔤_x`, given as a
subspace `F` of the model space of `𝔤`. Then there are weights `βₖ ∈ F*` and a chart of `M` at `x`
with values in `ℂⁿ = ℝⁿ × ℝⁿ`, sending `x` to `0`, in which `g = μ ∘ chart⁻¹`, read in the
continuous dual `𝔤*`, is smooth at `0` and reads on `F` as the weight model near `0`,
`g = g(0) + μ_β`; its derivative at `0` is onto the covectors vanishing on `F` and vanishes on the
vectors whose coordinates of weight zero vanish. These are the hypotheses of the local models of
the norm square of a moment map, such as
`TauCeti.exists_eventuallyEq_norm_sq_comp_of_comp_eq_weightMomentMap`; the chart is the weight
chart `TauCeti.SmoothTwoForm.IsMomentMap.exists_weightChart_stabilizer`. -/
theorem exists_weightChart_comp_eq_weightMomentMap
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) (x : M) :
    ∃ (n : ℕ) (F : Submodule ℝ E) (β : Fin n → StrongDual ℝ F)
      (chart : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        M (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞),
      (∀ ξ, ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x ↔ ξ ∈ F) ∧
      x ∈ chart.source ∧ chart x = 0 ∧
      ContDiffAt ℝ ∞ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘
        chart.symm) 0 ∧
      (∀ᶠ v in 𝓝 0, (((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘
        chart.symm) v - ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘
          chart.symm) 0).comp F.subtypeL = weightMomentMap β v) ∧
      (∀ a : StrongDual ℝ E, a.comp F.subtypeL = 0 → ∃ v, fderiv ℝ
        ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm) 0 v =
          a) ∧
      ∀ v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        (∀ k, β k = 0 → v.1 k = 0 ∧ v.2 k = 0) →
        fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘
          chart.symm) 0 v = 0 := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨n, F, β, -, chart, hiso, -, hx, hcx, -, -, hμ, hrange, hvan⟩ :=
    h.exists_weightChart_stabilizer hσ hG x
  have h0 : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ chart.target :=
    hcx ▸ chart.map_source hx
  have hs0 : chart.symm 0 = x := hcx ▸ chart.left_inv hx
  refine ⟨n, F, β, chart, hiso, hx, hcx, ((contMDiffOn_iff_contDiffOn.1
      (h.contMDiff_toContinuousLinearMap.comp_contMDiffOn chart.symm.contMDiffOn_toFun)).contDiffAt
        (chart.open_target.mem_nhds h0)),
    eventually_of_mem (chart.open_target.mem_nhds h0) fun v hv ↦ ?_,
    fun a ha ↦ hrange a fun ξ hξ ↦ by simpa using congr($ha ⟨ξ, (hiso ξ).1 hξ⟩), hvan⟩
  simp only [comp_apply, hs0]
  refine ContinuousLinearMap.ext fun η ↦ ?_
  have hη := hμ _ (chart.map_target hv) η
  rw [chart.right_inv hv] at hη
  -- Both sides are values of the linear maps `μ y` at `η`.
  exact sub_eq_iff_eq_add'.2 hη

/-- Convexity charts and local cones of a torus moment map at a point `x`, from the weight chart
of the stabilizer `G_x`. -/
private theorem exists_isConvexChart_and_map_nhds_eq [T2Space G]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) (x : M) :
    (∃ U, x ∈ U ∧
      IsConvexChart (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) U) ∧
    map (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) (𝓝 x) =
      𝓝[(LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) +ᵥ localCone I' μ x]
        (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∧
    ∃ (n : ℕ) (χ : Fin n → MulAction.stabilizer G x →ₜ* Circle) (β : Fin n → StrongDual ℝ E)
      (chart : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        M (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞),
      (∀ k (g : MulAction.stabilizer G x),
        ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x,
          (g : G) = mulInvariantExp (I := I) ξ → χ k g = Circle.exp (β k ξ)) ∧
      x ∈ chart.source ∧ chart x = 0 ∧
      (∀ g : MulAction.stabilizer G x, ∀ y ∈ chart.source, (g : G) • y ∈ chart.source ∧
        chart ((g : G) • y) = weightRotation (fun k ↦ Complex.arg (χ k g)) (chart y)) ∧
      (∀ y ∈ chart.source, ∀ v w : TangentSpace I' y,
        σ.eval₂ y v w = stdSymplecticForm (mvfderiv I' chart y v) (mvfderiv I' chart y w)) ∧
      (∀ y ∈ chart.source, ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x,
        μ y ξ = μ x ξ + weightMomentMap β (chart y) ξ) ∧
      localCone I' μ x =
        {ν | ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x, ν ξ = 0} +
          range (weightMomentMap β) := by
  obtain ⟨n, F, β, χ, chart, hiso, hχ, hx, hcx, hequiv, hform, hμ, hrange, hvan⟩ :=
    h.exists_weightChart_stabilizer hσ hG x
  obtain ⟨hU, hmap, β', hβ'ι, hβ'⟩ :=
    h.exists_isConvexChart_and_map_nhds_eq_of_weightChart (ι := F.subtypeL)
      Subtype.val_injective (fun ξ ↦ (hiso ξ).trans
        ⟨fun hξ ↦ ⟨⟨ξ, hξ⟩, rfl⟩, by rintro ⟨η, rfl⟩; exact η.property⟩) hx hcx hrange hvan hμ
  refine ⟨hU, hmap, n, χ, β', chart, fun k g ξ hξ hg ↦ ?_, hx, hcx, hequiv, hform,
    fun y hy ξ hξ ↦ ?_, hβ'⟩
  · have hξF := (hiso ξ).1 hξ
    exact (hχ k g ⟨ξ, hξF⟩ hg).trans congr(Circle.exp $((hβ'ι k ⟨ξ, hξF⟩).symm))
  · -- On `𝔤_x` the `β'ₖ` are the weights `βₖ` of the chart.
    refine (hμ y hy ⟨ξ, (hiso ξ).1 hξ⟩).trans (congrArg _ ?_)
    rw [weightMomentMap_apply β' _ ξ]
    simp [← hβ'ι]

/-- **Convexity charts of a torus moment map.** Let a compact commutative Lie group `G` act
smoothly on a finite-dimensional symplectic manifold `(M, σ)` without boundary, preserving `σ`,
with moment map `μ`. Then every point `x` of `M`, whatever its isotropy, lies in a convexity chart
of `μ`, read in the continuous dual `𝔤*`. -/
theorem exists_isConvexChart (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) (x : M) :
    ∃ U, x ∈ U ∧
      IsConvexChart (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) U :=
  have : T2Space G := I.t2Space_of_lieGroup ∞
  (h.exists_isConvexChart_and_map_nhds_eq hσ hG x).1

/-- **The local cone of a torus moment map.** Let a compact commutative Lie group `G` act smoothly
on a finite-dimensional symplectic manifold `(M, σ)` without boundary, preserving `σ`, with moment
map `μ`, and let `x ∈ M`, with isotropy algebra `𝔤_x`. For `ξ ∈ 𝔤_x` the point `x` is a critical
point of the component `μ^ξ`. Let `C_x = TauCeti.localCone I' μ x` be the set of covectors
`ν ∈ 𝔤*` for which some tangent vector `v` at `x` satisfies `ν(ξ) = ½ Hess_x(μ^ξ)(v, v)` for every
`ξ ∈ 𝔤_x`. Then `μ`, read in the continuous dual `𝔤*`, maps the neighbourhood filter of `x` onto
the neighbourhood filter of `μ(x)` within the local cone `μ(x) + C_x`: near `x` the image of `μ`
lies in `μ(x) + C_x`, and `μ` maps every neighbourhood of `x` onto a neighbourhood of `μ(x)` in
`μ(x) + C_x`.

The set `C_x` contains every covector vanishing on `𝔤_x` (`TauCeti.mem_localCone_of_forall_eq_zero`)
and is the annihilator of `𝔤_x` plus the cone of the extended weights of `G_x`
(`exists_localCone_eq_add_range_weightMomentMap`), so `μ(x) + C_x` is the local cone of Hilgert,
Neeb and Plank. -/
theorem map_nhds_eq_nhdsWithin_vadd_localCone
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) (x : M) :
    map (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) (𝓝 x) =
      𝓝[(LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) +ᵥ localCone I' μ x]
        (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) :=
  have : T2Space G := I.t2Space_of_lieGroup ∞
  (h.exists_isConvexChart_and_map_nhds_eq hσ hG x).2.1

/-- **The local cone of a torus moment map, as an annihilator plus the cone of the weights.** Let a
compact commutative Lie group `G` act smoothly on a finite-dimensional symplectic manifold `(M, σ)`
without boundary, preserving `σ`, with moment map `μ`, and let `x ∈ M`, with stabilizer `G_x` and
isotropy algebra `𝔤_x`. Then there are continuous characters `χₖ : G_x → S¹` and covectors
`βₖ ∈ 𝔤*` extending their weights, `χₖ (exp ξ) = e^{i βₖ(ξ)}` for `ξ ∈ 𝔤_x`, such that the local
cone `C_x = TauCeti.localCone I' μ x` of `map_nhds_eq_nhdsWithin_vadd_localCone` is the annihilator
of `𝔤_x` plus the cone spanned by the `βₖ`: the image of the weight model moment map
`μ_β`. This is the description `𝔤_x^⊥ + cone{βₖ}` of the local cone of Hilgert, Neeb and Plank.
In particular `βₖ(ξ) ∈ ℤ` whenever `ξ ∈ 𝔤_x` and `exp (2π ξ) = 1`.

The `χₖ` are the characters of `G_x` in a weight chart at `x`, and the `βₖ` extend its weights to
`𝔤`: there is a chart of `M` at `x` with values in `ℂⁿ = ℝⁿ × ℝⁿ`, sending `x` to `0`, whose source
is `G_x`-invariant, in which `g ∈ G_x` acts by the rotation `zₖ ↦ χₖ(g) zₖ`, which pulls the
standard symplectic form back to `σ`, and over whose source `μ = μ(x) + μ_β` on `𝔤_x`. -/
theorem exists_localCone_eq_add_range_weightMomentMap [T2Space G]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) (x : M) :
    ∃ (n : ℕ) (χ : Fin n → MulAction.stabilizer G x →ₜ* Circle) (β : Fin n → StrongDual ℝ E)
      (chart : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        M (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞),
      (∀ k (g : MulAction.stabilizer G x),
        ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x,
          (g : G) = mulInvariantExp (I := I) ξ → χ k g = Circle.exp (β k ξ)) ∧
      x ∈ chart.source ∧ chart x = 0 ∧
      (∀ g : MulAction.stabilizer G x, ∀ y ∈ chart.source, (g : G) • y ∈ chart.source ∧
        chart ((g : G) • y) = weightRotation (fun k ↦ Complex.arg (χ k g)) (chart y)) ∧
      (∀ y ∈ chart.source, ∀ v w : TangentSpace I' y,
        σ.eval₂ y v w = stdSymplecticForm (mvfderiv I' chart y v) (mvfderiv I' chart y w)) ∧
      (∀ y ∈ chart.source, ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x,
        μ y ξ = μ x ξ + weightMomentMap β (chart y) ξ) ∧
      localCone I' μ x =
        {ν | ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x, ν ξ = 0} +
          range (weightMomentMap β) :=
  (h.exists_isConvexChart_and_map_nhds_eq hσ hG x).2.2

/-- **The local cone of a torus moment map, through the linearized isotropy action.** Let a compact
commutative Lie group `G` act smoothly on a finite-dimensional symplectic manifold `(M, σ)` without
boundary, preserving `σ`, with moment map `μ`, and let `x ∈ M`. For `ξ` in the isotropy algebra
`𝔤_x`, let `A_ξ` be the linearized isotropy action on `T_x M`
(`TauCeti.isotropyLinearization`). Then `μ` maps the neighbourhood filter of `x` onto the
neighbourhood filter of `μ(x)` within `μ(x)` plus the covectors `ν` for which some tangent vector
`v` satisfies `ν(ξ) = ½ σ_x(v, A_ξ v)` for every `ξ ∈ 𝔤_x`: the values on `𝔤_x` are those of the
quadratic moment map of the linear symplectic action of `𝔤_x` on `T_x M`. -/
theorem map_nhds_eq_nhdsWithin_vadd_isotropyLinearization
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) (x : M) :
    map (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) (𝓝 x) =
      𝓝[(LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) +ᵥ
        {ν : StrongDual ℝ E | ∃ v : TangentSpace I' x,
          ∀ ξ : (InfinitesimalAction.fundamental I G I' M).isotropy x,
            ν (ξ : GroupLieAlgebra I G) =
              SmoothBundleForm.eval₂ σ x v (isotropyLinearization I' x ξ v) / 2}]
        (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have key (ξ : (InfinitesimalAction.fundamental I G I' M).isotropy x) (v : TangentSpace I' x) :
      SmoothBundleForm.eval₂ σ x v (isotropyLinearization I' x ξ v) =
        criticalHessian I' (fun y ↦ μ y ξ) x v v := by
    rw [h.criticalHessian_apply_eq_eval₂_isotropyLinearization hσ.isNondegenerate]
    exact SmoothBundleForm.eval₂_swap ..
  simp_rw [key, Subtype.forall]
  exact h.map_nhds_eq_nhdsWithin_vadd_localCone hσ hG x

end Stabilizer

/-! ### Convexity of the image and connectedness of the fibres -/

section Global

variable [CompactSpace G] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- **Convexity of torus moment maps, in the continuous dual.** Let a compact commutative Lie group
`G` act smoothly on a compact preconnected symplectic manifold `(M, σ)` without boundary,
preserving `σ`, with moment map `μ`. Then the image of `μ`, read in the continuous dual `𝔤*`, is
convex. -/
theorem convex_range_toContinuousLinearMap
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    Convex ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) :=
  h.contMDiff_toContinuousLinearMap.continuous.isProperMap
    |>.convex_range_of_isConvexChart (h.exists_isConvexChart hσ hG)

/-- **Torus moment maps are onto subsets of the moment polytope.** Let a compact commutative Lie
group `G` act smoothly on a compact preconnected symplectic manifold `(M, σ)` without boundary,
preserving `σ`, with moment map `μ`. Then `μ`, read in the continuous dual `𝔤*`, maps the preimage
of every subset `F` of the moment polytope `conv μ(M)` onto `F`, since the image of `μ` is convex
and so is all of `conv μ(M)`. -/
theorem image_preimage_of_subset_convexHull
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) {F : Set (StrongDual ℝ E)}
    (hF : F ⊆
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E))) :
    (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ''
        ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' F) = F :=
  image_preimage_eq_of_subset <|
    hF.trans (h.convex_range_toContinuousLinearMap hσ hG).convexHull_eq.subset

/-- **Convexity of torus moment maps.** Let a compact commutative Lie group `G` act smoothly on a
compact preconnected symplectic manifold `(M, σ)` without boundary, preserving `σ`, with moment
map `μ`. Then the image of `μ` is convex. -/
theorem convex_range (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    Convex ℝ (range μ) := by
  have hc := h.convex_range_toContinuousLinearMap hσ hG
  -- Transport back along the linear equivalence `𝔤^* ≃ 𝔤*` of algebraic and continuous duals,
  -- stated for families of functionals on the model space `E` of `𝔤`.
  have key : ∀ ν : M → Module.Dual ℝ E,
      Convex ℝ (range fun x ↦ (LinearMap.toContinuousLinearMap (ν x) : StrongDual ℝ E)) →
        Convex ℝ (range ν) := fun ν hν ↦ by
    simpa [← range_comp, Function.comp_def] using hν.linear_image
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).symm.toLinearMap
  exact key μ hc

/-- **Connectedness of the fibres of torus moment maps, in the continuous dual.** Let a compact
commutative Lie group `G` act smoothly on a compact preconnected symplectic manifold `(M, σ)`
without boundary, preserving `σ`, with moment map `μ`. Then every fibre of `μ`, read in the
continuous dual `𝔤*`, is preconnected. -/
theorem isPreconnected_preimage_singleton_toContinuousLinearMap
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (ν : StrongDual ℝ E) :
    IsPreconnected
      ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' {ν}) :=
  h.contMDiff_toContinuousLinearMap.continuous.isProperMap
    |>.isPreconnected_preimage_singleton_of_isConvexChart (h.exists_isConvexChart hσ hG) ν

/-- **Connectedness of the fibres of torus moment maps.** Let a compact commutative Lie group `G`
act smoothly on a compact preconnected symplectic manifold `(M, σ)` without boundary, preserving
`σ`, with moment map `μ`. Then every fibre of `μ` is preconnected, so connected when nonempty. -/
theorem isPreconnected_preimage_singleton
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
    IsPreconnected (μ ⁻¹' {ν}) := by
  convert h.isPreconnected_preimage_singleton_toContinuousLinearMap hσ hG
    (LinearMap.toContinuousLinearMap ν) using 1
  ext x
  exact (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).injective.eq_iff.symm

/-- **Connectedness of the preimages of connected sets.** Let a compact commutative Lie group `G`
act smoothly on a compact preconnected symplectic manifold `(M, σ)` without boundary, preserving
`σ`, with moment map `μ`. If a connected set `s ⊆ 𝔤*`, closed or not, lies in the image of `μ`,
read in the continuous dual `𝔤*`, then its preimage is connected: `μ` is a closed map, so its
restriction `μ⁻¹(s) → s` is a quotient map, with the connected fibres of `μ`. -/
theorem isConnected_preimage
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {s : Set (StrongDual ℝ E)} (hs : IsConnected s)
    (hsμ : s ⊆ range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) :
    IsConnected ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' s) := by
  have hf := h.contMDiff_toContinuousLinearMap.continuous
  exact hf.isClosedMap.isConnected_preimage hf
    (fun y _ ↦ h.isPreconnected_preimage_singleton_toContinuousLinearMap hσ hG y) hs hsμ

/-- **Local minima of the components of a torus moment map are global.** Let a compact commutative
Lie group `G` act smoothly on a compact preconnected symplectic manifold `(M, σ)` without
boundary, preserving `σ`, with moment map `μ`. If a component `μ^ξ` has a local minimum at `p`,
then it attains its minimum at `p`. No Morse or genericity condition on `ξ` is needed: the
convexity charts of `μ` are convexity charts of `μ^ξ`. -/
theorem isMinOn_of_isLocalMin_of_commGroup
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {ξ : E} {p : M} (hp : IsLocalMin (fun y ↦ μ y ξ) p) :
    IsMinOn (fun y ↦ μ y ξ) univ p := by
  set f : M → StrongDual ℝ E := fun x ↦ LinearMap.toContinuousLinearMap (μ x)
  set ℓ : StrongDual ℝ E →ₗ[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ ξ).toLinearMap
  -- `μ^ξ` is `ℓ ∘ f`: `LinearMap.toContinuousLinearMap` does not change values.
  have hcomp : (fun y ↦ μ y ξ) = ℓ ∘ f := rfl
  rw [hcomp] at hp ⊢
  refine IsProperMap.isMinOn_of_isLocalMin_of_isConvexChart
    (ℓ.continuous_of_finiteDimensional.comp
      h.contMDiff_toContinuousLinearMap.continuous).isProperMap (fun x ↦ ?_) hp
  obtain ⟨U, hxU, hU⟩ := h.exists_isConvexChart hσ hG x
  exact ⟨U, hxU, hU.linearMap_comp ℓ⟩

/-- **The Atiyah–Guillemin–Sternberg convexity theorem.** Let a compact connected commutative Lie
group `G`, a torus, act smoothly on a compact preconnected symplectic manifold `(M, σ)` without
boundary, preserving `σ`, with moment map `μ`. Then the image of `μ` is the convex hull of the
images of the fixed points, `μ(M) = conv μ(M^G)`. -/
theorem range_eq_convexHull_image_fixedPoints [PreconnectedSpace G]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    range μ = convexHull ℝ (μ '' MulAction.fixedPoints G M) := by
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact (h.range_subset_convexHull_image_fixedPoints hσ.isNondegenerate).antisymm
    (convexHull_min (image_subset_range μ _) (h.convex_range hσ hG))

end Global

/-! ### Moment maps proper into a convex open set -/

section ProperGlobal

variable [CompactSpace G] [T2Space M] [PreconnectedSpace M] {W : Set (StrongDual ℝ E)}

/-- **Convexity of torus moment maps proper into a convex open set.** Let a compact commutative Lie
group `G` act smoothly on a preconnected symplectic manifold `(M, σ)` without boundary, not
necessarily compact, preserving `σ`, with moment map `μ`. If `μ`, read in the continuous dual `𝔤*`,
takes values in a convex open set `W` and is proper as a map to `W`, then its image is convex. -/
theorem convex_range_toContinuousLinearMap_of_codRestrict
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hW : IsOpen W) (hWc : Convex ℝ W)
    {hμW : ∀ y, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ∈ W}
    (hμ : IsProperMap (W.codRestrict
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) hμW)) :
    Convex ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) :=
  hμ.convex_range_of_codRestrict_of_isConvexChart hW hWc (h.exists_isConvexChart hσ hG)

/-- **Connectedness of the fibres of torus moment maps proper into a convex open set.** Let a
compact commutative Lie group `G` act smoothly on a preconnected symplectic manifold `(M, σ)`
without boundary, not necessarily compact, preserving `σ`, with moment map `μ`. If `μ`, read in the
continuous dual `𝔤*`, takes values in a convex open set `W` and is proper as a map to `W`, then
every fibre of `μ` is preconnected, so connected when nonempty. -/
theorem isPreconnected_preimage_singleton_toContinuousLinearMap_of_codRestrict
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hW : IsOpen W) (hWc : Convex ℝ W)
    {hμW : ∀ y, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ∈ W}
    (hμ : IsProperMap (W.codRestrict
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) hμW))
    (ν : StrongDual ℝ E) :
    IsPreconnected
      ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' {ν}) :=
  hμ.isPreconnected_preimage_singleton_of_codRestrict_of_isConvexChart hW hWc
    (h.exists_isConvexChart hσ hG) ν

end ProperGlobal

/-! ### Restriction to a compact commutative subgroup -/

section Subgroup

open scoped IsMulCommutative

variable {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K] [LieGroup I ∞ K]
  [T2Space K] [MulAction K M] [ContMDiffSMul I I' ∞ K M] [T2Space M] [CompactSpace M]
  [PreconnectedSpace M]
  {ν : M → Module.Dual ℝ (GroupLieAlgebra I K)}

/-- **Convexity for a compact commutative subgroup.** Let a Lie group `K`, commutative or not, act
smoothly on a compact preconnected symplectic manifold `(M, σ)` without boundary, with moment map
`ν`. Let `T` be a compact commutative subgroup of `K`, for instance a torus, whose elements preserve
`σ`, and let `t ⊆ 𝔨` be its Lie algebra. Then the restrictions `(ν x)|_t` of the values of `ν` form
a convex subset of `t*`: the moment map `x ↦ (ν x)|_t` of the action of `T` has convex image. -/
theorem convex_range_domRestrict_of_isCompact
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I K I' M) ν) (hσ : σ.IsSymplectic)
    {T : Subgroup K} [IsMulCommutative T] (hT : IsCompact (T : Set K))
    (hTσ : ∀ g ∈ T, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {t : Submodule ℝ (GroupLieAlgebra I K)}
    (ht : t = (Lie.lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := K)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap) :
    Convex ℝ (range fun x ↦ (ν x).domRestrict t) := by
  subst ht
  -- `T` is a compact commutative Lie group, by the closed-subgroup theorem, acting on `M`.
  set F := (Lie.lieSubalgebraOfSubgroup (I := I) T).toSubmodule
  set d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hT.isClosed
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have : ContMDiffSMul 𝓘(ℝ, F) I' ∞ T M := d.contMDiffSMul
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT
  have hφ : MDifferentiableAt 𝓘(ℝ, F) I T.subtype 1 :=
    (d.contMDiff_subtypeVal 1).mdifferentiableAt (by simp)
  -- The moment map `x ↦ ν x ∘ dι` of `T` has convex image.
  have hc := (h.comp_monoidHom _ hφ fun _ _ ↦ rfl).convex_range hσ fun g ↦ hTσ g g.property
  -- The differential `dι : Lie(T) → 𝔨` of the inclusion is a linear isomorphism onto `t`.
  set L := T.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I
  have hrange : LinearMap.range L.toLinearMap = F.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := K)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap :=
    d.range_groupLieAlgebraMap_subtype_eq_map
  let Φ := (LinearEquiv.ofInjective L.toLinearMap d.injective_groupLieAlgebraMap_subtype).trans
    (LinearEquiv.ofEq _ _ hrange)
  -- Restricting to `t` is precomposing `ν x ∘ dι` with `Φ⁻¹`.
  have hΦ (x : M) : Φ.symm.dualMap ((ν x).comp L.toLinearMap) = (ν x).domRestrict _ := by
    ext y
    obtain ⟨η, rfl⟩ := Φ.surjective y
    simp only [LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]
    simp [Φ]
  simpa only [← range_comp, comp_def, LinearEquiv.coe_toLinearMap, hΦ] using
    hc.linear_image Φ.symm.dualMap.toLinearMap

end Subgroup

end SmoothTwoForm.IsMomentMap


end TauCeti
