/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Slice
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Restrict
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ConvexHull
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.NormalForm
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Convexity of torus moment maps

Let a compact commutative Lie group `G`, such as a torus, act smoothly on a compact connected
symplectic manifold `(M, σ)` without boundary, preserving `σ`, with moment map `μ : M → 𝔤*`. This
file proves the convexity theorem of Atiyah and Guillemin–Sternberg, together with the
connectedness of the fibres of `μ`:

* the image of `μ` is convex (`TauCeti.SmoothTwoForm.IsMomentMap.convex_range`);
* every fibre of `μ` is connected
  (`TauCeti.SmoothTwoForm.IsMomentMap.isPreconnected_preimage_singleton`);
* if `G` is connected, the image of `μ` is the convex hull of the images of the fixed points
  (`TauCeti.SmoothTwoForm.IsMomentMap.range_eq_convexHull_image_fixedPoints`), a convex polytope
  since these images are finitely many
  (`TauCeti.SmoothTwoForm.IsMomentMap.finite_image_fixedPoints`).

No assumption on the isotropy of the action is made: the action may have points whose isotropy
algebra is neither `0` nor `𝔤`, and it need not be effective.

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
`z ∈ ℂⁿ` at `x` in which `μ` restricted to `𝔤_x` is `μ(x) - ½ Σₖ |zₖ|² βₖ`, for the weights
`βₖ ∈ 𝔤_x*` of `G_x`. For a left inverse `P` of the inclusion `ι : 𝔤_x → 𝔤`, this reads

`μ = μ(x) + a - ½ Σ_{βₖ ≠ 0} |zₖ|² (βₖ ∘ P)`, with `a = (μ - μ(x)) ∘ (1 - ι P)`

in the annihilator `𝔤_x⁰` of `𝔤_x`, which meets the span of the weights `βₖ ∘ P` trivially. The
orbit directions `ξ_M(x)` are fixed by `G_x`, since `G` is commutative, so they have no
coordinates of nonzero weight. Hence `dμ_x`, which is onto `𝔤_x⁰`, vanishes on the coordinates
of nonzero weight, and the inverse function theorem completes `(a, z_{βₖ ≠ 0})` to a chart of `M`
at `x`. In this chart `μ` is the slice model of
`TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Slice`, whose convexity charts transport to
`M` (`TauCeti.exists_isConvexChart_of_comp_eq_weightMomentMap`). The isotropy algebra `𝔤_x` is the
image of the Lie algebra of `G_x` (`TauCeti.Lie.range_groupLieAlgebraMap_subtype_stabilizer`).

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `exists_weightChart_stabilizer`: the weight chart of the stabilizer at a point, in which the
  restriction of `μ` to the isotropy algebra is the weight model and the derivative of `μ` is onto
  the annihilator of the isotropy algebra.
* `exists_isConvexChart`: every point lies in a convexity chart of a moment map of a compact
  commutative Lie group.
* `convex_range`, `isPreconnected_preimage_singleton`: the image of the moment map on a compact
  connected manifold is convex and its fibres are connected.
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
open scoped Manifold ContDiff

namespace TauCeti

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
/-- The derivative at `0` of the moment map read through the inverse of a chart, `μ ∘ chart⁻¹`,
is `dμ_x ∘ d(chart⁻¹)_0`. -/
theorem fderiv_comp_symm_apply_apply
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hx : x ∈ chart.source)
    (hcx : chart x = 0) (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (ξ : GroupLieAlgebra I G) :
    fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm) 0
        w ξ =
      h.differential x (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) I'
        chart.symm 0 w) ξ := by
  have hs := chart_symm_zero hx hcx
  have h0 := zero_mem_chart_target hx hcx
  have hchain := (mvfderiv_eq_fderiv_apply ((fun y ↦
    (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm) 0 w).symm.trans
    ((mvfderiv_apply_eq_mfderiv_apply _ 0 w).trans (mfderiv_comp_apply_of_eq 0
      (h.contMDiff_toContinuousLinearMap.mdifferentiableAt (by simp))
      (chart.symm.mdifferentiableAt (by simp) h0) hs w))
  exact congr($(hchain.trans (h.mfderiv_toContinuousLinearMap_apply x _)) ξ)

omit [I'.Boundaryless] [I.Boundaryless] in
/-- In a symplectic chart at `x` with `chart x = 0`, the derivative at `0` of the moment map read
through the chart, `μ ∘ chart⁻¹`, is `w ↦ ω₀(d chart (ξ_M x), w)`. -/
theorem fderiv_comp_symm_apply_eq_stdSymplecticForm
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hx : x ∈ chart.source)
    (hcx : chart x = 0)
    (hform : ∀ v w : TangentSpace I' x,
      σ.eval₂ x v w = stdSymplecticForm (mvfderiv I' chart x v) (mvfderiv I' chart x w))
    (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (ξ : GroupLieAlgebra I G) :
    fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm) 0
        w ξ =
      stdSymplecticForm (mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        chart x (fundamentalVectorField I' ξ x)) w := by
  have hu : mvfderiv I' chart x (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      I' chart.symm 0 w) = w := by
    have hs := chart_symm_zero hx hcx
    have h0 := zero_mem_chart_target hx hcx
    subst hs
    exact (mvfderiv_apply_eq_mfderiv_apply _ _ _).trans
      (chart.mfderiv_apply_mfderiv_symm_apply (by simp) h0 w)
  refine ((fderiv_comp_symm_apply_apply h hx hcx w ξ).trans
    ((h.differential_apply_eq_eval₂ x _ ξ).trans (hform _ _))).trans ?_
  refine (congrArg (stdSymplecticForm _) hu).trans ?_
  rw [mvfderiv_apply_eq_mfderiv_apply, InfinitesimalAction.fundamental_apply]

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
  exact stdSymplecticForm_eq_zero_of_mem_coordSubmodule (s := {k | β k ≠ 0}ᶜ)
    (mem_coordSubmodule.2 fun k hk ↦
      coord_mfderiv_fundamentalVectorField_eq_zero (G := G) hβ hx hequiv hfix (by simpa using hk) ξ)
    (mem_coordSubmodule.2 fun k hk ↦ hw k (by simpa using hk))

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

end WeightChart

/-! ### Convexity charts at every point -/

section Stabilizer

variable [CompactSpace G] [T2Space M]

/-- **The weight chart of the stabilizer.** Let a compact commutative Lie group `G` act smoothly on
a finite-dimensional symplectic manifold `(M, σ)` without boundary, preserving `σ`, with moment
map `μ`, and let `x ∈ M`. Then there are a subspace `F` of `𝔤` containing the isotropy algebra
`𝔤_x`, weights `βₖ ∈ F*`, and a symplectic chart of `M` at `x` with values in `ℂⁿ = ℝⁿ × ℝⁿ`,
sending `x` to `0`, such that:

* `μ = μ(x) + μ_β` on `F`, over the source of the chart, where `μ_β` is the weight model moment
  map;
* the derivative at `0` of `μ ∘ chart⁻¹`, read in the continuous dual `𝔤*`, is onto the covectors
  vanishing on `𝔤_x`;
* this derivative vanishes on the vectors whose coordinates of weight zero vanish.

Here `F` is the image of the Lie algebra of the stabilizer `G_x` in `𝔤`, and the chart is the
weight normal form of `G_x` at its fixed point `x`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelChart`). -/
theorem exists_weightChart_stabilizer
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) (x : M) :
    ∃ (n : ℕ) (F : Submodule ℝ E) (β : Fin n → StrongDual ℝ F)
      (chart : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        M (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞),
      (∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x, (ξ : E) ∈ F) ∧
      x ∈ chart.source ∧ chart x = 0 ∧
      (∀ y ∈ chart.source, ∀ η : F,
        μ y (η : E) = μ x (η : E) + weightMomentMap β (chart y) η) ∧
      (∀ ν : StrongDual ℝ E, (∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x,
        ν ξ = 0) → ∃ w, fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
          StrongDual ℝ E)) ∘ chart.symm) 0 w = ν) ∧
      ∀ w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        (∀ k, β k = 0 → w.1 k = 0 ∧ w.2 k = 0) →
        fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘
          chart.symm) 0 w = 0 := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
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
  have hfix (g : MulAction.stabilizer G x) (g' : G) : g • g' • x = g' • x := by
    rw [Subgroup.smul_def, smul_smul, mul_comm, mul_smul, MulAction.mem_stabilizer_iff.1 g.property]
  refine ⟨n, F, fun k ↦ (β' k).comp es, chart, fun ξ hξ ↦ ?_, hxc, hcx, fun y hy η ↦ ?_,
    fun ν hν ↦ exists_fderiv_comp_symm_eq h hσ hxc hcx hν, fun w hw ↦
      fderiv_comp_symm_eq_zero (F := H) h hβ hxc hcx (fun g y hy ↦ (hequiv g y hy).2) hfix
        (hform x hxc) fun k hk ↦ hw k ?_⟩
  · rw [← LieSubalgebra.mem_toSubmodule, ← hrange, LinearMap.mem_range] at hξ
    obtain ⟨η, rfl⟩ := hξ
    exact ⟨η, rfl⟩
  · have h : μ y (ι (es η)) = μ x (ι (es η)) + weightMomentMap β (chart y) (es η) :=
      hμc y hy (es η)
    rw [hes η] at h
    rw [h]
    simp [weightMomentMap_apply, β']
  · simp only [β', hk, ContinuousLinearMap.zero_comp]

/-- **Convexity charts of a torus moment map.** Let a compact commutative Lie group `G` act
smoothly on a finite-dimensional symplectic manifold `(M, σ)` without boundary, preserving `σ`,
with moment map `μ`. Then every point `x` of `M`, whatever its isotropy, lies in a convexity chart
of `μ`, read in the continuous dual `𝔤*`. -/
theorem exists_isConvexChart (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) (x : M) :
    ∃ U, x ∈ U ∧
      IsConvexChart (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) U := by
  obtain ⟨n, F, β, chart, hiso, hx, hcx, hμ, hrange, hvan⟩ :=
    h.exists_weightChart_stabilizer hσ hG x
  have h0 := zero_mem_chart_target hx hcx
  -- `μ ∘ chart⁻¹` is smooth at `0`.
  have hcd : ContDiffAt ℝ ∞
      ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm) 0 :=
    contMDiffAt_iff_contDiffAt.1 ((h.contMDiff_toContinuousLinearMap (chart.symm 0)).comp 0
      ((chart.symm.contMDiffOn_toFun 0 h0).contMDiffAt (chart.open_target.mem_nhds h0)))
  refine exists_isConvexChart_of_comp_eq_weightMomentMap (ψ := chart.toOpenPartialHomeomorph)
    hx hcx (i := F.subtypeL) Subtype.val_injective (β := β) (fun y hy ↦ ?_)
    (hcd.hasStrictFDerivAt_fderiv (by simp)) (fun ν hν ↦ hrange ν fun ξ hξ ↦ ?_) hvan
  · ext η
    exact sub_eq_iff_eq_add'.2 (hμ y hy η)
  · exact congr($hν ⟨ξ, hiso ξ hξ⟩)

end Stabilizer

/-! ### Convexity of the image and connectedness of the fibres -/

section Global

variable [CompactSpace G] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **Convexity of torus moment maps.** Let a compact commutative Lie group `G` act smoothly on a
compact connected symplectic manifold `(M, σ)` without boundary, preserving `σ`, with moment map
`μ`. Then the image of `μ` is convex. -/
theorem convex_range (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    Convex ℝ (range μ) := by
  have hc := h.contMDiff_toContinuousLinearMap.continuous.isProperMap
    |>.convex_range_of_isConvexChart (h.exists_isConvexChart hσ hG)
  -- Transport back along the linear equivalence `𝔤^* ≃ 𝔤*` of algebraic and continuous duals,
  -- stated for families of functionals on the model space `E` of `𝔤`.
  have key : ∀ ν : M → Module.Dual ℝ E,
      Convex ℝ (range fun x ↦ (LinearMap.toContinuousLinearMap (ν x) : StrongDual ℝ E)) →
        Convex ℝ (range ν) := fun ν hν ↦ by
    simpa [← range_comp, Function.comp_def] using hν.linear_image
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).symm.toLinearMap
  exact key μ hc

/-- **Connectedness of the fibres of torus moment maps.** Let a compact commutative Lie group `G`
act smoothly on a compact connected symplectic manifold `(M, σ)` without boundary, preserving
`σ`, with moment map `μ`. Then every fibre of `μ` is preconnected, so connected when nonempty. -/
theorem isPreconnected_preimage_singleton
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
    IsPreconnected (μ ⁻¹' {ν}) := by
  have hc := h.contMDiff_toContinuousLinearMap.continuous.isProperMap
    |>.isPreconnected_preimage_singleton_of_isConvexChart (h.exists_isConvexChart hσ hG)
      (LinearMap.toContinuousLinearMap ν)
  convert hc using 1
  ext x
  exact (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).injective.eq_iff.symm

/-- **The Atiyah–Guillemin–Sternberg convexity theorem.** Let a compact connected commutative Lie
group `G`, a torus, act smoothly on a compact connected symplectic manifold `(M, σ)` without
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

/-! ### Restriction to a compact commutative subgroup -/

section Subgroup

open scoped IsMulCommutative

variable {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K] [LieGroup I ∞ K]
  [T2Space K] [MulAction K M] [ContMDiffSMul I I' ∞ K M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M]
  {ν : M → Module.Dual ℝ (GroupLieAlgebra I K)}

/-- **Convexity for a compact commutative subgroup.** Let a Lie group `K`, commutative or not, act
smoothly on a compact connected symplectic manifold `(M, σ)` without boundary, with moment map `ν`.
Let `T` be a compact commutative subgroup of `K`, for instance a torus, whose elements preserve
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
    d.range_groupLieAlgebraMap_subtype
  let Φ := (LinearEquiv.ofInjective L.toLinearMap d.injective_groupLieAlgebraMap_subtype).trans
    (LinearEquiv.ofEq _ _ hrange)
  -- Restricting to `t` is precomposing `ν x ∘ dι` with `Φ⁻¹`.
  have hΦ (x : M) : Φ.symm.dualMap ((ν x).comp L.toLinearMap) = (ν x).domRestrict _ := by
    ext y
    obtain ⟨η, rfl⟩ := Φ.surjective y
    simp only [LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]
    simp [Φ]
  simpa only [← range_comp, comp_def, LinearEquiv.coe_coe, hΦ] using
    hc.linear_image Φ.symm.dualMap.toLinearMap

end Subgroup

end SmoothTwoForm.IsMomentMap


end TauCeti
