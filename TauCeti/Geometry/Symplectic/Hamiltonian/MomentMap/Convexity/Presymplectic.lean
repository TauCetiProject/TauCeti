/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Analysis.Convex.LocalToGlobal.Operations
import TauCeti.Geometry.Manifold.GroupAction.InvariantForm
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.TangentLattice
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.GroupAction.Restrict
import TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType.LocallyFinite
import TauCeti.Geometry.Manifold.Riemannian.Invariant
import TauCeti.Geometry.Manifold.TwoForm.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.AffineSpan
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Thickening
import TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.Geometry.Symplectic.Manifold.Opens
import TauCeti.Topology.Algebra.Module.Baire
import TauCeti.Topology.VectorBundle.Hom

/-!
# Convexity of torus moment maps for presymplectic manifolds

Let a compact commutative Lie group `G`, such as a torus, act smoothly on a manifold `M` preserving
a closed two-form `σ`, with moment map `μ : M → 𝔤*`. The form may be degenerate, but its kernel is
required to consist of orbit directions: there is a subspace `𝔨 ⊆ 𝔤` with

`ker σ_x = {κ_M(x) | κ ∈ 𝔨}` for every `x ∈ M`.

This file proves that on a compact connected `M` the image of `μ` is convex, that the fibres of `μ`
are connected, and that

`μ(M) = conv μ({x | 𝔨 + 𝔤_x = 𝔤})`,

where `𝔤_x` is the isotropy algebra of `x`. For `𝔨 = 0` the form is symplectic and this is the
theorem of Atiyah and Guillemin–Sternberg.

## Orbit spaces

If `μ` is constant on the orbits of a subgroup `K` of `G`, it descends to a map `μ_K : M/K → 𝔤*` on
the orbit space, with the same image and with fibres the images of those of `μ`. So `μ_K` has convex
image and connected fibres, and when `G` is connected and `K` contains `exp 𝔨`, its image is the
convex hull of its values at the fixed points of `G ⧸ K`. These are statements about the topological
space `M/K` with its action of `G ⧸ K`, for an arbitrary subgroup `K`.

They are not a convexity theorem for symplectic orbifolds. When `K` is compact with Lie algebra `𝔨`
and acts locally freely, one expects `M/K` to be a symplectic orbifold with moment map `μ_K`, but
this file does not construct an orbifold structure on `M/K` or a symplectic form on it, and it
does not treat orbifolds that are not given as such a quotient.

## The proof

By the local-to-global principle for convexity it suffices to find a convexity chart of `μ` around
every point `x`.

* If `σ` is nondegenerate at `x`, it is nondegenerate on a `G`-invariant open neighbourhood of the
  orbit of `x`, and the charts of symplectic torus actions apply there.
* In general, choose `b₁, …, bₙ ∈ 𝔨` whose fundamental vector fields at `x` form a basis of
  `ker σ_x`. For a `G`-invariant Riemannian metric `g` the one-forms `αᵢ = g((bᵢ)_M, ·)` are
  invariant, and the thickening `σ + d(∑ᵢ sᵢ αᵢ)` on `M × ℝⁿ` is nondegenerate at `(x, 0)`. So its
  moment map `(y, s) ↦ μ(y) - ∑ᵢ sᵢ αᵢ(ξ_M)(y)` has a convexity chart `U` around `(x, 0)`.
* The components of `μ` in the directions of `𝔨` are constant. At a point `(y, s)` of `U`, for
  `κ = ∑ᵢ sᵢ bᵢ`, the `κ`-component of the moment map of the thickening differs from the constant by
  `g(κ_M, κ_M)(y)`, which vanishes only for `s = 0`. So the zero section is the part of `U` lying
  over an affine subspace of `𝔤*`, and `U` restricts to a convexity chart of `μ`.

For the convex hull, a component `μ^ξ` is critical at `x` exactly when `ξ ∈ 𝔨 + 𝔤_x`. There are
finitely many isotropy algebras, so for `ξ` in a dense set the maximum of `μ^ξ` is attained at a
point with `𝔨 + 𝔤_x = 𝔤`.

## Main results

The following declarations are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `exists_isConvexChart_of_nondegenerate_bilinFormAt`: a point at which `σ` is nondegenerate lies in
  a convexity chart of `μ`.
* `exists_isConvexChart_of_ker_bilinFormAt_eq`: every point lies in a convexity chart of `μ` when
  the kernel of `σ` consists of orbit directions.
* `convex_range_of_ker_bilinFormAt_eq`, `isPreconnected_preimage_singleton_of_ker_bilinFormAt_eq`:
  the image of `μ` is convex and its fibres are connected.
* `range_eq_convexHull_image_setOf_sup_isotropy_eq_top`: the image of `μ` is the convex hull of its
  values at the points with `𝔨 + 𝔤_x = 𝔤`.
* `convex_range_toContinuousLinearMap_of_codRestrict_of_ker_bilinFormAt_eq` and
  `isPreconnected_preimage_singleton_toContinuousLinearMap_of_codRestrict_of_ker_bilinFormAt_eq`:
  convexity and connected fibres for noncompact `M`, when `μ` is proper into a convex open set.
* `convex_range_orbitRelQuotient`, `isPreconnected_preimage_singleton_orbitRelQuotient`,
  `range_eq_convexHull_image_fixedPoints_orbitRelQuotient`: the corresponding statements for the map
  induced by `μ` on the orbit space `M/K`.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric varieties*,
  Transactions of the American Mathematical Society 349 (1997), 4201–4230 (convexity and connected
  fibres for symplectic orbifolds, which are not treated here).
* Y. Lin and R. Sjamaar, *Convexity properties of presymplectic moment maps*, arXiv:1706.00520.
* T. S. Ratiu and N. T. Zung, *Presymplectic convexity and (ir)rational polytopes*, Journal of
  Symplectic Geometry 17 (2019), 1479–1511.
* J. Hilgert, K.-H. Neeb and W. Plank, *Symplectic convexity theorems and coadjoint orbits*,
  Compositio Mathematica 94 (1994), 129–180 (the local-to-global principle).
-/

public section

noncomputable section

open Bundle Filter Set Function MulAction Module
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothTwoForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### Nondegeneracy of the thickening -/

section Pointwise

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {a : InfinitesimalAction 𝔤 I M}
  {ι : Type*} [Fintype ι] {b : ι → 𝔤} {α : ι → SmoothForm I M ℝ 1} {σ : SmoothTwoForm I M}
  {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}

/-- For the one-forms `αᵢ = g((bᵢ)_M, ·)`, the form `∑ᵢ sᵢ αᵢ` is `g(κ_M, ·)` with `κ = ∑ᵢ sᵢ bᵢ`.
-/
private theorem sum_mul_apply_eq_inner (hα : ∀ i (x : M) (v : TangentSpace I x),
    (α i).val x ![v] = g.inner x (a (b i) x) v) (s : ι → ℝ) (x : M) (v : TangentSpace I x) :
    ∑ i, s i * (α i).val x ![v] = g.inner x (a (∑ i, s i • b i) x) v := by
  simp only [hα, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, sum_apply, smul_apply,
    smul_eq_mul]

/-- A tangent vector of length zero for a Riemannian metric vanishes. -/
private theorem eq_zero_of_inner_self (x : M) {v : TangentSpace I x} (h : g.inner x v v = 0) :
    v = 0 := by
  by_contra hv
  exact (g.pos x v hv).ne' h

/-- **The thickening is nondegenerate on the zero section.** Let `b₁, …, bₙ ∈ 𝔨` be such that the
vectors `(bᵢ)_M(x)` form a basis of `𝔨 · x = {κ_M(x) | κ ∈ 𝔨}`, and suppose that `𝔨 · x` is the
kernel of `σ` at `x`. Then the thickening of `σ` by the one-forms `g((bᵢ)_M, ·)` is nondegenerate at
`(x, 0)`. -/
private theorem nondegenerate_bilinFormAt_thickening_zero {𝔨 : Submodule ℝ 𝔤} {x : M}
    (h𝔨 : LinearMap.ker (σ.bilinFormAt x) = 𝔨.map (a.eval x))
    (hα : ∀ i x (v : TangentSpace I x), (α i).val x ![v] = g.inner x (a (b i) x) v)
    (hb : ∀ i, b i ∈ 𝔨) (hli : ∀ s : ι → ℝ, a (∑ i, s i • b i) x = 0 → s = 0)
    (hsp : ∀ Z ∈ 𝔨, ∃ s : ι → ℝ, a (∑ i, s i • b i) x = a Z x) :
    ((σ.thickening α).bilinFormAt (x, 0)).Nondegenerate := by
  have hker (Z : 𝔤) (hZ : Z ∈ 𝔨) (v : TangentSpace I x) : σ.eval₂ x v (a Z x) = 0 := by
    have : a Z x ∈ LinearMap.ker (σ.bilinFormAt x) :=
      h𝔨 ▸ ⟨Z, hZ, a.eval_apply x Z⟩
    rw [SmoothBundleForm.eval₂_swap, ← SmoothForm.bilinFormAt_apply, LinearMap.mem_ker.1 this,
      LinearMap.zero_apply, neg_zero]
  refine (SmoothForm.isAlt_bilinFormAt _ _).isRefl.nondegenerate_iff_separatingLeft.2 fun w hw ↦ ?_
  set e := Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ι → ℝ)) (x, (0 : ι → ℝ))
  set v := (e w).1
  set t : ι → ℝ := NormedSpace.fromTangentSpace _ (e w).2
  have key (v' : TangentSpace I x) (t' : ι → ℝ) :
      σ.eval₂ x v v' + (g.inner x (a (∑ i, t i • b i) x) v' -
        g.inner x (a (∑ i, t' i • b i) x) v) = 0 := by
    have := hw (e.symm (v', (NormedSpace.fromTangentSpace _).symm t'))
    rw [SmoothForm.bilinFormAt_apply, eval₂_thickening] at this
    rw [← sum_mul_apply_eq_inner hα, ← sum_mul_apply_eq_inner hα, ← Finset.sum_sub_distrib]
    simpa [e, v, t] using this
  -- Pairing with vectors tangent to `ℝⁿ` gives `v ⊥ 𝔨 · x`.
  have hv (Z : 𝔤) (hZ : Z ∈ 𝔨) : g.inner x (a Z x) v = 0 := by
    obtain ⟨t', ht'⟩ := hsp Z hZ
    have := key 0 t'
    rwa [SmoothBundleForm.eval₂_zero_right, ht', map_zero, zero_sub, zero_add, neg_eq_zero] at this
  -- Pairing with vectors tangent to `𝔨 · x` gives `t = 0`.
  have htmem : ∑ i, t i • b i ∈ 𝔨 := sum_mem fun i _ ↦ 𝔨.smul_mem _ (hb i)
  have ht : t = 0 := hli t <| eq_zero_of_inner_self (g := g) x <| by
    have := key (a (∑ i, t i • b i) x) 0
    rw [hker _ htmem, zero_add] at this
    simpa only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero, zero_apply,
      sub_zero] using this
  -- So `v` is in the kernel of `σ`, which is `𝔨 · x`, and `v ⊥ v`.
  have hv0 : v = 0 := by
    have hvker : v ∈ LinearMap.ker (σ.bilinFormAt x) := LinearMap.mem_ker.2 <|
      LinearMap.ext fun v' ↦ by simpa [ht, SmoothForm.bilinFormAt_apply] using key v' 0
    rw [h𝔨] at hvker
    obtain ⟨Z, hZ, hZv⟩ := hvker
    rw [InfinitesimalAction.eval_apply] at hZv
    exact eq_zero_of_inner_self (g := g) x (by simpa [hZv] using hv Z hZ)
  refine e.injective ?_
  rw [map_zero]
  exact Prod.ext hv0 ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ι → ℝ)).injective
    (ht.trans (map_zero _).symm))

/-- **The zero section is cut out by the moment map of the thickening.** Let the thickening of `σ`
by the one-forms `αᵢ = g((bᵢ)_M, ·)` be nondegenerate at `(x, s)`. If `∑ᵢ sᵢ αᵢ(κ_M)` vanishes at
`x` for `κ = ∑ⱼ sⱼ bⱼ`, then `s = 0`: this sum is `g(κ_M, κ_M)`, so `κ_M(x) = 0`, and then the
vector `(0, s)` is in the kernel of the thickening. -/
private theorem eq_zero_of_nondegenerate_of_sum_eq_zero {x : M} {s : ι → ℝ}
    (hα : ∀ i (x : M) (v : TangentSpace I x), (α i).val x ![v] = g.inner x (a (b i) x) v)
    (hnd : ((σ.thickening α).bilinFormAt (x, s)).Nondegenerate)
    (hs : ∑ i, s i * (α i).val x ![a (∑ j, s j • b j) x] = 0) : s = 0 := by
  rw [sum_mul_apply_eq_inner hα] at hs
  have h0 := eq_zero_of_inner_self x hs
  set e := Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ι → ℝ)) (x, s)
  have hw : e.symm (0, (NormedSpace.fromTangentSpace (𝕜 := ℝ) _).symm s) = 0 := by
    refine hnd.1 _ fun w ↦ ?_
    rw [SmoothForm.bilinFormAt_apply, eval₂_thickening]
    have := sum_mul_apply_eq_inner hα s x (e w).1
    rw [h0, map_zero, zero_apply] at this
    have hz (i : ι) : (α i).val x ![(0 : TangentSpace I x)] = 0 := by rw [hα, map_zero]
    simp only [ContinuousLinearEquiv.apply_symm_apply, SmoothBundleForm.eval₂_zero_left, hz, e]
    simpa using this
  simpa using congr(e $hw)

end Pointwise

namespace IsMomentMap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  {σ : SmoothTwoForm I' M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [CompactSpace G] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-! ### Convexity charts -/

/-- **Convexity charts near a point of nondegeneracy.** Let a compact commutative Lie group `G` act
smoothly on a manifold `M` without boundary, preserving a closed two-form `σ`, with moment map `μ`.
If `σ` is nondegenerate at `x`, then `x` lies in a convexity chart of `μ`, read in the continuous
dual `𝔤*`, on which `σ` is nondegenerate. The form may be degenerate elsewhere. -/
theorem exists_isConvexChart_of_nondegenerate_bilinFormAt
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsClosed)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) {x : M}
    (hx : (σ.bilinFormAt x).Nondegenerate) :
    ∃ U, x ∈ U ∧ (∀ y ∈ U, (σ.bilinFormAt y).Nondegenerate) ∧
      IsConvexChart (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) U := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have : ContMDiffConstSMul I' ∞ G M := ContMDiffSMul.contMDiffConstSMul I
  -- The points of nondegeneracy form an open set `O`, on which `G` acts.
  have hO : IsOpen {y | (σ.flat y).IsInvertible} :=
    Continuous.isOpen_setOf_clm_bundle_isInvertible (𝕜 := ℝ) (F₁ := E')
      (F₂ := E' →L[ℝ] ℝ) (E₁ := TangentSpace I')
      (E₂ := fun y : M ↦ TangentSpace I' y →L[ℝ] ℝ) (b := fun y ↦ y)
      (ϕ := σ.flat) σ.contMDiff_flat.continuous
  let O : TopologicalSpace.Opens M := ⟨_, hO⟩
  let C := O.invariantCore G
  have hC (y : M) (hy : y ∈ C) : (σ.bilinFormAt y).Nondegenerate :=
    isInvertible_flat_iff.1 (TopologicalSpace.Opens.invariantCore_le G O hy)
  have hxC : x ∈ C := TopologicalSpace.Opens.mem_invariantCore.2 fun g ↦
    isInvertible_flat_iff.2 ((nondegenerate_bilinFormAt_smul_iff (hG g) x).2 hx)
  have hval : ContMDiff I' I' ∞ (Subtype.val : C → M) := contMDiff_subtypeVal
  have hinv (g : G) : SmoothForm.mpullback (fun y : C ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) (SmoothForm.mpullback Subtype.val hval σ) =
      SmoothForm.mpullback Subtype.val hval σ := by
    rw [SmoothForm.mpullback_mpullback_of_comp_eq _ hval hval
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) rfl, hG]
  have hmom : IsMomentMap (SmoothForm.mpullback Subtype.val hval σ)
      (InfinitesimalAction.fundamental I G I' C) (μ ∘ Subtype.val) :=
    h.mpullback hval fun ξ y ↦ by
      rw [InfinitesimalAction.fundamental_apply, InfinitesimalAction.fundamental_apply]
      exact mfderiv_fundamentalVectorField_of_map_smul (hval.mdifferentiableAt (by simp))
        ((ContMDiffSMul.contMDiff_smul_const (I := I) (I' := I') (n := ∞) y).mdifferentiableAt
          (by simp)) (fun _ ↦ rfl) ξ
  obtain ⟨U, hxU, hU⟩ := hmom.exists_isConvexChart
    ⟨hσ.mpullback _ _, isNondegenerate_mpullback_subtype_val_of_forall fun y ↦ hC y y.property⟩
    hinv ⟨x, hxC⟩
  exact ⟨Subtype.val '' U, ⟨_, hxU, rfl⟩, by rintro _ ⟨y, -, rfl⟩; exact hC y y.property,
    IsConvexChart.image_of_isOpenMap
      (f := fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E))
      continuous_subtypeVal C.isOpen.isOpenMap_subtypeVal hU⟩

omit [I'.Boundaryless] [I.Boundaryless] in
/-- **Invariant one-forms dual to the fundamental vector fields.** For a compact commutative Lie
group `G` acting on `M` there is a Riemannian metric `g` on `M` for which the one-forms
`α_ξ = g(ξ_M, ·)` are smooth and `G`-invariant, for all `ξ ∈ 𝔤`. -/
private theorem exists_mpullback_smul_eq_and_apply_eq_inner [SigmaCompactSpace M] :
    ∃ (g : ContMDiffRiemannianMetric I' ∞ E' (fun x : M ↦ TangentSpace I' x))
      (α : GroupLieAlgebra I G → SmoothForm I' M ℝ 1),
      (∀ ξ (k : G), SmoothForm.mpullback (fun x : M ↦ k • x)
        (ContMDiffSMul.contMDiff_const_smul (I := I) k) (α ξ) = α ξ) ∧
      ∀ ξ (x : M) (v : TangentSpace I' x),
        (α ξ).val x ![v] = g.inner x (InfinitesimalAction.fundamental I G I' M ξ x) v := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T1Space G := I.t1Space G
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  obtain ⟨g₀⟩ := nonempty_contMDiffRiemannianMetric (IB := I') (n := ⊤) (F := E')
    (E := fun x : M ↦ TangentSpace I' x)
  -- Haar averaging needs the action to be `C^(n + 1)` for a `C^n` metric; for `n = ∞` this is
  -- smoothness.
  have : ContMDiffSMul I I' (∞ + 1) G M := by
    rwa [ENat.coe_top_add_one]
  obtain ⟨g, hg⟩ := exists_contMDiffRiemannianMetric_inner_mfderiv (G := G) (n := ⊤) I g₀
  have hsmooth (ξ : GroupLieAlgebra I G) := fun x ↦
    (g.contMDiff x).clm_bundle_apply ((InfinitesimalAction.fundamental I G I' M).contMDiff ξ x)
  have happly (ξ : GroupLieAlgebra I G) (x : M) (v : TangentSpace I' x) :
      (SmoothForm.degreeOneEquiv.symm ⟨_, hsmooth ξ⟩).val x ![v] =
        g.inner x (InfinitesimalAction.fundamental I G I' M ξ x) v :=
    SmoothForm.degreeOneEquiv_symm_apply_apply _ x _
  refine ⟨g, fun ξ ↦ SmoothForm.degreeOneEquiv.symm ⟨_, hsmooth ξ⟩, fun ξ k ↦
    SmoothBundleForm.ext_eval₁ fun x v ↦ ?_, happly⟩
  -- The adjoint action of the commutative group is trivial, so `k` preserves `ξ_M`.
  have hξ := mfderiv_smul_fundamentalVectorField (I' := I') k ξ x
  rw [Lie.adjointContinuousLinearMap_eq_id, ContinuousLinearMap.id_apply] at hξ
  rw [SmoothForm.mpullback_apply_one, happly, happly, InfinitesimalAction.fundamental_apply, ← hξ,
    hg]

/-- **Convexity charts of the thickening.** For `G`-invariant one-forms `αᵢ`, a point of `M × ℝⁿ` at
which the thickening of `σ` by the `αᵢ` is nondegenerate lies in a convexity chart of its moment
map, on which the thickening is nondegenerate. -/
private theorem exists_isConvexChart_thickening {ι : Type*} [Fintype ι]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsClosed)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {α : ι → SmoothForm I' M ℝ 1} (hα : ∀ i (g : G), SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) (α i) = α i) {p : M × (ι → ℝ)}
    (hp : ((σ.thickening α).bilinFormAt p).Nondegenerate) :
    ∃ U, p ∈ U ∧ (∀ q ∈ U, ((σ.thickening α).bilinFormAt q).Nondegenerate) ∧
      IsConvexChart (fun q ↦ (LinearMap.toContinuousLinearMap
        (thickeningMomentMap (InfinitesimalAction.fundamental I G I' M) μ α q) :
          StrongDual ℝ E)) U := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- `G` acts on `M × ℝⁿ` through the first factor.
  let _ : MulAction G (ι → ℝ) :=
    { smul := fun _ s ↦ s, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  have : ContMDiffSMul I 𝓘(ℝ, ι → ℝ) ∞ G (ι → ℝ) := ⟨contMDiff_snd⟩
  have hmom := h.thickening (α := α) fun i ξ ↦ by
    rw [InfinitesimalAction.fundamental_apply]
    exact mlieDerivForm_fundamentalVectorField_eq_zero (hα i) ξ
  rw [← InfinitesimalAction.fundamental_eq_zero_of_forall_smul_eq (I := I) (G := G)
    (I' := 𝓘(ℝ, ι → ℝ)) (M := ι → ℝ) fun _ _ ↦ rfl, ← InfinitesimalAction.fundamental_prod] at hmom
  refine hmom.exists_isConvexChart_of_nondegenerate_bilinFormAt (isClosed_thickening hσ α)
    (fun g ↦ ?_) hp
  refine (mpullback_prodMap_thickening σ α
    (ContMDiffSMul.contMDiff_const_smul (I := I) g)).trans ?_
  rw [hG, funext fun i ↦ hα i g]

omit [I'.Boundaryless] [T2Space M] in
/-- For a subspace `𝔨` of a Lie algebra acting on `M` and a point `x`, there are `b₁, …, bₙ ∈ 𝔨`
such that the vectors `(bᵢ)_M(x)` form a basis of `{κ_M(x) | κ ∈ 𝔨}`. -/
private theorem exists_fin_mem_and_forall_eq_zero_and_forall_exists {𝔤 : Type*} [LieRing 𝔤]
    [LieAlgebra ℝ 𝔤] (a : InfinitesimalAction 𝔤 I' M) (𝔨 : Submodule ℝ 𝔤) (x : M) :
    ∃ (n : ℕ) (b : Fin n → 𝔤), (∀ i, b i ∈ 𝔨) ∧
      (∀ s : Fin n → ℝ, a (∑ i, s i • b i) x = 0 → s = 0) ∧
      ∀ Z ∈ 𝔨, ∃ s : Fin n → ℝ, a (∑ i, s i • b i) x = a Z x := by
  have : FiniteDimensional ℝ (TangentSpace I' x) := ‹FiniteDimensional ℝ E'›
  let w := Module.finBasis ℝ (𝔨.map (a.eval x))
  choose b hb hbw using fun i ↦ (w i).property
  have hsum (s : Fin _ → ℝ) : a (∑ i, s i • b i) x = (∑ i, s i • w i : 𝔨.map (a.eval x)) := by
    rw [← InfinitesimalAction.eval_apply, map_sum]
    simp [hbw]
  refine ⟨_, b, hb, fun s hs ↦ ?_,
    fun Z hZ ↦ ⟨w.repr ⟨a.eval x Z, Submodule.mem_map_of_mem hZ⟩, ?_⟩⟩
  · rw [hsum, Submodule.coe_eq_zero] at hs
    exact funext (Fintype.linearIndependent_iff.1 w.linearIndependent s hs)
  · rw [hsum, w.sum_repr]
    exact a.eval_apply x Z

variable {𝔨 : Submodule ℝ (GroupLieAlgebra I G)}

/-- **Convexity charts for a form whose kernel consists of orbit directions.** Let a compact
commutative Lie group `G` act smoothly on a preconnected, `σ`-compact manifold `M` without boundary,
preserving a closed two-form `σ`, with moment map `μ`. If there is a subspace `𝔨 ⊆ 𝔤` such that the
kernel of `σ` at every point `y` is `{κ_M(y) | κ ∈ 𝔨}`, then every point of `M` lies in a convexity
chart of `μ`, read in the continuous dual `𝔤*`. -/
theorem exists_isConvexChart_of_ker_bilinFormAt_eq [SigmaCompactSpace M] [PreconnectedSpace M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsClosed)
    (h𝔨 : ∀ x, LinearMap.ker (σ.bilinFormAt x) =
      𝔨.map ((InfinitesimalAction.fundamental I G I' M).eval x))
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) (x : M) :
    ∃ U, x ∈ U ∧
      IsConvexChart (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) U := by
  obtain ⟨g, α, hαG, hα⟩ := exists_mpullback_smul_eq_and_apply_eq_inner (I := I) (G := G)
    (I' := I') (M := M)
  obtain ⟨n, b, hb, hli, hsp⟩ := exists_fin_mem_and_forall_eq_zero_and_forall_exists
    (InfinitesimalAction.fundamental I G I' M) 𝔨 x
  -- The thickening by the forms `⟨(b i)_M, ·⟩` has a convexity chart `U` at `(x, 0)`.
  obtain ⟨U, hxU, hUnd, hU⟩ := h.exists_isConvexChart_thickening hσ hG (α := fun i ↦ α (b i))
    (fun i ↦ hαG (b i)) (nondegenerate_bilinFormAt_thickening_zero (h𝔨 x) (fun i ↦ hα (b i))
      hb hli hsp)
  -- On `U`, the zero section is the part of the thickening where the components of the moment map
  -- in `𝔨` have the same values as at `x`.
  let A : Set (StrongDual ℝ E) := {ν | ∀ κ ∈ 𝔨, ν κ = μ x κ}
  have hA : Convex ℝ A := fun ν hν ν' hν' s t _ _ hst κ hκ ↦ by
    change s * ν κ + t * ν' κ = μ x κ
    rw [hν κ hκ, hν' κ hκ, ← add_mul, hst, one_mul]
  have hμ𝔨 (κ : GroupLieAlgebra I G) (hκ : κ ∈ 𝔨) (y : M) : μ y κ = μ x κ :=
    h.apply_eq_apply_of_forall_eval₂_eq_zero (fun z v ↦ by
      have : InfinitesimalAction.fundamental I G I' M κ z ∈ LinearMap.ker (σ.bilinFormAt z) :=
        h𝔨 z ▸ ⟨κ, hκ, InfinitesimalAction.eval_apply _ z κ⟩
      rw [← SmoothForm.bilinFormAt_apply, LinearMap.mem_ker.1 this, LinearMap.zero_apply]) y x
  refine ⟨(fun y ↦ (y, 0)) ⁻¹' U, hxU, ?_⟩
  convert hU.comp_isEmbedding_of_inter_preimage_eq (isEmbedding_prodMkLeft (0 : Fin n → ℝ)) hA ?_
    using 1
  · funext y
    simp
  ext ⟨y, s⟩
  refine and_congr_right fun hq ↦ ⟨fun hs ↦ ⟨y, ?_⟩, ?_⟩
  · have hκ : ∑ j, s j • b j ∈ 𝔨 := sum_mem fun j _ ↦ 𝔨.smul_mem _ (hb j)
    have : thickeningMomentMap (InfinitesimalAction.fundamental I G I' M) μ (fun i ↦ α (b i))
        (y, s) (∑ j, s j • b j) = μ x (∑ j, s j • b j) := hs _ hκ
    rw [thickeningMomentMap_apply, hμ𝔨 _ hκ y, sub_eq_self] at this
    rw [eq_zero_of_nondegenerate_of_sum_eq_zero (fun i ↦ hα (b i)) (hUnd _ hq) this]
  · rintro ⟨y', hy'⟩ κ hκ
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hy'
    simpa using hμ𝔨 κ hκ _

/-! ### The convex hull -/

/-- A smooth action of a compact commutative Lie group on a compact manifold has only finitely many
isotropy algebras `𝔤_x`. -/
private theorem finite_range_isotropy_fundamental [CompactSpace M] :
    (range fun x : M ↦
      ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule).Finite := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have : ProperSMul G M := properSMul_of_compactSpace G M
  obtain ⟨t, ht, htM⟩ := ProperSMul.exists_finite_forall_exists_stabilizer_smul_mem I I'
    (G := G) (M := M)
  refine (ht.image fun S : Subgroup G ↦
    {ξ : GroupLieAlgebra I G | ∀ s : ℝ, mulInvariantExp (I := I) (s • ξ) ∈ S}).of_injOn
      (f := SetLike.coe) ?_ SetLike.coe_injective.injOn
  rintro _ ⟨x, rfl⟩
  obtain ⟨g, hg⟩ := htM x
  rw [stabilizer_smul_eq_right] at hg
  exact ⟨_, hg, Set.ext fun ξ ↦ Lie.mem_isotropy_fundamental_iff.symm⟩

/-- **The image of the moment map lies in the convex hull of special values.** Let a compact
commutative Lie group `G` act smoothly on a compact manifold `M` without boundary, with a moment map
`μ` for a two-form `σ` whose kernel at every point `y` is `{κ_M(y) | κ ∈ 𝔨}`, for a subspace
`𝔨 ⊆ 𝔤`. Then `μ(M) ⊆ conv μ({x | 𝔨 + 𝔤_x = 𝔤})`. Neither closedness or invariance of `σ` nor
connectedness of `M` or `G` is used. -/
theorem range_subset_convexHull_image_setOf_sup_isotropy_eq_top [CompactSpace M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (h𝔨 : ∀ x, LinearMap.ker (σ.bilinFormAt x) =
      𝔨.map ((InfinitesimalAction.fundamental I G I' M).eval x)) :
    range μ ⊆ convexHull ℝ (μ '' {x | 𝔨 ⊔
      ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule = ⊤}) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  set 𝔤x : M → Submodule ℝ (GroupLieAlgebra I G) := fun x ↦
    ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule
  have hfin : (range 𝔤x).Finite := finite_range_isotropy_fundamental
  -- The set of `x` with `𝔨 + 𝔤_x = 𝔤` is closed: it is a finite union of sets `{x | S ⊆ 𝔤_x}`.
  have hclosed (S : Submodule ℝ (GroupLieAlgebra I G)) : IsClosed {x | S ≤ 𝔤x x} := by
    have : {x | S ≤ 𝔤x x} = ⋂ ξ ∈ S, ⋂ s : ℝ, {x | mulInvariantExp (I := I) (s • ξ) • x = x} := by
      ext x
      simp only [mem_iInter]
      exact forall₂_congr fun ξ _ ↦ Lie.mem_isotropy_fundamental_iff
    rw [this]
    exact isClosed_biInter fun ξ _ ↦ isClosed_iInter fun s ↦
      isClosed_eq (continuous_const_smul _) continuous_id
  have hF : IsClosed {x | 𝔨 ⊔ 𝔤x x = ⊤} := by
    have : {x | 𝔨 ⊔ 𝔤x x = ⊤} = ⋃ S ∈ {S ∈ range 𝔤x | 𝔨 ⊔ S = ⊤}, {x | S ≤ 𝔤x x} := by
      ext x
      simp only [mem_iUnion, exists_prop]
      exact ⟨fun hx ↦ ⟨𝔤x x, ⟨mem_range_self x, hx⟩, le_refl (𝔤x x)⟩,
        fun ⟨S, hS, hx⟩ ↦ top_le_iff.1 (hS.2.symm.le.trans (sup_le_sup_left hx 𝔨))⟩
    rw [this]
    exact (hfin.subset (sep_subset _ _)).isClosed_biUnion fun S _ ↦ hclosed S
  -- Directions `ξ` outside the finitely many proper subspaces `𝔨 + 𝔤_y` are dense, and for them
  -- `μ^ξ` attains its maximum at a point with `𝔨 + 𝔤_y = 𝔤`.
  rintro _ ⟨x, rfl⟩
  have : Finite {S ∈ range 𝔤x | 𝔨 ⊔ S ≠ ⊤} := (hfin.subset (sep_subset _ _)).to_subtype
  refine hF.isCompact.mem_convexHull_image_of_dense
    (fun ξ ↦ (h.contMDiff ξ).continuous.continuousOn)
    (Submodule.dense_iInter_compl (p := fun S : {S ∈ range 𝔤x | 𝔨 ⊔ S ≠ ⊤} ↦ 𝔨 ⊔ S.val)
      (fun S ↦ Submodule.isClosed_of_finiteDimensional _) fun S ↦ S.property.2) fun ξ hξ ↦ ?_
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩
    (h.contMDiff ξ).continuous.continuousOn
  refine ⟨y, ?_, hy (mem_univ x)⟩
  by_contra hne
  exact mem_iInter.1 hξ ⟨𝔤x y, mem_range_self y, hne⟩
    ((h.mem_criticalPoints_iff_mem_sup_isotropy (h𝔨 y) ξ).1
      (hy.mem_criticalPoints BoundarylessManifold.isInteriorPoint))

/-! ### Global convexity -/

section Global

variable [PreconnectedSpace M]

/-- **Convexity of presymplectic torus moment maps.** Let a compact commutative Lie group `G` act
smoothly on a compact preconnected manifold `M` without boundary, preserving a closed two-form `σ`
whose kernel at every point `y` is `{κ_M(y) | κ ∈ 𝔨}`, for a subspace `𝔨 ⊆ 𝔤`, with moment map `μ`.
Then the image of `μ` is convex. -/
theorem convex_range_of_ker_bilinFormAt_eq [CompactSpace M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsClosed)
    (h𝔨 : ∀ x, LinearMap.ker (σ.bilinFormAt x) =
      𝔨.map ((InfinitesimalAction.fundamental I G I' M).eval x))
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    Convex ℝ (range μ) := by
  have hc := h.contMDiff_toContinuousLinearMap.continuous.isProperMap.convex_range_of_isConvexChart
    (h.exists_isConvexChart_of_ker_bilinFormAt_eq hσ h𝔨 hG)
  exact (LinearMap.convex_range_toContinuousLinearMap_iff (W := E)).1 hc

/-- **Connectedness of the fibres of presymplectic torus moment maps.** Let a compact commutative
Lie group `G` act smoothly on a compact preconnected manifold `M` without boundary, preserving a
closed two-form `σ` whose kernel at every point `y` is `{κ_M(y) | κ ∈ 𝔨}`, for a subspace `𝔨 ⊆ 𝔤`,
with moment map `μ`. Then every fibre of `μ` is preconnected, so connected when nonempty. -/
theorem isPreconnected_preimage_singleton_of_ker_bilinFormAt_eq [CompactSpace M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsClosed)
    (h𝔨 : ∀ x, LinearMap.ker (σ.bilinFormAt x) =
      𝔨.map ((InfinitesimalAction.fundamental I G I' M).eval x))
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
    IsPreconnected (μ ⁻¹' {ν}) := by
  convert h.contMDiff_toContinuousLinearMap.continuous.isProperMap
    |>.isPreconnected_preimage_singleton_of_isConvexChart
      (h.exists_isConvexChart_of_ker_bilinFormAt_eq hσ h𝔨 hG)
      (LinearMap.toContinuousLinearMap ν) using 1
  ext x
  exact (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).injective.eq_iff.symm

/-- **The convexity theorem for presymplectic torus actions.** Let a compact commutative Lie group
`G` act smoothly on a compact preconnected manifold `M` without boundary, preserving a closed
two-form `σ` whose kernel at every point `y` is `{κ_M(y) | κ ∈ 𝔨}`, for a subspace `𝔨 ⊆ 𝔤`, with
moment map `μ`. Then `μ(M) = conv μ({x | 𝔨 + 𝔤_x = 𝔤})`. For `𝔨 = 0` these are the points with open
stabilizer, the fixed points when `G` is connected. -/
theorem range_eq_convexHull_image_setOf_sup_isotropy_eq_top [CompactSpace M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsClosed)
    (h𝔨 : ∀ x, LinearMap.ker (σ.bilinFormAt x) =
      𝔨.map ((InfinitesimalAction.fundamental I G I' M).eval x))
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    range μ = convexHull ℝ (μ '' {x | 𝔨 ⊔
      ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule = ⊤}) :=
  (h.range_subset_convexHull_image_setOf_sup_isotropy_eq_top h𝔨).antisymm
    (convexHull_min (image_subset_range μ _) (h.convex_range_of_ker_bilinFormAt_eq hσ h𝔨 hG))

variable {W : Set (StrongDual ℝ E)}

omit [I'.Boundaryless] [T2Space M] [IsManifold I' ∞ M] [PreconnectedSpace M] in
/-- A space with a proper map to an open subset of a finite-dimensional space is `σ`-compact. -/
private theorem sigmaCompactSpace_of_isProperMap_codRestrict (hW : IsOpen W)
    {f : M → StrongDual ℝ E} {hfW : ∀ y, f y ∈ W} (hf : IsProperMap (W.codRestrict f hfW)) :
    SigmaCompactSpace M := by
  have : LocallyCompactSpace W := hW.locallyCompactSpace
  exact ⟨⟨fun n ↦ W.codRestrict f hfW ⁻¹' compactCovering W n,
    fun n ↦ hf.isCompact_preimage (isCompact_compactCovering W n),
    by rw [← preimage_iUnion, iUnion_compactCovering, preimage_univ]⟩⟩

/-- **Convexity of presymplectic torus moment maps proper into a convex open set.** Let a compact
commutative Lie group `G` act smoothly on a preconnected manifold `M` without boundary, not
necessarily compact, preserving a closed two-form `σ` whose kernel at every point `y` is
`{κ_M(y) | κ ∈ 𝔨}`, for a subspace `𝔨 ⊆ 𝔤`, with moment map `μ`. If `μ`, read in the continuous dual
`𝔤*`, takes values in a convex open set `W` and is proper as a map to `W`, then its image is
convex. -/
theorem convex_range_toContinuousLinearMap_of_codRestrict_of_ker_bilinFormAt_eq
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsClosed)
    (h𝔨 : ∀ x, LinearMap.ker (σ.bilinFormAt x) =
      𝔨.map ((InfinitesimalAction.fundamental I G I' M).eval x))
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hW : IsOpen W) (hWc : Convex ℝ W)
    {hμW : ∀ y, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ∈ W}
    (hμ : IsProperMap (W.codRestrict
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) hμW)) :
    Convex ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) :=
  have := sigmaCompactSpace_of_isProperMap_codRestrict hW hμ
  hμ.convex_range_of_codRestrict_of_isConvexChart hW hWc
    (h.exists_isConvexChart_of_ker_bilinFormAt_eq hσ h𝔨 hG)

/-- **Connectedness of the fibres of presymplectic torus moment maps proper into a convex open
set.** Let a compact commutative Lie group `G` act smoothly on a preconnected manifold `M` without
boundary, not necessarily compact, preserving a closed two-form `σ` whose kernel at every point `y`
is `{κ_M(y) | κ ∈ 𝔨}`, for a subspace `𝔨 ⊆ 𝔤`, with moment map `μ`. If `μ`, read in the continuous
dual `𝔤*`, takes values in a convex open set `W` and is proper as a map to `W`, then every fibre of
`μ` is preconnected, so connected when nonempty. -/
theorem isPreconnected_preimage_singleton_toContinuousLinearMap_of_codRestrict_of_ker_bilinFormAt_eq
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsClosed)
    (h𝔨 : ∀ x, LinearMap.ker (σ.bilinFormAt x) =
      𝔨.map ((InfinitesimalAction.fundamental I G I' M).eval x))
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hW : IsOpen W) (hWc : Convex ℝ W)
    {hμW : ∀ y, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ∈ W}
    (hμ : IsProperMap (W.codRestrict
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) hμW))
    (ν : StrongDual ℝ E) :
    IsPreconnected
      ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' {ν}) :=
  have := sigmaCompactSpace_of_isProperMap_codRestrict hW hμ
  hμ.isPreconnected_preimage_singleton_of_codRestrict_of_isConvexChart hW hWc
    (h.exists_isConvexChart_of_ker_bilinFormAt_eq hσ h𝔨 hG) ν

end Global

/-! ### Orbit spaces

Let `K` be a subgroup of `G` for which `μ` descends to a map `μK` on the orbit space `M/K`. The
following corollaries transfer the theorems above to `μK`. They concern the topological space `M/K`
with its action of `G ⧸ K`; no orbifold structure on `M/K` is used or constructed. -/

section OrbitSpace

variable [CompactSpace M] [PreconnectedSpace M] {K : Subgroup G}
  {μK : orbitRel.Quotient K M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **Convexity on the orbit space of a presymplectic torus action.** Let a compact commutative Lie
group `G` act smoothly on a compact preconnected manifold `M` without boundary, preserving a closed
two-form `σ` whose kernel at every point `y` is `{κ_M(y) | κ ∈ 𝔨}`, for a subspace `𝔨 ⊆ 𝔤`, with a
moment map that descends to a map `μK` on the orbit space `M/K` of a subgroup `K`. Then the image of
`μK` is convex. -/
theorem convex_range_orbitRelQuotient
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsClosed)
    (h𝔨 : ∀ x, LinearMap.ker (σ.bilinFormAt x) =
      𝔨.map ((InfinitesimalAction.fundamental I G I' M).eval x))
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμK : ∀ x : M, μK (Quotient.mk'' x) = μ x) :
    Convex ℝ (range μK) := by
  rw [← Quotient.mk''_surjective.range_comp μK, show μK ∘ Quotient.mk'' = μ from funext hμK]
  exact h.convex_range_of_ker_bilinFormAt_eq hσ h𝔨 hG

/-- **Connected fibres on the orbit space of a presymplectic torus action.** Let a compact
commutative Lie group `G` act smoothly on a compact preconnected manifold `M` without boundary,
preserving a closed two-form `σ` whose kernel at every point `y` is `{κ_M(y) | κ ∈ 𝔨}`, for a
subspace `𝔨 ⊆ 𝔤`, with a moment map that descends to a map `μK` on the orbit space `M/K` of a
subgroup `K`. Then every fibre of `μK` is preconnected, so connected when nonempty. -/
theorem isPreconnected_preimage_singleton_orbitRelQuotient
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsClosed)
    (h𝔨 : ∀ x, LinearMap.ker (σ.bilinFormAt x) =
      𝔨.map ((InfinitesimalAction.fundamental I G I' M).eval x))
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμK : ∀ x : M, μK (Quotient.mk'' x) = μ x) (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
    IsPreconnected (μK ⁻¹' {ν}) := by
  rw [← image_preimage_eq (μK ⁻¹' {ν}) Quotient.mk''_surjective, ← preimage_comp,
    show μK ∘ Quotient.mk'' = μ from funext hμK]
  exact (h.isPreconnected_preimage_singleton_of_ker_bilinFormAt_eq hσ h𝔨 hG ν).image _
    continuous_quotient_mk'.continuousOn

/-- **The image of the induced map on the orbit space as a convex hull.** This is the orbit space
form of `range_eq_convexHull_image_setOf_sup_isotropy_eq_top`. Let a compact connected commutative
Lie group `G`, a torus, act smoothly on a compact preconnected manifold `M` without boundary,
preserving a closed two-form `σ` whose kernel at every point `y` is `{κ_M(y) | κ ∈ 𝔨}`, for a
subspace `𝔨 ⊆ 𝔤`, with a moment map that descends to a map `μK` on the orbit space `M/K` of a
subgroup `K`. If `K` contains the exponentials of the elements of `𝔨`, then the image of `μK` is the
convex hull of its values at the fixed points of `G ⧸ K` in `M/K`. -/
theorem range_eq_convexHull_image_fixedPoints_orbitRelQuotient [T2Space G] [PreconnectedSpace G]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsClosed)
    (h𝔨 : ∀ x, LinearMap.ker (σ.bilinFormAt x) =
      𝔨.map ((InfinitesimalAction.fundamental I G I' M).eval x))
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hK : ∀ ξ ∈ 𝔨, mulInvariantExp (I := I) (ξ : GroupLieAlgebra I G) ∈ K)
    (hμK : ∀ x : M, μK (Quotient.mk'' x) = μ x) :
    range μK = convexHull ℝ (μK '' fixedPoints (G ⧸ K) (orbitRel.Quotient K M)) := by
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  refine Subset.antisymm ?_ (convexHull_min (image_subset_range μK _)
    (h.convex_range_orbitRelQuotient hσ h𝔨 hG hμK))
  have hrange : range μK = range μ := by
    rw [← Quotient.mk''_surjective.range_comp μK, show μK ∘ Quotient.mk'' = μ from funext hμK]
  rw [hrange]
  refine (h.range_subset_convexHull_image_setOf_sup_isotropy_eq_top h𝔨).trans (convexHull_mono ?_)
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨Quotient.mk'' x, fun q ↦ ?_, hμK x⟩
  -- Write `g = exp (κ + η)` with `κ ∈ 𝔨` and `η ∈ 𝔤ₓ`; then `g • x = exp κ • x`.
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨ξ, rfl⟩ := mulInvariantExp_surjective (I := I) (G := G) g
  obtain ⟨κ, hκ, η, hη, rfl⟩ := Submodule.mem_sup.1
    ((mem_ofPred_eq.mp hx).ge (Submodule.mem_top (x := ξ)))
  have hηx : mulInvariantExp (I := I) η • x = x := by
    simpa only [one_smul, mem_stabilizer_iff] using Lie.mem_isotropy_fundamental_iff.1 hη 1
  rw [orbitRel.Quotient.mk_smul_mk, GroupLieAlgebra.mulInvariantExp_add κ η, mul_smul, hηx]
  exact orbitRel.Quotient.quotient_smul_eq (g := (⟨_, hK κ hκ⟩ : K))

end OrbitSpace

end IsMomentMap

end TauCeti.SmoothTwoForm
