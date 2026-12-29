/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.LocalToGlobal
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Basic
import TauCeti.Analysis.Convex.DualHull
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Character
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.NormalQuotient
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Restrict
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity.Presymplectic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp
import TauCeti.Topology.Algebra.ProperAction.Orbit

/-!
# Convexity of the moment map of a toric orbifold presentation

Let `σ`, `π : G → T` and `μ : P → 𝔱*` be a presentation of a symplectic toric orbifold `P / K`
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`), where `K` is the kernel of `π` and `T` is
compact. If `P / K` is compact and connected, this file proves the convexity theorem of Lerman and
Tolman for it: the image of `μ` is convex, and the fibres of the map induced by `μ` on `P / K` are
preconnected.

The convexity theorem for étale presentations of an orbifold, in
`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity.Orbifold`, assumes that the torus acts
on the manifold of objects of the presentation. Here no action of `T` on `P`, or on a manifold of
slices for `K`, is required: `T` acts on the orbit space `P / K`, and the proof uses the action on
`P` of the extension `G` of `T` by `K`. This covers Delzant's construction and the frame bundle of
an orbifold.

## The proof

The proof is by the local-to-global principle on `P / K`, so the point is to find a convexity chart
at the class of every `x ∈ P`. The isotropy group at this class of the action of `T` is the image of
the stabilizer `G_x`, which is compact since `G` acts properly. Let `A` be the identity component of
`G_x`. Commutators in `A` lie in the finite group `K ∩ G_x`, because `T` is commutative, so they are
trivial, `A` being connected. So `A` is a torus acting on `P` with fixed point `x`, a finite cover
of the identity component of the isotropy group in `T`. On its Lie algebra `dπ` is injective, with
image the set of `τ ∈ 𝔱` for which the component `⟨μ, τ⟩` is critical at `x`. These are the
hypotheses of the convexity charts on the orbit space of the null directions of `σ`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_isConvexChart_orbitRelQuotient_and_map_nhds_eq`).

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`.

* `exists_isMulCommutative_le_stabilizer`: the torus of a point, a compact commutative subgroup of
  its stabilizer with the same one-parameter subgroups.
* `injective_and_range_groupLieAlgebraMap_comp_subtype`: `dπ` maps the Lie algebra of the torus of
  `x` isomorphically onto the image of the isotropy algebra of `x`.
* `exists_isConvexChart`: every point of `P / K` lies in a convexity chart of the induced map.
* `exists_forall_quotientMk_eq`: `μ` is induced by a map on `P / K`.
* `exists_map_nhds_eq`: `μ` maps the neighbourhoods of `x` onto the neighbourhoods of `μ x` in the
  translate by `μ x` of the local cone, the annihilator of the image of the isotropy algebra at `x`
  plus the cone spanned by the negatives of `dim T` covectors, integral on the periods of the
  stabilizer of `x`.
* `convex_range`: the image of `μ` is convex.
* `isPreconnected_image_preimage_singleton`: the fibres of the induced map on `P / K` are
  preconnected.
* `isMinOn_of_isLocalMin`: a local minimum of a component of `μ` is a global minimum.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Theorems 5.1
  and 5.2 (connected fibres and convexity, proved there by Morse theory).
* J. Hilgert, K.-H. Neeb and W. Plank, *Symplectic convexity theorems and coadjoint orbits*,
  Compositio Math. 94 (1994), 129–180 (the local-to-global principle).
-/

public section

noncomputable section

open Filter Function Module MulAction Set Topology
open scoped ContDiff IsMulCommutative Manifold Pointwise

namespace TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET]
  [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT}
  {T : Type*} [TopologicalSpace T] [ChartedSpace HT T] [CommGroup T] [LieGroup IT ∞ T]
  [CompactSpace T]
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [MulAction G P] [ContMDiffSMul I IP ∞ G P]
  {σ : SmoothTwoForm IP P} {π : G →* T} {μ : P → Dual ℝ (GroupLieAlgebra IT T)}

/-! ### The torus of a point -/

/-- **The torus of a point.** The stabilizer `G_x` of a point of a toric orbifold presentation
contains a compact commutative subgroup with the same one-parameter subgroups: its identity
component. Commutators in `G_x` lie in the kernel of `π`, which meets `G_x` in a finite group, so
they are trivial on the connected group. -/
theorem exists_isMulCommutative_le_stabilizer [T2Space G]
    (h : σ.IsToricOrbifoldPresentation I π μ) (x : P) :
    ∃ A : Subgroup G, IsMulCommutative A ∧ IsCompact (A : Set G) ∧ A ≤ stabilizer G x ∧
      ∀ ξ : GroupLieAlgebra I G, (∀ t : ℝ, mulInvariantExp (I := I) (t • ξ) ∈ A) ↔
        ∀ t : ℝ, mulInvariantExp (I := I) (t • ξ) ∈ stabilizer G x := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := h.properSMul
  have hGx := ProperSMul.isCompact_stabilizer (G := G) x
  have hle := (stabilizer G x).ambientConnectedComponentOfOne_le
  refine ⟨(stabilizer G x).ambientConnectedComponentOfOne, ⟨⟨fun a b ↦ ?_⟩⟩,
    hGx.of_isClosed_subset (Subgroup.isClosed_ambientConnectedComponentOfOne hGx.isClosed) hle, hle,
    fun ξ ↦ ⟨fun hξ t ↦ hle (hξ t), fun hξ ↦
      Subgroup.mem_ambientConnectedComponentOfOne_of_continuous
        (contMDiff_mulInvariantExp_smul ξ).continuous hξ (x₀ := 0) (by simp)⟩⟩
  have := h.finite_stabilizer_ker x
  -- The commutator map, from a connected space to a finite group, is constant.
  let c (p : (stabilizer G x).ambientConnectedComponentOfOne ×
      (stabilizer G x).ambientConnectedComponentOfOne) : stabilizer π.ker x :=
    ⟨⟨(p.1 * p.2 * p.1⁻¹ * p.2⁻¹ : (stabilizer G x).ambientConnectedComponentOfOne), by
      simp only [MonoidHom.mem_ker, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
      rw [mul_comm (π _), mul_inv_cancel_right, mul_inv_cancel]⟩,
      hle (p.1 * p.2 * p.1⁻¹ * p.2⁻¹).property⟩
  have hc : Continuous c := .subtype_mk (.subtype_mk (by fun_prop) _) _
  have h1 := congrArg (fun z : stabilizer π.ker x ↦ ((z : π.ker) : G))
    (hc.isConst_of_preconnectedSpace (a, b) (1, 1))
  refine Subtype.ext ?_
  simpa [c, mul_inv_eq_iff_eq_mul] using h1

omit [CompactSpace T] in
/-- **The Lie algebra of the torus of a point.** Let `A ≤ G` be a subgroup with the same
one-parameter subgroups as the stabilizer `G_x`, such as the torus of `x` in
`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_isMulCommutative_le_stabilizer`. Then
`dπ` maps the Lie algebra of `A` isomorphically onto the image of the isotropy algebra `𝔤_x`. -/
theorem injective_and_range_groupLieAlgebraMap_comp_subtype [T2Space G]
    (h : σ.IsToricOrbifoldPresentation I π μ) {x : P} {A : Subgroup G}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (d : Lie.EmbeddedLieSubgroupData I A F)
    (hA : ∀ ξ : GroupLieAlgebra I G, (∀ t : ℝ, mulInvariantExp (I := I) (t • ξ) ∈ A) ↔
      ∀ t : ℝ, mulInvariantExp (I := I) (t • ξ) ∈ stabilizer G x) :
    letI := d.chartedSpace
    Injective ((π.groupLieAlgebraMap I IT).comp (A.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I)) ∧
      range ((π.groupLieAlgebraMap I IT).comp (A.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I)) =
        π.groupLieAlgebraMap I IT '' (InfinitesimalAction.fundamental I G IP P).isotropy x := by
  let _ := d.chartedSpace
  have hrange (ξ : GroupLieAlgebra I G) : ξ ∈ (A.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).range ↔
      ξ ∈ (InfinitesimalAction.fundamental I G IP P).isotropy x := by
    rw [d.mem_range_groupLieAlgebraMap_subtype_iff, hA, Lie.mem_isotropy_fundamental_iff]
  exact ⟨fun η η' hη ↦ d.injective_groupLieAlgebraMap_subtype
    (h.injOn_groupLieAlgebraMap_isotropy x ((hrange _).1 ⟨η, rfl⟩) ((hrange _).1 ⟨η', rfl⟩) hη),
    Set.ext fun τ ↦ ⟨fun ⟨η, hη⟩ ↦ ⟨_, (hrange _).1 ⟨η, rfl⟩, hη⟩, fun ⟨ξ, hξ, hξτ⟩ ↦
      let ⟨η, hη⟩ := (hrange ξ).2 hξ; ⟨η, (congrArg _ hη).trans hξτ⟩⟩⟩

/-! ### Convexity charts and local cones -/

/-- The convexity chart and the local cone at a point of a toric orbifold presentation. -/
private theorem exists_isConvexChart_and_map_nhds_eq [IP.Boundaryless] [T2Space G]
    (h : σ.IsToricOrbifoldPresentation I π μ)
    {μ' : Quotient (orbitRel π.ker P) → Dual ℝ (GroupLieAlgebra IT T)}
    (hμ' : ∀ x, μ' (Quotient.mk _ x) = μ x) (x : P) :
    (∃ U, Quotient.mk (orbitRel π.ker P) x ∈ U ∧
      IsConvexChart (fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ ET)) U) ∧
    ∃ α : Fin (finrank ℝ ET) → StrongDual ℝ ET,
      (∀ ξ ∈ (InfinitesimalAction.fundamental I G IP P).isotropy x,
        mulInvariantExp (I := I) ((2 * Real.pi) • ξ) = 1 →
          ∀ k, ∃ z : ℤ, α k (π.groupLieAlgebraMap I IT ξ) = z) ∧
      map (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) (𝓝 x) =
        𝓝[(LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ ET) +ᵥ
          ({ν : StrongDual ℝ ET | ∀ ξ ∈ (InfinitesimalAction.fundamental I G IP P).isotropy x,
            ν (π.groupLieAlgebraMap I IT ξ) = 0} + range (weightMomentMap α))]
          (LinearMap.toContinuousLinearMap (μ x)) := by
  have := h.properSMul
  have : T2Space P := t2Space_of_properSMul_of_t1Group (G := G)
  -- The kernel `K` of `π`, a Lie group acting on `P`.
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) h.isClosed_ker
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := IP) (M := P)
  -- The torus `A` of `x`, a compact commutative Lie group fixing `x`.
  obtain ⟨A, _, hA, hAx, hAexp⟩ := h.exists_isMulCommutative_le_stabilizer x
  let dA := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hA.isClosed
  let _ := dA.chartedSpace
  have := dA.lieGroup
  have := dA.contMDiffSMul (I'' := IP) (M := P)
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  let FA := (Lie.lieSubalgebraOfSubgroup (I := I) A).toSubmodule
  -- Its Lie algebra maps onto `𝔤_x`, on which `dπ` is injective.
  have hrange (ξ : GroupLieAlgebra I G) : ξ ∈ (A.subtype.groupLieAlgebraMap 𝓘(ℝ, FA) I).range ↔
      ξ ∈ (InfinitesimalAction.fundamental I G IP P).isotropy x := by
    rw [dA.mem_range_groupLieAlgebraMap_subtype_iff, hAexp, Lie.mem_isotropy_fundamental_iff]
  let i : FA →L[ℝ] ET := (π.groupLieAlgebraMap I IT).comp (A.subtype.groupLieAlgebraMap 𝓘(ℝ, FA) I)
  obtain ⟨hi, himage⟩ : Injective i ∧ range i = π.groupLieAlgebraMap I IT ''
      (InfinitesimalAction.fundamental I G IP P).isotropy x :=
    h.injective_and_range_groupLieAlgebraMap_comp_subtype dA hAexp
  obtain ⟨n, χ, β, hn, hχ, hU, hnhds⟩ :=
    (h.isEquivariantMomentMap.toIsMomentMap.comp_monoidHom A.subtype
      (dA.contMDiff_subtypeVal.mdifferentiableAt (by simp)) fun _ _ ↦ rfl)
      |>.exists_isConvexChart_orbitRelQuotient_and_map_nhds_eq 𝓘(ℝ, _) h.isClosed
        (h.ker_bilinFormAt_eq_orbitTangent d) (h.isotropy_ker_eq_bot d x)
        (fun a ↦ h.mpullback_smul a) (fun a ↦ hAx a.property) h.contMDiff_toContinuousLinearMap
        (f' := fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ ET))
        (fun a y ↦ congrArg _ (h.apply_smul_eq (a : G) y)) (fun y ↦ congrArg _ (hμ' y)) hi
        -- `μ y` read on `ET`, the model space of `GroupLieAlgebra IT T`, is `μ y` by definition.
        (fun _ _ ↦ rfl) fun τ hτ ↦ himage.ge (h.mem_criticalPoints_iff.1 hτ)
  -- The number of weights is half of `dim P - dim K = 2 dim T`.
  have hdim := Subgroup.finrank_add_finrank_of_ker_eq ⟨π, h.contMDiff_hom⟩ rfl h.surjective_hom
    h.surjective_groupLieAlgebraMap d
  obtain rfl : n = finrank ℝ ET := by have := h.finrank_eq; omega
  -- Through a left inverse `r` of `i`, the cone is the annihilator of `dπ(𝔤_x)` plus a weight cone.
  obtain ⟨r, hr⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  refine ⟨hU, fun k ↦ (β k).comp r, fun ξ hξ hexp k ↦ ?_, hnhds.trans ?_⟩
  · -- If `ξ` is the image of `η` in the Lie algebra of `A`, then `exp (2π η) = 1`.
    obtain ⟨η, rfl⟩ := (hrange ξ).2 hξ
    have hη : mulInvariantExp (I := 𝓘(ℝ, FA)) (G := A) ((2 * Real.pi) • η) = 1 := by
      refine A.subtype_injective ?_
      rwa [A.subtype.map_mulInvariantExp dA.contMDiff_subtypeVal, map_smul, map_one]
    obtain ⟨m, hm⟩ := (χ k).exists_apply_eq_intCast_of_mulInvariantExp_two_pi_smul_eq_one (hχ k) hη
    exact ⟨m, (congrArg (β k) (hr η)).trans hm⟩
  rw [← coe_ker_precomp_add_range_weightMomentMap hr β]
  congr 4 with ν
  rw [SetLike.mem_coe, ContinuousLinearMap.mem_ker_precomp_iff, mem_ofPred_eq,
    ← forall_mem_range (p := fun τ ↦ ν τ = 0), himage]
  exact forall_mem_image

variable [IP.Boundaryless]

/-- **Convexity charts on a toric orbifold.** Let `σ`, `π : G → T` and `μ` be a toric orbifold
presentation with `T` compact, and let `μ'` be the map induced by `μ` on the orbifold `P / K`,
where `K` is the kernel of `π`. Then every point of `P / K` lies in a convexity chart of `μ'`,
read in the continuous dual of `𝔱`. -/
theorem exists_isConvexChart (h : σ.IsToricOrbifoldPresentation I π μ)
    {μ' : Quotient (orbitRel π.ker P) → Dual ℝ (GroupLieAlgebra IT T)}
    (hμ' : ∀ x, μ' (Quotient.mk _ x) = μ x) (q : Quotient (orbitRel π.ker P)) :
    ∃ U, q ∈ U ∧
      IsConvexChart (fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ ET)) U := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  induction q using Quotient.inductionOn with
  | h x => exact (h.exists_isConvexChart_and_map_nhds_eq hμ' x).1

omit [I.Boundaryless] [FiniteDimensional ℝ ET] [CompactSpace T] [IP.Boundaryless] in
/-- The moment map of a toric orbifold presentation is induced by a map on the orbit space of the
kernel. -/
theorem exists_forall_quotientMk_eq (h : σ.IsToricOrbifoldPresentation I π μ) :
    ∃ μ' : Quotient (orbitRel π.ker P) → Dual ℝ (GroupLieAlgebra IT T),
      ∀ x, μ' (Quotient.mk _ x) = μ x :=
  ⟨TauCeti.MulAction.orbitRelQuotientLift μ fun (k : π.ker) y ↦ h.apply_smul_eq (k : G) y,
    fun _ ↦ TauCeti.MulAction.orbitRelQuotientLift_mk _⟩

/-- **The local cone of a toric orbifold.** At every point `x` of a toric orbifold presentation with
`T` compact, there are `dim T` covectors `αₖ ∈ 𝔱*` such that `μ` maps the neighbourhood filter of
`x` onto the neighbourhood filter of `μ x` within the cone `μ x + C`, where `C` is the sum of the
annihilator of the image `dπ(𝔤_x) ⊆ 𝔱` of the isotropy algebra at `x` and of `cone{-αₖ}`. The
covectors are integral on the periods of the stabilizer: `αₖ (dπ ξ)` is an integer if `ξ ∈ 𝔤_x` and
`exp (2π ξ) = 1`. The image `dπ(𝔤_x)` is the Lie algebra of the stabilizer in `T` of the class of
`x`. The proof takes for the `αₖ` extensions to `𝔱` of the weights of the torus of `x` on a slice
for the kernel, which are described in
`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelSlice`. -/
theorem exists_map_nhds_eq [T2Space G] (h : σ.IsToricOrbifoldPresentation I π μ) (x : P) :
    ∃ α : Fin (finrank ℝ ET) → StrongDual ℝ ET,
      (∀ ξ ∈ (InfinitesimalAction.fundamental I G IP P).isotropy x,
        mulInvariantExp (I := I) ((2 * Real.pi) • ξ) = 1 →
          ∀ k, ∃ z : ℤ, α k (π.groupLieAlgebraMap I IT ξ) = z) ∧
      map (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) (𝓝 x) =
        𝓝[(LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ ET) +ᵥ
          ({ν : StrongDual ℝ ET | ∀ ξ ∈ (InfinitesimalAction.fundamental I G IP P).isotropy x,
            ν (π.groupLieAlgebraMap I IT ξ) = 0} + range (weightMomentMap α))]
          (LinearMap.toContinuousLinearMap (μ x)) :=
  let ⟨_, hμ'⟩ := h.exists_forall_quotientMk_eq
  (h.exists_isConvexChart_and_map_nhds_eq hμ' x).2

/-! ### Convexity -/

omit [I.Boundaryless] [LieGroup IT ∞ T] [CompactSpace T] [IP.Boundaryless] in
/-- The map induced by the moment map of a toric orbifold presentation on the orbifold `P / K` is
continuous, read in the continuous dual of `𝔱`. -/
theorem continuous_toContinuousLinearMap_quotient (h : σ.IsToricOrbifoldPresentation I π μ)
    {μ' : Quotient (orbitRel π.ker P) → Dual ℝ (GroupLieAlgebra IT T)}
    (hμ' : ∀ x, μ' (Quotient.mk _ x) = μ x) :
    Continuous fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ ET) := by
  refine isQuotientMap_quotient_mk'.continuous_iff.2 ?_
  exact h.contMDiff_toContinuousLinearMap.continuous.congr fun x ↦ congrArg _ (hμ' x).symm

variable [CompactSpace (Quotient (orbitRel π.ker P))]
  [PreconnectedSpace (Quotient (orbitRel π.ker P))]

/-- **The convexity theorem for toric orbifolds** (Lerman–Tolman). Let `σ`, `π : G → T` and `μ` be a
toric orbifold presentation with `T` compact, such that the orbifold `P / K`, where `K` is the
kernel of `π`, is compact and connected. Then the image of the moment map `μ : P → 𝔱*` is
convex. -/
theorem convex_range (h : σ.IsToricOrbifoldPresentation I π μ) : Convex ℝ (range μ) := by
  obtain ⟨μ', hμ'⟩ := h.exists_forall_quotientMk_eq
  have := h.properSMul_ker
  have hrange : range μ' = range μ := by
    rw [← Quotient.mk_surjective.range_comp μ']
    exact congrArg range (funext hμ')
  rw [← hrange]
  -- `GroupLieAlgebra IT T` is the tangent space of `T` at `1`, which is the model space `ET` by
  -- definition, so the passage between the two duals is the one stated on `ET`.
  exact (LinearMap.convex_range_toContinuousLinearMap_iff (W := ET)).1 <|
    (h.continuous_toContinuousLinearMap_quotient hμ').isProperMap
      |>.convex_range_of_isConvexChart (h.exists_isConvexChart hμ')

/-- **Connectedness of the fibres of the moment map of a toric orbifold** (Lerman–Tolman). Let `σ`,
`π : G → T` and `μ` be a toric orbifold presentation with `T` compact, such that the orbifold
`P / K`, where `K` is the kernel of `π`, is compact and connected. Then the image in `P / K` of
every fibre of `μ` is preconnected. The fibres of `μ` in `P` need not be connected, as `K` need not
be. -/
theorem isPreconnected_image_preimage_singleton (h : σ.IsToricOrbifoldPresentation I π μ)
    (ν : Dual ℝ (GroupLieAlgebra IT T)) :
    IsPreconnected (Quotient.mk (orbitRel π.ker P) '' (μ ⁻¹' {ν})) := by
  obtain ⟨μ', hμ'⟩ := h.exists_forall_quotientMk_eq
  have := h.properSMul_ker
  convert (h.continuous_toContinuousLinearMap_quotient hμ').isProperMap
    |>.isPreconnected_preimage_singleton_of_isConvexChart (h.exists_isConvexChart hμ')
      (LinearMap.toContinuousLinearMap ν) using 1
  have hpre : μ ⁻¹' {ν} = Quotient.mk (orbitRel π.ker P) ⁻¹' (μ' ⁻¹' {ν}) := by
    ext x
    simp only [mem_preimage, hμ']
  rw [hpre, image_preimage_eq _ Quotient.mk_surjective]
  ext q
  -- `GroupLieAlgebra IT T` is the tangent space of `T` at `1`, which is `ET` by definition.
  exact (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := ET) (F' := ℝ)).injective.eq_iff.symm

/-- **Local minima of the components of the moment map of a toric orbifold are global.** Let `σ`,
`π : G → T` and `μ` be a toric orbifold presentation with `T` compact, such that the orbifold
`P / K`, where `K` is the kernel of `π`, is compact and connected. If the component `y ↦ ⟨μ y, τ⟩`
has a local minimum at `x`, then it attains its minimum at `x`. -/
theorem isMinOn_of_isLocalMin (h : σ.IsToricOrbifoldPresentation I π μ)
    {τ : GroupLieAlgebra IT T} {x : P} (hx : IsLocalMin (fun y ↦ μ y τ) x) :
    IsMinOn (fun y ↦ μ y τ) univ x := by
  obtain ⟨μ', hμ'⟩ := h.exists_forall_quotientMk_eq
  have := h.properSMul_ker
  -- The component of the induced map is a linear functional of the induced map. Here
  -- `GroupLieAlgebra IT T` is the tangent space of `T` at `1`, which is `ET` by definition.
  let ℓ : StrongDual ℝ ET →ₗ[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ (show ET from τ)).toLinearMap
  let f' (q : Quotient (orbitRel π.ker P)) : StrongDual ℝ ET :=
    LinearMap.toContinuousLinearMap (μ' q)
  -- Evaluating `μ' q`, read on `ET`, at `τ` is evaluating `μ' q` at `τ`, by definition.
  have hf' (y : P) : (ℓ ∘ f') (Quotient.mk _ y) = μ y τ := congr($(hμ' y) τ)
  -- It has a local minimum at the class of `x`, since the projection to `P / K` is open.
  have hloc : IsLocalMin (ℓ ∘ f') (Quotient.mk (orbitRel π.ker P) x) := by
    rw [IsLocalMin, IsMinFilter, ← MulAction.isOpenQuotientMap_quotientMk.isOpenMap.map_nhds_eq
      continuous_quotient_mk'.continuousAt, eventually_map]
    exact hx.mono fun y hy ↦ by rwa [hf', hf']
  have hmin := IsProperMap.isMinOn_of_isLocalMin_of_isConvexChart
    (ℓ.continuous_of_finiteDimensional.comp
      (h.continuous_toContinuousLinearMap_quotient hμ')).isProperMap (fun q ↦ by
        obtain ⟨U, hqU, hU⟩ := h.exists_isConvexChart hμ' q
        exact ⟨U, hqU, hU.linearMap_comp ℓ⟩) hloc
  intro y _
  have hy := hmin (mem_univ (Quotient.mk (orbitRel π.ker P) y))
  rwa [mem_ofPred_eq, hf', hf'] at hy

end TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation
