/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Basic
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Isotropy

/-!
# The interior of the moment image of a toric orbifold

Let `σ`, `π : G → T` and `μ : P → 𝔱*` be a presentation of a symplectic toric orbifold `P / K`
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`), where `K` is the kernel of `π`. The points
of `P` with trivial isotropy algebra lie over the interior of the image of `μ`, since `μ` is a
submersion there. If `G` acts properly on `P` and `P / K` is connected, it follows that the image
of `μ` lies in the closure of its interior: the points of `P` with trivial stabilizer in `G` are
dense (`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.dense_setOf_stabilizer_eq_bot`).

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`.

* `mem_interior_range_of_isotropy_eq_bot`: the points with trivial isotropy algebra lie over the
  interior of the image of `μ`.
* `range_subset_closure_interior_range`: the interior of the image of `μ` is dense in the image.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Section 7.
-/

public section

open Filter Function Manifold Module MulAction Set Topology
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET]
  [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT}
  {T : Type*} [TopologicalSpace T] [ChartedSpace HT T] [CommGroup T] [LieGroup IT ∞ T]
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [MulAction G P] [ContMDiffSMul I IP ∞ G P]
  {σ : SmoothTwoForm IP P} {π : G →* T} {μ : P → Dual ℝ (GroupLieAlgebra IT T)}

omit [I.Boundaryless] [LieGroup IT ∞ T] in
/-- **Points with trivial isotropy algebra lie over the interior of the moment image.** If the
isotropy algebra `𝔤_x` of a point `x` of a toric orbifold presentation is trivial, then `μ x` lies
in the interior of the image of the moment map. Indeed no nonzero component of `μ` is critical at
`x` (`mem_criticalPoints_iff`), so the derivative of `μ` at `x` is surjective and `μ` is a
submersion at `x`. -/
theorem mem_interior_range_of_isotropy_eq_bot (h : σ.IsToricOrbifoldPresentation I π μ) {x : P}
    (hx : (InfinitesimalAction.fundamental I G IP P).isotropy x = ⊥) :
    (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ ET) ∈
      interior (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) := by
  set c : P → StrongDual ℝ ET := fun y ↦ LinearMap.toContinuousLinearMap (μ y)
  have hc : MDifferentiableAt IP 𝓘(ℝ, StrongDual ℝ ET) c x :=
    h.contMDiff_toContinuousLinearMap.mdifferentiableAt (by simp)
  -- The derivative of `μ` at `x`, read as a pairing of `T_x P` with `𝔱`, has injective flip: a
  -- vector `τ ∈ 𝔱` annihilating its image makes the component `⟨μ, τ⟩` critical at `x`.
  let B : TangentSpace IP x →ₗ[ℝ] ET →ₗ[ℝ] ℝ :=
    (ContinuousLinearMap.coeLM ℝ).comp (mvfderiv IP c x).toLinearMap
  have hB : Injective B.flip := by
    refine (injective_iff_map_eq_zero _).2 fun τ hτ ↦ ?_
    have hcrit : x ∈ criticalPoints IP fun y ↦ μ y τ := by
      rw [mem_criticalPoints]
      ext v
      exact ((ContinuousLinearMap.apply ℝ ℝ τ).mvfderiv_comp_apply hc v).trans
        (LinearMap.congr_fun hτ v)
    obtain ⟨ξ, hξ, rfl⟩ := h.mem_criticalPoints_iff.1 hcrit
    rw [hx, LieSubalgebra.mem_bot] at hξ
    rw [hξ, map_zero]
    -- `GroupLieAlgebra IT T` is `ET` by definition, so the zero of `𝔱` is the zero of `ET`.
    rfl
  -- So the derivative is surjective, by duality in finite dimension.
  have hs : Surjective (mfderiv IP 𝓘(ℝ, StrongDual ℝ ET) c x) := fun w ↦ by
    obtain ⟨v, hv⟩ := LinearMap.flip_injective_iff₂.1 hB
      (NormedSpace.fromTangentSpace (c x) w : StrongDual ℝ ET).toLinearMap
    have hv' : mvfderiv IP c x v = NormedSpace.fromTangentSpace (c x) w :=
      ContinuousLinearMap.coe_injective hv
    refine ⟨v, ?_⟩
    rw [mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply, hv',
      ContinuousLinearEquiv.symm_apply_apply]
  have hsub := ContMDiffOn.isSubmersionAtOfComplement_of_surjective_mfderiv
    h.contMDiff_toContinuousLinearMap.contMDiffOn isOpen_univ (mem_univ x) (by simp) hs
  exact mem_interior_iff_mem_nhds.2
    (hsub.isSubmersionAt.map_nhds_eq ▸ mem_map.2 (univ_mem' mem_range_self))

/-- **The interior of the moment image of a toric orbifold is dense in it.** Let `σ`, `π : G → T`
and `μ` be a toric orbifold presentation such that `G` acts properly on `P` and the orbifold
`P / K`, where `K` is the kernel of `π`, is connected. Then the image of `μ` lies in the closure of
its interior: the points of `P` with trivial stabilizer are dense and lie over the interior. -/
theorem range_subset_closure_interior_range [ProperSMul G P]
    [PreconnectedSpace (Quotient (orbitRel π.ker P))] (h : σ.IsToricOrbifoldPresentation I π μ) :
    (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) ⊆
      closure (interior
        (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET))) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space P := t2Space_of_properSMul_of_t1Group (G := G)
  rintro _ ⟨y, rfl⟩
  refine closure_mono ?_ (mem_closure_image
    (f := fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET))
    h.contMDiff_toContinuousLinearMap.continuous.continuousAt (h.dense_setOf_stabilizer_eq_bot y))
  rintro _ ⟨z, hz, rfl⟩
  refine h.mem_interior_range_of_isotropy_eq_bot
    (Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot.1 ?_)
  rw [hz.out]
  infer_instance

end TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation
