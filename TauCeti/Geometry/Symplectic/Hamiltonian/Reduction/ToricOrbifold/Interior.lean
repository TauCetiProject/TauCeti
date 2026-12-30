/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Basic
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Convexity
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Isotropy

/-!
# The interior of the moment image of a toric orbifold

Let `σ`, `π : G → T` and `μ : P → 𝔱*` be a presentation of a symplectic toric orbifold `P / K`
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`), where `K` is the kernel of `π` and `T` is
compact. If `P / K` is connected, the image of `μ` lies in the closure of its interior: the points
of `P` with trivial stabilizer in `G` are dense
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.dense_setOf_stabilizer_eq_bot`), and they lie
over the interior of the image
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.mem_interior_range_of_isotropy_eq_bot`).

## Main results

* `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.range_subset_closure_interior_range`: the
  interior of the image of `μ` is dense in the image.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Section 7.
-/

public section

open Function Module MulAction Set Topology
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
  [CompactSpace T]
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [MulAction G P] [ContMDiffSMul I IP ∞ G P]
  {σ : SmoothTwoForm IP P} {π : G →* T} {μ : P → Dual ℝ (GroupLieAlgebra IT T)}

/-- **The interior of the moment image of a toric orbifold is dense in it.** Let `σ`, `π : G → T`
and `μ` be a toric orbifold presentation with `T` compact, such that the orbifold `P / K`, where `K`
is the kernel of `π`, is connected. Then the image of `μ` lies in the closure of its interior: the
points of `P` with trivial stabilizer are dense and lie over the interior. -/
theorem range_subset_closure_interior_range [PreconnectedSpace (Quotient (orbitRel π.ker P))]
    (h : σ.IsToricOrbifoldPresentation I π μ) :
    (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) ⊆
      closure (interior
        (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET))) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have := h.properSMul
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
