/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Metric
public import TauCeti.Geometry.Manifold.TubularNeighborhood.ThomClass
public import TauCeti.Topology.VectorBundle.SphereBundle.Compact
public import TauCeti.Topology.VectorBundle.Thom.Collapse

/-!
# The collapse of the ambient manifold onto the Thom space of the normal bundle

Let `f : M → N` be a smooth embedding of a compact manifold into a Riemannian manifold, both without
boundary, and let `ν` be its normal bundle with the metric induced from `N`. Collapsing the
complement of the open unit disc bundle in the tube `TauCeti.SmoothEmbedding.tube` gives a
continuous map

  `N⁺ → Th(ν)`

from the one-point compactification of `N` (`TauCeti.SmoothEmbedding.normalCollapse`). It sends
infinity to the basepoint, and `f x` to the class of the zero vector over `x`. For `N = ℝⁿ` the
source is an `n`-sphere, and this is the collapse map `Sⁿ → Th(ν)` of the Pontryagin–Thom
construction and of Atiyah duality.

The tube is a chosen one. That the homotopy class of the collapse does not depend on the tube or on
the metric is not proved here. For a framed submanifold, the collapse onto the one-point
compactification of `M × V` is `TauCeti.thomCollapse`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, §18.
* M. F. Atiyah, *Thom complexes*, Proceedings of the London Mathematical Society (3) 11 (1961),
  291–310.
-/

public noncomputable section

open Bundle Manifold Set Topology
open scoped ContDiff Manifold

universe w

namespace TauCeti

/-- The zero section of a bundle with a Riemannian metric lies in the unit disc bundle. The zero
vectors are those of the given additive structure on the fibres, which the norm of the metric keeps
definitionally; for the normal bundle that is slow to check in place. -/
theorem zeroSection_mem_discBundle_of_riemannianBundle {B : Type w} {F : Type*} {ν : B → Type w}
    [∀ b, TopologicalSpace (ν b)] [∀ b, AddCommGroup (ν b)] [∀ b, Module ℝ (ν b)]
    [∀ b, IsTopologicalAddGroup (ν b)] [∀ b, ContinuousConstSMul ℝ (ν b)] [RiemannianBundle ν]
    (b : B) : zeroSection F ν b ∈ discBundle F ν :=
  zeroSection_mem_discBundle (F := F) (E := ν) b

end TauCeti

namespace TauCeti.SmoothEmbedding

variable {E H G : Type*} {V P M N : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [I.Boundaryless] [J.Boundaryless] [T2Space N] [SecondCountableTopology N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]

/-- **The collapse onto the Thom space of the normal bundle.** For a smooth embedding `f` of a
compact manifold into a Riemannian manifold `N`, this is the continuous map from the one-point
compactification of `N` to `Th(ν_f)` which sends the image under the tube of a normal vector `v` of
length at most one to the class of `v`, and all other points to the basepoint. The lengths are those
of the metric on `ν_f` induced from `N`. -/
def normalCollapse (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    let ν : M → Type w := fun x ↦ f.isImmersion.NormalSpace x hn
    letI : RiemannianBundle ν := ⟨f.normalRiemannianMetric hn⟩
    C(OnePoint N, thomSpace P ν) := by
  intro hn ν
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let : RiemannianBundle ν := ⟨f.normalRiemannianMetric hn⟩
  refine ⟨thomSpaceCollapse fun v : discBundle P ν ↦ (f.tube hdim v : OnePoint N), ?_⟩
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : IsManifold J (∞ + 1) N := by simpa using (inferInstance : IsManifold J ∞ N)
  let := f.normalSpaceContMDiffVectorBundle (m := ∞) hn (by simp) hdim
  let := f.isContMDiffRiemannianBundle_normalRiemannianMetric (m := ∞) hn (by simp) hdim
  have : IsContinuousRiemannianBundle P ν :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have := compactSpace_discBundle ℝ P ν
  exact continuous_thomSpaceCollapse_onePoint (f.isOpenEmbedding_tube hdim)

/-- The collapse of a normal vector of length at most one, seen in `N` through the tube, is its
class in the Thom space. -/
theorem normalCollapse_tube (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    let ν : M → Type w := fun x ↦ f.isImmersion.NormalSpace x hn
    letI : RiemannianBundle ν := ⟨f.normalRiemannianMetric hn⟩
    ∀ v : discBundle P ν,
      f.normalCollapse hdim (f.tube hdim v : OnePoint N) = thomSpaceπ P ν v := by
  intro hn ν v
  let := f.normalSpaceFiberBundle hn hdim
  let : RiemannianBundle ν := ⟨f.normalRiemannianMetric hn⟩
  exact thomSpaceCollapse_apply (F := P) (E := ν)
    (j := fun v ↦ (f.tube hdim v : OnePoint N))
    ((OnePoint.coe_injective.comp (f.isOpenEmbedding_tube hdim).injective).comp
      Subtype.val_injective) v

/-- The collapse sends exactly the points outside the open unit disc bundle of the tube to the
basepoint. -/
theorem normalCollapse_eq_basepoint_iff (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    let ν : M → Type w := fun x ↦ f.isImmersion.NormalSpace x hn
    letI : RiemannianBundle ν := ⟨f.normalRiemannianMetric hn⟩
    ∀ y : N, f.normalCollapse hdim (y : OnePoint N) = thomSpaceBasepoint P ν ↔
      ∀ v : TotalSpace P ν, ‖v.snd‖ < 1 → f.tube hdim v ≠ y := by
  intro hn ν y
  let := f.normalSpaceFiberBundle hn hdim
  let : RiemannianBundle ν := ⟨f.normalRiemannianMetric hn⟩
  refine (thomSpaceCollapse_eq_basepoint_iff (F := P) (E := ν)
    (j := fun v ↦ (f.tube hdim v : OnePoint N))
    ((OnePoint.coe_injective.comp (f.isOpenEmbedding_tube hdim).injective).comp
      Subtype.val_injective)).trans ⟨fun h v hv hy ↦ ?_, ?_⟩
  · exact h ⟨⟨v, mem_discBundle.2 hv.le⟩, hv, congrArg _ hy⟩
  · rintro h ⟨v, hv, hy⟩
    exact h v hv (OnePoint.coe_injective hy)

/-- The collapse sends infinity to the basepoint. -/
@[simp]
theorem normalCollapse_infty (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    let ν : M → Type w := fun x ↦ f.isImmersion.NormalSpace x hn
    letI : RiemannianBundle ν := ⟨f.normalRiemannianMetric hn⟩
    f.normalCollapse hdim OnePoint.infty = thomSpaceBasepoint P ν := by
  intro hn ν
  let := f.normalSpaceFiberBundle hn hdim
  let : RiemannianBundle ν := ⟨f.normalRiemannianMetric hn⟩
  exact thomSpaceCollapse_infty (F := P) (E := ν)

/-- The collapse sends the submanifold to the zero section of the normal bundle. -/
@[simp]
theorem normalCollapse_apply (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) (x : M) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    let ν : M → Type w := fun x ↦ f.isImmersion.NormalSpace x hn
    letI : RiemannianBundle ν := ⟨f.normalRiemannianMetric hn⟩
    f.normalCollapse hdim (f x : OnePoint N) =
      thomSpaceπ P ν ⟨zeroSection P ν x, zeroSection_mem_discBundle_of_riemannianBundle x⟩ := by
  intro hn ν
  let := f.normalSpaceFiberBundle hn hdim
  let : RiemannianBundle ν := ⟨f.normalRiemannianMetric hn⟩
  exact (congrArg (fun y : N ↦ f.normalCollapse hdim (y : OnePoint N))
    (f.tube_zeroSection hdim x).symm).trans
    (f.normalCollapse_tube hdim
      ⟨zeroSection P ν x, zeroSection_mem_discBundle_of_riemannianBundle x⟩)

end TauCeti.SmoothEmbedding
