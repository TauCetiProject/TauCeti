/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import TauCeti.Geometry.Symplectic.ExistsCompatible

/-!
# The complex orientation is constant in a family of almost complex structures

An almost complex structure `J` orients its manifold: the bases `(v₁, J v₁, …, vₙ, J vₙ)` are
positive. This file proves that the orientation does not change in a smooth family `J_p` of almost
complex structures with a connected parameter space, such as a path
(`TauCeti.ContMDiffAlmostComplexStructureFamily.orientation_freezeSmooth_eq`).

The orientation of a complex structure on a vector space is the symplectic orientation of every
symplectic form which tames it, and tameness is an open condition. So the orientation is locally
constant in continuous families of complex structures on one vector space
(`TauCeti.AlmostComplexStructure.eventually_orientation_eq_of_continuousAt`), and this is applied to
the restrictions of `J_p` to one tangent space.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford University
  Press (2017), Section 2.5 (complex structures on vector spaces and their orientations).
-/

public section

open Bundle Filter Module
open scoped ContDiff Manifold Topology

namespace TauCeti

/-- **The orientation of a complex structure is locally constant.** In a family of complex
structures on a finite-dimensional real vector space which is continuous at `x`, the structures at
points near `x` induce the orientation of the structure at `x`. -/
theorem AlmostComplexStructure.eventually_orientation_eq_of_continuousAt {X V : Type*}
    [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {J : X → AlmostComplexStructure V} {x : X}
    (hJ : ContinuousAt (fun y ↦ LinearMap.toContinuousLinearMap (J y).toLinearMap) x) {k : ℕ}
    (hk : finrank ℝ V = k) :
    ∀ᶠ y in 𝓝 x, (J y).orientation hk = (J x).orientation hk := by
  obtain ⟨σ, hσ⟩ := (J x).exists_tames
  filter_upwards [hσ.eventually_of_continuousAt hJ] with y hy
  rw [AlmostComplexStructure.orientation_eq_of_tames hy,
    AlmostComplexStructure.orientation_eq_of_tames hσ]

namespace ContMDiffAlmostComplexStructureFamily

variable {E H M EP HP P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  (J : ContMDiffAlmostComplexStructureFamily I M IP P ⊤)

/-- **The complex orientation is constant in connected families.** The members of a smooth family of
almost complex structures on `M` with a connected parameter space induce the same orientation. -/
theorem orientation_freezeSmooth_eq [PreconnectedSpace P] {k : ℕ} (hk : finrank ℝ E = k)
    (p q : P) : (J.freezeSmooth p).orientation hk = (J.freezeSmooth q).orientation hk := by
  refine Manifold.Orientation.ext fun x ↦ ?_
  rw [SmoothAlmostComplexStructure.orientationAt_orientation,
    SmoothAlmostComplexStructure.orientationAt_orientation]
  have hloc : IsLocallyConstant fun p ↦
      ((J.freezeSmooth p).almostComplexStructureAt x).orientation hk := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun p ↦ ?_
    -- The tangent space at `x` carries the norm of the model space `E`.
    let J' : P → AlmostComplexStructure E := fun p ↦ (J.freezeSmooth p).almostComplexStructureAt x
    refine AlmostComplexStructure.eventually_orientation_eq_of_continuousAt (J := J') ?_ hk
    have hc : Continuous fun p ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x
          (J.tangentEndomorphism (p, x)) :=
      J.contMDiff_tangentEndomorphism.continuous.comp (Continuous.prodMk_left x)
    have hc' := (FiberBundle.totalSpaceMk_isInducing (E →L[ℝ] E)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x).continuous_iff.2 hc
    refine (hc'.congr fun p ↦ ContinuousLinearMap.ext fun v ↦ ?_).continuousAt
    refine .trans ?_ ((J.freezeSmooth p).almostComplexStructureAt_apply x v).symm
    rw [freezeSmooth_toEndomorphism]
    exact (J.freeze_apply p x v).symm
  exact hloc.apply_eq_of_preconnectedSpace p q

end ContMDiffAlmostComplexStructureFamily

end TauCeti
