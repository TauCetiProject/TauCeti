/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.SmoothForm.Basic
public import TauCeti.RepresentationTheory.Automorphic.SmoothForm.Density
public import TauCeti.RepresentationTheory.Automorphic.SmoothForm.GroupAction
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.AdjointGrowth
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePoints.Components
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteComponents

/-!
# The Fréchet stages of the smooth automorphic forms on the adelic points

Let `G = Spec H` be a smooth affine group over a number field `K`. The smooth automorphic forms on
`G(K)\G(𝔸_K)` of a fixed open level `J`, with a fixed exponent `N` of growth, annihilated by a
fixed ideal `𝔞` of finite codimension in the centre of the enveloping algebra, form the space
`TauCeti.UniformGrowthStage.smoothAutomorphicStage`. By
`TauCeti.UniformGrowthStage.completeSpace_smoothAutomorphicStage` it is a Fréchet space. This file
shows that further general results on these spaces hold for `G(𝔸_K)` without extra hypotheses:

* the smooth automorphic forms are the union of the stages for ideals that are stable under the
  adjoint action, because `∏_w G(K_w)` has finitely many connected components;
* the action of `∏_w G(K_w)` on a stage for a stable ideal has moderate growth, because the matrix
  coefficients of the adjoint representation are bounded by powers of the height
  (`TauCeti.AdelicPoints.AutomorphicData.hasModerateGrowth_tangentAd`);
* automorphic forms are dense: every smooth automorphic form is a limit of automorphic forms of the
  same level and exponent, in the space `TauCeti.UniformGrowthStage`. This does not fix the ideal
  `𝔞`; for density inside a stage see
  `TauCeti.UniformGrowthStage.dense_automorphicForms_smoothAutomorphicStage`.

## Main results

* `TauCeti.AdelicPoints.AutomorphicData.mem_smoothAutomorphicForms_iff_exists_stable_stage`: the
  space is the union of the stages.
* `AutomorphicData.exists_seminorm_smoothAutomorphicStageContRepresentation_le_pow`:
  the action on a stage for a stable ideal has moderate growth.
* `TauCeti.AdelicPoints.AutomorphicData.exists_mem_topologicalClosure_automorphicForms`: density of
  the automorphic forms.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.7.1, p. 23.
* J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  Israel J. Math. 199 (2014), 45–111, §§2.1–2.5.
-/

public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField ContDiff Manifold TensorProduct
open scoped NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints.AutomorphicData

open PointTopology UniformGrowthStage

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ContMDiffMul.boundarylessManifold

universe u
variable {K H : Type u} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.Smooth K H] {d : AutomorphicData K H}
  {J : Subgroup (FiniteAdelicPoints (𝓞 K) K H)} {N : ℝ}
  {𝔞 : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ]
    GroupLieAlgebra (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w))))}

/-- **The action of `∏_w G(K_w)` on a stage has moderate growth**, if the ideal `𝔞` of the stage is
stable under the adjoint action: for every continuous seminorm `p` of the stage there are a
continuous seminorm `q` and an exponent `n` with `p (R(g) f) ≤ d.height (g, 1) ^ n * q f`. -/
theorem exists_seminorm_smoothAutomorphicStageContRepresentation_le_pow
    (h𝔞 : ∀ g, 𝔞.map (Lie.centerAd (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w) g) ≤
      𝔞)
    {p : Seminorm ℂ (smoothAutomorphicStage (infinitePointsModel K H) d.groupHeight
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) J N 𝔞)} (hp : Continuous p) :
    ∃ q : Seminorm ℂ (smoothAutomorphicStage (infinitePointsModel K H) d.groupHeight
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) J N 𝔞), Continuous q ∧ ∃ n : ℕ, ∀ g f,
        p (smoothAutomorphicStageContRepresentation d.groupHeight
          (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) J N h𝔞 g f) ≤
            d.height (g, 1) ^ n * q f := by
  simpa only [coe_groupHeight] using
    UniformGrowthStage.exists_seminorm_smoothAutomorphicStageContRepresentation_le_pow h𝔞
      (fun X l ↦ d.hasModerateGrowth_tangentAd X l) hp

/-- **The space of smooth automorphic forms on `G(K)\G(𝔸_K)` is the union of its stages** with open
level, real exponent, and an ideal of finite codimension that is stable under the adjoint action of
`∏_w G(K_w)`. -/
theorem mem_smoothAutomorphicForms_iff_exists_stable_stage {f : smoothFunctions K H} :
    f ∈ d.smoothAutomorphicForms ↔
      ∃ (J : OpenSubgroup (FiniteAdelicPoints (𝓞 K) K H)) (N : ℝ)
        (𝔞 : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ]
          GroupLieAlgebra (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w))))),
        Module.Finite ℂ (_ ⧸ 𝔞) ∧
          (∀ g, 𝔞.map (Lie.centerAd (infinitePointsModel K H)
            (∀ w, InfiniteLocalPoints K H w) g) ≤ 𝔞) ∧
          ∃ g ∈ smoothAutomorphicStage (infinitePointsModel K H) d.groupHeight
            (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) J.toSubgroup N 𝔞,
            toSmooth _ _ _ _ _ g = f := by
  have : Algebra.FiniteType K H := d.integralModel.finiteType
  rw [smoothAutomorphicForms_def]
  exact adelicSmoothFunctions.mem_smoothAutomorphicForms_iff_exists_stable_stage

/-- **Automorphic forms are dense in the smooth automorphic forms on `G(K)\G(𝔸_K)`**: every smooth
automorphic form has an open level `J` and an exponent `N` for which it is a limit of automorphic
forms of level `J` and exponent `N`, in the topology of the seminorms
`sup_x ‖R(u) f x‖ / d.height x ^ N`. No reductivity is assumed. -/
theorem exists_mem_topologicalClosure_automorphicForms {f : smoothFunctions K H}
    (hf : f ∈ d.smoothAutomorphicForms) :
    ∃ (J : OpenSubgroup (FiniteAdelicPoints (𝓞 K) K H)) (N : ℝ)
      (g : UniformGrowthStage (infinitePointsModel K H) d.groupHeight
        (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) J.toSubgroup N),
      toSmooth _ _ _ _ _ g = f ∧
        g ∈ (d.automorphicForms.comap (toSmooth _ _ _ _ _)).topologicalClosure := by
  rw [automorphicForms_eq_groupHeight]
  rw [smoothAutomorphicForms_def] at hf
  exact adelicSmoothFunctions.exists_mem_topologicalClosure_automorphicForms
    d.isCompact_compactSubgroupAtInfinity hf

end TauCeti.AdelicPoints.AutomorphicData
