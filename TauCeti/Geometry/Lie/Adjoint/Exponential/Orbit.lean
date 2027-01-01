/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Derivation
public import TauCeti.Geometry.Lie.Exponential.Basic
public import TauCeti.Geometry.Lie.Interior
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.LineDeriv
import TauCeti.Geometry.Lie.Adjoint.Representation.Basic
import TauCeti.Geometry.Lie.Exponential.Smoothness
import TauCeti.Geometry.Lie.Subgroup.LieAlgebra

/-!
# The local image of an orbit map of the adjoint action

For an element `X` of the Lie algebra `𝔤` of a real Lie group, the map `Y ↦ Ad (exp Y) X` has
derivative `Y ↦ ⁅Y, X⁆` at `0`. So if `Y ↦ p ⁅Y, X⁆` maps a subspace `S` of `𝔤` onto the target of a
linear map `p`, then `Y ↦ p (Ad (exp Y) X - X)` maps `S` onto a neighbourhood of `0`
(`TauCeti.Lie.eventually_exists_apply_Ad_lieExp_sub_eq`).
-/

public section

open Filter
open scoped ContDiff Manifold Topology

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

/-- **The orbit map of `X` under `Ad` is locally onto where its differential is.** Let `S` be a
subspace of the Lie algebra and `p` a continuous linear map from the Lie algebra to a normed space
`W`. If `Y ↦ p ⁅Y, X⁆` maps `S` onto `W`, then `Y ↦ p (Ad (exp Y) X - X)` maps `S` onto a
neighbourhood of `0` in `W`. -/
theorem eventually_exists_apply_Ad_lieExp_sub_eq {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {S : Submodule ℝ (LeftInvariantDerivation I G)}
    (X : LeftInvariantDerivation I G) (p : LeftInvariantDerivation I G →L[ℝ] W)
    (hp : ∀ Z : W, ∃ Y ∈ S, p ⁅Y, X⁆ = Z) :
    ∀ᶠ Z in 𝓝 (0 : W), ∃ Y ∈ S, p (Ad (I := I) (lieExp Y) X - X) = Z := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  have : FiniteDimensional ℝ W := Module.Finite.of_surjective
    (p : LeftInvariantDerivation I G →ₗ[ℝ] W) fun Z ↦ let ⟨Y, _, hY⟩ := hp Z; ⟨⁅Y, X⁆, hY⟩
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  let F : S → W := fun Y ↦ p (Ad (I := I) (lieExp (Y : LeftInvariantDerivation I G)) X - X)
  have hF : ContDiff ℝ ∞ F := by
    have hexp : ContMDiff 𝓘(ℝ, S) I ∞ fun Y : S ↦ lieExp (Y : LeftInvariantDerivation I G) :=
      contMDiff_lieExp.comp S.subtypeL.contDiff.contMDiff
    have hAd : ContMDiff 𝓘(ℝ, S) 𝓘(ℝ, LeftInvariantDerivation I G) ∞ fun Y : S ↦
        Ad (I := I) (lieExp (Y : LeftInvariantDerivation I G)) X :=
      contMDiff_Ad_apply.comp (hexp.prodMk contMDiff_const)
    exact p.contDiff.comp (hAd.contDiff.sub contDiff_const)
  have hF0 : F 0 = 0 := by
    simp only [F, Submodule.coe_zero, lieExp_zero, map_one, one_apply_eq_self, sub_self, map_zero]
  have hd (Y : S) : HasLineDerivAt ℝ F (p ⁅(Y : LeftInvariantDerivation I G), X⁆) 0 Y := by
    have h := (hasDerivAt_Ad_lieExp_smul_apply_zero (I := I)
      (Y : LeftInvariantDerivation I G) X).sub_const X
    simpa only [HasLineDerivAt, zero_add, F, Submodule.coe_smul, Function.comp_def] using
      p.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  have hstrict : HasStrictFDerivAt F (fderiv ℝ F 0) 0 :=
    hF.contDiffAt.hasStrictFDerivAt_fderiv (by simp)
  have hmap := hstrict.map_nhds_eq_of_hasLineDerivAt hd fun Z ↦ let ⟨Y, hY, h⟩ := hp Z; ⟨⟨Y, hY⟩, h⟩
  rw [hF0] at hmap
  filter_upwards [hmap ▸ range_mem_map] with Z ⟨Y, hY⟩
  exact ⟨Y, Y.property, hY⟩

end TauCeti.Lie
