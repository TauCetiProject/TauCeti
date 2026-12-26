/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Linear
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Faithful finite-dimensional representations of Lie groups

Let a Lie group `G` act smoothly, linearly and faithfully on a finite-dimensional real normed space
`V`. The infinitesimal action `ξ ↦ ξ_V` of the Lie algebra on `V` is injective
(`TauCeti.fundamentalLinearMap_injective`). Hence the representation `ρ : G → End(V)`,
`ρ(g) v = g • v`, has injective differential at every point, and when `G` is compact it is a smooth
embedding of `G` into the vector space `End(V)`
(`TauCeti.isSmoothEmbedding_coe_smulLeft`). A map `u` into `G` is then smooth as soon as the
operator-valued map `ρ ∘ u` is, which is how the regularity theory of linear equations applies to
maps with values in a compact Lie group.

## Main results

* `TauCeti.fundamentalLinearMap_injective`: a faithful linear action is infinitesimally faithful.
* `TauCeti.contMDiff_coe_smulLeft`: the representation is a smooth map into `V →L[ℝ] V`.
* `TauCeti.isSmoothEmbedding_coe_smulLeft`: for a compact group and a faithful action it is a smooth
  embedding.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer GTM 98 (1985),
  Chapter III, §4 (faithful representations of compact Lie groups).
-/

public section

noncomputable section

open Manifold
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V]

/-- **The operators of a smooth linear action depend smoothly on the group element**: the
representation `g ↦ (v ↦ g • v)` is a `C^n` map into the continuous linear endomorphisms. -/
theorem contMDiff_coe_smulLeft {n : ℕ∞ω} [ContinuousConstSMul G V] [ContMDiffSMul I 𝓘(ℝ, V) n G V] :
    ContMDiff I 𝓘(ℝ, V →L[ℝ] V) n
      (fun g : G ↦ ((ContinuousLinearEquiv.smulLeft g : V ≃L[ℝ] V) : V →L[ℝ] V)) := fun g ↦
  contMDiffAt_clm_apply.2 fun v ↦ ContMDiffSMul.contMDiff_smul_const (I := I) (n := n) v g

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G] [ContMDiffSMul I 𝓘(ℝ, V) ∞ G V]
  [FaithfulSMul G V]

/-- **A faithful linear action is infinitesimally faithful**: the infinitesimal action
`ξ ↦ ξ_V` of the Lie algebra on `V` is injective. -/
theorem fundamentalLinearMap_injective : Function.Injective (fundamentalLinearMap I G V) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ ↦ ?_
  have hker := InfinitesimalAction.ker_toLinearMap_fundamental_eq_bot (I := I) (G := G)
    (I' := 𝓘(ℝ, V)) (M := V)
  refine (Submodule.mem_bot ℝ).1 (hker ▸ LinearMap.mem_ker.2 (funext fun v ↦ ?_))
  have h := LinearMap.congr_fun hξ v
  rw [fundamentalLinearMap_apply_eq_fundamentalVectorField, LinearMap.zero_apply] at h
  rw [InfinitesimalAction.coe_toLinearMap, InfinitesimalAction.fundamental_apply]
  exact (map_eq_zero_iff _ (NormedSpace.fromTangentSpace (𝕜 := ℝ) v).injective).1 h

/-- The differential of a faithful representation `g ↦ (v ↦ g • v)` is injective at every point. -/
theorem injective_mfderiv_coe_smulLeft [ContinuousConstSMul G V] (g : G) :
    Function.Injective (mfderiv I 𝓘(ℝ, V →L[ℝ] V)
      (fun g : G ↦ ((ContinuousLinearEquiv.smulLeft g : V ≃L[ℝ] V) : V →L[ℝ] V)) g) := by
  have hρ : MDifferentiableAt I 𝓘(ℝ, V →L[ℝ] V)
      (fun g : G ↦ ((ContinuousLinearEquiv.smulLeft g : V ≃L[ℝ] V) : V →L[ℝ] V)) g :=
    (contMDiff_coe_smulLeft (n := 1)).mdifferentiableAt one_ne_zero
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  -- By the Leibniz rule the differential sends `w` to `ρ(g) ∘ (θ w)_V`, with `θ` the
  -- Maurer-Cartan form, so infinitesimal faithfulness gives `θ w = 0`.
  refine (injective_iff_map_eq_zero _).1 (mfderiv_inv_mul_injective (I := I) g) w
    (fundamentalLinearMap_injective (I := I) (G := G) (V := V) ((LinearMap.ext fun v ↦ ?_).trans
      (map_zero _).symm))
  have h := mvfderiv_smul_apply_eq_smul_add_fundamentalLinearMap (I := I) (IM := I)
    (g := fun h : G ↦ h) (u := fun _ ↦ v) (x := g) mdifferentiableAt_id mdifferentiableAt_const w
  have hv : mvfderiv I (fun h : G ↦ h • v) g w = 0 := by
    refine (mvfderiv_clm_apply_const hρ v w).trans ?_
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, hw, map_zero]
    rfl
  rw [hv, mvfderiv_const, eq_comm, smul_eq_zero_iff_eq] at h
  -- The remaining terms are the derivatives of a constant and of the identity.
  have hid : mfderiv I I (fun h : G ↦ h) g w = w := by
    rw [← Function.id_def, mfderiv_id]
    rfl
  rw [hid] at h
  exact (zero_add _).symm.trans h

/-- **A faithful representation of a compact Lie group is a smooth embedding** into the vector space
of continuous linear endomorphisms. -/
theorem isSmoothEmbedding_coe_smulLeft [I.Boundaryless] [CompactSpace G] [ContinuousConstSMul G V] :
    IsSmoothEmbedding I 𝓘(ℝ, V →L[ℝ] V) ∞
      (fun g : G ↦ ((ContinuousLinearEquiv.smulLeft g : V ≃L[ℝ] V) : V →L[ℝ] V)) := by
  have hs : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞
      (fun g : G ↦ ((ContinuousLinearEquiv.smulLeft g : V ≃L[ℝ] V) : V →L[ℝ] V)) :=
    contMDiff_coe_smulLeft
  refine ⟨hs.isImmersion_of_injective_mfderiv (by simp) injective_mfderiv_coe_smulLeft,
    (hs.continuous.isClosedEmbedding fun g h hgh ↦ ?_).isEmbedding⟩
  exact FaithfulSMul.eq_of_smul_eq_smul fun v : V ↦ DFunLike.congr_fun hgh v

end TauCeti
