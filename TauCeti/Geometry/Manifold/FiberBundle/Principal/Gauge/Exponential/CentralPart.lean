/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Projection
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Exponential

/-!
# The central part of an exponential gauge transformation

Let `P → B` be a smooth principal `G`-bundle whose structure group is compact, with Lie algebra
`𝔤 = 𝔷 ⊕ [𝔤, 𝔤]`, let `A` be a connection form on `P` and let `ξ` be a section of the adjoint
bundle. By `TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Exponential`, the gauge transform
`Φ_{exp ξ}^* A` is obtained from `A` by the time-one flow of the affine vector field
`a ↦ dξ + [a, ξ]`. The central part `p_𝔷 ξ` enters only through its derivative. This has two
consequences.

* The central part of `A` changes by the derivative of the central part of `ξ`:
  `p_𝔷 (Φ_{exp ξ}^* A) = p_𝔷 A + d_A (p_𝔷 ξ)`.
* If `p_𝔷 ξ` is parallel, then `exp ξ` and `exp(ξ - p_𝔷 ξ)` transform `A` in the same way. So a
  gauge transformation `exp ξ` which does not change the central part of `A` can be replaced by one
  with `ξ` in the derived algebra. For `G = U(n)` this is a gauge transformation of determinant `1`.

## Main results

* `TauCeti.PrincipalBundle.adCenterProjection_eq_adCovariantDeriv_of_mpullback_gaugeMap_eq`: if
  `Φ_{exp ξ}^* A = A + η`, then `p_𝔷 η = d_A (p_𝔷 ξ)`.
* `IsConnectionForm.mpullback_gaugeMap_mulInvariantExp_sub_adCenterProjection`, in the namespace
  `TauCeti.PrincipalBundle`: `Φ_{exp(ξ - p_𝔷 ξ)}^* A = Φ_{exp ξ}^* A` if `d_A (p_𝔷 ξ) = 0`.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §§3 and 6.
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [CompactSpace G] [T2Space G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)

/-- **The central part of an exponential gauge transformation.** If `exp ξ` transforms the
connection form `A` into `A + η`, then `p_𝔷 η = d_A (p_𝔷 ξ)`: in the flow which computes the
transform, the bracket with `ξ` has no central part. -/
theorem adCenterProjection_eq_adCovariantDeriv_of_mpullback_gaugeMap_eq (hA : IsConnectionForm A)
    {ξ : adTensorialForms G P IB IG 0} {η : adTensorialForms G P IB IG 1}
    (h : SmoothForm.mpullback
        (gaugeMap fun y ↦ mulInvariantExp (I := IG) (G := G) (ξ.val.val y 0 : GroupLieAlgebra IG G))
        (contMDiff_gaugeMap ξ.val.contMDiff_apply_zero.mulInvariantExp) A = A + η.val) :
    adCenterProjection G P IB IG 1 η =
      adCovariantDeriv hβ hA (adCenterProjection G P IB IG 0 ξ) := by
  have := FiniteDimensional.completeSpace ℝ EG
  -- `p` is `p_𝔷` read on the model space `EG`, of which `GroupLieAlgebra IG G` is a synonym: the
  -- forms and `β` have values in `EG`. `hp` and the last step are terms, as rewriting does not see
  -- through this identification.
  let p : EG →L[ℝ] EG := Lie.centerProjection IG G
  have hp (a b : EG) : p (β a b) = 0 := (congrArg p (hβ a b)).trans (Lie.centerProjection_lie a b)
  rw [← adCenterProjection_adCovariantDeriv]
  refine adTensorialForms_ext fun x v ↦ ?_
  obtain ⟨v, rfl⟩ : ∃ w, v = ![w] := ⟨v 0, funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl⟩
  rw [adCenterProjection_val_apply, adCenterProjection_val_apply, coe_adCovariantDeriv,
    gaugeCovariantDeriv_val]
  have h' := congrArg (fun φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1 ↦
    p (φ.val x ![v])) h
  simp only [hA.mpullback_gaugeMap_mulInvariantExp_apply hβ
    (mem_adTensorialForms.1 ξ.property)] at h'
  have hadd : (A + η.val).val x ![v] = A.val x ![v] + η.val.val x ![v] := by
    simp only [Submodule.coe_add, Pi.add_apply, _root_.add_apply]
  have hflip (y : EG) : p (β.flip (ξ.val.val x 0) y) = (0 : EG →L[ℝ] EG) (p y) := by
    rw [ContinuousLinearMap.flip_apply, hp, _root_.zero_apply]
  rw [ContinuousLinearMap.map_affineExp p hflip, ContinuousLinearMap.affineExp_zero, hadd,
    map_add] at h'
  -- The flow gives `p_𝔷 η = p_𝔷 (dξ)`, and `p_𝔷` kills the bracket term of `d_A ξ = dξ + [A, ξ]`.
  have hη : p (η.val.val x ![v]) =
      p (mextDeriv ξ.val.val x ![v] + β (A.val x ![v]) (ξ.val.val x 0)) := by
    rw [map_add, hp, add_zero]
    exact (add_left_cancel h').symm
  exact hη

/-- **Removing a parallel central part.** If the central part of `ξ` is parallel, then `exp ξ` and
`exp(ξ - p_𝔷 ξ)` transform the connection form `A` in the same way: the flow which computes the
transform only depends on `dξ` and on the bracket with `ξ`. -/
theorem IsConnectionForm.mpullback_gaugeMap_mulInvariantExp_sub_adCenterProjection
    (hA : IsConnectionForm A) {ξ : adTensorialForms G P IB IG 0}
    (h : adCovariantDeriv hβ hA (adCenterProjection G P IB IG 0 ξ) = 0) :
    SmoothForm.mpullback
        (gaugeMap fun y ↦ mulInvariantExp (I := IG) (G := G)
          ((ξ - adCenterProjection G P IB IG 0 ξ).val.val y 0 : GroupLieAlgebra IG G))
        (contMDiff_gaugeMap
          (ξ - adCenterProjection G P IB IG 0 ξ).val.contMDiff_apply_zero.mulInvariantExp) A =
      SmoothForm.mpullback
        (gaugeMap fun y ↦ mulInvariantExp (I := IG) (G := G) (ξ.val.val y 0 : GroupLieAlgebra IG G))
        (contMDiff_gaugeMap ξ.val.contMDiff_apply_zero.mulInvariantExp) A := by
  refine SmoothBundleForm.ext fun x v ↦ ?_
  obtain ⟨v, rfl⟩ : ∃ w, v = ![w] := ⟨v 0, funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl⟩
  rw [hA.mpullback_gaugeMap_mulInvariantExp_apply hβ (mem_adTensorialForms.1 (Subtype.property _)),
    hA.mpullback_gaugeMap_mulInvariantExp_apply hβ (mem_adTensorialForms.1 ξ.property)]
  have hd : mextDerivₗ (IB.prod IG) 0 (adCenterProjection G P IB IG 0 ξ).val = 0 :=
    (coe_adCovariantDeriv_adCenterProjection hβ hA ξ).symm.trans (congrArg Subtype.val h)
  have hd' : mextDeriv (ξ - adCenterProjection G P IB IG 0 ξ).val.val x ![v] =
      mextDeriv ξ.val.val x ![v] := by
    rw [← mextDerivₗ_apply, ← mextDerivₗ_apply, AddSubgroupClass.coe_sub, map_sub, hd, sub_zero]
  have hb : β.flip ((ξ - adCenterProjection G P IB IG 0 ξ).val.val x 0) =
      β.flip (ξ.val.val x 0) := by
    have hsub := map_sub (evalAdTensorialForms IB IG x) ξ (adCenterProjection G P IB IG 0 ξ)
    simp only [evalAdTensorialForms_apply] at hsub
    have hz : β.flip ((adCenterProjection G P IB IG 0 ξ).val.val x 0) = 0 := by
      ext y
      rw [ContinuousLinearMap.flip_apply, _root_.zero_apply, adCenterProjection_val_apply]
      -- A term, as `hβ` is stated on the synonym `GroupLieAlgebra IG G` of `EG`.
      exact (hβ _ _).trans (Lie.lie_centerProjection y _)
    rw [hsub, map_sub, hz, sub_zero]
  rw [hd', hb]

end TauCeti.PrincipalBundle
