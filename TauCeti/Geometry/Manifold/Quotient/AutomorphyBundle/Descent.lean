/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Quotient.AutomorphyBundle.Picard
import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.Geometry.Manifold.LocalDiffeomorph.LocalInverse

/-!
# Bundles whose pull-back to a covering is trivial come from factors of automorphy

Let `p : E → X` be a quotient covering for a group `G` which is a `C^n` local diffeomorphism, and
let `A` be a `C^n` vector bundle on `X`. Suppose that the pull-back of `A` to `E` has a global
`C^n` frame. In the chart `i` of `A` the frame is a family of invertible operators `φ i y`, for `y`
over the domain of the chart, and `φ j y` is the transition from `i` to `j` at `p y`, applied to
`φ i y`. The frames at `y` and at `g • y` are two frames of the same fibre of `A`, and comparing
them gives a factor of automorphy

`J g y = (φ i (g • y))⁻¹ * φ i y`,

which does not depend on `i` (`IsQuotientCoveringMap.frameFactor`). This file proves that `J` is
`C^n` and that `A` is isomorphic to the automorphy bundle of `J`
(`IsQuotientCoveringMap.frameFactorIso`). So a bundle on `X` comes from a factor of automorphy if
its pull-back to `E` is trivial.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, §2.2.
* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §2.1 and Appendix B.
-/

public section

open Bundle CategoryTheory Set Topology VectorBundleCore
open TauCeti (ContMDiffFiniteRankBundleCore FiniteRankBundleCore)
open TauCeti.AutomorphicBundles (AutomorphyFactor)
open scoped Manifold ContDiff

namespace IsQuotientCoveringMap

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {p : E → X} (hp : IsQuotientCoveringMap p G) {𝕜 : Type*} [NontriviallyNormedField 𝕜]

section Factor

variable {r : ℕ} (φ : X → E → ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)

/-- **The factor of automorphy of a frame.** If `φ i y`, for `y` over the domain of the chart `i` of
a bundle on `X`, is a frame of the pull-back of the bundle to `E` read in that chart, then
`J g y = (φ i (g • y))⁻¹ * φ i y` compares the frames at `g • y` and at `y`. The definition uses the
chart `i = p y`; `IsQuotientCoveringMap.frameFactor_apply` gives the formula in every chart. -/
def frameFactor : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ where
  toFun g y := (φ (p y) (g • y))⁻¹ * φ (p y) y
  map_one' y := by simp
  map_mul' g h y := by simp [hp.map_smul, mul_smul, mul_assoc]

/-- The defining formula of the factor of automorphy of a frame, in the chart at `p y`. -/
theorem frameFactor_def (g : G) (y : E) :
    hp.frameFactor φ g y = (φ (p y) (g • y))⁻¹ * φ (p y) y := (rfl)

end Factor

variable {EE : Type*} [NormedAddCommGroup EE] [NormedSpace 𝕜 EE] {HE : Type*} [TopologicalSpace HE]
  {IE : ModelWithCorners 𝕜 EE HE}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HE E] [ChartedSpace HB X] {n : ℕ∞ω}

section Frame

variable {A : FiniteRankBundleCore 𝕜 X}
  {φ : X → E → ((Fin A.rank → 𝕜) →L[𝕜] Fin A.rank → 𝕜)ˣ}
  (hφ : ∀ i j y, p y ∈ A.core.baseSet i → p y ∈ A.core.baseSet j →
    (φ j y).val = (A.core.coordChange i j (p y)).comp (φ i y).val)
include hφ

/-- The factor of automorphy of a frame, in any chart. -/
theorem frameFactor_apply (g : G) {i : X} {y : E} (hi : p y ∈ A.core.baseSet i) :
    hp.frameFactor φ g y = (φ i (g • y))⁻¹ * φ i y := by
  have hy : p y ∈ A.core.baseSet (p y) := A.mem_baseSet_self _
  have h₁ := hφ _ i y hy hi
  have h₂ := hφ (p y) i (g • y) (by rwa [hp.map_smul]) (by rwa [hp.map_smul])
  rw [frameFactor_def, eq_inv_mul_iff_mul_eq]
  ext1
  rw [Units.val_mul, h₂, h₁, hp.map_smul, ← ContinuousLinearMap.mul_def,
    ← ContinuousLinearMap.mul_def, mul_assoc, ← Units.val_mul, mul_inv_cancel_left]

/-- The factor of automorphy of a `C^n` frame is `C^n`. -/
theorem contMDiff_frameFactor (hp_diff : IsLocalDiffeomorph IE IB n p)
    (hφn : ∀ i, ContMDiffOn IE 𝓘(𝕜, (Fin A.rank → 𝕜) →L[𝕜] Fin A.rank → 𝕜) n
      (fun y ↦ (φ i y).val) (p ⁻¹' A.core.baseSet i)) (g : G) :
    ContMDiff IE 𝓘(𝕜, (Fin A.rank → 𝕜) →L[𝕜] Fin A.rank → 𝕜) n
      fun y ↦ (hp.frameFactor φ g y).val := fun y ↦ by
  have : ContMDiffConstSMul IE n G E := hp.contMDiffConstSMul hp_diff
  have hO : IsOpen (p ⁻¹' A.core.baseSet (p y)) := (A.core.isOpen_baseSet _).preimage hp.continuous
  have hmaps : MapsTo (g • ·) (p ⁻¹' A.core.baseSet (p y)) (p ⁻¹' A.core.baseSet (p y)) :=
    fun z hz ↦ by rwa [mem_preimage, hp.map_smul]
  have h := ((hφn (p y)).units_inv_pi.comp (contMDiff_const_smul g).contMDiffOn hmaps).clm_comp
    (hφn (p y))
  refine (h.congr fun z hz ↦ ?_).contMDiffAt (hO.mem_nhds (A.mem_baseSet_self _))
  rw [hp.frameFactor_apply hφ g hz, Units.val_mul, ContinuousLinearMap.mul_def,
    Function.comp_apply]

variable (hJ : ∀ g, Continuous fun y ↦ (hp.frameFactor φ g y).val)

/-- The factor of automorphy of a frame relates the frames at the values of two local sections. -/
private theorem mul_frameFactor_deckChange {i i' j x : X}
    (hi : x ∈ (hp.automorphyFiniteRankCore (hp.frameFactor φ) hJ).core.baseSet i)
    (hi' : x ∈ (hp.automorphyFiniteRankCore (hp.frameFactor φ) hJ).core.baseSet i')
    (hj : x ∈ A.core.baseSet j) :
    φ j (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i') x) *
      hp.frameFactor φ (hp.deckChange (Function.surjInv hp.surjective i)
        (Function.surjInv hp.surjective i') x)
        (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i) x) =
      φ j (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i) x) := by
  rw [automorphyFiniteRankCore_baseSet] at hi hi'
  rw [hp.frameFactor_apply hφ _ (i := j)
    (by rwa [hp.isLocalHomeomorph.apply_localInverseAt_of_mem hi]),
    hp.deckChange_smul_localInverseAt ⟨hi, hi'⟩, mul_inv_cancel_left]

/-- Change of the chart of the bundle, for the frame at the value of a local section. -/
private theorem coordChange_comp_frame {i j j' x : X}
    (hi : x ∈ (hp.automorphyFiniteRankCore (hp.frameFactor φ) hJ).core.baseSet i)
    (hj : x ∈ A.core.baseSet j) (hj' : x ∈ A.core.baseSet j') :
    (A.core.coordChange j j' x).comp
      (φ j (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i) x)).val =
      (φ j' (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i) x)).val := by
  rw [automorphyFiniteRankCore_baseSet] at hi
  have h := hp.isLocalHomeomorph.apply_localInverseAt_of_mem hi
  simpa only [h] using (hφ j j' (hp.isLocalHomeomorph.localInverseAt
    (Function.surjInv hp.surjective i) x) (by rwa [h]) (by rwa [h])).symm

end Frame

section Iso

variable {A : ContMDiffFiniteRankBundleCore IB n X}
  {φ : X → E → ((Fin A.toCore.rank → 𝕜) →L[𝕜] Fin A.toCore.rank → 𝕜)ˣ}
  (hφ : ∀ i j y, p y ∈ A.toCore.core.baseSet i → p y ∈ A.toCore.core.baseSet j →
    (φ j y).val = (A.toCore.core.coordChange i j (p y)).comp (φ i y).val)
  (hp_diff : IsLocalDiffeomorph IE IB n p)
  (hφn : ∀ i, ContMDiffOn IE 𝓘(𝕜, (Fin A.toCore.rank → 𝕜) →L[𝕜] Fin A.toCore.rank → 𝕜) n
    (fun y ↦ (φ i y).val) (p ⁻¹' A.toCore.core.baseSet i))

/-- The frame, read along a local section of the covering, is `C^n` on the common domain of a chart
of the automorphy bundle and a chart of `A`. -/
private theorem contMDiffOn_frame_localInverseAt (i j : X) :
    ContMDiffOn IB 𝓘(𝕜, (Fin A.toCore.rank → 𝕜) →L[𝕜] Fin A.toCore.rank → 𝕜) n
      (fun x ↦ (φ j (hp.isLocalHomeomorph.localInverseAt
        (Function.surjInv hp.surjective i) x)).val)
      ((hp.automorphyContMDiffCore IB n (hp.frameFactor φ) hp_diff
        (hp.contMDiff_frameFactor hφ hp_diff hφn)).toCore.core.baseSet i ∩
          A.toCore.core.baseSet j) := by
  rw [toCore_automorphyContMDiffCore, automorphyFiniteRankCore_baseSet]
  refine (hφn j).comp ((hp.isLocalHomeomorph.contMDiffOn_localInverseAt hp_diff _).mono
    inter_subset_left) fun x hx ↦ ?_
  rw [mem_preimage, mem_preimage, hp.isLocalHomeomorph.apply_localInverseAt_of_mem hx.1]
  exact hx.2

/-- The inverse of the frame, read along a local section of the covering, is `C^n` on the common
domain of a chart of `A` and a chart of the automorphy bundle. -/
private theorem contMDiffOn_frame_inv_localInverseAt (j i : X) :
    ContMDiffOn IB 𝓘(𝕜, (Fin A.toCore.rank → 𝕜) →L[𝕜] Fin A.toCore.rank → 𝕜) n
      (fun x ↦ (φ j (hp.isLocalHomeomorph.localInverseAt
        (Function.surjInv hp.surjective i) x))⁻¹.val)
      (A.toCore.core.baseSet j ∩ (hp.automorphyContMDiffCore IB n (hp.frameFactor φ) hp_diff
        (hp.contMDiff_frameFactor hφ hp_diff hφn)).toCore.core.baseSet i) := by
  rw [inter_comm]
  exact (hp.contMDiffOn_frame_localInverseAt hφ hp_diff hφn i j).units_inv_pi

/-- The map from the automorphy bundle of a frame to the bundle: in the chart `j` it is the frame
at the value of the local section. -/
private noncomputable def frameFactorHom :
    (hp.automorphyContMDiffCore IB n (hp.frameFactor φ) hp_diff
      (hp.contMDiff_frameFactor hφ hp_diff hφn)).toCore ⟶ A.toCore :=
  { operator i j := ⟨_, continuousOn_iff_continuous_domRestrict.1
      (hp.contMDiffOn_frame_localInverseAt hφ hp_diff hφn i j).continuousOn⟩
    compatible i i' j j' x hi hi' hj hj' v := by
      have h₁ := hp.coordChange_comp_frame hφ _ hi hj hj'
      have h₂ := hp.mul_frameFactor_deckChange hφ _ hi hi' hj'
      rw [← h₂, Units.val_mul, ContinuousLinearMap.mul_def] at h₁
      simpa only [toCore_automorphyContMDiffCore, automorphyFiniteRankCore_coordChange,
        ContinuousMap.coe_mk, domRestrict_apply, ContinuousLinearMap.comp_apply] using
        congr($h₁ v) }

/-- The operators of `IsQuotientCoveringMap.frameFactorHom` are the frame. -/
private theorem frameFactorHom_operator (i j : X)
    (x : ↥((hp.automorphyContMDiffCore IB n (hp.frameFactor φ) hp_diff
      (hp.contMDiff_frameFactor hφ hp_diff hφn)).toCore.core.baseSet i ∩
        A.toCore.core.baseSet j)) :
    (hp.frameFactorHom hφ hp_diff hφn).operator i j x =
      (φ j (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i) x)).val :=
  -- The operator is the value of a continuous map which is this function by definition.
  rfl

/-- The inverse of `IsQuotientCoveringMap.frameFactorHom`. -/
private noncomputable def frameFactorInv :
    A.toCore ⟶ (hp.automorphyContMDiffCore IB n (hp.frameFactor φ) hp_diff
      (hp.contMDiff_frameFactor hφ hp_diff hφn)).toCore :=
  { operator j i := ⟨_, continuousOn_iff_continuous_domRestrict.1
      (hp.contMDiffOn_frame_inv_localInverseAt hφ hp_diff hφn j i).continuousOn⟩
    compatible j j' i i' x hj hj' hi hi' v := by
      have h₁ := hp.coordChange_comp_frame hφ _ hi hj hj'
      have h₂ := hp.mul_frameFactor_deckChange hφ _ hi hi' hj'
      rw [← eq_inv_mul_iff_mul_eq] at h₂
      set s := hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i) x
      set s' := hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i') x
      have h₃ : (hp.frameFactor φ (hp.deckChange (Function.surjInv hp.surjective i)
          (Function.surjInv hp.surjective i') x) s).val.comp (φ j s)⁻¹.val =
            (φ j' s')⁻¹.val.comp (A.toCore.core.coordChange j j' x) := by
        rw [h₂, Units.val_mul, ← h₁]
        simp only [← ContinuousLinearMap.mul_def, mul_assoc, Units.mul_inv, mul_one]
      simpa only [toCore_automorphyContMDiffCore, automorphyFiniteRankCore_coordChange,
        ContinuousMap.coe_mk, domRestrict_apply, ContinuousLinearMap.comp_apply] using
        congr($h₃ v) }

/-- The operators of `IsQuotientCoveringMap.frameFactorInv` are the inverse of the frame. -/
private theorem frameFactorInv_operator (j i : X)
    (x : ↥(A.toCore.core.baseSet j ∩ (hp.automorphyContMDiffCore IB n (hp.frameFactor φ) hp_diff
      (hp.contMDiff_frameFactor hφ hp_diff hφn)).toCore.core.baseSet i)) :
    (hp.frameFactorInv hφ hp_diff hφn).operator j i x =
      (φ j (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i) x))⁻¹.val :=
  -- The operator is the value of a continuous map which is this function by definition.
  rfl

/-- **A bundle whose pull-back to the covering has a `C^n` frame is an automorphy bundle.** Let `A`
be a `C^n` vector bundle on `X`, and let `φ i y`, for `y` over the domain of the chart `i` of `A`,
be a `C^n` frame of the pull-back of `A` to `E`, read in that chart. Then the automorphy bundle of
the factor `J g y = (φ i (g • y))⁻¹ * φ i y` is isomorphic to `A`. -/
noncomputable def frameFactorIso :
    hp.automorphyContMDiffCore IB n (hp.frameFactor φ) hp_diff
      (hp.contMDiff_frameFactor hφ hp_diff hφn) ≅ A :=
  ContMDiffFiniteRankBundleCore.isoMk
    { hom := hp.frameFactorHom hφ hp_diff hφn
      inv := hp.frameFactorInv hφ hp_diff hφn
      hom_inv_id := FiniteRankBundleCore.hom_ext fun x ↦ by
        rw [FiniteRankBundleCore.fiberMap_comp, FiniteRankBundleCore.fiberMap_id,
          CoordinateHom.fiberMap_def, CoordinateHom.fiberMap_def, frameFactorHom_operator,
          frameFactorInv_operator, ← ContinuousLinearMap.mul_def, Units.inv_mul,
          ContinuousLinearMap.one_def]
      inv_hom_id := FiniteRankBundleCore.hom_ext fun x ↦ by
        rw [FiniteRankBundleCore.fiberMap_comp, FiniteRankBundleCore.fiberMap_id,
          CoordinateHom.fiberMap_def, CoordinateHom.fiberMap_def, frameFactorHom_operator,
          frameFactorInv_operator, ← ContinuousLinearMap.mul_def, Units.mul_inv,
          ContinuousLinearMap.one_def] }
    (CoordinateHom.contMDiff_totalSpaceMap _ fun i j ↦
      (hp.contMDiffOn_frame_localInverseAt hφ hp_diff hφn i j).congr fun x hx ↦ by
        rw [← CoordinateHom.operator_eq _ i j ⟨x, hx⟩, frameFactorHom_operator])
    (CoordinateHom.contMDiff_totalSpaceMap _ fun j i ↦
      (hp.contMDiffOn_frame_inv_localInverseAt hφ hp_diff hφn j i).congr fun x hx ↦ by
        rw [← CoordinateHom.operator_eq _ j i ⟨x, hx⟩, frameFactorInv_operator])

/-- In the chart `i` of the automorphy bundle and the chart `j` of `A`, the isomorphism
`IsQuotientCoveringMap.frameFactorIso` is the frame at the value of the local section `i` of the
covering. -/
theorem frameFactorIso_hom_operator (i j : X)
    (x : ↥((hp.automorphyContMDiffCore IB n (hp.frameFactor φ) hp_diff
      (hp.contMDiff_frameFactor hφ hp_diff hφn)).toCore.core.baseSet i ∩
        A.toCore.core.baseSet j)) :
    (hp.frameFactorIso hφ hp_diff hφn).hom.toHom.operator i j x =
      (φ j (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i) x)).val := by
  rw [frameFactorIso, ContMDiffFiniteRankBundleCore.isoMk_hom_toHom, frameFactorHom_operator]

/-- In the chart `j` of `A` and the chart `i` of the automorphy bundle, the inverse of
`IsQuotientCoveringMap.frameFactorIso` is the inverse of the frame at the value of the local section
`i` of the covering. -/
theorem frameFactorIso_inv_operator (j i : X)
    (x : ↥(A.toCore.core.baseSet j ∩ (hp.automorphyContMDiffCore IB n (hp.frameFactor φ) hp_diff
      (hp.contMDiff_frameFactor hφ hp_diff hφn)).toCore.core.baseSet i)) :
    (hp.frameFactorIso hφ hp_diff hφn).inv.toHom.operator j i x =
      (φ j (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i) x))⁻¹.val := by
  rw [frameFactorIso, ContMDiffFiniteRankBundleCore.isoMk_inv_toHom, frameFactorInv_operator]

end Iso

end IsQuotientCoveringMap
