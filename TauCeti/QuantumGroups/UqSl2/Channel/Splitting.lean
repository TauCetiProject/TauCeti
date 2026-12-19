/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.Channel.Projector
public import Mathlib.LinearAlgebra.Projection

/-!
# The native fundamental cup-kernel splitting

The two actual native channel projectors identify the tensor module with the
product of the cup line and cap kernel. Mathlib supplies the product equivalence
of complementary submodules; the native projection identities determine its
coordinates, inverse, and compatibility with the quantum-group action.
-/

public noncomputable section
namespace TauCeti.UqSl2
variable (q : ℂ) [Fact (q ≠ 0)]

/-- The positive native channel is a projection onto its actual cup line. -/
theorem nativeChannelProjector_isProj (hq : q ^ 2 + 1 ≠ 0) :
    LinearMap.IsProj (Submodule.span ℂ {nativeChannelCup q}) (nativeChannelProjector q) := by
  constructor
  · intro v
    rw [← nativeChannelProjector_range q hq]
    exact ⟨v, rfl⟩
  · exact nativeChannelProjector_eq_self_of_mem_span q hq

/-- The actual cup line and cap kernel are complementary submodules. -/
theorem nativeChannel_isCompl (hq : q ^ 2 + 1 ≠ 0) :
    IsCompl (Submodule.span ℂ {nativeChannelCup q}) (LinearMap.ker (nativeChannelCap q)) := by
  simpa only [nativeChannelProjector_ker q hq] using
    (nativeChannelProjector_isProj q hq).isCompl

/-- The positive projection with codomain the actual native cup line. -/
@[expose] def nativeChannelCupProjection (hq : q ^ 2 + 1 ≠ 0) :
    NativeChannelTensor q →ₗ[ℂ] Submodule.span ℂ {nativeChannelCup q} :=
  (nativeChannelProjector q).codRestrict _ fun v => by
    rw [← nativeChannelProjector_range q hq]
    exact ⟨v, rfl⟩

/-- The complementary projection with codomain the actual raw cap kernel. -/
@[expose] def nativeChannelKernelProjection (hq : q ^ 2 + 1 ≠ 0) :
    NativeChannelTensor q →ₗ[ℂ] LinearMap.ker (nativeChannelCap q) :=
  (nativeChannelComplement q).codRestrict _ fun v => by
    rw [← nativeChannelComplement_range q hq]
    exact ⟨v, rfl⟩

/-- The native tensor splits as the product of the cup line and original cap kernel. -/
@[expose] def nativeChannelSplittingEquiv (hq : q ^ 2 + 1 ≠ 0) :
    NativeChannelTensor q ≃ₗ[ℂ]
      Submodule.span ℂ {nativeChannelCup q} × LinearMap.ker (nativeChannelCap q) :=
  (Submodule.prodEquivOfIsCompl _ _ (nativeChannel_isCompl q hq)).symm

/-- The inverse splitting adds the two actual native tensor components. -/
@[simp] theorem nativeChannelSplittingEquiv_symm_apply (hq : q ^ 2 + 1 ≠ 0)
    (p : Submodule.span ℂ {nativeChannelCup q} × LinearMap.ker (nativeChannelCap q)) :
    (nativeChannelSplittingEquiv q hq).symm p = (p.1 : NativeChannelTensor q) + p.2 := rfl

/-- The splitting coordinates are precisely the two native channel projections. -/
theorem nativeChannelSplittingEquiv_apply (hq : q ^ 2 + 1 ≠ 0)
    (v : NativeChannelTensor q) :
    nativeChannelSplittingEquiv q hq v =
      (nativeChannelCupProjection q hq v, nativeChannelKernelProjection q hq v) := by
  apply (nativeChannelSplittingEquiv q hq).symm.injective
  rw [LinearEquiv.symm_apply_apply, nativeChannelSplittingEquiv_symm_apply]
  change v = nativeChannelProjector q v + nativeChannelComplement q v
  change v = nativeChannelProjector q v + (v - nativeChannelProjector q v)
  abel

/-- The first splitting coordinate acts through the full native quantum-group action. -/
theorem nativeChannelSplittingEquiv_fst_smul (hq : q ^ 2 + 1 ≠ 0)
    (x : UqSl2 q) (v : NativeChannelTensor q) :
    ((nativeChannelSplittingEquiv q hq (x • v)).1 : NativeChannelTensor q) =
      x • ((nativeChannelSplittingEquiv q hq v).1 : NativeChannelTensor q) := by
  rw [nativeChannelSplittingEquiv_apply, nativeChannelSplittingEquiv_apply]
  exact nativeChannelProjector_smul q x v

/-- The second splitting coordinate also respects the full native action. -/
theorem nativeChannelSplittingEquiv_snd_smul (hq : q ^ 2 + 1 ≠ 0)
    (x : UqSl2 q) (v : NativeChannelTensor q) :
    ((nativeChannelSplittingEquiv q hq (x • v)).2 : NativeChannelTensor q) =
      x • ((nativeChannelSplittingEquiv q hq v).2 : NativeChannelTensor q) := by
  rw [nativeChannelSplittingEquiv_apply, nativeChannelSplittingEquiv_apply]
  exact nativeChannelComplement_smul q x v


/-- Raw cap evaluation is injective on the actual native cup line. -/
theorem nativeChannelCupCap_injective (hq : q ^ 2 + 1 ≠ 0) :
    Function.Injective ((nativeChannelCap q).domRestrict
      (Submodule.span ℂ {nativeChannelCup q})) := by
  intro a b h
  apply Subtype.ext
  have ha := nativeChannelProjector_eq_self_of_mem_span q hq a a.property
  have hb := nativeChannelProjector_eq_self_of_mem_span q hq b b.property
  rw [← ha, ← hb, nativeChannelProjector_apply, nativeChannelProjector_apply]
  change nativeChannelCap q a = nativeChannelCap q b at h
  rw [h]

/-- Raw cap evaluation covers every scalar on the actual native cup line. -/
theorem nativeChannelCupCap_surjective (hq : q ^ 2 + 1 ≠ 0) :
    Function.Surjective ((nativeChannelCap q).domRestrict
      (Submodule.span ℂ {nativeChannelCup q})) := by
  intro c
  let a : Submodule.span ℂ {nativeChannelCup q} :=
    ⟨(c / (q ^ 2 + 1)) • nativeChannelCup q,
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))⟩
  refine ⟨a, ?_⟩
  simp only [LinearMap.domRestrict_apply]
  dsimp only [a]
  rw [map_smul, nativeChannelCap_cup]
  simp [smul_eq_mul, div_eq_mul_inv, hq]

/-- Raw cap evaluation gives scalar coordinates on the actual native cup line. -/
@[expose] def nativeChannelCupCapEquiv (hq : q ^ 2 + 1 ≠ 0) :
    Submodule.span ℂ {nativeChannelCup q} ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective ((nativeChannelCap q).domRestrict _)
    ⟨nativeChannelCupCap_injective q hq, nativeChannelCupCap_surjective q hq⟩

/-- The cup-line scalar coordinate is the raw cap coefficient. -/
@[simp] theorem nativeChannelCupCapEquiv_apply (hq : q ^ 2 + 1 ≠ 0)
    (a : Submodule.span ℂ {nativeChannelCup q}) :
    nativeChannelCupCapEquiv q hq a = nativeChannelCap q a := rfl

/-- The scalar and kernel coordinates of the actual native fundamental tensor. -/
@[expose] def nativeChannelScalarSplittingEquiv (hq : q ^ 2 + 1 ≠ 0) :
    NativeChannelTensor q ≃ₗ[ℂ] ℂ × LinearMap.ker (nativeChannelCap q) :=
  (nativeChannelSplittingEquiv q hq).trans
    (LinearEquiv.prodCongr (nativeChannelCupCapEquiv q hq) (LinearEquiv.refl ℂ _))

/-- Scalar coordinates use the raw cap, while kernel coordinates use the complement. -/
theorem nativeChannelScalarSplittingEquiv_apply (hq : q ^ 2 + 1 ≠ 0)
    (v : NativeChannelTensor q) :
    nativeChannelScalarSplittingEquiv q hq v =
      (nativeChannelCap q v, nativeChannelKernelProjection q hq v) := by
  change ((nativeChannelCupCapEquiv q hq) (nativeChannelSplittingEquiv q hq v).1,
    (nativeChannelSplittingEquiv q hq v).2) = _
  rw [nativeChannelSplittingEquiv_apply]
  apply Prod.ext
  · change nativeChannelCap q (nativeChannelProjector q v) = nativeChannelCap q v
    exact nativeChannelCap_projector q hq v
  · rfl

/-- The inverse scalar splitting uses the raw channel eigenvalue exactly once. -/
theorem nativeChannelScalarSplittingEquiv_symm_apply (hq : q ^ 2 + 1 ≠ 0)
    (c : ℂ) (b : LinearMap.ker (nativeChannelCap q)) :
    (nativeChannelScalarSplittingEquiv q hq).symm (c, b) =
      (c / (q ^ 2 + 1)) • nativeChannelCup q + b := by
  apply (nativeChannelScalarSplittingEquiv q hq).injective
  rw [LinearEquiv.apply_symm_apply, nativeChannelScalarSplittingEquiv_apply]
  apply Prod.ext
  · change c = nativeChannelCap q ((c / (q ^ 2 + 1)) • nativeChannelCup q + b)
    rw [map_add, map_smul, nativeChannelCap_cup, LinearMap.mem_ker.mp b.property, add_zero]
    simp [smul_eq_mul, div_eq_mul_inv, hq]
  · apply Subtype.ext
    change (b : NativeChannelTensor q) =
      (c / (q ^ 2 + 1)) • nativeChannelCup q + b -
        nativeChannelProjector q ((c / (q ^ 2 + 1)) • nativeChannelCup q + b)
    rw [map_add, map_smul, nativeChannelProjector_cup q hq]
    have hb : nativeChannelProjector q b = 0 :=
      LinearMap.mem_ker.mp ((nativeChannelProjector_ker q hq).symm ▸ b.property)
    rw [hb, add_zero]
    abel

end TauCeti.UqSl2
