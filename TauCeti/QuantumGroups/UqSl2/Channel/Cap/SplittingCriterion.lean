/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.QuantumGroups.UqSl2.Channel.Trivial.Splitting
import Mathlib.Tactic

/-!
# The exact equivariant splitting criterion for the raw cap

The raw cap always surjects onto the trivial representation. It has a
quantum-group-linear right inverse exactly away from the repeated root.
-/

public noncomputable section
namespace TauCeti.UqSl2
open Module BialgebraModule
variable (q : ℂ) [Fact (q ≠ 0)]

/-- The raising-generator coordinate detects the two mixed native tensor coordinates. -/
theorem nativeChannel_e_coordinate00 (hq : q - q⁻¹ ≠ 0) (v : NativeChannelTensor q) :
    nativeChannelCoordinates q (e q • v) (0, 0) =
      q * nativeChannelCoordinates q v (0, 1) + nativeChannelCoordinates q v (1, 0) := by
  let c (i : Fin 2 × Fin 2) :=
    (LinearMap.proj i : (Fin 2 × Fin 2 → ℂ) →ₗ[ℂ] ℂ).comp
      (nativeChannelCoordinates q).toLinearMap
  have h : (c (0, 0)).comp (Algebra.lsmul ℂ ℂ (NativeChannelTensor q) (e q)) =
      q • c (0, 1) + c (1, 0) := by
    apply (nativeChannelBasis q).ext
    rintro ⟨i, j⟩
    change nativeChannelCoordinates q (e q • nativeChannelBasis q (i, j)) (0, 0) =
      q * nativeChannelCoordinates q (nativeChannelBasis q (i, j)) (0, 1) +
        nativeChannelCoordinates q (nativeChannelBasis q (i, j)) (1, 0)
    rw [nativeChannelBasis_apply]
    fin_cases i <;> fin_cases j
    all_goals simp only [e_smul_tmul, LadderModule.e_smul_basis, LadderModule.k_smul_basis]
    all_goals simp [
      (show LadderModule.vec q 1 1 0 = LadderModule.basis q 1 1 0 from
        LadderModule.vec_coe (0 : Fin 2)),
      ← nativeChannelBasis_apply, ← smul_tmul', nativeChannelCoordinates,
      Basis.equivFun_self, quantumInteger_one hq]
  exact LinearMap.congr_fun h v

private theorem sub_inv_ne_zero_at_repeated_root (hq : q ^ 2 = -1) : q - q⁻¹ ≠ 0 := by
  intro h
  have hs : q ^ 2 = 1 := by
    calc
      q ^ 2 = q * q := pow_two q
      _ = q * q⁻¹ := congrArg (q * ·) (sub_eq_zero.mp h)
      _ = 1 := mul_inv_cancel₀ (Fact.out : q ≠ 0)
  norm_num [hq] at hs

/-- At a repeated root, every vector killed by the raising generator has zero raw cap. -/
theorem nativeChannelCap_eq_zero_of_e_smul_eq_zero (hq : q ^ 2 = -1)
    (v : NativeChannelTensor q) (he : e q • v = 0) : nativeChannelCap q v = 0 := by
  have h := nativeChannel_e_coordinate00 q (sub_inv_ne_zero_at_repeated_root q hq) v
  rw [he, map_zero] at h
  simp only [Pi.zero_apply] at h
  rw [nativeChannelCap_eq_coordinates]
  linear_combination q * h + nativeChannelCoordinates q v (0, 1) * hq

/-- Every actual intertwiner from the trivial module is killed by raw cap at the repeated root. -/
theorem nativeChannelCapMap_comp_eq_zero (hq : q ^ 2 = -1)
    (s : Trivial ℂ (UqSl2 q) →ₗ[UqSl2 q] NativeChannelTensor q) :
    (nativeChannelCapMap q).comp s = 0 := by
  ext z
  apply (trivialEquiv ℂ (UqSl2 q)).injective
  change trivialEquiv ℂ (UqSl2 q) (nativeChannelCapMap q (s z)) =
    trivialEquiv ℂ (UqSl2 q) 0
  rw [nativeChannelCapMap_apply, map_zero]
  apply nativeChannelCap_eq_zero_of_e_smul_eq_zero q hq
  rw [← s.map_smul]
  have hz : e q • z = 0 := by
    apply (trivialEquiv ℂ (UqSl2 q)).injective
    simp [trivialEquiv_smul, ← counit_apply]
  rw [hz, map_zero]

/-- The surjective raw cap has no actual UqSl2-linear section at a repeated root. -/
theorem nativeChannelCapMap_comp_ne_id (hq : q ^ 2 = -1)
    (s : Trivial ℂ (UqSl2 q) →ₗ[UqSl2 q] NativeChannelTensor q) :
    (nativeChannelCapMap q).comp s ≠ LinearMap.id := by
  rw [nativeChannelCapMap_comp_eq_zero q hq s]
  intro h
  have hz := LinearMap.congr_fun h ((trivialEquiv ℂ (UqSl2 q)).symm 1)
  have hc := congrArg (trivialEquiv ℂ (UqSl2 q)) hz
  simp at hc

/-- The raw cap admits an actual quantum-group-linear section exactly at distinct roots. -/
theorem nativeChannelCapMap_has_section_iff :
    (∃ s : Trivial ℂ (UqSl2 q) →ₗ[UqSl2 q] NativeChannelTensor q,
      (nativeChannelCapMap q).comp s = LinearMap.id) ↔ q ^ 2 + 1 ≠ 0 := by
  constructor
  · rintro ⟨s, hs⟩ hq
    have hroot : q ^ 2 = -1 := by linear_combination hq
    exact nativeChannelCapMap_comp_ne_id q hroot s hs
  · intro hq
    refine ⟨nativeChannelSplitCupMap q, ?_⟩
    ext z
    exact nativeChannelCapMap_splitCupMap q hq z

/-- The actual native tensor square is not semisimple at a repeated root. -/
theorem nativeChannel_not_isSemisimpleModule (hq : q ^ 2 = -1) :
    ¬ IsSemisimpleModule (UqSl2 q) (NativeChannelTensor q) := by
  intro h
  letI := h
  obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property (nativeChannelCapMap q)
    (nativeChannelCapMap_surjective q) (LinearMap.id :
      Trivial ℂ (UqSl2 q) →ₗ[UqSl2 q] Trivial ℂ (UqSl2 q))
  exact nativeChannelCapMap_comp_ne_id q hq s hs

end TauCeti.UqSl2
