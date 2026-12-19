/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.Channel.ClebschGordan
public import TauCeti.QuantumGroups.UqSl2.Channel.Trivial.Basic
public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Projection

import TauCeti.Algebra.Field.Basic

/-!
# The actual native cap kernel and its generic ladder coordinates

The existing named Clebsch–Gordan projections have explicit raw cap coefficients.
Their highest-weight-two inclusion identifies the actual cap kernel through the
standard range equivalence, with no additional projector or tensor decomposition API.
-/

public noncomputable section

namespace TauCeti.UqSl2

open BialgebraModule

variable (q : ℂ) [Fact (q ≠ 0)]

/-- The cap kills the entire actual highest-weight-two inclusion. -/
theorem nativeChannelCGCap_inclusion_zero (hq : IsGenericQuantumParameter q)
    (y : LadderModule q 2 1) :
    nativeChannelCap q
      (clebschGordanInclusion (m := 1) (n := 1) (ε := 1) (δ := 1) hq
        (⟨0, by decide⟩ : Fin (min 1 1 + 1)) y) = 0 := by
  let g : LadderModule q 2 1 →ₗ[UqSl2 q] Trivial ℂ (UqSl2 q) := (nativeChannelCapMap q).comp
    (clebschGordanInclusion (m := 1) (n := 1) (ε := 1) (δ := 1) hq
      (⟨0, by decide⟩ : Fin (min 1 1 + 1)))
  have h := LadderModule.apply_eq_basis_repr_zero_smul hq g y
  have hi : clebschGordanInclusion (m := 1) (n := 1) (ε := 1) (δ := 1) hq
      (⟨0, by decide⟩ : Fin (min 1 1 + 1)) (LadderModule.vec q 2 1 0) =
      nativeChannelBasis q (0, 0) := by
    have hi0 : clebschGordanInclusion (m := 1) (n := 1) (ε := 1) (δ := 1) hq
        (⟨0, by decide⟩ : Fin (min 1 1 + 1)) (LadderModule.vec q 2 1 0) =
        clebschGordanVector q 1 1 1 1 0 :=
      clebschGordanInclusion_vec_zero (m := 1) (n := 1) (ε := 1) (δ := 1) hq
        (⟨0, by decide⟩ : Fin (min 1 1 + 1))
    rw [hi0, clebschGordanVector_zero, nativeChannelBasis_apply]
    congr 1 <;> exact LadderModule.vec_coe (0 : Fin 2)
  have hg : g (LadderModule.vec q 2 1 0) = 0 := by
    apply (trivialEquiv ℂ (UqSl2 q)).injective
    simp only [g, LinearMap.comp_apply, nativeChannelCapMap,
      LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply, map_zero]
    change nativeChannelCap q
      (clebschGordanInclusion (m := 1) (n := 1) (ε := 1) (δ := 1) hq
        (⟨0, by decide⟩ : Fin (min 1 1 + 1)) (LadderModule.vec q 2 1 0)) = 0
    rw [hi, nativeChannelCap_basis]
    simp
  rw [hg, smul_zero] at h
  have hh := congrArg (trivialEquiv ℂ (UqSl2 q)) h
  simpa only [g, LinearMap.comp_apply, nativeChannelCapMap,
    LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply, map_zero] using hh

omit [Fact (q ≠ 0)] in
/-- The one-dimensional highest-weight-zero ladder is exactly its single chosen basis coordinate. -/
private theorem nativeChannelCG_zero_ladder_coordinates (y : LadderModule q 0 1) :
    y = (LadderModule.basis q 0 1).repr y 0 • LadderModule.vec q 0 1 0 := by
  have h := (LadderModule.basis q 0 1).sum_repr y
  have hh : y = (LadderModule.basis q 0 1).repr y 0 • LadderModule.basis q 0 1 0 := by
    simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] using h.symm
  calc
    y = (LadderModule.basis q 0 1).repr y 0 • LadderModule.basis q 0 1 0 := hh
    _ = _ := by
      congr 1
      exact (LadderModule.vec_coe (0 : Fin 1)).symm

/-- The actual j=1 inclusion has the cup normalization fixed by its highest vector. -/
theorem nativeChannelCG_inclusion_one_coordinates (hq : IsGenericQuantumParameter q)
    (y : LadderModule q 0 1) :
    clebschGordanInclusion (m := 1) (n := 1) (ε := 1) (δ := 1) hq
      (⟨1, by decide⟩ : Fin (min 1 1 + 1)) y =
      (LadderModule.basis q 0 1).repr y 0 • nativeChannelCup q := by
  conv_lhs => rw [nativeChannelCG_zero_ladder_coordinates q y]
  rw [LinearMap.map_smul_of_tower]
  have hi : clebschGordanInclusion (m := 1) (n := 1) (ε := 1) (δ := 1) hq
      (⟨1, by decide⟩ : Fin (min 1 1 + 1)) (LadderModule.vec q 0 1 0) =
      clebschGordanVector q 1 1 1 1 1 :=
    clebschGordanInclusion_vec_zero (m := 1) (n := 1) (ε := 1) (δ := 1) hq
      (⟨1, by decide⟩ : Fin (min 1 1 + 1))
  have hq2 : q ^ 2 ≠ 1 :=
    fun h => hq.sub_inv_ne_zero ((sub_inv_eq_zero_iff (Fact.out : q ≠ 0)).mpr h)
  rw [hi, ← (nativeChannelCup_eq_clebschGordanVector_one_iff q).mpr hq2]

omit [Fact (q ≠ 0)] in
/-- Genericity implies that the bounded cup normalization is invertible. -/
private theorem nativeChannelCG_generic_normalization_ne_zero (hq : IsGenericQuantumParameter q) :
    q ^ 2 + 1 ≠ 0 := by
  intro h
  have hh : q ^ 2 = -1 := (eq_neg_iff_add_eq_zero).mpr h
  apply hq.pow_ne_one (n := 4) (by decide)
  calc
    q ^ 4 = (q ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hh]; norm_num

/-- Applying the raw cap to the actual inverse CG expansion extracts its zero-weight channel. -/
theorem nativeChannelCG_named_projection_coordinate_mul (hq : IsGenericQuantumParameter q)
    (v : NativeChannelTensor q) :
    (LadderModule.basis q 0 1).repr
      (clebschGordanProjection (m := 1) (n := 1) (ε := 1) (δ := 1) hq
        (⟨1, by decide⟩ : Fin (min 1 1 + 1)) v) 0 * (q ^ 2 + 1) = nativeChannelCap q v := by
  let e := clebschGordanEquiv (m := 1) (n := 1) (ε := 1) (δ := 1) hq
  have hv : nativeChannelCap q v =
      (LadderModule.basis q 0 1).repr
      (clebschGordanProjection (m := 1) (n := 1) (ε := 1) (δ := 1) hq
        (⟨1, by decide⟩ : Fin (min 1 1 + 1)) v) 0 * (q ^ 2 + 1) := by
    conv_lhs => rw [← e.apply_symm_apply v]
    rw [clebschGordanEquiv_apply]
    change nativeChannelCap q (∑ j : Fin 2,
      clebschGordanInclusion (m := 1) (n := 1) (ε := 1) (δ := 1) hq j
        (e.symm v j)) = _
    rw [Fin.sum_univ_two, map_add]
    change nativeChannelCap q (clebschGordanInclusion hq
        (⟨0, by decide⟩ : Fin (min 1 1 + 1)) (e.symm v ⟨0, by decide⟩)) +
      nativeChannelCap q (clebschGordanInclusion hq
        (⟨1, by decide⟩ : Fin (min 1 1 + 1)) (e.symm v ⟨1, by decide⟩)) = _
    rw [nativeChannelCGCap_inclusion_zero, nativeChannelCG_inclusion_one_coordinates,
      map_smul, nativeChannelCap_cup]
    simp only [zero_add, smul_eq_mul]
    rw [clebschGordanProjection_apply]
  exact hv.symm

/-- The inverse CG coefficient is the raw cap divided by q²+1. -/
theorem nativeChannelCG_named_projection_coordinate (hq : IsGenericQuantumParameter q)
    (v : NativeChannelTensor q) :
    (LadderModule.basis q 0 1).repr
      (clebschGordanProjection (m := 1) (n := 1) (ε := 1) (δ := 1) hq
        (⟨1, by decide⟩ : Fin (min 1 1 + 1)) v) 0 = nativeChannelCap q v / (q ^ 2 + 1) :=
  (eq_div_iff (nativeChannelCG_generic_normalization_ne_zero q hq)).mpr
    (nativeChannelCG_named_projection_coordinate_mul q hq v)

/-- The actual named highest-weight-zero projection has the native cap coefficient. -/
theorem nativeChannelCG_named_projection_eq_cap (hq : IsGenericQuantumParameter q)
    (v : NativeChannelTensor q) :
    clebschGordanProjection (m := 1) (n := 1) (ε := 1) (δ := 1) hq
        (⟨1, by decide⟩ : Fin (min 1 1 + 1)) v =
      (nativeChannelCap q v / (q ^ 2 + 1)) • LadderModule.vec q 0 1 0 := by
  have h := nativeChannelCG_zero_ladder_coordinates q
    (clebschGordanProjection (m := 1) (n := 1) (ε := 1) (δ := 1) hq
      (⟨1, by decide⟩ : Fin (min 1 1 + 1)) v)
  rw [nativeChannelCG_named_projection_coordinate] at h
  exact h

/-- The actual named projection followed by its inclusion equals normalized rawP. -/
theorem nativeChannelCG_named_inclusion_projection_eq_rawP (hq : IsGenericQuantumParameter q)
    (v : NativeChannelTensor q) :
    clebschGordanInclusion (m := 1) (n := 1) (ε := 1) (δ := 1) hq
        (⟨1, by decide⟩ : Fin (min 1 1 + 1))
        (clebschGordanProjection hq (⟨1, by decide⟩ : Fin (min 1 1 + 1)) v) =
      (q ^ 2 + 1)⁻¹ • nativeChannelOperator q v := by
  rw [nativeChannelCG_inclusion_one_coordinates]
  change (LadderModule.basis q 0 1).repr
      (clebschGordanProjection (m := 1) (n := 1) (ε := 1) (δ := 1) hq
        (⟨1, by decide⟩ : Fin (min 1 1 + 1)) v) 0 • nativeChannelCup q = _
  rw [nativeChannelCG_named_projection_coordinate]
  change (nativeChannelCap q v / (q ^ 2 + 1)) • nativeChannelCup q =
    (q ^ 2 + 1)⁻¹ • (nativeChannelCap q v • nativeChannelCup q)
  rw [smul_smul, div_eq_mul_inv, mul_comm]

/-- The actual highest-weight-two channel is identity minus the normalized raw cup-cap map. -/
theorem nativeChannelCG_named_zero_inclusion_projection_eq_sub_rawP
    (hq : IsGenericQuantumParameter q) (v : NativeChannelTensor q) :
    clebschGordanInclusion (m := 1) (n := 1) (ε := 1) (δ := 1) hq
        (⟨0, by decide⟩ : Fin (min 1 1 + 1))
        (clebschGordanProjection (ε := 1) (δ := 1) hq (⟨0, by decide⟩ : Fin (min 1 1 + 1)) v) =
      v - (q ^ 2 + 1)⁻¹ • nativeChannelOperator q v := by
  have h := sum_clebschGordanInclusion_projection (m := 1) (n := 1)
    (ε := 1) (δ := 1) hq v
  change (∑ j : Fin 2,
    clebschGordanInclusion (m := 1) (n := 1) (ε := 1) (δ := 1) hq j
      (clebschGordanProjection (ε := 1) (δ := 1) hq j v)) = v at h
  rw [Fin.sum_univ_two] at h
  change clebschGordanInclusion (m := 1) (n := 1) (ε := 1) (δ := 1) hq
      (⟨0, by decide⟩ : Fin (min 1 1 + 1))
      (clebschGordanProjection (ε := 1) (δ := 1) hq
        (⟨0, by decide⟩ : Fin (min 1 1 + 1)) v) +
    clebschGordanInclusion (m := 1) (n := 1) (ε := 1) (δ := 1) hq
      (⟨1, by decide⟩ : Fin (min 1 1 + 1))
      (clebschGordanProjection (ε := 1) (δ := 1) hq
        (⟨1, by decide⟩ : Fin (min 1 1 + 1)) v) = v at h
  rw [nativeChannelCG_named_inclusion_projection_eq_rawP] at h
  exact eq_sub_of_add_eq h

/-- The actual highest-weight-two inclusion has image exactly the Uq-linear cap kernel. -/
theorem nativeChannelCG_named_zero_range_eq_cap_kernel (hq : IsGenericQuantumParameter q) :
    LinearMap.range (clebschGordanInclusion (m := 1) (n := 1) (ε := 1) (δ := 1) hq
      (⟨0, by decide⟩ : Fin (min 1 1 + 1))) = LinearMap.ker (nativeChannelCapMap q) := by
  apply le_antisymm
  · rintro v ⟨y, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply (trivialEquiv ℂ (UqSl2 q)).injective
    rw [nativeChannelCapMap_apply, map_zero]
    exact nativeChannelCGCap_inclusion_zero q hq y
  · intro v hv
    refine ⟨clebschGordanProjection (ε := 1) (δ := 1) hq
      (⟨0, by decide⟩ : Fin (min 1 1 + 1)) v, ?_⟩
    have hc := congrArg (trivialEquiv ℂ (UqSl2 q)) (LinearMap.mem_ker.mp hv)
    rw [nativeChannelCapMap_apply, map_zero] at hc
    rw [nativeChannelCG_named_zero_inclusion_projection_eq_sub_rawP]
    change v - (q ^ 2 + 1)⁻¹ • (nativeChannelCap q v • nativeChannelCup q) = v
    rw [hc, zero_smul, smul_zero, sub_zero]

/-- The standard range equivalence identifies the actual highest-weight-two cap kernel. -/
@[expose] def nativeChannelCGCapKernelLadderEquiv (hq : IsGenericQuantumParameter q) :
    LadderModule q 2 1 ≃ₗ[UqSl2 q] LinearMap.ker (nativeChannelCapMap q) :=
  (LinearEquiv.ofInjective
    (clebschGordanInclusion (m := 1) (n := 1) (ε := 1) (δ := 1) hq
      (⟨0, by decide⟩ : Fin (min 1 1 + 1)))
    (clebschGordanInclusion_injective hq (⟨0, by decide⟩ : Fin (min 1 1 + 1)))).trans
      (LinearEquiv.ofEq _ _ (nativeChannelCG_named_zero_range_eq_cap_kernel q hq))

/-- The forward equivalence is the actual normalized highest-weight-two inclusion. -/
@[simp] theorem nativeChannelCGCapKernelLadderEquiv_apply_coe
    (hq : IsGenericQuantumParameter q) (a : LadderModule q 2 1) :
    (nativeChannelCGCapKernelLadderEquiv q hq a : NativeChannelTensor q) =
      clebschGordanInclusion (m := 1) (n := 1) (ε := 1) (δ := 1) hq
        (⟨0, by decide⟩ : Fin (min 1 1 + 1)) a := rfl

/-- The inverse equivalence is the existing actual named highest-weight-two projection. -/
@[simp] theorem nativeChannelCGCapKernelLadderEquiv_symm_apply
    (hq : IsGenericQuantumParameter q) (v : LinearMap.ker (nativeChannelCapMap q)) :
    (nativeChannelCGCapKernelLadderEquiv q hq).symm v =
      clebschGordanProjection (m := 1) (n := 1) (ε := 1) (δ := 1) hq
        (⟨0, by decide⟩ : Fin (min 1 1 + 1)) (v : NativeChannelTensor q) := by
  have he : clebschGordanInclusion (m := 1) (n := 1) (ε := 1) (δ := 1) hq
      (⟨0, by decide⟩ : Fin (min 1 1 + 1))
      ((nativeChannelCGCapKernelLadderEquiv q hq).symm v) =
      (v : NativeChannelTensor q) := by
    simpa only [nativeChannelCGCapKernelLadderEquiv_apply_coe] using
      congrArg (fun w : LinearMap.ker (nativeChannelCapMap q) => (w : NativeChannelTensor q))
        ((nativeChannelCGCapKernelLadderEquiv q hq).apply_symm_apply v)
  rw [← he]
  exact (clebschGordanProjection_inclusion_self (m := 1) (n := 1)
    (ε := 1) (δ := 1) hq (⟨0, by decide⟩ : Fin (min 1 1 + 1)) _).symm


end TauCeti.UqSl2
