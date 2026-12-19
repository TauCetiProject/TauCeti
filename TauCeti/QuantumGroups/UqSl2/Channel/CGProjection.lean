/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.Channel.ClebschGordan
public import TauCeti.QuantumGroups.UqSl2.Channel.Trivial.Basic
public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Projection

/-!
# The actual native cap kernel and its generic ladder coordinates

The named zero-channel projection reconstructs the cap kernel and gives a
quantum-group-linear equivalence with the highest-weight-two ladder module.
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
    simp [channelCupCoordinates]
  rw [hg, smul_zero] at h
  have hh := congrArg (trivialEquiv ℂ (UqSl2 q)) h
  simpa only [g, LinearMap.comp_apply, nativeChannelCapMap,
    LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply, map_zero] using hh

omit [Fact (q ≠ 0)] in
/-- The zero-dimensional ladder is exactly its single chosen basis coordinate. -/
theorem nativeChannelCG_zero_ladder_coordinates (y : LadderModule q 0 1) :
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
  have hq2 : q ^ 2 ≠ 1 := by
    intro hh
    have hz := (quantumInteger_eq_zero_iff (Fact.out : q ≠ 0) 1).mpr
      (by simpa using hh)
    rw [quantumInteger_one hq.sub_inv_ne_zero] at hz
    exact one_ne_zero hz
  rw [hi, ← (nativeChannelCup_eq_clebschGordanVector_one_iff q).mpr hq2]

/-- The actual highest-weight-zero coordinate of the inverse CG decomposition. -/
def nativeChannelCGProjectionCoefficient (hq : IsGenericQuantumParameter q)
    (v : NativeChannelTensor q) : ℂ :=
  (LadderModule.basis q 0 1).repr
    ((clebschGordanEquiv (m := 1) (n := 1) (ε := 1) (δ := 1) hq).symm v
      (⟨1, by decide⟩ : Fin (min 1 1 + 1))) 0

omit [Fact (q ≠ 0)] in
/-- Genericity implies that the bounded cup normalization is invertible. -/
theorem nativeChannelCG_generic_normalization_ne_zero (hq : IsGenericQuantumParameter q) :
    q ^ 2 + 1 ≠ 0 := by
  intro h
  have hh : q ^ 2 = -1 := (eq_neg_iff_add_eq_zero).mpr h
  apply hq.pow_ne_one (n := 4) (by decide)
  calc
    q ^ 4 = (q ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hh]; norm_num

/-- Applying the raw cap to the actual inverse CG expansion extracts its zero-weight channel. -/
theorem nativeChannelCGProjectionCoefficient_mul (hq : IsGenericQuantumParameter q)
    (v : NativeChannelTensor q) :
    nativeChannelCGProjectionCoefficient q hq v * (q ^ 2 + 1) = nativeChannelCap q v := by
  let e := clebschGordanEquiv (m := 1) (n := 1) (ε := 1) (δ := 1) hq
  have hv : nativeChannelCap q v =
      nativeChannelCGProjectionCoefficient q hq v * (q ^ 2 + 1) := by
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
    rfl
  exact hv.symm

/-- The inverse CG coefficient is the raw cap divided by q²+1. -/
theorem nativeChannelCGProjectionCoefficient_eq (hq : IsGenericQuantumParameter q)
    (v : NativeChannelTensor q) :
    nativeChannelCGProjectionCoefficient q hq v = nativeChannelCap q v / (q ^ 2 + 1) :=
  (eq_div_iff (nativeChannelCG_generic_normalization_ne_zero q hq)).mpr
    (nativeChannelCGProjectionCoefficient_mul q hq v)

/-- The actual inverse j=1 component, the right side of `clebschGordanProjection_apply`. -/
theorem nativeChannelCG_inverse_one_eq (hq : IsGenericQuantumParameter q)
    (v : NativeChannelTensor q) :
    (clebschGordanEquiv (m := 1) (n := 1) (ε := 1) (δ := 1) hq).symm v
        (⟨1, by decide⟩ : Fin (min 1 1 + 1)) =
      (nativeChannelCap q v / (q ^ 2 + 1)) • LadderModule.vec q 0 1 0 := by
  have h := nativeChannelCG_zero_ladder_coordinates q
    ((clebschGordanEquiv (m := 1) (n := 1) (ε := 1) (δ := 1) hq).symm v
      (⟨1, by decide⟩ : Fin (min 1 1 + 1)))
  change _ = nativeChannelCGProjectionCoefficient q hq v • LadderModule.vec q 0 1 0 at h
  rw [nativeChannelCGProjectionCoefficient_eq] at h
  exact h

/-- The included inverse component equals the quadratic normalization of rawP. -/
theorem nativeChannelCG_included_inverse_eq_rawP (hq : IsGenericQuantumParameter q)
    (v : NativeChannelTensor q) :
    clebschGordanInclusion (m := 1) (n := 1) (ε := 1) (δ := 1) hq
        (⟨1, by decide⟩ : Fin (min 1 1 + 1))
        ((clebschGordanEquiv (m := 1) (n := 1) (ε := 1) (δ := 1) hq).symm v
          (⟨1, by decide⟩ : Fin (min 1 1 + 1))) =
      (q ^ 2 + 1)⁻¹ • nativeChannelOperator q v := by
  rw [nativeChannelCG_inclusion_one_coordinates]
  change nativeChannelCGProjectionCoefficient q hq v • nativeChannelCup q = _
  rw [nativeChannelCGProjectionCoefficient_eq]
  change (nativeChannelCap q v / (q ^ 2 + 1)) • nativeChannelCup q =
    (q ^ 2 + 1)⁻¹ • (nativeChannelCap q v • nativeChannelCup q)
  rw [smul_smul, div_eq_mul_inv, mul_comm]

/-- The actual named highest-weight-zero projection has the native cap coefficient. -/
theorem nativeChannelCG_named_projection_eq_cap (hq : IsGenericQuantumParameter q)
    (v : NativeChannelTensor q) :
    clebschGordanProjection (m := 1) (n := 1) (ε := 1) (δ := 1) hq
        (⟨1, by decide⟩ : Fin (min 1 1 + 1)) v =
      (nativeChannelCap q v / (q ^ 2 + 1)) • LadderModule.vec q 0 1 0 := by
  rw [clebschGordanProjection_apply]
  exact nativeChannelCG_inverse_one_eq q hq v

/-- The actual named projection followed by its inclusion equals normalized rawP. -/
theorem nativeChannelCG_named_inclusion_projection_eq_rawP (hq : IsGenericQuantumParameter q)
    (v : NativeChannelTensor q) :
    clebschGordanInclusion (m := 1) (n := 1) (ε := 1) (δ := 1) hq
        (⟨1, by decide⟩ : Fin (min 1 1 + 1))
        (clebschGordanProjection hq (⟨1, by decide⟩ : Fin (min 1 1 + 1)) v) =
      (q ^ 2 + 1)⁻¹ • nativeChannelOperator q v := by
  rw [clebschGordanProjection_apply]
  exact nativeChannelCG_included_inverse_eq_rawP q hq v

/-- The single basis coordinate of the named projection is the scalar native cap quotient. -/
theorem nativeChannelCG_named_projection_coordinate (hq : IsGenericQuantumParameter q)
    (v : NativeChannelTensor q) :
    (LadderModule.basis q 0 1).repr
        (clebschGordanProjection (m := 1) (n := 1) (ε := 1) (δ := 1) hq
          (⟨1, by decide⟩ : Fin (min 1 1 + 1)) v) 0 =
      nativeChannelCap q v / (q ^ 2 + 1) := by
  rw [nativeChannelCG_named_projection_eq_cap]
  simp [LadderModule.basis_repr_vec]

end TauCeti.UqSl2

public noncomputable section

namespace TauCeti.UqSl2

open BialgebraModule

variable (q : ℂ) [Fact (q ≠ 0)]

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

/-- The named highest-weight-two channel equals the existing actual equivariant complement. -/
theorem nativeChannelCG_named_zero_comp_eq_complement (hq : IsGenericQuantumParameter q) :
    (clebschGordanInclusion (m := 1) (n := 1) (ε := 1) (δ := 1) hq
        (⟨0, by decide⟩ : Fin (min 1 1 + 1))).comp
        (clebschGordanProjection (ε := 1) (δ := 1) hq (⟨0, by decide⟩ : Fin (min 1 1 + 1))) =
      nativeChannelEquivariantComplement q := by
  apply LinearMap.ext
  intro v
  change _ = v - (q ^ 2 + 1)⁻¹ • nativeChannelOperator q v
  exact nativeChannelCG_named_zero_inclusion_projection_eq_sub_rawP q hq v

/-- On the actual cap kernel, the named highest-weight-two channel reconstructs the vector. -/
theorem nativeChannelCG_named_zero_reconstructs_cap_kernel (hq : IsGenericQuantumParameter q)
    (v : NativeChannelTensor q) (hv : nativeChannelCapMap q v = 0) :
    clebschGordanInclusion (m := 1) (n := 1) (ε := 1) (δ := 1) hq
        (⟨0, by decide⟩ : Fin (min 1 1 + 1))
        (clebschGordanProjection (ε := 1) (δ := 1) hq
            (⟨0, by decide⟩ : Fin (min 1 1 + 1)) v) = v := by
  have hc := congrArg (trivialEquiv ℂ (UqSl2 q)) hv
  rw [nativeChannelCapMap_apply, map_zero] at hc
  rw [nativeChannelCG_named_zero_inclusion_projection_eq_sub_rawP]
  change v - (q ^ 2 + 1)⁻¹ • (nativeChannelCap q v • nativeChannelCup q) = v
  rw [hc, zero_smul, smul_zero, sub_zero]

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
    exact ⟨clebschGordanProjection (ε := 1) (δ := 1) hq (⟨0, by decide⟩ : Fin (min 1 1 + 1)) v,
      nativeChannelCG_named_zero_reconstructs_cap_kernel q hq v (LinearMap.mem_ker.mp hv)⟩

/-- Both actual ladder coordinates reconstruct a native tensor uniquely. -/
theorem nativeChannelCG_named_unique_reconstruction (hq : IsGenericQuantumParameter q)
    (v : NativeChannelTensor q) :
    ∃! y : LadderModule q 2 1 × LadderModule q 0 1,
      clebschGordanInclusion (m := 1) (n := 1) (ε := 1) (δ := 1) hq
          (⟨0, by decide⟩ : Fin (min 1 1 + 1)) y.1 +
        clebschGordanInclusion (ε := 1) (δ := 1) hq
            (⟨1, by decide⟩ : Fin (min 1 1 + 1)) y.2 = v := by
  refine ⟨⟨clebschGordanProjection (ε := 1) (δ := 1) hq (⟨0, by decide⟩ : Fin (min 1 1 + 1)) v,
    clebschGordanProjection (ε := 1) (δ := 1) hq (⟨1, by decide⟩ : Fin (min 1 1 + 1)) v⟩, ?_, ?_⟩
  · dsimp only
    rw [nativeChannelCG_named_zero_inclusion_projection_eq_sub_rawP,
      nativeChannelCG_named_inclusion_projection_eq_rawP]
    exact sub_add_cancel _ _
  · intro y hy
    have h01 : (⟨0, by decide⟩ : Fin (min 1 1 + 1)) ≠ ⟨1, by decide⟩ := by decide
    apply Prod.ext
    · have h := congrArg
        (clebschGordanProjection (m := 1) (n := 1) (ε := 1) (δ := 1) hq
          (⟨0, by decide⟩ : Fin (min 1 1 + 1))) hy
      rw [map_add, clebschGordanProjection_inclusion_self,
        clebschGordanProjection_inclusion_of_ne hq h01, add_zero] at h
      exact h
    · have h := congrArg
        (clebschGordanProjection (m := 1) (n := 1) (ε := 1) (δ := 1) hq
          (⟨1, by decide⟩ : Fin (min 1 1 + 1))) hy
      rw [map_add, clebschGordanProjection_inclusion_of_ne hq h01.symm,
        clebschGordanProjection_inclusion_self, zero_add] at h
      exact h



/-- The actual highest-weight-two inclusion and named zero projection identify the cap kernel. -/
@[expose] def nativeChannelCGCapKernelLadderEquiv (hq : IsGenericQuantumParameter q) :
    LadderModule q 2 1 ≃ₗ[UqSl2 q] LinearMap.ker (nativeChannelCapMap q) where
  toFun a := ⟨clebschGordanInclusion (m := 1) (n := 1) (ε := 1) (δ := 1) hq
      (⟨0, by decide⟩ : Fin (min 1 1 + 1)) a, by
    apply LinearMap.mem_ker.mpr
    apply (trivialEquiv ℂ (UqSl2 q)).injective
    rw [nativeChannelCapMap_apply, map_zero]
    exact nativeChannelCGCap_inclusion_zero q hq a⟩
  invFun v := clebschGordanProjection (m := 1) (n := 1) (ε := 1) (δ := 1) hq
    (⟨0, by decide⟩ : Fin (min 1 1 + 1)) (v : NativeChannelTensor q)
  left_inv a := by
    change clebschGordanProjection (m := 1) (n := 1) (ε := 1) (δ := 1) hq
      (⟨0, by decide⟩ : Fin (min 1 1 + 1))
      (clebschGordanInclusion (m := 1) (n := 1) (ε := 1) (δ := 1) hq
        (⟨0, by decide⟩ : Fin (min 1 1 + 1)) a) = a
    exact clebschGordanProjection_inclusion_self (m := 1) (n := 1) (ε := 1) (δ := 1) hq
      (⟨0, by decide⟩ : Fin (min 1 1 + 1)) a
  right_inv v := by
    apply Subtype.ext
    exact nativeChannelCG_named_zero_reconstructs_cap_kernel q hq
      (v : NativeChannelTensor q) (LinearMap.mem_ker.mp v.property)
  map_add' a b := by
    apply Subtype.ext
    exact map_add _ a b
  map_smul' x a := by
    apply Subtype.ext
    exact map_smul _ x a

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
        (⟨0, by decide⟩ : Fin (min 1 1 + 1)) (v : NativeChannelTensor q) := rfl

/-- Every actual cap-kernel vector is recovered by the chosen named ladder projection. -/
theorem nativeChannelCGCapKernelLadderEquiv_reconstruction
    (hq : IsGenericQuantumParameter q) (v : LinearMap.ker (nativeChannelCapMap q)) :
    (nativeChannelCGCapKernelLadderEquiv q hq
        ((nativeChannelCGCapKernelLadderEquiv q hq).symm v) : NativeChannelTensor q) =
      (v : NativeChannelTensor q) := by
  exact congrArg (fun w : LinearMap.ker (nativeChannelCapMap q) =>
    (w : NativeChannelTensor q)) ((nativeChannelCGCapKernelLadderEquiv q hq).apply_symm_apply v)

end TauCeti.UqSl2
