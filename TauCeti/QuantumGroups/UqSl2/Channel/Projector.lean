/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.Channel.Native

/-!
# Native fundamental channel projectors

At a nonzero raw channel eigenvalue, the cup-cap operator normalizes to an
intertwining projection onto the actual cup line. Its complementary projection
has image exactly the raw cap kernel. The repeated-root parameter remains
outside this normalization, without altering the unnormalised channel API.
-/

public noncomputable section
namespace TauCeti.UqSl2

variable (q : ℂ) [Fact (q ≠ 0)]

/-- Contracting the native raw cup gives the channel eigenvalue. -/
theorem nativeChannelCap_cup :
    nativeChannelCap q (nativeChannelCup q) = q ^ 2 + 1 := by
  rw [nativeChannelCap_eq_coordinates, nativeChannelCup_coordinates]
  simp [channelCupCoordinates]
  ring

/-- The positive channel projection on the actual native tensor carrier. -/
@[expose] def nativeChannelProjector : Module.End ℂ (NativeChannelTensor q) :=
  (q ^ 2 + 1)⁻¹ • nativeChannelOperator q

/-- The complementary channel projection on the actual native tensor carrier. -/
@[expose] def nativeChannelComplement : Module.End ℂ (NativeChannelTensor q) :=
  1 - nativeChannelProjector q

/-- The projection evaluates using the original raw contraction and cup. -/
theorem nativeChannelProjector_apply (v : NativeChannelTensor q) :
    nativeChannelProjector q v =
      (nativeChannelCap q v / (q ^ 2 + 1)) • nativeChannelCup q := by
  simp [nativeChannelProjector, nativeChannelOperator, div_eq_mul_inv,
    smul_smul, mul_comm]

/-- The normalized projection fixes the native cup. -/
@[simp] theorem nativeChannelProjector_cup (hq : q ^ 2 + 1 ≠ 0) :
    nativeChannelProjector q (nativeChannelCup q) = nativeChannelCup q := by
  rw [nativeChannelProjector_apply, nativeChannelCap_cup, div_self hq, one_smul]

/-- The normalized projection preserves the original contraction on arbitrary tensors. -/
@[simp] theorem nativeChannelCap_projector (hq : q ^ 2 + 1 ≠ 0)
    (v : NativeChannelTensor q) :
    nativeChannelCap q (nativeChannelProjector q v) = nativeChannelCap q v := by
  rw [nativeChannelProjector_apply, map_smul, nativeChannelCap_cup]
  simp [smul_eq_mul, div_eq_mul_inv, hq]

/-- The positive channel operator is an idempotent on the actual tensor module. -/
theorem nativeChannelProjector_idempotent (hq : q ^ 2 + 1 ≠ 0) :
    nativeChannelProjector q * nativeChannelProjector q = nativeChannelProjector q := by
  ext v
  change nativeChannelProjector q (nativeChannelProjector q v) = _
  rw [nativeChannelProjector_apply, nativeChannelCap_projector q hq,
    ← nativeChannelProjector_apply]

/-- The image of the normalized projector is the actual native cup line. -/
theorem nativeChannelProjector_range (hq : q ^ 2 + 1 ≠ 0) :
    LinearMap.range (nativeChannelProjector q) =
      Submodule.span ℂ {nativeChannelCup q} := by
  apply le_antisymm
  · rintro v ⟨w, rfl⟩
    rw [nativeChannelProjector_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · apply Submodule.span_le.mpr
    intro v hv
    have hv' : v = nativeChannelCup q := by simpa using hv
    subst v
    exact ⟨nativeChannelCup q, nativeChannelProjector_cup q hq⟩

/-- The projector fixes every tensor in the actual native cup line. -/
theorem nativeChannelProjector_eq_self_of_mem_span (hq : q ^ 2 + 1 ≠ 0)
    (v : NativeChannelTensor q) (hv : v ∈ Submodule.span ℂ {nativeChannelCup q}) :
    nativeChannelProjector q v = v := by
  rw [← nativeChannelProjector_range q hq] at hv
  obtain ⟨w, rfl⟩ := hv
  exact LinearMap.congr_fun (nativeChannelProjector_idempotent q hq) w

/-- The kernel of the normalized projector is exactly the original cap kernel. -/
theorem nativeChannelProjector_ker (hq : q ^ 2 + 1 ≠ 0) :
    LinearMap.ker (nativeChannelProjector q) = LinearMap.ker (nativeChannelCap q) := by
  ext v
  simp only [LinearMap.mem_ker]
  constructor
  · intro h
    rw [← nativeChannelCap_projector q hq v, h, map_zero]
  · intro h
    rw [nativeChannelProjector_apply, h, zero_div, zero_smul]

/-- The complementary projector has image precisely the actual raw cap kernel. -/
theorem nativeChannelComplement_range (hq : q ^ 2 + 1 ≠ 0) :
    LinearMap.range (nativeChannelComplement q) = LinearMap.ker (nativeChannelCap q) := by
  apply le_antisymm
  · rintro v ⟨w, rfl⟩
    change nativeChannelCap q (w - nativeChannelProjector q w) = 0
    rw [map_sub, nativeChannelCap_projector q hq, sub_self]
  · intro v hv
    have h := (nativeChannelProjector_ker q hq).symm ▸ hv
    refine ⟨v, ?_⟩
    change v - nativeChannelProjector q v = v
    rw [LinearMap.mem_ker.mp h, sub_zero]

/-- The complementary channel is idempotent on the full native tensor carrier. -/
theorem nativeChannelComplement_idempotent (hq : q ^ 2 + 1 ≠ 0) :
    nativeChannelComplement q * nativeChannelComplement q = nativeChannelComplement q := by
  ext v
  have h := LinearMap.congr_fun (nativeChannelProjector_idempotent q hq) v
  change nativeChannelProjector q (nativeChannelProjector q v) = nativeChannelProjector q v at h
  change (v - nativeChannelProjector q v) -
    nativeChannelProjector q (v - nativeChannelProjector q v) =
      v - nativeChannelProjector q v
  rw [map_sub, h, sub_self, sub_zero]

/-- Positive channel matrix coordinates use the same native normalization. -/
theorem nativeChannelProjector_toMatrix :
    LinearMap.toMatrix (nativeChannelBasis q) (nativeChannelBasis q)
      (nativeChannelProjector q) = (q ^ 2 + 1)⁻¹ • channelMatrix q := by
  simp [nativeChannelProjector, nativeChannelOperator_toMatrix]

/-- Both channels sum to the identity on every native tensor. -/
theorem nativeChannelProjector_add_complement :
    nativeChannelProjector q + nativeChannelComplement q = 1 := by
  simp [nativeChannelComplement]

/-- The normalized channel intertwines the full quantum-group action. -/
theorem nativeChannelProjector_smul (x : UqSl2 q) (v : NativeChannelTensor q) :
    nativeChannelProjector q (x • v) = x • nativeChannelProjector q v := by
  change (q ^ 2 + 1)⁻¹ • nativeChannelOperator q (x • v) =
    x • ((q ^ 2 + 1)⁻¹ • nativeChannelOperator q v)
  rw [nativeChannelOperator_smul]
  exact smul_comm _ _ _

/-- The complementary channel also intertwines the full quantum-group action. -/
theorem nativeChannelComplement_smul (x : UqSl2 q) (v : NativeChannelTensor q) :
    nativeChannelComplement q (x • v) = x • nativeChannelComplement q v := by
  change x • v - nativeChannelProjector q (x • v) =
    x • (v - nativeChannelProjector q v)
  rw [nativeChannelProjector_smul, smul_sub]


/-- The positive channel projection as an actual quantum-group-linear endomorphism. -/
@[expose] def nativeChannelEquivariantProjector :
    Module.End (UqSl2 q) (NativeChannelTensor q) where
  toFun := nativeChannelProjector q
  map_add' := (nativeChannelProjector q).map_add
  map_smul' := nativeChannelProjector_smul q

/-- The complementary projection as an actual quantum-group-linear endomorphism. -/
@[expose] def nativeChannelEquivariantComplement :
    Module.End (UqSl2 q) (NativeChannelTensor q) where
  toFun := nativeChannelComplement q
  map_add' := (nativeChannelComplement q).map_add
  map_smul' := nativeChannelComplement_smul q

/-- The equivariant projection keeps the original complex-linear tensor coordinates. -/
@[simp] theorem nativeChannelEquivariantProjector_apply (v : NativeChannelTensor q) :
    nativeChannelEquivariantProjector q v = nativeChannelProjector q v := rfl

/-- The complementary equivariant endomorphism keeps the original tensor coordinates. -/
@[simp] theorem nativeChannelEquivariantComplement_apply (v : NativeChannelTensor q) :
    nativeChannelEquivariantComplement q v = nativeChannelComplement q v := rfl

/-- The actual quantum-group-linear channel endomorphism is idempotent. -/
theorem nativeChannelEquivariantProjector_idempotent (hq : q ^ 2 + 1 ≠ 0) :
    nativeChannelEquivariantProjector q * nativeChannelEquivariantProjector q =
      nativeChannelEquivariantProjector q := by
  apply LinearMap.ext
  intro v
  exact LinearMap.congr_fun (nativeChannelProjector_idempotent q hq) v

/-- The actual complementary quantum-group-linear channel endomorphism is idempotent. -/
theorem nativeChannelEquivariantComplement_idempotent (hq : q ^ 2 + 1 ≠ 0) :
    nativeChannelEquivariantComplement q * nativeChannelEquivariantComplement q =
      nativeChannelEquivariantComplement q := by
  apply LinearMap.ext
  intro v
  exact LinearMap.congr_fun (nativeChannelComplement_idempotent q hq) v

end TauCeti.UqSl2
