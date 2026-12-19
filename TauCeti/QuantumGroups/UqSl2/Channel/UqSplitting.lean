/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.Channel.Projector
public import Mathlib.LinearAlgebra.Projection

/-!
# The channel splitting as an actual quantum-group linear equivalence

The range and kernel of the raw equivariant channel are genuine UqSl2
submodules at every nonzero parameter. Their underlying vectors are the complex cup line
and the raw cap
kernel. The complementary-submodule equivalence therefore preserves the full
quantum-group action in its type, as well as the original tensor coordinates.
-/

public noncomputable section
namespace TauCeti.UqSl2
variable (q : ℂ) [Fact (q ≠ 0)]

/-- The cup line as an actual quantum-group submodule of the native tensor. -/
@[expose] def nativeChannelUqCup : Submodule (UqSl2 q) (NativeChannelTensor q) :=
  LinearMap.range (nativeRawChannelEnd q)

/-- The cap kernel as an actual quantum-group submodule of the native tensor. -/
@[expose] def nativeChannelUqKernel : Submodule (UqSl2 q) (NativeChannelTensor q) :=
  LinearMap.ker (nativeRawChannelEnd q)

/-- The raw cup submodule has the original cup-line vectors at every nonzero parameter. -/
theorem mem_nativeChannelUqCup_iff (v : NativeChannelTensor q) :
    v ∈ nativeChannelUqCup q ↔ v ∈ Submodule.span ℂ {nativeChannelCup q} := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [nativeRawChannelEnd_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · intro hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    refine ⟨c • nativeChannelBasis q (0, 1), ?_⟩
    rw [nativeRawChannelEnd_apply, map_smul, nativeChannelCap_basis]
    simp [channelCupCoordinates]

/-- The raw channel kernel is exactly the original contraction kernel at every parameter. -/
theorem mem_nativeChannelUqKernel_iff (v : NativeChannelTensor q) :
    v ∈ nativeChannelUqKernel q ↔ nativeChannelCap q v = 0 := by
  change nativeChannelCap q v • nativeChannelCup q = 0 ↔ _
  constructor
  · intro h
    have hc := congrArg (fun w => nativeChannelCoordinates q w (0, 1)) h
    simpa [map_smul, nativeChannelCup_coordinates, channelCupCoordinates] using hc
  · intro h
    rw [h, zero_smul]

/-- Away from the repeated root, the raw cup line and cap kernel are complementary. -/
theorem nativeChannelUq_isCompl (hq : q ^ 2 + 1 ≠ 0) :
    IsCompl (nativeChannelUqCup q) (nativeChannelUqKernel q) := by
  have hr : nativeChannelUqCup q =
      LinearMap.range (nativeChannelEquivariantProjector q) := by
    ext v
    rw [mem_nativeChannelUqCup_iff]
    change _ ↔ v ∈ LinearMap.range (nativeChannelProjector q)
    rw [nativeChannelProjector_range q hq]
  have hk : nativeChannelUqKernel q =
      LinearMap.ker (nativeChannelEquivariantProjector q) := by
    ext v
    rw [mem_nativeChannelUqKernel_iff]
    change _ ↔ v ∈ LinearMap.ker (nativeChannelProjector q)
    rw [nativeChannelProjector_ker q hq, LinearMap.mem_ker]
  rw [hr, hk]
  exact ((nativeChannelEquivariantProjector q).isProj_range_iff_isIdempotentElem.mpr
    (nativeChannelEquivariantProjector_idempotent q hq)).isCompl

/-- The native tensor splits through an actual UqSl2-linear equivalence. -/
@[expose] def nativeChannelUqSplittingEquiv (hq : q ^ 2 + 1 ≠ 0) :
    NativeChannelTensor q ≃ₗ[UqSl2 q] nativeChannelUqCup q × nativeChannelUqKernel q :=
  (Submodule.prodEquivOfIsCompl _ _ (nativeChannelUq_isCompl q hq)).symm

/-- The inverse UqSl2-linear splitting adds the two original tensor components. -/
@[simp] theorem nativeChannelUqSplittingEquiv_symm_apply (hq : q ^ 2 + 1 ≠ 0)
    (p : nativeChannelUqCup q × nativeChannelUqKernel q) :
    (nativeChannelUqSplittingEquiv q hq).symm p = (p.1 : NativeChannelTensor q) + p.2 := rfl

end TauCeti.UqSl2
