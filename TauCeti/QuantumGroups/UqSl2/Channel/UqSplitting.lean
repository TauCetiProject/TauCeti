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

The range and kernel of the native equivariant projector are genuine UqSl2
submodules. Their underlying vectors are the complex cup line and the raw cap
kernel. The complementary-submodule equivalence therefore preserves the full
quantum-group action in its type, as well as the original tensor coordinates.
-/

public noncomputable section
namespace TauCeti.UqSl2
variable (q : ℂ) [Fact (q ≠ 0)]

/-- The cup line as an actual quantum-group submodule of the native tensor. -/
@[expose] def nativeChannelUqCup : Submodule (UqSl2 q) (NativeChannelTensor q) :=
  LinearMap.range (nativeChannelEquivariantProjector q)

/-- The cap kernel as an actual quantum-group submodule of the native tensor. -/
@[expose] def nativeChannelUqKernel : Submodule (UqSl2 q) (NativeChannelTensor q) :=
  LinearMap.ker (nativeChannelEquivariantProjector q)

/-- The actual quantum-group cup submodule has exactly the original cup-line vectors. -/
theorem mem_nativeChannelUqCup_iff (hq : q ^ 2 + 1 ≠ 0) (v : NativeChannelTensor q) :
    v ∈ nativeChannelUqCup q ↔ v ∈ Submodule.span ℂ {nativeChannelCup q} := by
  change (∃ w, nativeChannelProjector q w = v) ↔ _
  rw [← LinearMap.mem_range, nativeChannelProjector_range q hq]

/-- The actual quantum-group kernel consists exactly of tensors with zero raw cap. -/
theorem mem_nativeChannelUqKernel_iff (hq : q ^ 2 + 1 ≠ 0) (v : NativeChannelTensor q) :
    v ∈ nativeChannelUqKernel q ↔ nativeChannelCap q v = 0 := by
  change nativeChannelProjector q v = 0 ↔ _
  rw [← LinearMap.mem_ker, nativeChannelProjector_ker q hq, LinearMap.mem_ker]

/-- The two genuine quantum-group submodules are complementary. -/
theorem nativeChannelUq_isCompl (hq : q ^ 2 + 1 ≠ 0) :
    IsCompl (nativeChannelUqCup q) (nativeChannelUqKernel q) := by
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
