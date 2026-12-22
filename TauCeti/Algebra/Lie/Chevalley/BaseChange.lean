/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Basic
public import Mathlib.Algebra.Lie.BaseChange
import TauCeti.Algebra.Lie.Chevalley.Reductive

/-!
# Rationalized Chevalley brackets and the full Cartan lattice

Scalar extension to ℚ preserves the commuting Cartan vectors and the opposite-root
`sl₂` relations. Every rationalized Cartan vector remains in the integer span of
any integral basis of the full cocharacter lattice. These facts allow integral
straightening to use the actual coroot without choosing a central/coroot splitting.
-/

public section

namespace RootPairing.ChevalleyLieAlgebra

open Module
open scoped TensorProduct

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
variable {P : RootPairing ι ℤ X Y} (c : P.ChevalleyConstants)

/-- Rationalized Cartan vectors commute. -/
theorem tmul_cartan_lie_tmul_cartan (y z : Y) :
    ⁅(1 : ℚ) ⊗ₜ[ℤ] cartan c y, (1 : ℚ) ⊗ₜ[ℤ] cartan c z⁆ = 0 := by
  simp [LieAlgebra.ExtendScalars.bracket_tmul]

/-- The bracket of rationalized opposite root vectors is the rationalized coroot. -/
theorem tmul_root_lie_tmul_root_reflectionPerm (i : ι) :
    ⁅(1 : ℚ) ⊗ₜ[ℤ] root c i, (1 : ℚ) ⊗ₜ[ℤ] root c (P.reflectionPerm i i)⁆ =
      (1 : ℚ) ⊗ₜ[ℤ] cartan c (P.coroot i) := by
  simp [LieAlgebra.ExtendScalars.bracket_tmul]

/-- A rationalized coroot acts with weight two on its root vector. -/
theorem tmul_cartan_coroot_lie_tmul_root (i : ι) :
    ⁅(1 : ℚ) ⊗ₜ[ℤ] cartan c (P.coroot i), (1 : ℚ) ⊗ₜ[ℤ] root c i⁆ =
      2 • ((1 : ℚ) ⊗ₜ[ℤ] root c i) := by
  simp [LieAlgebra.ExtendScalars.bracket_tmul, P.root_coroot_eq_pairing,
    two_smul, TensorProduct.tmul_add]

/-- A rationalized coroot acts with weight minus two on its opposite root vector. -/
theorem tmul_cartan_coroot_lie_tmul_root_reflectionPerm (i : ι) :
    ⁅(1 : ℚ) ⊗ₜ[ℤ] cartan c (P.coroot i),
      (1 : ℚ) ⊗ₜ[ℤ] root c (P.reflectionPerm i i)⁆ =
      -(2 • ((1 : ℚ) ⊗ₜ[ℤ] root c (P.reflectionPerm i i))) := by
  simp [LieAlgebra.ExtendScalars.bracket_tmul, P.root_coroot_eq_pairing,
    two_smul, TensorProduct.tmul_add, TensorProduct.tmul_neg]

/-- A rationalized Cartan vector acts on a root vector by the integral weight of the root. -/
theorem tmul_cartan_lie_tmul_root (y : Y) (i : ι) :
    ⁅(1 : ℚ) ⊗ₜ[ℤ] cartan c y, (1 : ℚ) ⊗ₜ[ℤ] root c i⁆ =
      (P.toLinearMap (P.root i) y : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] root c i) := by
  rw [Int.cast_smul_eq_zsmul]
  simp [LieAlgebra.ExtendScalars.bracket_tmul, TensorProduct.tmul_smul]

/-- A rationalized Cartan vector acts on the opposite root vector by the opposite weight. -/
theorem tmul_cartan_lie_tmul_root_reflectionPerm (y : Y) (i : ι) :
    ⁅(1 : ℚ) ⊗ₜ[ℤ] cartan c y, (1 : ℚ) ⊗ₜ[ℤ] root c (P.reflectionPerm i i)⁆ =
      -((P.toLinearMap (P.root i) y : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] root c (P.reflectionPerm i i))) := by
  rw [tmul_cartan_lie_tmul_root, P.root_reflectionPerm, P.reflection_apply_self, map_neg,
    LinearMap.neg_apply, Int.cast_neg, neg_smul]

/-- Rationalized root vectors are nonzero. -/
theorem tmul_root_ne_zero (i : ι) : (1 : ℚ) ⊗ₜ[ℤ] root c i ≠ 0 := fun h ↦ by
  simpa using congrArg (fun z ↦ (baseChangeEquiv c ℚ z).2 i) h

/-- Rationalized coroots are nonzero. -/
theorem tmul_cartan_coroot_ne_zero (i : ι) : (1 : ℚ) ⊗ₜ[ℤ] cartan c (P.coroot i) ≠ 0 := fun h ↦ by
  have := tmul_cartan_lie_tmul_root c (P.coroot i) i
  rw [h, zero_lie, P.root_coroot_eq_pairing, P.pairing_same] at this
  exact tmul_root_ne_zero c i ((smul_eq_zero_iff_right (by norm_num)).mp this.symm)

/-- Every rationalized Cartan vector lies in the integer span of the rationalized
Cartan vectors attached to an integral basis of the full cocharacter lattice. -/
theorem tmul_cartan_mem_span_tmul_cartan_basis {J : Type*} (bY : Basis J ℤ Y) (y : Y) :
    (1 : ℚ) ⊗ₜ[ℤ] cartan c y ∈
      Submodule.span ℤ (Set.range fun j => (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j)) := by
  let f : Y →ₗ[ℤ] ℚ ⊗[ℤ] ChevalleyLieAlgebra c :=
    (TensorProduct.mk ℤ ℚ _ 1).comp (cartan c)
  have hspan : Submodule.span ℤ (Set.range (f ∘ bY)) = LinearMap.range f := by
    rw [Set.range_comp, ← Submodule.map_span, bY.span_eq, Submodule.map_top]
  exact hspan.symm ▸ (LinearMap.mem_range_self f y)

end RootPairing.ChevalleyLieAlgebra
