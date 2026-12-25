/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Basic
public import Mathlib.Algebra.Lie.BaseChange

/-!
# Chevalley brackets after scalar extension and the full Cartan lattice

Scalar extension to any commutative ring preserves the brackets of two root vectors whose roots
are not opposite: such a bracket is a structure constant times the root vector of the sum, or zero
if the sum is no root.

Scalar extension to ℚ preserves the commuting Cartan vectors, the integral weights of the root
vectors and the opposite-root `sl₂` relations. Every rationalized Cartan vector remains in the
integer span of any integral basis of the full cocharacter lattice. These facts allow integral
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
  simp [LieAlgebra.ExtendScalars.bracket_tmul, TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul]

section RootBrackets

variable {K : Type*} [CommRing K] {i j k : ι}

/-- If `αₖ = αᵢ + αⱼ`, the bracket of the scalar extended root vectors of `i` and `j` is the entry
of the table times the root vector of `k`. -/
theorem tmul_root_lie_tmul_root_of_root_eq_add (h : P.root k = P.root i + P.root j) :
    ⁅(1 : K) ⊗ₜ[ℤ] root c i, (1 : K) ⊗ₜ[ℤ] root c j⁆ =
      c.structConst i j • ((1 : K) ⊗ₜ[ℤ] root c k) := by
  simp only [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, root_lie_root_of_root_eq_add c h,
    TensorProduct.tmul_smul]

/-- If `αᵢ + αⱼ` is neither a root nor zero, the scalar extended root vectors of `i` and `j`
commute. -/
theorem tmul_root_lie_tmul_root_of_notMem_of_add_ne_zero
    (hnot : P.root i + P.root j ∉ Set.range P.root) (hne : P.root i + P.root j ≠ 0) :
    ⁅(1 : K) ⊗ₜ[ℤ] root c i, (1 : K) ⊗ₜ[ℤ] root c j⁆ = 0 := by
  simp only [LieAlgebra.ExtendScalars.bracket_tmul,
    root_lie_root_of_notMem_of_add_ne_zero c hnot hne, TensorProduct.tmul_zero]

end RootBrackets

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
