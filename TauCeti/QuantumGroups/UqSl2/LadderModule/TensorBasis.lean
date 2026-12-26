/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.QuantumGroups.UqSl2.LadderModule.Basic
public import TauCeti.QuantumGroups.UqSl2.TensorProduct

/-!
# The tensor basis of signed ladder modules

The pure tensor basis and its coordinates use the linear equivalence with the underlying
tensor product. They apply to the native tensor representation for every nonzero parameter.
-/

public section

open Module TauCeti.BialgebraModule

namespace TauCeti.UqSl2.LadderModule

variable {q : ℂ} [Fact (q ≠ 0)] (m : ℕ) (ε : ℤˣ) (n : ℕ) (δ : ℤˣ)

/-- The pure tensor basis of two signed ladder modules. -/
noncomputable def tensorBasis : Basis (Fin (m + 1) × Fin (n + 1)) ℂ
    (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)) :=
  BialgebraModule.tensorBasis ℂ (UqSl2 q) (basis q m ε) (basis q n δ)

/-- The tensor basis consists of the pure tensors of the native ladder vectors. -/
@[simp]
theorem tensorBasis_apply (p : Fin (m + 1) × Fin (n + 1)) :
    tensorBasis (q := q) m ε n δ p = tmul ℂ (UqSl2 q)
      (vec q m ε p.1) (vec q n δ p.2) := by
  rcases p with ⟨i, j⟩
  simp [tensorBasis, ← vec_coe]

/-- The coordinates of a pure tensor are the products of its two ladder coordinates. -/
@[simp]
theorem tensorBasis_repr_tmul (x : LadderModule q m ε) (y : LadderModule q n δ)
    (p : Fin (m + 1) × Fin (n + 1)) :
    (tensorBasis m ε n δ).repr (tmul ℂ (UqSl2 q) x y) p =
      (basis q m ε).repr x p.1 * (basis q n δ).repr y p.2 := by
  rw [tensorBasis, BialgebraModule.tensorBasis_repr_tmul, smul_eq_mul, mul_comm]

end TauCeti.UqSl2.LadderModule
