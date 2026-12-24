/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
public import TauCeti.QuantumGroups.UqSl2.LadderModule.TensorBasis

import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Weight bases of tensor products of signed ladder modules

The pure tensors of ladder vectors give an explicit basis of each weight space. The indices
are selected by their actual `K` eigenvalues, so the construction also handles coincident
weights at roots of unity. At a generic parameter the weight `εδ q^(m+n-2r)` selects precisely
the diagonal `i+j=r`, giving its multiplicity without assuming a Clebsch–Gordan decomposition.

The conventions are those of A. Virelizier, *Quantum groups*, Sections 2.3 and 4.1,
printed pages 8 and 13. His positive type-1 basis is rescaled to the native ladder basis;
the signed extension and the nonzero root-of-unity case use the native generator formulas.
-/

public section

open Module TauCeti.BialgebraModule

namespace TauCeti.UqSl2.LadderModule

variable {q : ℂ} [Fact (q ≠ 0)] (m : ℕ) (ε : ℤˣ) (n : ℕ) (δ : ℤˣ)

/-- The weight of a tensor basis vector is the product of its two ladder weights. -/
theorem k_smul_tensorBasis (p : Fin (m + 1) × Fin (n + 1)) :
    k q • tensorBasis (q := q) m ε n δ p =
      (((ε * δ : ℤˣ) : ℂ) * q ^ ((m : ℤ) + n - 2 * (p.1.val + p.2.val))) •
        tensorBasis (q := q) m ε n δ p := by
  rw [tensorBasis_apply, k_smul_tmul, k_smul_vec, k_smul_vec,
    ← smul_tmul', tmul_smul, smul_smul]
  congr 1
  rw [Units.val_mul, Int.cast_mul, mul_mul_mul_comm, ← zpow_add₀ (Fact.out : q ≠ 0)]
  congr 2
  ring

/-- The weight-space basis selects all pure tensors with the specified actual eigenvalue. -/
noncomputable def tensorWeightBasis (μ : ℂ) :
    Basis {p : Fin (m + 1) × Fin (n + 1) //
      ((ε * δ : ℤˣ) : ℂ) * q ^ ((m : ℤ) + n - 2 * (p.1.val + p.2.val)) = μ} ℂ
      (weightSpace q (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)) μ) :=
  ((tensorBasis m ε n δ).eigenspaceBasis
    (f := Algebra.lsmul ℂ ℂ _ (k q))
    (fun i => by simpa only [Algebra.lsmul_coe] using k_smul_tensorBasis m ε n δ i) μ).map
      (LinearEquiv.ofEq _ _ (weightSpace_def μ).symm)

/-- Each weight-basis vector is the corresponding pure tensor, viewed in the tensor module. -/
@[simp]
theorem coe_tensorWeightBasis (μ : ℂ)
    (p : {p : Fin (m + 1) × Fin (n + 1) //
      ((ε * δ : ℤˣ) : ℂ) * q ^ ((m : ℤ) + n - 2 * (p.1.val + p.2.val)) = μ}) :
    (tensorWeightBasis (q := q) m ε n δ μ p :
      Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)) =
        tmul ℂ (UqSl2 q) (vec q m ε p.val.1) (vec q n δ p.val.2) := by
  rw [tensorWeightBasis, Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.coe_eigenspaceBasis, tensorBasis_apply]

/-- A weight-space coordinate is the corresponding ambient tensor-basis coordinate. -/
@[simp]
theorem tensorWeightBasis_repr_apply (μ : ℂ)
    (x : weightSpace q (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)) μ)
    (p : {p : Fin (m + 1) × Fin (n + 1) //
      ((ε * δ : ℤˣ) : ℂ) * q ^ ((m : ℤ) + n - 2 * (p.1.val + p.2.val)) = μ}) :
    (tensorWeightBasis (q := q) m ε n δ μ).repr x p =
      (tensorBasis m ε n δ).repr x.val p.val := by
  rw [tensorWeightBasis, Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.ofEq_symm,
    Module.Basis.eigenspaceBasis_repr_apply, LinearEquiv.coe_ofEq_apply]

omit [Fact (q ≠ 0)] in
/-- At a generic parameter a tensor basis vector has the `r`-th weight exactly when its
indices sum to `r`. The weight is written with an integer exponent, also when `r > m+n`. -/
theorem tensorWeight_eq_iff (hq : IsGenericQuantumParameter q) (r : ℕ)
    (p : Fin (m + 1) × Fin (n + 1)) :
    ((ε * δ : ℤˣ) : ℂ) * q ^ ((m : ℤ) + n - 2 * (p.1.val + p.2.val)) =
      ((ε * δ : ℤˣ) : ℂ) * q ^ ((m : ℤ) + n - 2 * r) ↔ p.1.val + p.2.val = r := by
  rw [hq.units_mul_zpow_inj]
  simp only [true_and]
  constructor <;> intro h <;> omega

/-- The multiplicity of the `r`-th tensor weight is the number of in-range pairs on the
`r`-th diagonal. This counts weight vectors directly, without decomposing the module. -/
theorem finrank_weightSpace_tensor (hq : IsGenericQuantumParameter q) (r : ℕ) :
    finrank ℂ (weightSpace q
      (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))
      (((ε * δ : ℤˣ) : ℂ) * q ^ ((m : ℤ) + n - 2 * r))) =
        Nat.card {p : Fin (m + 1) × Fin (n + 1) // p.1.val + p.2.val = r} := by
  rw [weightSpace_def, (tensorBasis m ε n δ).finrank_eigenspace_eq_card
    (k_smul_tensorBasis m ε n δ)]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun p ↦ tensorWeight_eq_iff m ε n δ hq r p)

end TauCeti.UqSl2.LadderModule
