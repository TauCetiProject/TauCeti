/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.Character
public import TauCeti.QuantumGroups.UqSl2.Dual.Basic

import TauCeti.LinearAlgebra.Charpoly.Dual

/-!
# Weights and characters of contragredient `U_q(sl₂)`-modules

On the contragredient `V*` of a `UqSl2 q`-module, with action `(a φ)(v) = φ(S(a) v)`, the
generator `K` acts by the transpose of the action of `S(K) = K⁻¹`. Hence a functional has weight
`μ` exactly when it is an eigenvector with eigenvalue `μ` of the transpose of `K⁻¹`, and for a
finite-dimensional module the `μ`-weight space of `V*` has the dimension of the `μ⁻¹`-weight space
of `V`. This holds for every nonzero parameter, whether or not `K` acts diagonalizably. In terms of
formal characters, the coefficient of `ch V*` at `μ` is the coefficient of `ch V` at `μ⁻¹`.

At a generic parameter the weights `μ` and `μ⁻¹` of a finite-dimensional module have the same
multiplicity, so `V` and `V*` have the same character. Since the character determines a
finite-dimensional module, every finite-dimensional `UqSl2 q`-module is then isomorphic to its
contragredient. For the signed simples `L_m^ε` an explicit isomorphism is
`TauCeti.UqSl2.LadderModule.hopfDualEquiv`.

## Main results

* `TauCeti.UqSl2.eigenspace_lsmul_kInv`: the `μ`-eigenspace of `K⁻¹` is the `μ⁻¹`-weight space.
* `TauCeti.UqSl2.weightSpace_dual_eq_comap`: the `μ`-weight space of the contragredient is the
  `μ`-eigenspace of the transpose of `K⁻¹`.
* `TauCeti.UqSl2.finrank_weightSpace_dual`: `dim (V*)_μ = dim V_(μ⁻¹)` for finite-dimensional `V`.
* `TauCeti.UqSl2.formalCharacter_dual_coeff`: the same statement for formal characters.
* `TauCeti.UqSl2.formalCharacter_dual`: at a generic parameter, `ch V* = ch V`.
* `TauCeti.UqSl2.nonempty_linearEquiv_dual`: at a generic parameter, every finite-dimensional
  module is isomorphic to its contragredient.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Section III.5, equation (5.6),
  for the contragredient module, Theorem VII.2.2 for complete reducibility, and Exercise VII.8.6
  for the self-duality of the simple modules.
-/

public section

open Module

namespace TauCeti.UqSl2

variable {q : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (UqSl2 q) V] [IsScalarTower ℂ (UqSl2 q) V]

/-- The eigenvectors of `K⁻¹` with eigenvalue `μ` are the vectors of weight `μ⁻¹`. -/
theorem eigenspace_lsmul_kInv (μ : ℂ) :
    (Algebra.lsmul ℂ ℂ V (kInv q)).eigenspace μ = weightSpace q V μ⁻¹ := by
  ext v
  simp only [Module.End.mem_eigenspace_iff, Algebra.lsmul_coe, mem_weightSpace_iff]
  refine ⟨fun hv ↦ ?_, fun hv ↦ by
    simpa using kInv_smul_of_mem_weightSpace (mem_weightSpace_iff.mpr hv)⟩
  -- Applying `K` to `K⁻¹ v = μ v` gives `v = μ (K v)`.
  have hv' : v = μ • k q • v := by
    rw [← smul_comm, ← hv, smul_smul, k_mul_kInv, one_smul]
  rcases eq_or_ne μ 0 with rfl | hμ
  · rw [zero_smul] at hv'
    simp [hv']
  · calc
      k q • v = μ⁻¹ • μ • k q • v := by rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
      _ = μ⁻¹ • v := by rw [← hv']

variable [Fact (q ≠ 0)]

/-- The `μ`-weight space of the contragredient is the preimage of the `μ`-eigenspace of the
transpose of the action of `K⁻¹`. -/
theorem weightSpace_dual_eq_comap (μ : ℂ) :
    weightSpace q (BialgebraModule.Dual ℂ (UqSl2 q) V) μ =
      (Module.End.eigenspace (Algebra.lsmul ℂ ℂ V (kInv q)).dualMap μ).comap
        (BialgebraModule.dualEquiv ℂ (UqSl2 q) V).toLinearMap := by
  rw [weightSpace_def]
  exact eigenspace_eq_comap_of_intertwine
    (fun φ ↦ LinearMap.ext fun v ↦ by simp [Algebra.lsmul_apply]) μ

/-- **Weight spaces of the contragredient.** For a finite-dimensional module and every nonzero
parameter, the `μ`-weight space of the contragredient has the dimension of the `μ⁻¹`-weight space
of the module. -/
@[simp]
theorem finrank_weightSpace_dual [FiniteDimensional ℂ V] (μ : ℂ) :
    finrank ℂ (weightSpace q (BialgebraModule.Dual ℂ (UqSl2 q) V) μ) =
      finrank ℂ (weightSpace q V μ⁻¹) := by
  rw [weightSpace_dual_eq_comap, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    Module.End.finrank_eigenspace_dualMap, eigenspace_lsmul_kInv]

/-- The coefficient of the character of the contragredient at `μ` is the coefficient of the
character of the module at `μ⁻¹`. -/
theorem formalCharacter_dual_coeff [FiniteDimensional ℂ V] (μ : ℂ) :
    (formalCharacter q (BialgebraModule.Dual ℂ (UqSl2 q) V)).coeff μ =
      (formalCharacter q V).coeff μ⁻¹ := by
  rw [formalCharacter_coeff, formalCharacter_coeff, finrank_weightSpace_dual]

/-- At a generic parameter, a finite-dimensional module and its contragredient have the same
character. -/
theorem formalCharacter_dual (hq : IsGenericQuantumParameter q) [FiniteDimensional ℂ V] :
    formalCharacter q (BialgebraModule.Dual ℂ (UqSl2 q) V) = formalCharacter q V := by
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun μ ↦ ?_)
  rw [formalCharacter_dual_coeff, formalCharacter_coeff, formalCharacter_coeff,
    finrank_weightSpace_inv hq]

/-- **Self-duality.** At a generic parameter, every finite-dimensional `UqSl2 q`-module is
isomorphic to its contragredient. -/
theorem nonempty_linearEquiv_dual (hq : IsGenericQuantumParameter q) [FiniteDimensional ℂ V] :
    Nonempty (V ≃ₗ[UqSl2 q] BialgebraModule.Dual ℂ (UqSl2 q) V) :=
  (nonempty_linearEquiv_iff_formalCharacter_eq hq).2 (formalCharacter_dual hq).symm

end TauCeti.UqSl2
