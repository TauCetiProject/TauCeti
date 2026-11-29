/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.MatrixPolynomial
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Diagonal

/-!
# The diagonal invariant model of rectangular matrix forms

For the action `P(Z) ↦ P(gᵀ * Z * h)`, degree-`d` matrix forms identify equivariantly with
simultaneous permutation invariants in the product of the two standard tensor powers, as long
as `d!` is invertible. This puts matrix forms in the model where the Schur–Weyl decomposition
can be applied to each standard tensor power.

See R. Howe, *Perspectives on invariant theory*, Israel Math. Conf. Proc. 8 (1995), §2.1.
The two-sided action is identified with the symmetric-power action by
`TauCeti.symmetricPowerExternalTensorStdEquivMatrixForms`.
-/

public section

open Matrix MvPolynomial
open scoped TensorProduct Nat

namespace TauCeti

variable {R : Type} [CommRing R] {m n d : ℕ}

/-- Degree-`d` forms on `m × n` matrices are the diagonal permutation invariants in the product
of the two standard tensor powers, equivariantly for the two general linear groups. -/
noncomputable def matrixFormsEquivDiagonalTensorInvariants (h : IsUnit (d ! : R)) :
    (rectangularHomogeneousMatrixRep (m := Fin m) (n := Fin n) (R := R) d).Equiv
      ((stdRep R m).diagonalTensorInvariants (stdRep R n) d) :=
  (symmetricPowerExternalTensorStdEquivMatrixForms R m n d).symm.trans
    ((stdRep R m).symmetricPowerExternalTensorEquiv (stdRep R n) h)

/-- A product of matrix-entry variables goes to the orbit sum with one term for each permutation,
so terms are counted with multiplicity when the variable labels repeat. -/
@[simp]
theorem coe_matrixFormsEquivDiagonalTensorInvariants_prod_X (h : IsUnit (d ! : R))
    (a : Fin d → Fin m) (b : Fin d → Fin n) :
    (matrixFormsEquivDiagonalTensorInvariants h
        ⟨∏ i, X (a i, b i), by
          simpa using IsHomogeneous.prod Finset.univ
            (fun i : Fin d ↦ (X (a i, b i) : MvPolynomial _ R))
            (fun _ ↦ 1) (fun i _ ↦ isHomogeneous_X R (a i, b i))⟩ :
        (⨂[R]^d (Fin m → R)) ⊗[R] (⨂[R]^d (Fin n → R))) =
      ∑ s : Equiv.Perm (Fin d), (⨂ₜ[R] i, Pi.single (a (s i)) 1) ⊗ₜ[R]
        (⨂ₜ[R] i, Pi.single (b (s i)) 1) := by
  have hp := coe_symmetricPowerExternalTensorStdEquivMatrixForms_tprod R m n d a b
  simp only [matrixFormsEquivDiagonalTensorInvariants, Representation.Equiv.trans_apply]
  have hmon : (symmetricPowerExternalTensorStdEquivMatrixForms R m n d
      (⨂ₛ[R] i, Pi.single (a i) 1 ⊗ₜ[R] Pi.single (b i) 1)) = ⟨∏ i, X (a i, b i), by
        simpa using IsHomogeneous.prod Finset.univ
          (fun i : Fin d ↦ (X (a i, b i) : MvPolynomial _ R))
          (fun _ ↦ 1) (fun i _ ↦ isHomogeneous_X R (a i, b i))⟩ := Subtype.ext hp
  rw [← hmon, Representation.Equiv.symm_apply_apply,
    Representation.coe_symmetricPowerExternalTensorEquiv_tprod]

end TauCeti
