/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Kronecker.FactorPermutation
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Unitary
import TauCeti.RepresentationTheory.Symmetric.TensorAction.GeneralLinear

/-!
# Schur–Weyl duality for the unitary group

A matrix on the tensor power `(ℂ^κ)^{⊗ι}` that commutes with `U^{⊗ι}` for every unitary matrix `U`
is a linear combination of the matrices that permute the tensor factors.

Over the general linear group this is `Matrix.mem_span_permMatrixHom_piCongrLeft'`. The commutation
relation is an identity between polynomials in the entries of the group element, and the unitary
group is Zariski dense in the complex matrices, so it is enough to impose it on unitary matrices.

## Main results

* `Matrix.mem_span_range_factorPermHom_of_forall_unitaryGroup`: a matrix commuting with the
  Kronecker powers of the unitary matrices is a linear combination of the matrices permuting the
  tensor factors.

## References

* H. Weyl, *The Classical Groups*, Princeton University Press (1939), Chapters III and VIII.
* B. Collins, P. Śniady, *Integration with respect to the Haar measure on unitary, orthogonal and
  symplectic group*, Comm. Math. Phys. 264 (2006), 773–795, §2.
-/

public section

open Equiv

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A matrix that commutes with the Kronecker power of every unitary matrix commutes with the
Kronecker power of every complex matrix. -/
theorem mul_kroneckerPower_comm_of_forall_unitaryGroup {B : Matrix (ι → κ) (ι → κ) ℂ}
    (hB : ∀ U : unitaryGroup κ ℂ, B * U.val.kroneckerPower ι = U.val.kroneckerPower ι * B)
    (g : Matrix κ κ ℂ) : B * g.kroneckerPower ι = g.kroneckerPower ι * B := by
  ext p q
  -- Both entries are polynomials in the entries of `g`.
  let F : MvPolynomial (κ × κ) ℂ := ∑ s, MvPolynomial.C (B p s) * ∏ i, MvPolynomial.X (s i, q i)
  let G : MvPolynomial (κ × κ) ℂ := ∑ s, (∏ i, MvPolynomial.X (p i, s i)) * MvPolynomial.C (B s q)
  have hF (h : Matrix κ κ ℂ) :
      F.eval (fun ij ↦ h ij.1 ij.2) = (B * h.kroneckerPower ι) p q := by
    simp [F, Matrix.mul_apply]
  have hG (h : Matrix κ κ ℂ) :
      G.eval (fun ij ↦ h ij.1 ij.2) = (h.kroneckerPower ι * B) p q := by
    simp [G, Matrix.mul_apply]
  have hFG : F = G := MvPolynomial.eq_of_eval_eq_on_unitaryGroup fun U hU ↦ by
    rw [hF, hG, hB ⟨U, hU⟩]
  rw [← hF, ← hG, hFG]

/-- **Schur–Weyl duality for the unitary group.** A matrix on the tensor power `(ℂ^κ)^{⊗ι}` that
commutes with `U^{⊗ι}` for every unitary matrix `U` is a linear combination of the matrices
permuting the tensor factors. -/
theorem mem_span_range_factorPermHom_of_forall_unitaryGroup {B : Matrix (ι → κ) (ι → κ) ℂ}
    (hB : ∀ U : unitaryGroup κ ℂ, B * U.val.kroneckerPower ι = U.val.kroneckerPower ι * B) :
    B ∈ Submodule.span ℂ (Set.range (factorPermHom (ι := ι) κ ℂ)) := by
  have hg := mul_kroneckerPower_comm_of_forall_unitaryGroup hB
  -- Number the tensor factors and the coordinates.
  let a := Fintype.equivFin ι
  let b := Fintype.equivFin κ
  let e : (ι → κ) ≃ (Fin (Fintype.card ι) → Fin (Fintype.card κ)) := a.arrowCongr b
  have hpow (g : Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card κ)) ℂ) :
      g.kroneckerPower (Fin (Fintype.card ι)) =
        ((g.submatrix b b).kroneckerPower ι).submatrix e.symm e.symm := by
    ext p q
    simp only [submatrix_apply, kroneckerPower_apply]
    rw [← a.symm.prod_comp]
    simp [e]
  have : NeZero ((Fintype.card ι).factorial : ℂ) :=
    ⟨Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)⟩
  have h := mem_span_permMatrixHom_piCongrLeft' (B.submatrix e.symm e.symm) fun g ↦ by
    rw [hpow, submatrix_mul_equiv, submatrix_mul_equiv, hg]
  have h' := Submodule.mem_map_of_mem (f := (reindexLinearEquiv ℂ ℂ e.symm e.symm).toLinearMap) h
  rw [Submodule.map_span, ← Set.range_comp] at h'
  have hBe : reindexLinearEquiv ℂ ℂ e.symm e.symm (B.submatrix e.symm e.symm) = B := by
    ext p q
    simp
  rw [LinearEquiv.coe_toLinearMap, hBe] at h'
  refine Submodule.span_mono ?_ h'
  rintro _ ⟨σ, rfl⟩
  refine ⟨a.symm.permCongr σ, ?_⟩
  ext p q
  rw [Function.comp_apply, ← factorPermHom_eq_permMatrixHom, coe_reindexLinearEquiv, reindex_apply,
    submatrix_apply, factorPermHom_apply, factorPermHom_apply]
  refine if_congr ?_ rfl rfl
  rw [← e.injective.eq_iff, Equiv.symm_symm]
  refine Eq.congr ?_ rfl
  ext i
  simp [e]

end Matrix
