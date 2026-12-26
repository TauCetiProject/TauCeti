/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.MatrixPolynomial
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Character
import TauCeti.LinearAlgebra.SymmetricPower.Basis
import TauCeti.RepresentationTheory.ClassicalGroups.Diagonal
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy

/-!
# The characters of rectangular matrix forms

Over any commutative ring, a pair of diagonal matrices scales each standard basis tensor
`eᵢ ⊗ eⱼ` by `xᵢ yⱼ`. The trace on the symmetric power is the complete homogeneous symmetric
polynomial in these products. Over a field of characteristic zero, the Cauchy identity expresses
this torus character as a sum of products of Weyl characters, the character identity of polynomial
Howe duality. Unitary diagonalization extends the identity to the product of unitary groups.

## References

* R. Howe, *Perspectives on invariant theory*, Israel Math. Conf. Proc. 8 (1995), §2.1.
* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 4, (4.3).
-/

public section

open Matrix Module MvPolynomial
open scoped TensorProduct

namespace TauCeti

variable {k : Type*} {m n : ℕ}

/-- The character of degree-`d` rectangular forms on a pair of diagonal matrices is the
complete homogeneous symmetric polynomial in the pairwise products of their diagonal entries. -/
theorem char_rectangularHomogeneousMatrixRep_diagGL [CommRing k] (d : ℕ)
    (x : Fin m → kˣ) (y : Fin n → kˣ) :
    (rectangularHomogeneousMatrixRep d).character (GeneralLinearGroup.diagonal x,
        GeneralLinearGroup.diagonal y) =
      eval (fun p : Fin m × Fin n ↦ (x p.1 : k) * (y p.2 : k)) (hsymm _ k d) := by
  let b := (Pi.basisFun k (Fin m)).tensorProduct (Pi.basisFun k (Fin n))
  -- Supply the additive group inducing the additive monoid used by the tensor action.
  let _ : AddCommGroup ((Fin m → k) ⊗[k] (Fin n → k)) := TensorProduct.addCommGroup
  have hchar := Representation.char_iso
    (V := Sym[k]^d ((Fin m → k) ⊗[k] (Fin n → k)))
    (symmetricPowerExternalTensorStdEquivMatrixForms k m n d)
  rw [← hchar, Representation.character, Representation.symmetricPower_apply, eval_hsymm]
  refine b.trace_map_symmetricPower_of_apply _ _ d fun ⟨i, j⟩ ↦ ?_
  simp only [b, Basis.tensorProduct_apply, Representation.externalTensor_apply_tmul,
    stdRep_diagGL_apply_basisFun, TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_smul,
    smul_comm (x i : k) (y j : k)]

/-- The Cauchy character identity for rectangular matrix forms on the pair of diagonal tori:
there is one product of Weyl characters per partition of the degree with at most `min m n`
parts. -/
theorem char_rectangularHomogeneousMatrixRep_diagGL_eq_sum [Field k] [CharZero k] (d : ℕ)
    (x : Fin m → kˣ) (y : Fin n → kˣ) :
    (rectangularHomogeneousMatrixRep d).character (GeneralLinearGroup.diagonal x,
        GeneralLinearGroup.diagonal y) =
      ∑ μ : {μ : d.Partition // μ.parts.card ≤ min m n},
        (weylFDRepOfShape k m (YoungDiagram.ofPartition μ.val)).character
            (GeneralLinearGroup.diagonal x) *
        (weylFDRepOfShape k n (YoungDiagram.ofPartition μ.val)).character
            (GeneralLinearGroup.diagonal y) := by
  rw [char_rectangularHomogeneousMatrixRep_diagGL, ← aeval_eq_eval,
    ← sum_aeval_schurPoly_mul_aeval_schurPoly (R := k) (fun i ↦ (x i : k)) (fun j ↦ (y j : k)) d,
    ← Fintype.sum_subtype_add_sum_subtype (fun μ : d.Partition ↦ μ.parts.card ≤ min m n)]
  simp_rw [char_weylFDRepOfShape_ofPartition_diagonal, aeval_eq_eval]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun μ _ ↦ ?_)
  rcases min_lt_iff.mp (not_le.mp μ.property) with hm | hn
  · rw [schurPoly_eq_zero_of_card_lt (σ := Fin m) _ (by simpa only [Fintype.card_fin] using hm),
      map_zero, zero_mul]
  · rw [schurPoly_eq_zero_of_card_lt (σ := Fin n) _ (by simpa only [Fintype.card_fin] using hn),
      map_zero, mul_zero]

/-- On `U(m) × U(n)`, the degree-`d` matrix-form character is the sum of products of the
restricted Weyl characters, one product for each partition of `d` with at most `min m n` parts. -/
theorem char_rectangularHomogeneousMatrixRep_unitary_eq_sum (d : ℕ)
    (u : unitaryGroup (Fin m) ℂ) (v : unitaryGroup (Fin n) ℂ) :
    (rectangularHomogeneousMatrixRep d).character (Unitary.toUnits u, Unitary.toUnits v) =
      ∑ μ : {μ : d.Partition // μ.parts.card ≤ min m n},
        (weylFDRepOfShape ℂ m (YoungDiagram.ofPartition μ.val)).character (Unitary.toUnits u) *
        (weylFDRepOfShape ℂ n (YoungDiagram.ofPartition μ.val)).character (Unitary.toUnits v) := by
  obtain ⟨x, hx⟩ := exists_isConj_unitaryTorusHom u
  obtain ⟨y, hy⟩ := exists_isConj_unitaryTorusHom v
  obtain ⟨a, ha⟩ := isConj_iff.mp (Unitary.toUnits.map_isConj hx)
  obtain ⟨b, hb⟩ := isConj_iff.mp (Unitary.toUnits.map_isConj hy)
  rw [toUnits_unitaryTorusHom] at ha hb
  have hpair : (a, b) * (Unitary.toUnits u, Unitary.toUnits v) * (a, b)⁻¹ =
      (GeneralLinearGroup.diagonal (fun i ↦ Circle.toUnits (x i)),
          GeneralLinearGroup.diagonal (fun j ↦ Circle.toUnits (y j))) :=
    Prod.ext ha hb
  rw [← Representation.char_conj _ _ (a, b), hpair,
    char_rectangularHomogeneousMatrixRep_diagGL_eq_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← ha, ← hb, FDRep.char_conj, FDRep.char_conj]

end TauCeti
