/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.MatrixPolynomial
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Character
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy

/-!
# The characters of rectangular matrix forms

Over a field of characteristic zero, the Cauchy identity expresses the torus character computed
in `TauCeti.char_rectangularHomogeneousMatrixRep_diagGL` as a sum of products of Weyl characters.
This is the character identity of polynomial Howe duality. Unitary diagonalization extends the
identity to the product of unitary groups.

## References

* R. Howe, *Perspectives on invariant theory*, Israel Math. Conf. Proc. 8 (1995), §2.1.
* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 4, (4.3).
-/

public section

open Matrix MvPolynomial

namespace TauCeti

variable {k : Type*} {m n : ℕ}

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
