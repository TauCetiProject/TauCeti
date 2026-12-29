/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.Polar.Symplectic

/-!
# Definite complex structures for the standard symplectic form

A definite complex structure is a real matrix `A` which preserves the standard symplectic form `Jₘ`
and for which `Jₘ A` is symmetric and positive or negative definite. Then `A ^ 2 = -1`. These
matrices form one conjugacy class under the real symplectic similitudes, that of `-Jₘ`. They are the
points of the Siegel double space.

A matrix `A` preserving `Jₘ` with `Jₘ A` positive definite is conjugate to `-Jₘ` under `Sp₂ₘ(ℝ)`, by
the square root of the positive definite symplectic matrix `A Jₘ`. The similitude `diag(1, -1)`, of
multiplier `-1`, exchanges the positive and the negative definite case.

## Main definitions

* `Matrix.IsDefiniteComplexStructure`: the real matrices `A` preserving `Jₘ` with `Jₘ A` symmetric
  and positive or negative definite.

## Main results

* `Matrix.IsDefiniteComplexStructure.mul_self`: a definite complex structure has square `-1`.
* `Matrix.IsDefiniteComplexStructure.conj`: similitudes conjugate definite complex structures to
  definite complex structures.
* `Matrix.isDefiniteComplexStructure_iff_exists`: the definite complex structures are the conjugates
  of `-Jₘ` under real symplectic similitudes.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §6.
* P. Deligne, *Travaux de Shimura*, Séminaire Bourbaki 389 (1971), §1.
-/

public section

open TauCeti TauCeti.SymplecticSimilitude

namespace Matrix

variable {m : ℕ}

/-- **Definite complex structures**: the real matrices `A` which preserve the standard symplectic
form `Jₘ` and for which `Jₘ A` is symmetric and positive or negative definite. They satisfy
`A ^ 2 = -1` (`Matrix.IsDefiniteComplexStructure.mul_self`). For the positive sign this is the
matrix form of `TauCeti.SymplecticForm.Compatible`, for the form `(x, y) ↦ xᵀ Jₘ y`. -/
def IsDefiniteComplexStructure (A : Matrix (Fin (m + m)) (Fin (m + m)) ℝ) : Prop :=
  A * JFin m ℝ * Aᵀ = JFin m ℝ ∧ ((JFin m ℝ * A).PosDef ∨ (-(JFin m ℝ * A)).PosDef)

variable {A : Matrix (Fin (m + m)) (Fin (m + m)) ℝ}

/-- The two conditions on a definite complex structure. -/
theorem isDefiniteComplexStructure_iff :
    A.IsDefiniteComplexStructure ↔
      A * JFin m ℝ * Aᵀ = JFin m ℝ ∧ ((JFin m ℝ * A).PosDef ∨ (-(JFin m ℝ * A)).PosDef) :=
  (Iff.rfl)

/-- The matrix `-Jₘ` is a definite complex structure. -/
theorem isDefiniteComplexStructure_neg_JFin : (-JFin m ℝ).IsDefiniteComplexStructure := by
  refine ⟨by simp [JFin_transpose, JFin_mul_self], .inl ?_⟩
  rw [Matrix.mul_neg, JFin_mul_self, neg_neg]
  exact .one

/-- A definite complex structure has square `-1`. -/
theorem IsDefiniteComplexStructure.mul_self (hA : A.IsDefiniteComplexStructure) : A * A = -1 := by
  have hsymm : (JFin m ℝ * A).IsHermitian :=
    hA.2.elim (·.isHermitian) fun h ↦ by simpa using h.isHermitian.neg
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at hsymm
  simpa using mul_self_eq_neg_smul_one_of_isSymm (r := 1) (by simpa using hA.1) hsymm

/-- Congruence along the inverse of an invertible real matrix keeps a matrix positive definite. -/
private theorem PosDef.transpose_inv_mul_mul_inv {B : Matrix (Fin (m + m)) (Fin (m + m)) ℝ}
    (hB : B.PosDef) (g : GL (Fin (m + m)) ℝ) : (g⁻¹.valᵀ * B * g⁻¹.val).PosDef := by
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (IsUnit.posDef_star_left_conjugate_iff g⁻¹.isUnit).2 hB

variable {k : Type*} [CommRing k] [Algebra k ℝ]

/-- **Similitudes conjugate definite complex structures to definite complex structures.** -/
theorem IsDefiniteComplexStructure.conj (hA : A.IsDefiniteComplexStructure)
    (g : pointsSubgroup k m ℝ) :
    (g.val.1.val * A * g.val.1⁻¹.val).IsDefiniteComplexStructure := by
  have hg := (mem_pointsSubgroup_iff _).1 g.property
  refine ⟨conj_mul_JFin_mul_transpose hg hA.1, ?_⟩
  rw [JFin_mul_conj hg]
  rcases lt_or_gt_of_ne g.val.2.ne_zero with hc | hc <;> rcases hA.2 with h | h <;>
    have h := h.transpose_inv_mul_mul_inv g.val.1
  · exact .inr (by simpa using h.smul (neg_pos.2 hc))
  · exact .inl (by simpa using h.smul (neg_pos.2 hc))
  · exact .inl (h.smul hc)
  · exact .inr (by simpa using h.smul hc)

variable (k) in
/-- A matrix `A` preserving `Jₘ` with `Jₘ A` positive definite is conjugate to `-Jₘ` by a symplectic
matrix, read as a similitude of multiplier `1`. -/
private theorem exists_mul_eq_neg_mul_JFin (hA : A * JFin m ℝ * Aᵀ = JFin m ℝ)
    (hpos : (JFin m ℝ * A).PosDef) :
    ∃ g : pointsSubgroup k m ℝ, A * g.val.1.val = g.val.1.val * -JFin m ℝ := by
  obtain ⟨g, hg, hgA⟩ := SymplecticGroup.exists_mul_eq_neg_mul_J
    (submatrix_mem_symplecticGroup hA) (by
      rw [← JFin_submatrix, submatrix_mul_equiv]
      exact hpos.posSemidef.submatrix finSumFinEquiv)
  let e := (GLSymplecticFin.mulEquivGLSymplectic m ℝ).trans
    (GLSymplectic.mulEquivSymplecticGroup (Fin m) ℝ)
  obtain ⟨u, hu⟩ := e.surjective ⟨g, hg⟩
  obtain rfl : u.val.val.submatrix finSumFinEquiv finSumFinEquiv = g := by
    simpa [e] using congrArg Subtype.val hu
  refine ⟨⟨(u.val, 1), mk_one_mem_pointsSubgroup u.property⟩, ?_⟩
  rw [← JFin_submatrix, submatrix_mul_equiv, submatrix_mul_equiv] at hgA
  exact submatrix_injective finSumFinEquiv.surjective finSumFinEquiv.surjective
    (hgA.trans (by ext; simp))

variable (k) in
/-- **The definite complex structures form one conjugacy class under real symplectic similitudes**,
that of `-Jₘ`. -/
theorem isDefiniteComplexStructure_iff_exists :
    A.IsDefiniteComplexStructure ↔ ∃ g : pointsSubgroup k m ℝ,
      A = g.val.1.val * -JFin m ℝ * g.val.1⁻¹.val := by
  refine ⟨fun hA ↦ ?_, fun ⟨g, hg⟩ ↦ hg ▸ isDefiniteComplexStructure_neg_JFin.conj g⟩
  suffices ∃ g : pointsSubgroup k m ℝ, A * g.val.1.val = g.val.1.val * -JFin m ℝ by
    obtain ⟨g, hg⟩ := this
    exact ⟨g, (Units.eq_mul_inv_iff_mul_eq _).2 hg⟩
  rcases hA.2 with h | h
  · exact exists_mul_eq_neg_mul_JFin k hA.1 h
  -- The similitude `q = diag(1, -1)` exchanges the two signs.
  let q := (siegelCocharacterPoints k m ℝ (-1))⁻¹
  have hq : (q.val.2 : ℝ) = -1 := by simp [q]
  have hqJ := (mem_pointsSubgroup_iff _).1 q.property
  obtain ⟨g, hg⟩ := exists_mul_eq_neg_mul_JFin k (conj_mul_JFin_mul_transpose hqJ hA.1) (by
    rw [JFin_mul_conj hqJ, hq, neg_one_smul, ← Matrix.neg_mul, ← Matrix.mul_neg]
    exact h.transpose_inv_mul_mul_inv q.val.1)
  refine ⟨q⁻¹ * g, ?_⟩
  -- The matrix of `q⁻¹ * g` is the product of the matrices of `q⁻¹` and `g`.
  change A * (q.val.1⁻¹.val * g.val.1.val) = q.val.1⁻¹.val * g.val.1.val * -JFin m ℝ
  rw [Matrix.mul_assoc _ g.val.1.val, ← hg]
  simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

end Matrix
