/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LinearHomComplex.Coevaluation
public import TauCeti.Geometry.Symplectic.Floer.Cap.OrientationLine.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The cap pairing of a regraded orientation line

Let `o` be the orientation line of a capped orbit `(x, D)` of a Hamiltonian on a symplectic
manifold of dimension `2n`, a chain complex of modules concentrated in the raw homological degree
`μ = μ(x, D)`, with its dual chain complex `o∨` (`ChainComplex.linearDual`) and the evaluation
`o∨ ⊗ o ⟶ R[0]` of the raw grading (`ChainComplex.linearDualEvaluation`). The Floer cochain
complex `C^k = CF_(n-k)` is the regrading of the raw complex by `n`
(`ChainComplex.regradeEquivalence`), so in it the line of `(x, D)` is the regrading
`O^k = o_(n-k)` of `o` by `n`, concentrated in cochain degree `n - μ`. This file computes the cap
pairing `γ : C⁺ ⊗ C⁻ ⟶ V` and its sewing coevaluation `q : V ⟶ C⁻ ⊗ C⁺`
(`TauCeti.Floer.capPairing`) of the regraded line in terms of the raw evaluation and
coevaluation of `o`.

The regraded line has two duals.

* **The cochain dual.** The dual `O'` of the cochain complex `O`, with the cochain evaluation
  `φ ⊗ a ↦ φ(a)` (`TauCeti.exactPairingLinearHomComplex`). This is the dual the cochain grading
  sees, and the cap lines `C⁺ = O ⊗ λ` and `C⁻ = λ' ⊗ O'` formed with it are the cap lines of the
  Floer cochain complex.
* **The regraded raw dual.** The regrading `D` of `o∨` by `-n`, with the regradings of the raw
  evaluation and coevaluation of `o` (`ChainComplex.regradeExactPairing`).

The comparison `ChainComplex.regradeLinearDualIso` identifies `O'` with `D`, and the evaluations
and coevaluations of the two gradings differ by `(-1)^n`. So does the cap pairing: the cap pairing
of the cochain grading is `(-1)^n` times the cap pairing formed with the regraded raw dual, after
the comparison of duals on the factor `O'` of `C⁻`
(`TauCeti.Floer.capPairing_evaluation_regrade`), and the same holds for the sewing coevaluation
(`TauCeti.Floer.capPairing_coevaluation_regrade`).

On the cap lines this combines with the Koszul sign of the interchange of `C⁺` and `C⁻`. For a
pairing `λ' ⊗ λ ⟶ V` of lines of raw degree `n` placed, as in
`TauCeti.Geometry.Symplectic.Floer.Cap.OrientationLine.Basic`, in cochain degree `-n`, the cap line
`C⁺ = O ⊗ λ` sits in cochain degree `p = (n - μ) - n = -μ` and `C⁻ = λ' ⊗ O'` in cochain degree
`q = -n + (μ - n) = μ - 2n`. The Koszul sign `(-1)^(p q) = (-1)^μ` and the sign `(-1)^n` of the
comparison of duals together give the coefficient `(-1)^(μ + n)`: on the cap lines the cap pairing
of the cochain grading is `(-1)^(μ + n)` times the unsigned flip followed by the negative-first
evaluation formed with the raw evaluation of `o`
(`TauCeti.Floer.ιTensorObj_capPairing_evaluation_f_regrade_of_eq`), and the same holds for the
sewing coevaluation (`TauCeti.Floer.capPairing_coevaluation_f_regrade_of_eq`). This is the
coefficient `(-1)^(μ + n)` of the raw grading, where the cap lines sit in degrees `-(n + μ)` and
`μ - n` (`TauCeti.Floer.ιTensorObj_capPairing_evaluation_f_of_eq`): regrading the orientation line
by `n` does not change the coefficient of the cap pairing read through the raw evaluation.

## Main results

* `TauCeti.Floer.capPairing_evaluation_regrade` and
  `TauCeti.Floer.capPairing_coevaluation_regrade`: the cap pairing and the sewing coevaluation of
  the regraded line with its cochain dual are `(-1)^n` times those formed with the regraded raw
  dual, through `ChainComplex.regradeLinearDualIso`.
* `TauCeti.Floer.ιTensorObj_capPairing_evaluation_f_regrade` and
  `TauCeti.Floer.capPairing_coevaluation_f_regrade`: on the summand `C⁺_p ⊗ C⁻_q`, the coefficient
  `(-1)^(p q + n)`; the `_of_eq` forms give `(-1)^(μ + n)` on the cap lines.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition,
  AMS Colloquium Publications 52, 2012, Appendix A.2, on determinant lines.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, Publ. Newton Inst. 8 (1996), for the cohomological regrading of Floer complexes.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory HomologicalComplex ComplexShape

universe u

namespace TauCeti.Floer

variable {R : Type u} [CommRing R] (K : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℤ)
  [IsIso (TauCeti.linearHomComplexDualTensor R (K.restriction (embeddingUpIntDownIntSub n))
    (K.restriction (embeddingUpIntDownIntSub n)))]
  {L L' V : CochainComplex (ModuleCat.{u} R) ℤ} (P : TwistedPairing L L' V)

/-- On the cap lines of a regraded line, in cochain degrees `p = -μ` and `q = μ - 2n`, the Koszul
sign `(-1)^(p q)` and the sign `(-1)^n` of the comparison of duals give `(-1)^(μ + n)`. -/
private theorem negOnePow_mul_add_eq_negOnePow_add (n μ p q : ℤ) (hp : p = -μ)
    (hq : q = μ - 2 * n) : (p * q + n).negOnePow = (μ + n).negOnePow := by
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self μ
  rw [Int.negOnePow_eq_iff]
  exact ⟨-r + μ * n, by subst hp hq; linear_combination (-1 : ℤ) * hr⟩

/-- **The cap pairing of a regraded line.** For the regrading `O` of a chain complex `K` by `n`,
the cap pairing of `C⁺ = O ⊗ λ` and `C⁻ = λ' ⊗ O'` formed with the cochain dual `O'` of `O` is
`(-1)^n` times the cap pairing formed with the regrading of the dual `K∨` by `-n`, after the
comparison `ChainComplex.regradeLinearDualIso` of the two duals on the factor `O'` of `C⁻`. -/
theorem capPairing_evaluation_regrade :
    (capPairing (K.restriction (embeddingUpIntDownIntSub n))
        (CochainComplex.linearHomComplex R (K.restriction (embeddingUpIntDownIntSub n)) (𝟙_ _))
          P).evaluation =
      n.negOnePow • ((K.restriction (embeddingUpIntDownIntSub n) ⊗ L) ◁
          (L' ◁ (K.regradeLinearDualIso n).hom) ≫
        (capPairing (K.restriction (embeddingUpIntDownIntSub n))
          (K.linearDual.restriction (embeddingUpIntDownIntSub (-n))) P).evaluation) := by
  rw [capPairing_evaluation_exactPairingCongrRight]
  simp only [Preadditive.smul_iso_hom, Iso.symm_hom, Units.smul_def, whiskerLeft_zsmul,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, ← Units.val_mul, Int.units_mul_self,
    Units.val_one, one_smul, ← whiskerLeft_comp_assoc, whiskerLeft_hom_inv, whiskerLeft_id,
    Category.id_comp]

/-- **The sewing coevaluation of a regraded line.** For the regrading `O` of a chain complex `K` by
`n`, the sewing coevaluation into `C⁻ ⊗ C⁺` formed with the cochain dual `O'` of `O` is `(-1)^n`
times the sewing coevaluation formed with the regrading of the dual `K∨` by `-n`, followed by the
inverse of the comparison `ChainComplex.regradeLinearDualIso` of the two duals on the factor of
`C⁻`. -/
theorem capPairing_coevaluation_regrade :
    (capPairing (K.restriction (embeddingUpIntDownIntSub n))
        (CochainComplex.linearHomComplex R (K.restriction (embeddingUpIntDownIntSub n)) (𝟙_ _))
          P).coevaluation =
      n.negOnePow • ((capPairing (K.restriction (embeddingUpIntDownIntSub n))
          (K.linearDual.restriction (embeddingUpIntDownIntSub (-n))) P).coevaluation ≫
        (L' ◁ (K.regradeLinearDualIso n).inv) ▷
          (K.restriction (embeddingUpIntDownIntSub n) ⊗ L)) := by
  rw [capPairing_coevaluation_exactPairingCongrRight]
  simp only [Preadditive.smul_iso_inv, Iso.symm_inv, Int.units_inv_eq_self, Units.smul_def,
    whiskerLeft_zsmul, zsmul_whiskerRight, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul, Category.assoc,
    ← comp_whiskerRight, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, id_whiskerRight,
    Category.comp_id]

/-- **The Koszul sign of the cap pairing of a regraded line.** On the summand `C⁺_p ⊗ C⁻_q` of
degree `j = p + q`, the cap pairing of the regraded line `O` with its cochain dual `O'` is
`(-1)^(p q + n)` times the comparison of duals on the factor of `C⁻`, the unsigned flip, and the
negative-first evaluation formed with the regraded raw dual. -/
@[reassoc]
theorem ιTensorObj_capPairing_evaluation_f_regrade (p q j : ℤ) (h : p + q = j) :
    ιTensorObj (K.restriction (embeddingUpIntDownIntSub n) ⊗ L)
        (L' ⊗ CochainComplex.linearHomComplex R (K.restriction (embeddingUpIntDownIntSub n)) (𝟙_ _))
        p q j h ≫
        (capPairing (K.restriction (embeddingUpIntDownIntSub n))
          (CochainComplex.linearHomComplex R (K.restriction (embeddingUpIntDownIntSub n)) (𝟙_ _))
            P).evaluation.f j =
      (p * q + n).negOnePow • ((K.restriction (embeddingUpIntDownIntSub n) ⊗ L).X p ◁
          (L' ◁ (K.regradeLinearDualIso n).hom).f q ≫
        (β_ ((K.restriction (embeddingUpIntDownIntSub n) ⊗ L).X p)
          ((L' ⊗ K.linearDual.restriction (embeddingUpIntDownIntSub (-n))).X q)).hom ≫
          ιTensorObj (L' ⊗ K.linearDual.restriction (embeddingUpIntDownIntSub (-n)))
            (K.restriction (embeddingUpIntDownIntSub n) ⊗ L) q p j (by omega) ≫
            (P.tensor (K.restriction (embeddingUpIntDownIntSub n))
              (K.linearDual.restriction
                (embeddingUpIntDownIntSub (-n)))).evaluation.f j) := by
  rw [capPairing_evaluation_regrade, units_smul_f_apply, Linear.comp_units_smul, comp_f,
    ι_whiskerLeft_assoc, ιTensorObj_capPairing_evaluation_f, Linear.comp_units_smul, smul_smul,
    Int.negOnePow_add, mul_comm]

/-- **The coefficient `(-1)^(μ + n)` of the cap pairing of a regraded line.** Let the regraded line
`O` sit in cochain degree `n - μ` and the lines `λ`, `λ'` of raw degree `n` in cochain degree
`-n`, so that the cap lines `C⁺ = O ⊗ λ` and `C⁻ = λ' ⊗ O'` sit in cochain degrees `-μ` and
`μ - 2n`. On them the cap pairing is `(-1)^(μ + n)` times the comparison of duals, the unsigned
flip and the negative-first evaluation formed with the regraded raw dual: the coefficient of the
raw grading (`TauCeti.Floer.ιTensorObj_capPairing_evaluation_f_of_eq`). -/
@[reassoc]
theorem ιTensorObj_capPairing_evaluation_f_regrade_of_eq (μ p q j : ℤ) (hp : p = -μ)
    (hq : q = μ - 2 * n) (h : p + q = j) :
    ιTensorObj (K.restriction (embeddingUpIntDownIntSub n) ⊗ L)
        (L' ⊗ CochainComplex.linearHomComplex R (K.restriction (embeddingUpIntDownIntSub n)) (𝟙_ _))
        p q j h ≫
        (capPairing (K.restriction (embeddingUpIntDownIntSub n))
          (CochainComplex.linearHomComplex R (K.restriction (embeddingUpIntDownIntSub n)) (𝟙_ _))
            P).evaluation.f j =
      (μ + n).negOnePow • ((K.restriction (embeddingUpIntDownIntSub n) ⊗ L).X p ◁
          (L' ◁ (K.regradeLinearDualIso n).hom).f q ≫
        (β_ ((K.restriction (embeddingUpIntDownIntSub n) ⊗ L).X p)
          ((L' ⊗ K.linearDual.restriction (embeddingUpIntDownIntSub (-n))).X q)).hom ≫
          ιTensorObj (L' ⊗ K.linearDual.restriction (embeddingUpIntDownIntSub (-n)))
            (K.restriction (embeddingUpIntDownIntSub n) ⊗ L) q p j (by omega) ≫
            (P.tensor (K.restriction (embeddingUpIntDownIntSub n))
              (K.linearDual.restriction
                (embeddingUpIntDownIntSub (-n)))).evaluation.f j) := by
  rw [ιTensorObj_capPairing_evaluation_f_regrade,
    negOnePow_mul_add_eq_negOnePow_add n μ p q hp hq]

/-- **The Koszul sign of the sewing coevaluation of a regraded line.** If the coevaluation of the
negative-first evaluation formed with the regraded raw dual is, in degree `j`, a morphism `g`
followed by the inclusion of the summand `C⁺_p ⊗ C⁻_q`, then the sewing coevaluation of the
regraded line `O` with its cochain dual `O'` is `(-1)^(p q + n)` times `g` followed by the unsigned
flip into `C⁻_q ⊗ C⁺_p` and the inverse comparison of duals on the factor of `C⁻`. -/
theorem capPairing_coevaluation_f_regrade (p q j : ℤ) (h : p + q = j)
    (g : V.X j ⟶ (K.restriction (embeddingUpIntDownIntSub n) ⊗ L).X p ⊗
      (L' ⊗ K.linearDual.restriction (embeddingUpIntDownIntSub (-n))).X q)
    (hg : (P.tensor (K.restriction (embeddingUpIntDownIntSub n))
        (K.linearDual.restriction (embeddingUpIntDownIntSub (-n)))).coevaluation.f j =
      g ≫ ιTensorObj (K.restriction (embeddingUpIntDownIntSub n) ⊗ L)
        (L' ⊗ K.linearDual.restriction (embeddingUpIntDownIntSub (-n))) p q j h) :
    (capPairing (K.restriction (embeddingUpIntDownIntSub n))
        (CochainComplex.linearHomComplex R (K.restriction (embeddingUpIntDownIntSub n)) (𝟙_ _))
          P).coevaluation.f j =
      (p * q + n).negOnePow • (g ≫
        (β_ ((K.restriction (embeddingUpIntDownIntSub n) ⊗ L).X p)
          ((L' ⊗ K.linearDual.restriction (embeddingUpIntDownIntSub (-n))).X q)).hom ≫
          (L' ◁ (K.regradeLinearDualIso n).inv).f q ▷
            (K.restriction (embeddingUpIntDownIntSub n) ⊗ L).X p ≫
            ιTensorObj
              (L' ⊗ CochainComplex.linearHomComplex R (K.restriction (embeddingUpIntDownIntSub n))
                (𝟙_ _))
              (K.restriction (embeddingUpIntDownIntSub n) ⊗ L) q p j (by omega)) := by
  rw [capPairing_coevaluation_regrade, units_smul_f_apply, comp_f,
    capPairing_coevaluation_f _ _ P p q j h g hg, Linear.units_smul_comp, Category.assoc,
    Category.assoc, ι_whiskerRight, smul_smul, Int.negOnePow_add, mul_comm]
  -- The summand inclusion is spelled with the codomain `CochainComplex.linearDual` of
  -- `regradeLinearDualIso`, which is the dual with the unit of cochain complexes by definition.
  rfl

/-- **The coefficient `(-1)^(μ + n)` of the sewing coevaluation of a regraded line.** With the cap
lines in cochain degrees `-μ` and `μ - 2n`, as in
`TauCeti.Floer.ιTensorObj_capPairing_evaluation_f_regrade_of_eq`, the sewing coevaluation is
`(-1)^(μ + n)` times the coevaluation of the negative-first evaluation formed with the regraded raw
dual, the unsigned flip and the inverse comparison of duals. -/
theorem capPairing_coevaluation_f_regrade_of_eq (μ p q j : ℤ) (hp : p = -μ) (hq : q = μ - 2 * n)
    (h : p + q = j)
    (g : V.X j ⟶ (K.restriction (embeddingUpIntDownIntSub n) ⊗ L).X p ⊗
      (L' ⊗ K.linearDual.restriction (embeddingUpIntDownIntSub (-n))).X q)
    (hg : (P.tensor (K.restriction (embeddingUpIntDownIntSub n))
        (K.linearDual.restriction (embeddingUpIntDownIntSub (-n)))).coevaluation.f j =
      g ≫ ιTensorObj (K.restriction (embeddingUpIntDownIntSub n) ⊗ L)
        (L' ⊗ K.linearDual.restriction (embeddingUpIntDownIntSub (-n))) p q j h) :
    (capPairing (K.restriction (embeddingUpIntDownIntSub n))
        (CochainComplex.linearHomComplex R (K.restriction (embeddingUpIntDownIntSub n)) (𝟙_ _))
          P).coevaluation.f j =
      (μ + n).negOnePow • (g ≫
        (β_ ((K.restriction (embeddingUpIntDownIntSub n) ⊗ L).X p)
          ((L' ⊗ K.linearDual.restriction (embeddingUpIntDownIntSub (-n))).X q)).hom ≫
          (L' ◁ (K.regradeLinearDualIso n).inv).f q ▷
            (K.restriction (embeddingUpIntDownIntSub n) ⊗ L).X p ≫
            ιTensorObj
              (L' ⊗ CochainComplex.linearHomComplex R (K.restriction (embeddingUpIntDownIntSub n))
                (𝟙_ _))
              (K.restriction (embeddingUpIntDownIntSub n) ⊗ L) q p j (by omega)) := by
  rw [capPairing_coevaluation_f_regrade K n P p q j h g hg,
    negOnePow_mul_add_eq_negOnePow_add n μ p q hp hq]

end TauCeti.Floer
