/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Murphy.Basic

/-!
# Row sorting of PBW translates of Young symmetrizers

For any permutation `w`, sort the rows of the tableau obtained by applying `w` to the
row-reading tableau. If `d` is the conjugator of the resulting row-standard tableau, then
`T_w x_μ = q^(ℓ(w) - ℓ(d)) T_d x_μ`. Thus row sorting removes only a parabolic factor;
it introduces no additional tableaux and its coefficient is a unit at every parameter.
Applying the same calculation on the right reduces `T_u x_μ T_(v⁻¹)` to a single Murphy
element with both indices row-standard. The inverse in the final PBW index is a group
inverse, not the inverse of a Hecke element.

These identities provide the row-sorting step in integral tableau straightening. In
particular, a shorter permutation produced by a Garnir relation need not itself give a
row-standard tableau: its extra row permutations are absorbed by the exact power of `q`
below. No quantum factorial or difference of Hecke roots is inverted, so the formulas
also apply at roots of unity and in positive characteristic.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, Section 3.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Lemmas 3.3–3.4 and the proof of Lemma 3.12.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open YoungTableau

variable {R : Type*} [CommRing R] (q : Rˣ) {μ : YoungDiagram}

/-- Row sorting an arbitrary PBW translate of the Young row symmetrizer gives exactly one
Dipper–James vector. Its coefficient records the length removed by sorting the rows. -/
theorem Tw_mul_youngRowSymmetrizer_eq_smul_youngPermutationModuleBasis
    (w : Equiv.Perm (Fin μ.card)) :
    Tw q (permCoxeterSystem μ.card) w * youngRowSymmetrizer q (shapePartition μ) =
      (q : R) ^ ((permCoxeterSystem μ.card).length w -
        (permCoxeterSystem μ.card).length
          (rowYoungConjugator (w • RowStandardTableau.rowSuperstandard μ).toTableau)) •
        (youngPermutationModuleBasis q μ (w • RowStandardTableau.rowSuperstandard μ) :
          TypeAHeckeAlgebra R q μ.card) := by
  have hd := RowStandardTableau.rowYoungConjugator_smul w
    (RowStandardTableau.rowSuperstandard μ)
  simp only [RowStandardTableau.rowSuperstandard_toTableau,
    rowYoungConjugator_rowSuperstandard, mul_one] at hd
  rw [coe_youngPermutationModuleBasis, youngRowSymmetrizer_def,
    Tw_mul_parabolicEigenSum_eq_smul_minimalCosetRep _ _ (by simp [sub_mul]), hd]

/-- Right row sorting is the reversal of left row sorting. The PBW factor on the right
is indexed by `w⁻¹`, whereas its resulting tableau is obtained by applying `w`. -/
theorem youngRowSymmetrizer_mul_Tw_inv_eq_smul_reverse_youngPermutationModuleBasis
    (w : Equiv.Perm (Fin μ.card)) :
    youngRowSymmetrizer q (shapePartition μ) * Tw q (permCoxeterSystem μ.card) w⁻¹ =
      (q : R) ^ ((permCoxeterSystem μ.card).length w -
        (permCoxeterSystem μ.card).length
          (rowYoungConjugator (w • RowStandardTableau.rowSuperstandard μ).toTableau)) •
        reverse q (youngPermutationModuleBasis q μ
          (w • RowStandardTableau.rowSuperstandard μ) : TypeAHeckeAlgebra R q μ.card) := by
  have h := congrArg (reverse q)
    (Tw_mul_youngRowSymmetrizer_eq_smul_youngPermutationModuleBasis q w)
  simpa only [reverse_mul, reverse_Tw, reverse_youngRowSymmetrizer, map_smul] using h

/-- Sorting both PBW indices of a Young row symmetrizer produces a single row-standard
Murphy element, with a unit coefficient even at singular parameters. -/
theorem Tw_mul_youngRowSymmetrizer_mul_Tw_inv_eq_smul_murphyElement
    (u v : Equiv.Perm (Fin μ.card)) :
    Tw q (permCoxeterSystem μ.card) u * youngRowSymmetrizer q (shapePartition μ) *
        Tw q (permCoxeterSystem μ.card) v⁻¹ =
      (q : R) ^
        (((permCoxeterSystem μ.card).length u -
            (permCoxeterSystem μ.card).length
              (rowYoungConjugator (u • RowStandardTableau.rowSuperstandard μ).toTableau)) +
          ((permCoxeterSystem μ.card).length v -
            (permCoxeterSystem μ.card).length
              (rowYoungConjugator (v • RowStandardTableau.rowSuperstandard μ).toTableau))) •
        murphyElement q (u • RowStandardTableau.rowSuperstandard μ)
          (v • RowStandardTableau.rowSuperstandard μ) := by
  rw [mul_assoc, youngRowSymmetrizer_mul_Tw_inv_eq_smul_reverse_youngPermutationModuleBasis,
    mul_smul_comm]
  simp only [coe_youngPermutationModuleBasis, reverse_mul, reverse_Tw,
    reverse_youngRowSymmetrizer]
  rw [← mul_assoc, Tw_mul_youngRowSymmetrizer_eq_smul_youngPermutationModuleBasis, smul_mul_assoc,
    smul_smul, mul_comm, ← pow_add, murphyElement_eq_youngPermutationModuleBasis_mul]

end TauCeti.TypeAHeckeAlgebra
