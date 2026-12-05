/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.ReducedWord
public import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup.Garnir.Length

/-!
# Reduced Hecke factorizations at a Garnir inversion

Let `r` carry the row-reading tableau to a row-standard tableau with a column inversion,
and let `v` be a minimal row shuffle in its row-reading Garnir belt. Then
`T_(r v) T_(v⁻¹) = T_r`. The second factor is indexed by the inverse permutation;
it can differ from the algebra inverse of `T_v`. This distinction is essential in integral
straightening.

The factorization extracts a shuffle term from the tableau vector before applying a Garnir
relation. It holds over every commutative ring and every unit Hecke parameter, including
singular parameters, because the Coxeter lengths add exactly.

## References

* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), proof of Lemma 3.12.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open YoungTableau

/-- Extracting a minimal Garnir shuffle from an inverted row-standard tableau gives a
length-additive PBW factorization, without inverting quantum integers. -/
theorem Tw_mul_Tw_inv_of_garnir_shuffle {R : Type*} [CommRing R] (q : Rˣ)
    {μ : YoungDiagram} (t : RowStandardTableau μ) {i j : ℕ}
    (hc : (i + 1, j) ∈ μ)
    (hinv : t ⟨(i + 1, j), hc⟩ < t ⟨(i, j), μ.up_left_mem (by omega) le_rfl hc⟩)
    {v : Equiv.Perm (Fin μ.card)}
    (hv : v ∈ (permCoxeterSystem μ.card).parabolic (rowGarnirParabolicSet μ i j))
    (hmin : ∀ k ∈ youngParabolicSet (shapePartition μ),
      ¬ (permCoxeterSystem μ.card).IsLeftDescent v k) :
    Tw q (permCoxeterSystem μ.card) (rowYoungConjugator t.toTableau * v) *
        Tw q (permCoxeterSystem μ.card) v⁻¹ =
      (Tw q (permCoxeterSystem μ.card) (rowYoungConjugator t.toTableau) :
        TypeAHeckeAlgebra R q μ.card) := by
  have hlen := t.length_rowYoungConjugator_mul_add_length_of_garnir_shuffle hc hinv hv hmin
  have he := Tw_mul_Tw (q := q) (permCoxeterSystem μ.card)
    (v := rowYoungConjugator t.toTableau * v) (w := v⁻¹)
    (by simpa only [mul_inv_cancel_right, CoxeterSystem.length_inv] using hlen.symm)
  simpa only [mul_inv_cancel_right] using he

end TauCeti.TypeAHeckeAlgebra
