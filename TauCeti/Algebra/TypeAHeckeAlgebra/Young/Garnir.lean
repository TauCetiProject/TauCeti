/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Symmetrizer
public import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Garnir
public import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup.Garnir.Basic

/-!
# Integral Garnir relations retaining the outside rows

For the row-reading Garnir belt at `(i, j)`, let `G` be the weighted sum of its permutations
with no left row descent. Its identity term is `1`. The product `x_μ G` is a left multiple of
the symmetrizer for the belt merged into one block and the remaining pieces of every row.
Thus `x_μ` is congruent to the negative sum of its nonidentity shuffle terms modulo that
principal left ideal. Unlike membership in the ideal of the belt symmetrizer alone, this
relation retains the outside row factors used in tableau straightening.

Everything holds over arbitrary commutative rings at every unit parameter, including repeated
Hecke roots and vanishing quantum factorials. The result identifies the actual consecutive-block
symmetrizer. Identifying the resulting relations with the span of strictly dominating Murphy
shapes still requires the higher-shape straightening argument; no dominance claim is made here.

## References

* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), proof of Lemma 3.12.
* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, Section 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

variable {R : Type*} [CommRing R] (q : Rˣ) (μ : YoungDiagram) (i j : ℕ)

/-- The row Garnir shuffle sum: the weighted belt permutations with no left descent in
the row subgroup. The identity is included exactly once. -/
noncomputable def youngGarnirSum : TypeAHeckeAlgebra R q μ.card := by
  classical
  exact ∑ y : {v : (permCoxeterSystem μ.card).parabolic (rowGarnirParabolicSet μ i j) //
    ∀ k ∈ youngParabolicSet (shapePartition μ),
      ¬ (permCoxeterSystem μ.card).IsLeftDescent (v : Equiv.Perm (Fin μ.card)) k},
    (q : R) ^ (permCoxeterSystem μ.card).length (y.val : Equiv.Perm (Fin μ.card)) •
      Tw q (permCoxeterSystem μ.card) y.val

open scoped Classical in
/-- The explicit weighted expansion of the Garnir shuffle sum. -/
theorem youngGarnirSum_eq_sum :
    youngGarnirSum q μ i j =
      ∑ y : {v : (permCoxeterSystem μ.card).parabolic (rowGarnirParabolicSet μ i j) //
        ∀ k ∈ youngParabolicSet (shapePartition μ),
          ¬ (permCoxeterSystem μ.card).IsLeftDescent (v : Equiv.Perm (Fin μ.card)) k},
        (q : R) ^ (permCoxeterSystem μ.card).length (y.val : Equiv.Perm (Fin μ.card)) •
          Tw q (permCoxeterSystem μ.card) y.val :=
  (rfl)

open scoped Classical in
/-- Isolating the identity shuffle gives the coefficient-one Garnir relation. -/
theorem youngGarnirSum_eq_one_add_sum :
    youngGarnirSum q μ i j = 1 +
      ∑ y : {v : (permCoxeterSystem μ.card).parabolic (rowGarnirParabolicSet μ i j) //
        ∀ k ∈ youngParabolicSet (shapePartition μ),
          ¬ (permCoxeterSystem μ.card).IsLeftDescent (v : Equiv.Perm (Fin μ.card)) k}
        with (y.val : Equiv.Perm (Fin μ.card)) ≠ 1,
        (q : R) ^ (permCoxeterSystem μ.card).length (y.val : Equiv.Perm (Fin μ.card)) •
          Tw q (permCoxeterSystem μ.card) y.val := by
  classical
  let e : {v : (permCoxeterSystem μ.card).parabolic (rowGarnirParabolicSet μ i j) //
      ∀ k ∈ youngParabolicSet (shapePartition μ),
        ¬ (permCoxeterSystem μ.card).IsLeftDescent (v : Equiv.Perm (Fin μ.card)) k} :=
    ⟨1, fun k _ ↦ (permCoxeterSystem μ.card).not_isLeftDescent_one k⟩
  have he (y : {v : (permCoxeterSystem μ.card).parabolic (rowGarnirParabolicSet μ i j) //
      ∀ k ∈ youngParabolicSet (shapePartition μ),
        ¬ (permCoxeterSystem μ.card).IsLeftDescent (v : Equiv.Perm (Fin μ.card)) k}) :
      (y.val : Equiv.Perm (Fin μ.card)) = 1 ↔ y = e := by
    constructor
    · intro h
      exact Subtype.ext (Subtype.ext h)
    · rintro rfl
      rfl
  have hfilter : (Finset.univ.filter fun y ↦
      (y.val : Equiv.Perm (Fin μ.card)) ≠ 1) = Finset.univ.erase e := by
    ext y
    simp [he]
  rw [youngGarnirSum_eq_sum, hfilter, ← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
  simp [e]

/-- The integral Garnir product lies in the principal left ideal of the merged-belt
symmetrizer, with every outside row factor retained. No quantum factorial is inverted. -/
theorem youngRowSymmetrizer_mul_youngGarnirSum_mem_ideal :
    youngRowSymmetrizer q (shapePartition μ) * youngGarnirSum q μ i j ∈
      Ideal.span {(parabolicEigenSum (q := q) (permCoxeterSystem μ.card)
        (μ.rowGarnirMergedParabolicSet i j) (q : R))} := by
  classical
  rw [Ideal.mem_span_singleton', youngRowSymmetrizer_def, youngGarnirSum_eq_sum]
  apply CoxeterSystem.exists_mul_parabolicEigenSum_eq_parabolicEigenSum_mul_sum
    (permCoxeterSystem μ.card) (youngParabolicSet (shapePartition μ))
      (rowGarnirParabolicSet μ i j) (μ.rowGarnirMergedParabolicSet i j) (by simp [sub_mul])
  intro k hk
  rcases YoungDiagram.mem_rowGarnirMergedParabolicSet.mp hk with hk | ⟨hkrow, hkout⟩
  · exact Or.inl hk
  · refine Or.inr ⟨hkrow, fun l hl ↦ ?_⟩
    have hl' := mem_rowGarnirParabolicSet.mp hl
    omega

end TauCeti.TypeAHeckeAlgebra
