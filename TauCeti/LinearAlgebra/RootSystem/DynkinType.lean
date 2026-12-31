/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import TauCeti.LinearAlgebra.Matrix.Cartan.Basic
import TauCeti.LinearAlgebra.RootSystem.HomInvariance

/-!
# Dynkin types

The Cartan-Killing classification says that an irreducible reduced crystallographic finite root
system is described by one of a short list of combinatorial types. This file introduces those types
as a plain enumeration `TauCeti.DynkinType`, equips it with a rank, a validity predicate carving out
the rank ranges in which the types are pairwise distinct and irreducible, and attaches to each type
its standard integer Cartan matrix, taken from Mathlib's `CartanMatrix` family and numbered by
Bourbaki's node labels, with node `i` at index `i - 1`, except in type `D`, which follows the
numbering of Mathlib's `CartanMatrix.D`: the reverse of Bourbaki's, with node `i` at index
`n - i`, so that the fork nodes are `0` and `1` and the branch node is `2`. The predicate
`TauCeti.HasCartanType` then says that the Cartan matrix of a base agrees with the standard matrix
of a given type under a single simultaneous relabelling of rows and columns.

The enumeration is deliberately plain: the rank ranges `A n (1 ≤ n)`, `B n (2 ≤ n)`, `C n (3 ≤ n)`,
`D n (4 ≤ n)` are carried by `TauCeti.DynkinType.Valid` rather than baked into the constructors.
Those bounds remove two different kinds of redundancy. The rank-zero types `A 0`, `B 0`, `C 0`,
`D 0` have empty Cartan matrices, and `D 2` has the reducible matrix of `A₁ × A₁`, so none of these
names an irreducible root system at all. The other excluded types are low-rank coincidences: `B 1`,
`C 1` and `D 1` are `A 1`, `C 2` is `B 2`, and `D 3` is `A 3`, so each of them does name an
irreducible root system, but one the list already carries under a valid name. What the bounds
secure is therefore uniqueness of the type, not the existence of a root system realizing it. Note
in particular that `Valid` is *not* preserved by exchanging `B n` and `C n`: `B 2` is valid while
`C 2` is not, precisely because they name the same root system.

The matching in `TauCeti.HasCartanType` is oriented, using one relabelling `e` on both indices
rather than allowing the matrix to be transposed. This is what keeps `Bₙ` and `Cₙ` apart from rank
`3` on, where they are different root systems whose standard Cartan matrices are transposes of one
another (`CartanMatrix.B_transpose`) and an unoriented match would identify them. At rank at most
`2` the orientation carries no information about *these* matrices: relabelling by the swap of two
indices transposes the off-diagonal entries but exchanges the diagonal ones as well, and every
diagonal entry of a standard Cartan matrix is `2`, so here transposition is itself a simultaneous
relabelling. Hence `B 2` and `C 2` match exactly the same bases, in keeping with their naming the
same root system; `Valid` keeps only `B 2` of those two names.

## Main definitions

* `TauCeti.DynkinType`: the enumeration `A n`, `B n`, `C n`, `D n`, `E6`, `E7`, `E8`, `F4`, `G2`.
* `TauCeti.DynkinType.rank`: the number of simple roots of a type.
* `TauCeti.DynkinType.Valid`: the rank ranges on which the types are the classification list.
* `TauCeti.DynkinType.IsSimplyLaced`: the types `A`, `D`, `E` with only single edges.
* `TauCeti.DynkinType.cartanMatrix`: the standard integer Cartan matrix of a type.
* `TauCeti.HasCartanType`: a base whose Cartan matrix reindexes to a standard one.

## Main results

* `TauCeti.DynkinType.cartanMatrix_apply_same` and
  `TauCeti.DynkinType.cartanMatrix_apply_le_zero_of_ne`: the standard matrices have diagonal `2`
  and nonpositive off-diagonal entries.
* `TauCeti.DynkinType.cartanMatrix_apply_eq_zero_iff_symm`: their zero pattern is symmetric, so each
  is a generalized Cartan matrix.
* `TauCeti.DynkinType.cartanMatrix_C_two_apply_eq_cartanMatrix_B_two`: the matrices of `B 2` and
  `C 2` are exchanged by the swap of the two Bourbaki nodes.
* `TauCeti.DynkinType.isSimplyLaced_cartanMatrix_iff`: the standard Cartan matrix of a type is
  simply laced exactly when the type is or has rank at most one; rank at most one also holds of
  `A 0`, `A 1`, `D 0` and `D 1`, but the types the second alternative *adds* to the first are
  precisely the degenerate `B 0`, `B 1`, `C 0` and `C 1`, whose matrices have no off-diagonal
  entries to constrain.
* `TauCeti.DynkinType.isSimplyLaced_cartanMatrix_iff_of_valid`: among valid types the simply-laced
  Cartan matrices are therefore exactly those of types `A`, `D` and `E`.
* `TauCeti.DynkinType.isSimplyLaced_of_isSymm_cartanMatrix`: a valid type whose Cartan matrix is
  symmetric is simply laced.
* `TauCeti.HasCartanType.isSimplyLaced_iff` and
  `TauCeti.HasCartanType.isSimplyLaced_iff_of_valid`: both statements transferred to a base of
  Cartan type `t`.
* `TauCeti.hasCartanType_map_iff` and `TauCeti.HasCartanType.map`: equivalences of root pairings
  preserve and reflect `TauCeti.HasCartanType` over any commutative ring (transporting Mathlib's
  chosen integer lifts `RootPairing.pairingIn ℤ`, which uniquely determine the integral Cartan
  matrix when `ℤ → R` is injective).
* `TauCeti.hasCartanType_of_cartanMatrix_eq`: a numbering of the simple roots by the nodes of `t`
  that displays the standard Cartan matrix gives Cartan type `t`.
* `TauCeti.HasCartanType.exists_supportEquiv_cartanMatrix_eq`: two bases of the same Cartan type
  are related by a relabelling of their supports that matches their Cartan matrices.

## References

See Bourbaki, *Lie Groups and Lie Algebras, Chapters 4-6*, plates I-IX, and Humphreys, *Introduction
to Lie Algebras and Representation Theory*, Chapter 11, for the standard Cartan matrices.
-/

public section

namespace TauCeti

open Matrix

/-- The Dynkin types: the four classical families `Aₙ`, `Bₙ`, `Cₙ`, `Dₙ`, whose constructors accept
every natural number, together with the five exceptional types. The rank ranges on which these are
the types occurring in the Cartan-Killing classification are carried by
`TauCeti.DynkinType.Valid`, not by the constructors. -/
inductive DynkinType where
  /-- Type `Aₙ`, the type of `slₙ₊₁`. -/
  | A (n : ℕ)
  /-- Type `Bₙ`, the type of `so₂ₙ₊₁`. -/
  | B (n : ℕ)
  /-- Type `Cₙ`, the type of `sp₂ₙ`. -/
  | C (n : ℕ)
  /-- Type `Dₙ`, the type of `so₂ₙ`. -/
  | D (n : ℕ)
  /-- The exceptional type `E₆`. -/
  | E6
  /-- The exceptional type `E₇`. -/
  | E7
  /-- The exceptional type `E₈`. -/
  | E8
  /-- The exceptional type `F₄`. -/
  | F4
  /-- The exceptional type `G₂`. -/
  | G2
  deriving DecidableEq

namespace DynkinType

/-- The rank of a Dynkin type: the number of simple roots, equivalently the size of its Cartan
matrix. This is exposed because it appears in the *type* of `TauCeti.DynkinType.cartanMatrix`, so
even the statement `(A n).cartanMatrix = CartanMatrix.A n` needs `Fin (A n).rank` to reduce to
`Fin n`. -/
@[expose] def rank : DynkinType → ℕ
  | .A n | .B n | .C n | .D n => n
  | .E6 => 6
  | .E7 => 7
  | .E8 => 8
  | .F4 => 4
  | .G2 => 2

@[simp] lemma rank_A (n : ℕ) : (A n).rank = n := rfl
@[simp] lemma rank_B (n : ℕ) : (B n).rank = n := rfl
@[simp] lemma rank_C (n : ℕ) : (C n).rank = n := rfl
@[simp] lemma rank_D (n : ℕ) : (D n).rank = n := rfl
@[simp] lemma rank_E6 : E6.rank = 6 := rfl
@[simp] lemma rank_E7 : E7.rank = 7 := rfl
@[simp] lemma rank_E8 : E8.rank = 8 := rfl
@[simp] lemma rank_F4 : F4.rank = 4 := rfl
@[simp] lemma rank_G2 : G2.rank = 2 := rfl

/-- The rank ranges on which the Dynkin types are pairwise distinct and irreducible. Outside them
the standard Cartan matrices are degenerate or coincide: `B 1 = C 1 = A 1`, `C 2` is `B 2`
transposed, `D 2` is `A 1 × A 1` and `D 3` is `A 3` relabelled. -/
def Valid : DynkinType → Prop
  | .A n => 1 ≤ n
  | .B n => 2 ≤ n
  | .C n => 3 ≤ n
  | .D n => 4 ≤ n
  | .E6 | .E7 | .E8 | .F4 | .G2 => True

instance : DecidablePred Valid := fun t ↦
  match t with
  | .A n => inferInstanceAs (Decidable (1 ≤ n))
  | .B n => inferInstanceAs (Decidable (2 ≤ n))
  | .C n => inferInstanceAs (Decidable (3 ≤ n))
  | .D n => inferInstanceAs (Decidable (4 ≤ n))
  | .E6 | .E7 | .E8 | .F4 | .G2 => inferInstanceAs (Decidable True)

@[simp] lemma valid_A {n : ℕ} : (A n).Valid ↔ 1 ≤ n := Iff.rfl
@[simp] lemma valid_B {n : ℕ} : (B n).Valid ↔ 2 ≤ n := Iff.rfl
@[simp] lemma valid_C {n : ℕ} : (C n).Valid ↔ 3 ≤ n := Iff.rfl
@[simp] lemma valid_D {n : ℕ} : (D n).Valid ↔ 4 ≤ n := Iff.rfl
@[simp] lemma valid_E6 : E6.Valid := trivial
@[simp] lemma valid_E7 : E7.Valid := trivial
@[simp] lemma valid_E8 : E8.Valid := trivial
@[simp] lemma valid_F4 : F4.Valid := trivial
@[simp] lemma valid_G2 : G2.Valid := trivial

/-- A valid Dynkin type has at least one simple root. -/
lemma rank_pos {t : DynkinType} (ht : t.Valid) : 0 < t.rank := by
  cases t <;> simp_all <;> omega

/-- The simply-laced Dynkin types are those all of whose edges are single, namely `A`, `D` and the
exceptional `E` types; equivalently (`isSimplyLaced_cartanMatrix_iff_of_valid`) those valid types
whose standard Cartan matrix has all off-diagonal entries `0` or `-1`. -/
def IsSimplyLaced : DynkinType → Prop
  | .A _ | .D _ | .E6 | .E7 | .E8 => True
  | .B _ | .C _ | .F4 | .G2 => False

instance : DecidablePred IsSimplyLaced := fun t ↦
  match t with
  | .A _ | .D _ | .E6 | .E7 | .E8 => inferInstanceAs (Decidable True)
  | .B _ | .C _ | .F4 | .G2 => inferInstanceAs (Decidable False)

@[simp] lemma isSimplyLaced_A (n : ℕ) : (A n).IsSimplyLaced := trivial
@[simp] lemma isSimplyLaced_D (n : ℕ) : (D n).IsSimplyLaced := trivial
@[simp] lemma isSimplyLaced_E6 : E6.IsSimplyLaced := trivial
@[simp] lemma isSimplyLaced_E7 : E7.IsSimplyLaced := trivial
@[simp] lemma isSimplyLaced_E8 : E8.IsSimplyLaced := trivial
@[simp] lemma not_isSimplyLaced_B (n : ℕ) : ¬ (B n).IsSimplyLaced := not_false
@[simp] lemma not_isSimplyLaced_C (n : ℕ) : ¬ (C n).IsSimplyLaced := not_false
@[simp] lemma not_isSimplyLaced_F4 : ¬ F4.IsSimplyLaced := not_false
@[simp] lemma not_isSimplyLaced_G2 : ¬ G2.IsSimplyLaced := not_false

/-- The standard integer Cartan matrix of a Dynkin type, indexed by `Fin t.rank` in the Bourbaki
node numbering, so that `cartanMatrix t i j = ⟨αᵢ, αⱼ^∨⟩` for Bourbaki node `i + 1` at index `i`.
The classical families and the exceptional matrices are Mathlib's `CartanMatrix.A`, `.B`, `.C`,
`.D`, `.E₆`, `.E₇`, `.E₈` and `.F₄`, whose conventions agree with Bourbaki's plates, except that
Mathlib numbers the nodes of `CartanMatrix.D` in the reverse of Bourbaki's order, Bourbaki node `i`
of `Dₙ` being at index `n - i`. Type `D` keeps Mathlib's numbering.

Type `G₂` is the one place where they do not. Mathlib's `CartanMatrix.G₂` is documented as the
transpose of Bourbaki's plate IX matrix, so the Bourbaki numbering — node `1` short, node `2` long,
giving `!![2, -1; -3, 2]` — is `CartanMatrix.G₂ᵀ`. The transpose of a Cartan matrix is again one,
of the same diagram with the arrow reversed, and here it is the Bourbaki-numbered representative
that this enumeration pins. -/
def cartanMatrix : (t : DynkinType) → Matrix (Fin t.rank) (Fin t.rank) ℤ
  | .A n => CartanMatrix.A n
  | .B n => CartanMatrix.B n
  | .C n => CartanMatrix.C n
  | .D n => CartanMatrix.D n
  | .E6 => CartanMatrix.E 6
  | .E7 => CartanMatrix.E 7
  | .E8 => CartanMatrix.E 8
  | .F4 => CartanMatrix.F₄
  | .G2 => CartanMatrix.G₂ᵀ

-- The parenthesized `(rfl)` proofs keep these out of the implicit `@[defeq]` set, which would
-- otherwise demand that `cartanMatrix` be `@[expose]`d; as `@[simp]` lemmas they are the intended
-- elimination API either way.
@[simp] lemma cartanMatrix_A (n : ℕ) : (A n).cartanMatrix = CartanMatrix.A n := (rfl)
@[simp] lemma cartanMatrix_B (n : ℕ) : (B n).cartanMatrix = CartanMatrix.B n := (rfl)
@[simp] lemma cartanMatrix_C (n : ℕ) : (C n).cartanMatrix = CartanMatrix.C n := (rfl)
@[simp] lemma cartanMatrix_D (n : ℕ) : (D n).cartanMatrix = CartanMatrix.D n := (rfl)
@[simp] lemma cartanMatrix_E6 : E6.cartanMatrix = CartanMatrix.E 6 := (rfl)
@[simp] lemma cartanMatrix_E7 : E7.cartanMatrix = CartanMatrix.E 7 := (rfl)
@[simp] lemma cartanMatrix_E8 : E8.cartanMatrix = CartanMatrix.E 8 := (rfl)
@[simp] lemma cartanMatrix_F4 : F4.cartanMatrix = CartanMatrix.F₄ := (rfl)
@[simp] lemma cartanMatrix_G2 : G2.cartanMatrix = CartanMatrix.G₂ᵀ := (rfl)

/-- **The two rank-two standard Cartan matrices differ only by the node numbering**: exchanging
Bourbaki nodes `1` and `2` carries the matrix of `B 2` to the matrix of `C 2`. This is the
low-rank coincidence that `TauCeti.DynkinType.Valid` records by keeping only the name `B 2` of the
two. From rank three on there is no such relabelling, `Bₙ` and `Cₙ` being different root systems
whose matrices are transposes; at rank two transposition is itself a relabelling because both
diagonal entries are `2`. -/
theorem cartanMatrix_C_two_apply_eq_cartanMatrix_B_two (i j : Fin 2) :
    (C 2).cartanMatrix i j =
      (B 2).cartanMatrix (Equiv.swap (0 : Fin 2) 1 i) (Equiv.swap (0 : Fin 2) 1 j) := by
  fin_cases i <;> fin_cases j <;> decide

/-- Every diagonal entry of a standard Cartan matrix is `2`. -/
@[simp] lemma cartanMatrix_apply_same (t : DynkinType) (i : Fin t.rank) :
    t.cartanMatrix i i = 2 := by
  cases t with
  | A n => rw [cartanMatrix_A]; exact congrFun (CartanMatrix.A_diag n) i
  | B n => simpa only [cartanMatrix_B] using CartanMatrix.B_diag n i
  | C n => simpa only [cartanMatrix_C] using CartanMatrix.C_diag n i
  | D n => simpa only [cartanMatrix_D] using CartanMatrix.D_diag n i
  | E6 => rw [cartanMatrix_E6]; exact CartanMatrix.E_diag 6 i
  | E7 => rw [cartanMatrix_E7]; exact CartanMatrix.E_diag 7 i
  | E8 => rw [cartanMatrix_E8]; exact CartanMatrix.E_diag 8 i
  | F4 => rw [cartanMatrix_F4]; exact CartanMatrix.F₄_diag i
  | G2 =>
    dsimp only [rank_G2] at i
    rw [cartanMatrix_G2, Matrix.transpose_apply]
    exact CartanMatrix.G₂_diag i

/-- Every off-diagonal entry of a standard Cartan matrix is nonpositive. -/
lemma cartanMatrix_apply_le_zero_of_ne (t : DynkinType) {i j : Fin t.rank} (h : i ≠ j) :
    t.cartanMatrix i j ≤ 0 := by
  cases t with
  | A n => simpa only [cartanMatrix_A] using CartanMatrix.A_apply_le_zero_of_ne n i j h
  | B n => simpa only [cartanMatrix_B] using CartanMatrix.B_off_diag_nonpos n i j h
  | C n => simpa only [cartanMatrix_C] using CartanMatrix.C_off_diag_nonpos n i j h
  | D n => simpa only [cartanMatrix_D] using CartanMatrix.D_off_diag_nonpos n i j h
  | E6 => rw [cartanMatrix_E6]; exact CartanMatrix.E_off_diag_nonpos 6 i j h
  | E7 => rw [cartanMatrix_E7]; exact CartanMatrix.E_off_diag_nonpos 7 i j h
  | E8 => rw [cartanMatrix_E8]; exact CartanMatrix.E_off_diag_nonpos 8 i j h
  | F4 => rw [cartanMatrix_F4]; exact CartanMatrix.F₄_off_diag_nonpos i j h
  | G2 =>
    dsimp only [rank_G2] at i j
    rw [cartanMatrix_G2, Matrix.transpose_apply]
    exact CartanMatrix.G₂_off_diag_nonpos j i h.symm

/-- The zero pattern of a standard Cartan matrix is symmetric: two simple roots are orthogonal in
one order exactly when they are in the other. With `cartanMatrix_apply_same` and
`cartanMatrix_apply_le_zero_of_ne` this says each standard matrix is a generalized Cartan matrix.
This is the `DynkinType` analogue of `RootPairing.Base.cartanMatrix_apply_eq_zero_iff_symm`. -/
lemma cartanMatrix_apply_eq_zero_iff_symm (t : DynkinType) (i j : Fin t.rank) :
    t.cartanMatrix i j = 0 ↔ t.cartanMatrix j i = 0 := by
  have symm_case {k : ℕ} {X : Matrix (Fin k) (Fin k) ℤ} (hX : X.IsSymm) (i j : Fin k) :
      X i j = 0 ↔ X j i = 0 := by rw [hX.apply]
  cases t with
  | A n => simpa only [cartanMatrix_A] using symm_case (CartanMatrix.A_isSymm n) i j
  | D n => simpa only [cartanMatrix_D] using symm_case (CartanMatrix.D_isSymm n) i j
  | E6 => rw [cartanMatrix_E6]; exact symm_case (CartanMatrix.E_isSymm 6) i j
  | E7 => rw [cartanMatrix_E7]; exact symm_case (CartanMatrix.E_isSymm 7) i j
  | E8 => rw [cartanMatrix_E8]; exact symm_case (CartanMatrix.E_isSymm 8) i j
  | B n =>
    dsimp only [rank_B] at i j
    rw [cartanMatrix_B]
    exact CartanMatrix.B_apply_eq_zero_iff_symm i j
  | C n =>
    dsimp only [rank_C] at i j
    rw [cartanMatrix_C, ← CartanMatrix.B_transpose, Matrix.transpose_apply, Matrix.transpose_apply]
    exact CartanMatrix.B_apply_eq_zero_iff_symm j i
  | F4 => fin_cases i <;> fin_cases j <;> decide
  | G2 => fin_cases i <;> fin_cases j <;> decide

/-- **A standard Cartan matrix is simply laced exactly when its type is, or the type has rank at
most one.** The second alternative is not redundant. Rank at most one holds for `A 0`, `A 1`, `D 0`
and `D 1` as well, but those types are simply laced anyway, so the types it adds to the first
alternative are precisely `B 0`, `B 1`, `C 0` and `C 1`, whose matrices have no off-diagonal entries
at all and so are vacuously simply laced even though the types are not. Excluding those four is all
that `isSimplyLaced_cartanMatrix_iff_of_valid` needs. -/
theorem isSimplyLaced_cartanMatrix_iff (t : DynkinType) :
    t.cartanMatrix.IsSimplyLaced ↔ t.IsSimplyLaced ∨ t.rank ≤ 1 := by
  cases t with
  | A n => simp [CartanMatrix.isSimplyLaced_A]
  | D n => simp [CartanMatrix.isSimplyLaced_D]
  | E6 => simp [CartanMatrix.isSimplyLaced_E]
  | E7 => simp [CartanMatrix.isSimplyLaced_E]
  | E8 => simp [CartanMatrix.isSimplyLaced_E]
  | F4 => simp [CartanMatrix.not_isSimplyLaced_F₄]
  | G2 => simp [CartanMatrix.not_isSimplyLaced_G₂]
  | B n => simp
  | C n => simp

/-- **Among valid Dynkin types the simply-laced Cartan matrices are exactly those of types `A`, `D`
and `E`.** Validity is what rules out `B 1 = A 1`, whose matrix is simply laced. -/
theorem isSimplyLaced_cartanMatrix_iff_of_valid {t : DynkinType} (ht : t.Valid) :
    t.cartanMatrix.IsSimplyLaced ↔ t.IsSimplyLaced := by
  refine (isSimplyLaced_cartanMatrix_iff t).trans (or_iff_left_of_imp fun h ↦ ?_)
  cases t <;> simp_all <;> omega

/-- A standard Cartan matrix that is simply laced is symmetric: its off-diagonal entries are `0`
or `-1`, and by `cartanMatrix_apply_eq_zero_iff_symm` which of the two an entry is depends only on
the unordered pair of indices. By `isSimplyLaced_cartanMatrix_iff` the hypothesis holds for every
simply-laced type, and for the degenerate `B 0`, `B 1`, `C 0`, `C 1` besides. -/
lemma cartanMatrix_isSymm_of_isSimplyLaced {t : DynkinType} (ht : t.cartanMatrix.IsSimplyLaced) :
    t.cartanMatrix.IsSymm :=
  ht.isSymm_of_eq_zero_imp fun i j ↦ (cartanMatrix_apply_eq_zero_iff_symm t i j).mp

/-- **The Cartan matrix of a simply-laced Dynkin type is symmetric.** -/
theorem IsSimplyLaced.isSymm_cartanMatrix {t : DynkinType} (ht : t.IsSimplyLaced) :
    t.cartanMatrix.IsSymm :=
  cartanMatrix_isSymm_of_isSimplyLaced ((isSimplyLaced_cartanMatrix_iff t).mpr (Or.inl ht))

/-- The entry opposite a double- or triple-bond Cartan entry is `-1`. -/
theorem cartanMatrix_eq_neg_one_of_cartanMatrix_le_neg_two (t : DynkinType)
    (i j : Fin t.rank) (hji : t.cartanMatrix j i ≤ -2) : t.cartanMatrix i j = -1 := by
  have hne : j ≠ i := by
    rintro rfl
    simp at hji
  by_cases hsl : t.IsSimplyLaced
  · rcases ((isSimplyLaced_cartanMatrix_iff t).mpr (.inl hsl)) hne with h | h <;> omega
  · cases t with
    | B n =>
      rw [cartanMatrix_B] at hji ⊢
      exact CartanMatrix.B_apply_eq_neg_one_of_le_neg_two hji
    | C n =>
      dsimp only [rank_C] at i j
      rw [cartanMatrix_C, ← CartanMatrix.B_transpose, Matrix.transpose_apply] at hji ⊢
      exact CartanMatrix.B_apply_eq_neg_one_of_le_neg_two hji
    | F4 =>
      revert hji
      fin_cases i <;> fin_cases j <;> decide
    | G2 =>
      revert hji
      fin_cases i <;> fin_cases j <;> decide
    | _ => exact (hsl (by simp)).elim

/-- **A valid Dynkin type with a symmetric Cartan matrix is simply laced**: an off-diagonal entry
`≤ -2` would face the entry `-1` across the diagonal. This is the converse of
`TauCeti.DynkinType.IsSimplyLaced.isSymm_cartanMatrix`. -/
theorem isSimplyLaced_of_isSymm_cartanMatrix {t : DynkinType} (ht : t.Valid)
    (h : t.cartanMatrix.IsSymm) : t.IsSimplyLaced := by
  refine (isSimplyLaced_cartanMatrix_iff_of_valid ht).mp fun i j hij ↦ ?_
  have hle := t.cartanMatrix_apply_le_zero_of_ne hij
  by_cases h2 : t.cartanMatrix i j ≤ -2
  · have h1 := t.cartanMatrix_eq_neg_one_of_cartanMatrix_le_neg_two j i h2
    rw [h.apply i j] at h1
    omega
  · omega

/-- Outside type G₂, an off-diagonal Cartan entry is `0`, `-1` or `-2`. -/
theorem cartanMatrix_mem_of_ne_G2_of_ne {t : DynkinType}
    (hs : t ≠ .G2) {k l : Fin t.rank} (hkl : k ≠ l) :
    t.cartanMatrix k l ∈ ({0, -1, -2} : Set ℤ) := by
  by_cases hsl : t.IsSimplyLaced
  · rcases ((isSimplyLaced_cartanMatrix_iff t).mpr (.inl hsl)) hkl with hk | hk <;>
      simp [hk]
  · cases t with
    | B n =>
      dsimp only [rank_B] at k l
      rw [cartanMatrix_B]
      exact CartanMatrix.B_apply_mem_of_ne hkl
    | C n =>
      dsimp only [rank_C] at k l
      rw [cartanMatrix_C, ← CartanMatrix.B_transpose, Matrix.transpose_apply]
      exact CartanMatrix.B_apply_mem_of_ne hkl.symm
    | F4 =>
      revert hkl
      fin_cases k <;> fin_cases l <;> decide
    | G2 => exact (hs rfl).elim
    | _ => exact (hsl (by simp)).elim

/-- Outside type G₂, the two Cartan entries at distinct nodes form an orthogonal pair,
a single bond, or one of the two orientations of a double bond. -/
theorem cartanMatrix_eq_zero_and_eq_zero_or_of_ne_G2_of_ne {t : DynkinType}
    (hs : t ≠ .G2) {i j : Fin t.rank} (h : i ≠ j) :
    (t.cartanMatrix i j = 0 ∧ t.cartanMatrix j i = 0) ∨
    (t.cartanMatrix i j = -1 ∧ t.cartanMatrix j i = -1) ∨
    (t.cartanMatrix i j = -1 ∧ t.cartanMatrix j i = -2) ∨
    (t.cartanMatrix i j = -2 ∧ t.cartanMatrix j i = -1) := by
  have hp := t.cartanMatrix_eq_neg_one_of_cartanMatrix_le_neg_two i j
  have hz := t.cartanMatrix_apply_eq_zero_iff_symm i j
  have hi := cartanMatrix_mem_of_ne_G2_of_ne hs h
  have hj := cartanMatrix_mem_of_ne_G2_of_ne hs (Ne.symm h)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
  rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;> simp_all

end DynkinType

section RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [P.IsCrystallographic]

/-- A base of a crystallographic root pairing **has Cartan type `t`** when its Cartan matrix agrees
with the standard Cartan matrix of `t` after a single simultaneous relabelling of rows and columns.
Matching without transposing is deliberate: from rank `3` on, `Bₙ` and `Cₙ` are different root
systems with transposed Cartan matrices (`CartanMatrix.B_transpose`), so an unoriented match would
identify them. It does not separate `B 2` from `C 2`, which are the same root system;
`TauCeti.DynkinType.Valid` excludes `C 2`. -/
def HasCartanType (b : P.Base) (t : DynkinType) : Prop :=
  ∃ e : b.support ≃ Fin t.rank, ∀ i j, b.cartanMatrix i j = t.cartanMatrix (e i) (e j)

variable {P}

/-- Having Cartan type `t`, unfolded to the relabelling it asserts to exist. The body of
`TauCeti.HasCartanType` is deliberately not exposed, so this is the interface through which
consumers in other modules build and destructure it. -/
lemma hasCartanType_iff (b : P.Base) (t : DynkinType) :
    HasCartanType P b t ↔
      ∃ e : b.support ≃ Fin t.rank, ∀ i j, b.cartanMatrix i j = t.cartanMatrix (e i) (e j) :=
  (Iff.rfl)

/-- A base has Cartan type `t` when some numbering of its simple roots by the nodes of `t` displays
the standard Cartan matrix of `t`. This is `TauCeti.hasCartanType_iff` for a relabelling given in
the direction from nodes to simple roots. -/
theorem hasCartanType_of_cartanMatrix_eq {b : P.Base} {t : DynkinType}
    (f : Fin t.rank ≃ b.support)
    (h : ∀ i j, b.cartanMatrix (f i) (f j) = t.cartanMatrix i j) : HasCartanType P b t :=
  (hasCartanType_iff b t).mpr ⟨f.symm, fun i j ↦ by
    rw [← h, f.apply_symm_apply, f.apply_symm_apply]⟩

/-- **Two bases of the same Cartan type are related by a relabelling matching their Cartan
matrices.** Each of the two bases comes with a labelling of its support by the nodes of `t`, and
composing one with the inverse of the other identifies the supports; the two Cartan matrices then
agree because each agrees with the standard matrix of `t`.

This is the hypothesis of Mathlib's `RootPairing.Base.equivOfCartanMatrixEq`, and is pure
bookkeeping about the labellings: it needs neither finiteness nor reducedness of the two root
pairings, nor a common coefficient ring, with the root-system content left to that theorem. -/
theorem HasCartanType.exists_supportEquiv_cartanMatrix_eq {ι₂ R₂ M₂ N₂ : Type*} [CommRing R₂]
    [AddCommGroup M₂] [Module R₂ M₂] [AddCommGroup N₂] [Module R₂ N₂]
    {P₂ : RootPairing ι₂ R₂ M₂ N₂} [P₂.IsCrystallographic]
    {b : P.Base} {b₂ : P₂.Base} {t : DynkinType}
    (h : HasCartanType P b t) (h₂ : HasCartanType P₂ b₂ t) :
    ∃ e : b.support ≃ b₂.support, ∀ i j, b₂.cartanMatrix (e i) (e j) = b.cartanMatrix i j := by
  obtain ⟨e, he⟩ := (hasCartanType_iff b t).mp h
  obtain ⟨e₂, he₂⟩ := (hasCartanType_iff b₂ t).mp h₂
  exact ⟨e.trans e₂.symm, fun i j ↦ by
    simp only [Equiv.trans_apply, he₂, he, Equiv.apply_symm_apply]⟩

/-- Having Cartan type `t`, expressed as a reindexing of matrices rather than entrywise. -/
lemma hasCartanType_iff_reindex (b : P.Base) (t : DynkinType) :
    HasCartanType P b t ↔
      ∃ e : b.support ≃ Fin t.rank, b.cartanMatrix.reindex e e = t.cartanMatrix := by
  refine exists_congr fun e ↦ ⟨fun h ↦ ?_, fun h i j ↦ ?_⟩
  · ext i j
    simpa using h (e.symm i) (e.symm j)
  · simpa using congrFun₂ h (e i) (e j)

/-- The rank of the Cartan type of a base is its number of simple roots. -/
lemma HasCartanType.card_support {b : P.Base} {t : DynkinType} (h : HasCartanType P b t) :
    b.support.card = t.rank := by
  obtain ⟨e, -⟩ := h
  simpa using Fintype.card_congr e

/-- **An equivalence of root pairings preserves and reflects `TauCeti.HasCartanType`.** No
characteristic-zero hypothesis is needed because `TauCeti.HasCartanType` is defined using
Mathlib's chosen integer lifts (`RootPairing.pairingIn ℤ`), which `e` reindexes via
`RootPairing.Base.map_equiv_cartanMatrixIn`. When `ℤ → R` is not injective, those chosen lifts need
not recover the usual integral Cartan matrix of a root system; in characteristic zero they do. -/
@[simp]
theorem hasCartanType_map_iff {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₂] [Module R N₂] {P₂ : RootPairing ι₂ R M₂ N₂} [P₂.IsCrystallographic]
    {b : P.Base} {t : DynkinType} (e : P.Equiv P₂) :
    HasCartanType P₂ (b.map e) t ↔ HasCartanType P b t := by
  classical
  rw [hasCartanType_iff_reindex, hasCartanType_iff_reindex]
  dsimp only [RootPairing.Base.cartanMatrix]
  rw [b.map_equiv_cartanMatrixIn ℤ e]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨(b.supportMapEquiv e).trans f, ?_⟩,
    fun ⟨f, hf⟩ ↦ ⟨(b.supportMapEquiv e).symm.trans f, ?_⟩⟩
  · rwa [← Equiv.trans_apply, Matrix.reindex_trans] at hf
  · rw [← Equiv.trans_apply, Matrix.reindex_trans, ← Equiv.trans_assoc, Equiv.self_trans_symm,
      Equiv.refl_trans]
    exact hf

/-- **An equivalence of root pairings transports `TauCeti.HasCartanType`.** Like
`TauCeti.hasCartanType_map_iff`, this holds over any commutative ring for the predicate defined via
Mathlib's chosen integer lifts `RootPairing.pairingIn ℤ`, which uniquely determine the integral
Cartan matrix when `ℤ → R` is injective. -/
theorem HasCartanType.map {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₂] [Module R N₂] {P₂ : RootPairing ι₂ R M₂ N₂} [P₂.IsCrystallographic]
    {b : P.Base} {t : DynkinType} (h : HasCartanType P b t) (e : P.Equiv P₂) :
    HasCartanType P₂ (b.map e) t :=
  (hasCartanType_map_iff e).mpr h

/-- **A base of Cartan type `t` is simply laced exactly when `t` is, or `t` has rank at most one.**
The second alternative adds only the degenerate types `B 0`, `B 1`, `C 0` and `C 1`: the remaining
types of rank at most one, namely `A 0`, `A 1`, `D 0` and `D 1`, are simply laced already. -/
theorem HasCartanType.isSimplyLaced_iff {b : P.Base} {t : DynkinType} (h : HasCartanType P b t) :
    b.cartanMatrix.IsSimplyLaced ↔ t.IsSimplyLaced ∨ t.rank ≤ 1 := by
  obtain ⟨e, he⟩ := (hasCartanType_iff_reindex b t).mp h
  rw [← DynkinType.isSimplyLaced_cartanMatrix_iff, ← he]
  simp

/-- **A base of valid Cartan type `t` is simply laced exactly when `t` is**, that is, exactly when
`t` is one of `A`, `D`, `E₆`, `E₇`, `E₈`. -/
theorem HasCartanType.isSimplyLaced_iff_of_valid {b : P.Base} {t : DynkinType}
    (h : HasCartanType P b t) (ht : t.Valid) :
    b.cartanMatrix.IsSimplyLaced ↔ t.IsSimplyLaced := by
  obtain ⟨e, he⟩ := (hasCartanType_iff_reindex b t).mp h
  rw [← DynkinType.isSimplyLaced_cartanMatrix_iff_of_valid ht, ← he]
  simp

end RootPairing

end TauCeti
