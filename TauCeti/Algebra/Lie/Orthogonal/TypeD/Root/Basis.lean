/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Orthogonal.TypeD.Root.DiagonalBasis

/-!
# A native type-D basis with the numbered simple coroots

When two is invertible, the Bourbaki simple coroots replace the elementary diagonal
vectors in the native even orthogonal basis. The off-diagonal difference-root vectors
and the two sum-root families are retained, including the reversed indices in the
negative family. Thus the numbered Cartan, raising and lowering generators are literal
basis members. The diagonal coordinates are the prefix-sum and half-total formulas
of the simple-root basis.
-/

public section

namespace TauCeti.TypeDStd

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- The native even orthogonal basis whose diagonal slots are the numbered simple coroots. -/
noncomputable def pinnedRootBasis (n : ℕ) (hn : 4 ≤ n) :
    Module.Basis (RootEntryIndex (Fin n)) R (LieAlgebra.Orthogonal.typeD (Fin n) R) :=
  basisOfDiagonal (isUnit_of_invertible (2 : R)).eq_zero_of_add_self_eq_zero
    (DynkinType.typeDSimpleRootBasis R n (by omega))

/-- Diagonal slots are exactly the numbered Cartan generators. -/
@[simp]
theorem pinnedRootBasis_diagonal (n : ℕ) (hn : 4 ≤ n) (i : Fin n) :
    pinnedRootBasis (R := R) n hn (.inl (i, i)) = cartanGenerator n hn i := by
  rw [pinnedRootBasis, basisOfDiagonal_diagonal, DynkinType.typeDSimpleRootBasis_apply,
    cartanGenerator_eq_typeDDiagonalEquiv]

/-- The simple-coroot coefficients are prefix sums up to `k.rev` for `2 ≤ k`. At the two fork
nodes `1` and `0` they are, respectively, half the total of the upper diagonal minus its last
entry, and half the total. -/
theorem pinnedRootBasis_repr_diagonal (n : ℕ) (hn : 4 ≤ n)
    (X : LieAlgebra.Orthogonal.typeD (Fin n) R) (k : Fin n) :
    (pinnedRootBasis (R := R) n hn).repr X (.inl (k, k)) =
      if 2 ≤ (k : ℕ) then ∑ j ∈ Finset.Iic k.rev, X.val (.inl j) (.inl j)
      else if (k : ℕ) = 1 then
        ⅟ (2 : R) * (∑ j, X.val (.inl j) (.inl j)) -
          X.val (.inl ⟨n - 1, by omega⟩) (.inl ⟨n - 1, by omega⟩)
      else ⅟ (2 : R) * (∑ j, X.val (.inl j) (.inl j)) := by
  rw [pinnedRootBasis, basisOfDiagonal_repr_diagonal]
  exact DynkinType.typeDSimpleRootBasis_repr_apply R (by omega) _ k

/-- Off-diagonal slots retain their difference-root vectors. -/
@[simp]
theorem pinnedRootBasis_inl_of_ne (n : ℕ) (hn : 4 ≤ n) {i j : Fin n} (h : i ≠ j) :
    pinnedRootBasis (R := R) n hn (.inl (i, j)) = differenceRootGenerator i j :=
  basisOfDiagonal_inl_of_ne _ _ h

/-- Positive sum-root slots retain the original upper-right block vectors. -/
@[simp]
theorem pinnedRootBasis_inr_inl (n : ℕ) (hn : 4 ≤ n)
    (p : {p : Fin n × Fin n // p.1 < p.2}) :
    pinnedRootBasis (R := R) n hn (.inr (.inl p)) =
      sumRootGenerator p.val.1 p.val.2 :=
  basisOfDiagonal_inr_inl _ _ p

/-- Negative sum-root slots retain the reversed native lower-left block vectors. -/
@[simp]
theorem pinnedRootBasis_inr_inr (n : ℕ) (hn : 4 ≤ n)
    (p : {p : Fin n × Fin n // p.1 < p.2}) :
    pinnedRootBasis (R := R) n hn (.inr (.inr p)) =
      negSumRootGenerator p.val.2 p.val.1 :=
  basisOfDiagonal_inr_inr _ _ p

/-- Off-diagonal difference-root coefficients are upper-left matrix entries. -/
@[simp]
theorem pinnedRootBasis_repr_inl_of_ne (n : ℕ) (hn : 4 ≤ n)
    (X : LieAlgebra.Orthogonal.typeD (Fin n) R) {i j : Fin n} (h : i ≠ j) :
    (pinnedRootBasis (R := R) n hn).repr X (.inl (i, j)) =
      X.val (.inl i) (.inl j) :=
  basisOfDiagonal_repr_inl_of_ne _ _ X h

/-- Positive sum-root coefficients are strict upper entries of the upper-right block. -/
@[simp]
theorem pinnedRootBasis_repr_inr_inl (n : ℕ) (hn : 4 ≤ n)
    (X : LieAlgebra.Orthogonal.typeD (Fin n) R)
    (p : {p : Fin n × Fin n // p.1 < p.2}) :
    (pinnedRootBasis (R := R) n hn).repr X (.inr (.inl p)) =
      X.val (.inl p.val.1) (.inr p.val.2) :=
  basisOfDiagonal_repr_inr_inl _ _ X p

/-- Negative sum-root coefficients include the sign of the reversed native generator. -/
@[simp]
theorem pinnedRootBasis_repr_inr_inr (n : ℕ) (hn : 4 ≤ n)
    (X : LieAlgebra.Orthogonal.typeD (Fin n) R)
    (p : {p : Fin n × Fin n // p.1 < p.2}) :
    (pinnedRootBasis (R := R) n hn).repr X (.inr (.inr p)) =
      -X.val (.inr p.val.1) (.inl p.val.2) :=
  basisOfDiagonal_repr_inr_inr _ _ X p

/-- A chain raising generator occupies the forward adjacent difference-root slot. -/
theorem pinnedRootBasis_chain_eq_rootGenerator (n : ℕ) (hn : 4 ≤ n)
    (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    pinnedRootBasis (R := R) n hn (.inl (i, chainNext n i hi)) =
      rootGenerator n hn (.inl i.rev) := by
  rw [pinnedRootBasis_inl_of_ne n hn (ne_chainNext n i hi),
    differenceRootGenerator_chain_eq_rootGenerator n hn i hi]

/-- A chain lowering generator occupies the reversed adjacent difference-root slot. -/
theorem pinnedRootBasis_reverse_chain_eq_rootGenerator (n : ℕ) (hn : 4 ≤ n)
    (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    pinnedRootBasis (R := R) n hn (.inl (chainNext n i hi, i)) =
      rootGenerator n hn (.inr i.rev) := by
  rw [pinnedRootBasis_inl_of_ne n hn (ne_chainNext n i hi).symm,
    differenceRootGenerator_reverse_chain_eq_rootGenerator n hn i hi]

/-- The fork raising generator occupies the positive sum-root slot. -/
theorem pinnedRootBasis_fork_eq_rootGenerator (n : ℕ) (hn : 4 ≤ n) :
    pinnedRootBasis (R := R) n hn
        (.inr (.inl ⟨(forkLeft n hn, forkRight n hn), forkLeft_lt_forkRight n hn⟩)) =
      rootGenerator n hn (.inl ⟨0, by omega⟩) := by
  rw [pinnedRootBasis_inr_inl, sumRootGenerator_fork_eq_rootGenerator n hn]

/-- The fork lowering generator occupies the reversed negative sum-root slot. -/
theorem pinnedRootBasis_reverse_fork_eq_rootGenerator (n : ℕ) (hn : 4 ≤ n) :
    pinnedRootBasis (R := R) n hn
        (.inr (.inr ⟨(forkLeft n hn, forkRight n hn), forkLeft_lt_forkRight n hn⟩)) =
      rootGenerator n hn (.inr ⟨0, by omega⟩) := by
  rw [pinnedRootBasis_inr_inr, negSumRootGenerator_reverse_fork_eq_rootGenerator n hn]

/-- The numbered Cartan generators have unit coordinate vectors. -/
@[simp]
theorem pinnedRootBasis_repr_cartanGenerator (n : ℕ) (hn : 4 ≤ n) (i : Fin n) :
    (pinnedRootBasis (R := R) n hn).repr (cartanGenerator n hn i) =
      Finsupp.single (.inl (i, i)) 1 := by
  rw [← pinnedRootBasis_diagonal n hn i, Module.Basis.repr_self]

/-- The chain raising generators have unit forward-slot coordinate vectors. -/
@[simp]
theorem pinnedRootBasis_repr_rootGenerator_chain (n : ℕ) (hn : 4 ≤ n)
    (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    (pinnedRootBasis (R := R) n hn).repr (rootGenerator n hn (.inl i.rev)) =
      Finsupp.single (.inl (i, chainNext n i hi)) 1 := by
  rw [← pinnedRootBasis_chain_eq_rootGenerator n hn i hi, Module.Basis.repr_self]

/-- The chain lowering generators have unit reversed-slot coordinate vectors. -/
@[simp]
theorem pinnedRootBasis_repr_rootGenerator_reverse_chain (n : ℕ) (hn : 4 ≤ n)
    (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    (pinnedRootBasis (R := R) n hn).repr (rootGenerator n hn (.inr i.rev)) =
      Finsupp.single (.inl (chainNext n i hi, i)) 1 := by
  rw [← pinnedRootBasis_reverse_chain_eq_rootGenerator n hn i hi, Module.Basis.repr_self]

/-- The fork raising generator has a unit positive sum-root coordinate vector. -/
@[simp]
theorem pinnedRootBasis_repr_rootGenerator_fork (n : ℕ) (hn : 4 ≤ n) :
    (pinnedRootBasis (R := R) n hn).repr
      (rootGenerator n hn (.inl ⟨0, by omega⟩)) =
      Finsupp.single
        (.inr (.inl ⟨(forkLeft n hn, forkRight n hn), forkLeft_lt_forkRight n hn⟩)) 1 := by
  rw [← pinnedRootBasis_fork_eq_rootGenerator n hn, Module.Basis.repr_self]

/-- The fork lowering generator has a unit negative sum-root coordinate vector. -/
@[simp]
theorem pinnedRootBasis_repr_rootGenerator_reverse_fork (n : ℕ) (hn : 4 ≤ n) :
    (pinnedRootBasis (R := R) n hn).repr
      (rootGenerator n hn (.inr ⟨0, by omega⟩)) =
      Finsupp.single
        (.inr (.inr ⟨(forkLeft n hn, forkRight n hn), forkLeft_lt_forkRight n hn⟩)) 1 := by
  rw [← pinnedRootBasis_reverse_fork_eq_rootGenerator n hn, Module.Basis.repr_self]

end TauCeti.TypeDStd
