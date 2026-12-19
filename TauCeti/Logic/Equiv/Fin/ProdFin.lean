/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Ring
import TauCeti.Logic.Equiv.Fin.Basic
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Exchanging and regrouping the components of indices of products

Through `finProdFinEquiv`, an index `x` of `Fin (m * n)` is the pair `(x.divNat, x.modNat)` of
`Fin m × Fin n`. This file transports two rearrangements of pairs to such indices:
`TauCeti.finMulCommEquiv` exchanges the two components, `Fin (m * n) ≃ Fin (n * m)`, and
`TauCeti.finMulMulMulCommEquiv` regroups `((i₁, j₁), (i₂, j₂))` as `((i₁, i₂), (j₁, j₂))`,
`Fin (m * n * (m' * n')) ≃ Fin (m * m' * (n * n'))`, the index form of `mul_mul_mul_comm`. Both
are permutations of positions, not the casts `finCongr` along the equalities of the sizes. They
relabel the indices of Kronecker products, where an index is read as a pair in this way.
-/

public section

namespace TauCeti

variable {m n m' n' : ℕ}

/-- The exchange `(i, j) ↦ (j, i)` of the two components of an index of `Fin (m * n)`, read as a
pair by `finProdFinEquiv`. -/
def finMulCommEquiv : Fin (m * n) ≃ Fin (n * m) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)

/-- The regrouping `((i₁, j₁), (i₂, j₂)) ↦ ((i₁, i₂), (j₁, j₂))` of an index of
`Fin (m * n * (m' * n'))`, each index of a product read as a pair by `finProdFinEquiv`. -/
def finMulMulMulCommEquiv : Fin (m * n * (m' * n')) ≃ Fin (m * m' * (n * n')) :=
  finProdFinEquiv.symm.trans <|
    (Equiv.prodCongr finProdFinEquiv.symm finProdFinEquiv.symm).trans <|
      (Equiv.prodProdProdComm _ _ _ _).trans <|
        (Equiv.prodCongr finProdFinEquiv finProdFinEquiv).trans finProdFinEquiv

/-- The exchange of the components is its own inverse, with the sizes exchanged. -/
@[simp]
theorem finMulCommEquiv_symm : (finMulCommEquiv : Fin (m * n) ≃ Fin (n * m)).symm =
    finMulCommEquiv := by
  ext x
  simp [finMulCommEquiv]

/-- The regrouping is its own inverse, with the middle sizes `n` and `m'` exchanged. -/
@[simp]
theorem finMulMulMulCommEquiv_symm :
    (finMulMulMulCommEquiv : Fin (m * n * (m' * n')) ≃ Fin (m * m' * (n * n'))).symm =
      finMulMulMulCommEquiv := by
  ext x
  simp [finMulMulMulCommEquiv]

end TauCeti

namespace Fin

open TauCeti

variable {m n m' n' : ℕ}

/-- The exchange of the components sends the flattened pair `(i, j)` to the flattened `(j, i)`. -/
@[simp]
theorem finMulCommEquiv_finProdFinEquiv (i : Fin m) (j : Fin n) :
    finMulCommEquiv (finProdFinEquiv (i, j)) = finProdFinEquiv (j, i) := by
  simp [finMulCommEquiv]

@[simp]
theorem divNat_finMulCommEquiv (x : Fin (m * n)) : (finMulCommEquiv x).divNat = x.modNat := by
  simp [finMulCommEquiv]

@[simp]
theorem modNat_finMulCommEquiv (x : Fin (m * n)) : (finMulCommEquiv x).modNat = x.divNat := by
  simp [finMulCommEquiv]

@[simp]
theorem divNat_finMulMulMulCommEquiv (x : Fin (m * n * (m' * n'))) :
    (finMulMulMulCommEquiv x).divNat = finProdFinEquiv (x.divNat.divNat, x.modNat.divNat) := by
  simp [finMulMulMulCommEquiv]

@[simp]
theorem modNat_finMulMulMulCommEquiv (x : Fin (m * n * (m' * n'))) :
    (finMulMulMulCommEquiv x).modNat = finProdFinEquiv (x.divNat.modNat, x.modNat.modNat) := by
  simp [finMulMulMulCommEquiv]

end Fin

namespace Fin

/-- The inverse associativity cast takes a right-grouped triple to left-grouped coordinates. -/
@[simp] theorem cast_mul_assoc_symm_finProdFinEquiv {m n l : ℕ} (a : Fin m) (b : Fin n)
    (c : Fin l) :
    Fin.cast (Nat.mul_assoc m n l).symm (finProdFinEquiv (a, finProdFinEquiv (b, c))) =
      finProdFinEquiv (finProdFinEquiv (a, b), c) := by
  ext
  simp only [Fin.val_cast, finProdFinEquiv_apply_val]
  ring

/-- The inverse left unit cast inserts the unique coordinate of `Fin 1` on the left. -/
@[simp] theorem cast_one_mul_symm {n : ℕ} (a : Fin n) :
    Fin.cast (Nat.one_mul n).symm a = finProdFinEquiv ((0 : Fin 1), a) := by
  ext
  simp [finProdFinEquiv_apply_val]

/-- The inverse right unit cast inserts the unique coordinate of `Fin 1` on the right. -/
@[simp] theorem cast_mul_one_symm {n : ℕ} (a : Fin n) :
    Fin.cast (Nat.mul_one n).symm a = finProdFinEquiv (a, (0 : Fin 1)) := by
  ext
  simp [finProdFinEquiv_apply_val]

/-- Unflattening a triple commutes with regrouping the three index sets. -/
theorem prodAssoc_symm_finProdFinEquiv_symm {m n l : ℕ} (i : Fin (m * (n * l))) :
    (Equiv.prodAssoc _ _ _).symm
        (Prod.map id finProdFinEquiv.symm (finProdFinEquiv.symm i)) =
      Prod.map finProdFinEquiv.symm id
        (finProdFinEquiv.symm ((finCongr (Nat.mul_assoc m n l)).symm i)) := by
  obtain ⟨⟨a, bc⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨b, c⟩, rfl⟩ := finProdFinEquiv.surjective bc
  simp [finCongr_symm]

end Fin
