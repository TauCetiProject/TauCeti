/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Prod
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

namespace Equiv

/-- Product of two equivalences in flattened coordinates. -/
@[expose]
def finProdFinCongr {m₁ m₂ n₁ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
    Fin (m₁ * m₂) ≃ Fin (n₁ * n₂) :=
  finProdFinEquiv.symm.trans ((e₁.prodCongr e₂).trans finProdFinEquiv)

/-- The product equivalence acts componentwise on a flattened pair. -/
@[simp] theorem finProdFinCongr_finProdFinEquiv {m₁ m₂ n₁ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) (i : Fin m₁) (j : Fin m₂) :
    e₁.finProdFinCongr e₂ (finProdFinEquiv (i, j)) = finProdFinEquiv (e₁ i, e₂ j) := by
  simp [finProdFinCongr]

/-- Inverting the product equivalence inverts each component equivalence. -/
@[simp] theorem finProdFinCongr_symm {m₁ m₂ n₁ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
    (e₁.finProdFinCongr e₂).symm = e₁.symm.finProdFinCongr e₂.symm := by
  ext i
  simp [finProdFinCongr]

end Equiv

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
