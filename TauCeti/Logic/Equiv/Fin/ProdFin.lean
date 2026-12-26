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

`Equiv.finProdFinCongr` applies a pair of equivalences componentwise in flattened coordinates.
The triangle, pentagon, and two hexagon identities describe how these equivalences interact with
the unit, associativity, and symmetry of flattened Kronecker indices.
-/

public section

namespace Equiv

/-- Product of two equivalences in flattened coordinates. -/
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

namespace Equiv

open TauCeti

/-- The two ways of removing a singleton factor from a flattened triple coincide. -/
theorem finProdFinCongr_triangle (a b : ℕ) :
    (finCongr (Nat.mul_assoc a 1 b)).trans
      (finProdFinCongr (Equiv.refl (Fin a)) (finCongr (Nat.one_mul b))) =
      finProdFinCongr (finCongr (Nat.mul_one a)) (Equiv.refl (Fin b)) := by
  refine Equiv.ext fun x ↦ ?_
  obtain ⟨⟨p, q⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨p', u⟩, rfl⟩ := finProdFinEquiv.surjective p
  have hu : u = 0 := Subsingleton.elim _ _
  subst u
  have h1 : Fin.cast (Nat.one_mul b) (finProdFinEquiv ((0 : Fin 1), q)) = q := by
    ext; simp [finProdFinEquiv_apply_val]
  have h2 : Fin.cast (Nat.mul_one a) (finProdFinEquiv (p', (0 : Fin 1))) = p' := by
    ext; simp [finProdFinEquiv_apply_val]
  simp [Equiv.trans_apply, finCongr_apply, Fin.cast_mul_assoc_finProdFinEquiv,
    h1, h2]

/-- The two reassociation paths for four flattened factors coincide. -/
theorem finProdFinCongr_pentagon (w x y z : ℕ) :
    let a1 : Fin (w * x * y * z) ≃ Fin (w * (x * y) * z) :=
      finProdFinCongr (finCongr (Nat.mul_assoc w x y)) (Equiv.refl (Fin z))
    let a2 : Fin (w * (x * y) * z) ≃ Fin (w * (x * y * z)) :=
      finCongr (Nat.mul_assoc w (x * y) z)
    let a3 : Fin (w * (x * y * z)) ≃ Fin (w * (x * (y * z))) :=
      finProdFinCongr (Equiv.refl (Fin w)) (finCongr (Nat.mul_assoc x y z))
    a1.trans (a2.trans a3) =
      (finCongr (Nat.mul_assoc (w * x) y z)).trans (finCongr (Nat.mul_assoc w x (y * z))) := by
  intro a1 a2 a3
  refine Equiv.ext fun t ↦ ?_
  obtain ⟨⟨wxy, z'⟩, rfl⟩ := finProdFinEquiv.surjective t
  obtain ⟨⟨wx, y'⟩, rfl⟩ := finProdFinEquiv.surjective wxy
  obtain ⟨⟨w', x'⟩, rfl⟩ := finProdFinEquiv.surjective wx
  simp [a1, a2, a3, Equiv.trans_apply, finCongr_apply,
    Fin.cast_mul_assoc_finProdFinEquiv]

/-- Moving the first flattened factor past the other two equals two successive exchanges. -/
theorem finProdFinCongr_hexagon_forward (x y z : ℕ) :
    let b1 : Fin (x * y * z) ≃ Fin (y * x * z) :=
      finProdFinCongr (finMulCommEquiv : Fin (x * y) ≃ Fin (y * x)) (Equiv.refl (Fin z))
    let b2 : Fin (y * (x * z)) ≃ Fin (y * (z * x)) :=
      finProdFinCongr (Equiv.refl (Fin y)) (finMulCommEquiv : Fin (x * z) ≃ Fin (z * x))
    (finCongr (Nat.mul_assoc x y z)).trans
      ((finMulCommEquiv : Fin (x * (y * z)) ≃ Fin (y * z * x)).trans
        (finCongr (Nat.mul_assoc y z x))) =
      b1.trans ((finCongr (Nat.mul_assoc y x z)).trans b2) := by
  intro b1 b2
  refine Equiv.ext fun t ↦ ?_
  obtain ⟨⟨xy, z'⟩, rfl⟩ := finProdFinEquiv.surjective t
  obtain ⟨⟨x', y'⟩, rfl⟩ := finProdFinEquiv.surjective xy
  simp [b1, b2, Equiv.trans_apply, finCongr_apply,
    Fin.cast_mul_assoc_finProdFinEquiv, Fin.finMulCommEquiv_finProdFinEquiv]

/-- Moving the last flattened factor past the other two equals two successive exchanges. -/
theorem finProdFinCongr_hexagon_reverse (x y z : ℕ) :
    let c1 : Fin (x * (y * z)) ≃ Fin (x * (z * y)) :=
      finProdFinCongr (Equiv.refl (Fin x)) (finMulCommEquiv : Fin (y * z) ≃ Fin (z * y))
    let c2 : Fin (x * z * y) ≃ Fin (z * x * y) :=
      finProdFinCongr (finMulCommEquiv : Fin (x * z) ≃ Fin (z * x)) (Equiv.refl (Fin y))
    (finCongr (Nat.mul_assoc x y z)).symm.trans
      ((finMulCommEquiv : Fin (x * y * z) ≃ Fin (z * (x * y))).trans
        (finCongr (Nat.mul_assoc z x y)).symm) =
      c1.trans ((finCongr (Nat.mul_assoc x z y)).symm.trans c2) := by
  intro c1 c2
  refine Equiv.ext fun t ↦ ?_
  obtain ⟨⟨x', yz⟩, rfl⟩ := finProdFinEquiv.surjective t
  obtain ⟨⟨y', z'⟩, rfl⟩ := finProdFinEquiv.surjective yz
  simp [c1, c2, Equiv.trans_apply, finCongr_apply,
    Fin.cast_mul_assoc_symm_finProdFinEquiv, Fin.finMulCommEquiv_finProdFinEquiv]

end Equiv
