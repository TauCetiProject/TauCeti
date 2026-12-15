/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymplecticOLattice.Basic
public import TauCeti.LinearAlgebra.BilinearForm.ElementaryDivisors

/-!
# The polarization type of a symplectic order-lattice

The integral pairing of a symplectic order-lattice `L` is a nondegenerate alternating form on a
free `ℤ`-module of rank `2g`. By the elementary divisor theorem for alternating forms it has, in
a suitable `ℤ`-basis `e₁, …, e_g, f₁, …, f_g`, the matrix `[[0, D], [-D, 0]]` with
`D = diag(d₁, …, d_g)`, the `dᵢ` positive and `d₁ ∣ d₂ ∣ ⋯ ∣ d_g`. These elementary divisors are
unique; they are the *polarization type* of `L`. For the order `ℤ` this is the type of the
polarization whose Riemann form is the pairing; for a general order it is the type of the
underlying integral alternating lattice, forgetting the order action.

The dual index of `L` is the square of the product of its polarization type:
`[L^# : L] = (d₁ ⋯ d_g)²`. In particular `L` is self-dual exactly when its type is `(1, …, 1)`,
and self-dual at a prime `p` exactly when `p` divides no `dᵢ`.

## Main declarations

* `TauCeti.SymplecticOLattice.polarizationType`: the elementary divisors `d₁ ∣ ⋯ ∣ d_g`.
* `TauCeti.SymplecticOLattice.exists_basis_toMatrix_eq_polarizationType`,
  `TauCeti.SymplecticOLattice.polarizationType_pos`,
  `TauCeti.SymplecticOLattice.polarizationType_dvd`,
  `TauCeti.SymplecticOLattice.polarizationType_eq`: the normal form, positivity, divisibility
  and uniqueness characterizing the type.
* `TauCeti.SymplecticOLattice.dualIndex_eq_prod_polarizationType_sq`:
  `[L^# : L] = (d₁ ⋯ d_g)²`.
* `TauCeti.SymplecticOLattice.isSelfDualAt_iff_forall_not_dvd_polarizationType`: `L` is
  self-dual at a prime `p` exactly when `p` divides no `dᵢ`.

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, §1.2.1 and
  Definition 1.4.1.1.
* D. Mumford, *Abelian varieties*, §23 (the type of a polarization).
-/

public section

noncomputable section

open Module Matrix

namespace TauCeti.SymplecticOLattice

variable {O V : Type*} [Ring O] [StarRing O] [AddCommGroup V] [Module ℚ V] [Module O V]
  (L : SymplecticOLattice O V)

/-- **The polarization type** of a symplectic order-lattice of rank `2g`: the positive elementary
divisors `d₁ ∣ d₂ ∣ ⋯ ∣ d_g` of its integral pairing, for which the pairing has matrix
`[[0, D], [-D, 0]]`, `D = diag(d₁, …, d_g)`, in some `ℤ`-basis of the lattice. They are unique
(`SymplecticOLattice.polarizationType_eq`). -/
def polarizationType : Fin (finrank ℤ L.lattice / 2) → ℤ :=
  L.integralPairing_isAlt.polarizationType L.integralPairing_nondegenerate

/-- The integral pairing has the matrix `[[0, D], [-D, 0]]`, with `D` the diagonal of the
polarization type, in some `ℤ`-basis of the lattice. -/
theorem exists_basis_toMatrix_eq_polarizationType :
    ∃ b : Basis (Fin (finrank ℤ L.lattice / 2) ⊕ Fin (finrank ℤ L.lattice / 2)) ℤ L.lattice,
      LinearMap.BilinForm.toMatrix b L.integralPairing =
        fromBlocks 0 (diagonal L.polarizationType) (-diagonal L.polarizationType) 0 :=
  L.integralPairing_isAlt.exists_basis_toMatrix_eq_polarizationType _

/-- The entries of the polarization type are positive. -/
theorem polarizationType_pos (i : Fin (finrank ℤ L.lattice / 2)) : 0 < L.polarizationType i :=
  L.integralPairing_isAlt.polarizationType_pos _ i

/-- The entries of the polarization type form a divisibility chain. -/
theorem polarizationType_dvd {i j : Fin (finrank ℤ L.lattice / 2)} (hij : i ≤ j) :
    L.polarizationType i ∣ L.polarizationType j :=
  L.integralPairing_isAlt.polarizationType_dvd _ hij

/-- **The polarization type is the unique elementary divisor chain**: if the integral pairing has
matrix `[[0, D], [-D, 0]]` in a basis indexed by `Fin g ⊕ Fin g`, with `D = diag(d₁, …, d_g)` a
nonnegative divisibility chain, then `d` is the polarization type, read along
`finrank ℤ L.lattice / 2 = g`. -/
theorem polarizationType_eq {g : ℕ} (hg : finrank ℤ L.lattice / 2 = g)
    {b : Basis (Fin g ⊕ Fin g) ℤ L.lattice} {d : Fin g → ℤ} (hd : ∀ i, 0 ≤ d i)
    (hdd : ∀ i j, i ≤ j → d i ∣ d j)
    (hb : LinearMap.BilinForm.toMatrix b L.integralPairing =
      fromBlocks 0 (diagonal d) (-diagonal d) 0) :
    L.polarizationType = d ∘ Fin.cast hg :=
  L.integralPairing_isAlt.polarizationType_eq _ hg hd hdd hb

/-- **The dual index is the square of the product of the polarization type**:
`[L^# : L] = (d₁ ⋯ d_g)²`. -/
theorem dualIndex_eq_prod_polarizationType_sq :
    (L.dualIndex : ℤ) = (∏ i, L.polarizationType i) ^ 2 := by
  classical
  let b := Module.Free.chooseBasis ℤ L.lattice
  rw [L.dualIndex_eq_natAbs_det b, Int.natCast_natAbs, polarizationType,
    L.integralPairing_isAlt.det_toMatrix_eq_prod_polarizationType_sq, abs_sq]

/-- A symplectic order-lattice is self-dual exactly when every entry of its polarization type
is one. -/
theorem dual_eq_iff_polarizationType_eq_one :
    L.dual = L.toSubmodule ↔ ∀ i, L.polarizationType i = 1 := by
  rw [← dualIndex_eq_one_iff, ← Nat.cast_inj (R := ℤ), dualIndex_eq_prod_polarizationType_sq,
    Nat.cast_one, pow_eq_one_iff_of_nonneg
      (Finset.prod_nonneg fun i _ ↦ (L.polarizationType_pos i).le) two_ne_zero]
  refine ⟨fun h i ↦ Int.eq_one_of_dvd_one (L.polarizationType_pos i).le ?_,
    fun h ↦ Finset.prod_eq_one fun i _ ↦ h i⟩
  exact h ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

/-- A symplectic order-lattice is self-dual at a prime `p` exactly when `p` divides no entry of
its polarization type. -/
theorem isSelfDualAt_iff_forall_not_dvd_polarizationType {p : ℕ} (hp : p.Prime) :
    L.IsSelfDualAt p ↔ ∀ i, ¬ (p : ℤ) ∣ L.polarizationType i := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [L.isSelfDualAt_iff_not_dvd_dualIndex hp, ← Int.natCast_dvd_natCast,
    dualIndex_eq_prod_polarizationType_sq, hp'.dvd_pow_iff_dvd two_ne_zero,
    hp'.dvd_finsetProd_iff]
  simp only [Finset.mem_univ, true_and, not_exists]

end TauCeti.SymplecticOLattice
