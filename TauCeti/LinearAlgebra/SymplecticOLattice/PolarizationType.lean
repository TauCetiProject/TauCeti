/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymplecticOLattice.Basic
public import TauCeti.LinearAlgebra.BilinearForm.ElementaryDivisors
import TauCeti.LinearAlgebra.BilinearForm.Dual.Index

/-!
# The dual index and the polarization type of a symplectic lattice

Let `L` be a symplectic `O`-lattice with integral alternating pairing `⟨·,·⟩`. The dual index
`[L^# : L]` is the absolute value of the Gram determinant `det ⟨bᵢ, bⱼ⟩` in any `ℤ`-basis `b` of
`L` (`SymplecticOLattice.dualIndex_eq_natAbs_det`), by the corresponding statement
`LinearMap.BilinForm.relIndex_dualSubmodule_eq_natAbs_det` for any integral bilinear form. Since
the index is finite, the Gram determinant is nonzero, so the integral pairing is nondegenerate
over `ℤ`
(`SymplecticOLattice.integralPairing_nondegenerate`).

The elementary divisor theory of nondegenerate integral alternating forms then applies to the
underlying integral lattice. Its type `d₁ ∣ ⋯ ∣ d_g`, all positive, is
`SymplecticOLattice.polarizationType`: `L` has a basis `e₁, …, e_g, f₁, …, f_g` with
`⟨eᵢ, fᵢ⟩ = dᵢ` and all other pairings of basis vectors zero. The order action plays no role here;
for `O = ℤ` this is the type of the polarization the lattice defines. The dual index is the square
of the product of the type (`SymplecticOLattice.dualIndex_eq_prod_polarizationType_sq`), so `L` is
self-dual exactly when every `dᵢ` is one
(`SymplecticOLattice.dualIndex_eq_one_iff_forall_polarizationType_eq_one`).

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, §1.2.1 and
  Definition 1.4.1.1.
* C. Birkenhake and H. Lange, *Complex Abelian Varieties*, 2nd ed., Grundlehren 302 (2004),
  §3.1 (the type of a polarization).
-/

public section

noncomputable section

open Module

namespace TauCeti.SymplecticOLattice

variable {O V : Type*} [Ring O] [StarRing O] [AddCommGroup V] [Module ℚ V] [Module O V]
  (L : SymplecticOLattice O V)

section DualIndex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The dual index is the Gram determinant.** In every `ℤ`-basis `b` of the lattice, the index
`[L^# : L]` is the absolute value of the determinant of the matrix `⟨bᵢ, bⱼ⟩` of the integral
pairing. -/
theorem dualIndex_eq_natAbs_det (b : Basis ι ℤ L.lattice) :
    L.dualIndex = (LinearMap.BilinForm.toMatrix b L.integralPairing).det.natAbs := by
  have hle : L.lattice ≤ L.pairing.dualSubmodule L.lattice := fun x hx ↦ by
    rw [← L.dual_restrictScalars]
    exact L.le_dual (L.mem_lattice.mp hx)
  have hpair : L.integralPairing = L.pairing.dualSubmoduleToDual L.lattice ∘ₗ
      Submodule.inclusion hle := by
    ext x y
    apply Int.cast_injective (α := ℚ)
    rw [integralPairing_spec, LinearMap.comp_apply,
      LinearMap.BilinForm.dualSubmoduleToDual_apply_apply]
    simpa using (L.pairing.dualSubmodulePairing_spec (R := ℤ) (Submodule.inclusion hle x) y).symm
  rw [hpair, ← L.pairing.relIndex_dualSubmodule_eq_natAbs_det L.nondegenerate L.lattice hle b,
    dualIndex_def, ← L.dual_restrictScalars]
  -- Restricting scalars does not change the underlying additive subgroup.
  rfl

/-- The Gram determinant of the integral pairing is nonzero in every `ℤ`-basis. -/
theorem det_toMatrix_integralPairing_ne_zero (b : Basis ι ℤ L.lattice) :
    (LinearMap.BilinForm.toMatrix b L.integralPairing).det ≠ 0 := by
  rw [← Int.natAbs_ne_zero, ← L.dualIndex_eq_natAbs_det b]
  exact L.dualIndex_ne_zero

end DualIndex

/-- The integral pairing is nondegenerate over `ℤ`. -/
theorem integralPairing_nondegenerate : L.integralPairing.Nondegenerate :=
  (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (Free.chooseBasis ℤ L.lattice)).mpr
    (L.det_toMatrix_integralPairing_ne_zero _)

/-- **The polarization type** of a symplectic lattice: the elementary divisors
`d₁ ∣ d₂ ∣ ⋯ ∣ d_g`, all positive, of its integral alternating pairing, where `2g` is the rank of
the lattice. In a suitable `ℤ`-basis `e₁, …, e_g, f₁, …, f_g` the pairing has
`⟨eᵢ, fᵢ⟩ = dᵢ = -⟨fᵢ, eᵢ⟩` and all other pairings zero. The order action is forgotten. -/
def polarizationType : Fin (finrank ℤ L.lattice / 2) → ℤ :=
  L.integralPairing_isAlt.polarizationType L.integralPairing_nondegenerate

/-- The polarization type of a symplectic lattice is the type of its integral pairing. -/
theorem polarizationType_def : L.polarizationType =
    L.integralPairing_isAlt.polarizationType L.integralPairing_nondegenerate :=
  (rfl)

/-- The entries of the polarization type are positive. -/
theorem polarizationType_pos (i : Fin (finrank ℤ L.lattice / 2)) : 0 < L.polarizationType i :=
  L.integralPairing_isAlt.polarizationType_pos _ i

/-- The entries of the polarization type form a divisibility chain. -/
theorem polarizationType_dvd {i j : Fin (finrank ℤ L.lattice / 2)} (hij : i ≤ j) :
    L.polarizationType i ∣ L.polarizationType j :=
  L.integralPairing_isAlt.polarizationType_dvd _ hij

/-- The integral pairing has the matrix `[[0, D], [-D, 0]]`, `D` the diagonal of the polarization
type, in some `ℤ`-basis of the lattice. -/
theorem exists_basis_toMatrix_eq_polarizationType :
    ∃ b : Basis (Fin (finrank ℤ L.lattice / 2) ⊕ Fin (finrank ℤ L.lattice / 2)) ℤ L.lattice,
      LinearMap.BilinForm.toMatrix b L.integralPairing =
        Matrix.fromBlocks 0 (Matrix.diagonal L.polarizationType)
          (-Matrix.diagonal L.polarizationType) 0 :=
  L.integralPairing_isAlt.exists_basis_toMatrix_eq_polarizationType _

/-- **The polarization type is the unique elementary divisor chain**: if the integral pairing has
matrix `[[0, D], [-D, 0]]` in a basis indexed by `Fin g ⊕ Fin g`, with `D = diag(d₁, …, d_g)` and
`d` a nonnegative divisibility chain, then `d` is the polarization type. -/
theorem polarizationType_eq {g : ℕ} (hg : finrank ℤ L.lattice / 2 = g)
    {b : Basis (Fin g ⊕ Fin g) ℤ L.lattice} {d : Fin g → ℤ} (hd : ∀ i, 0 ≤ d i)
    (hdd : ∀ i j, i ≤ j → d i ∣ d j)
    (hb : LinearMap.BilinForm.toMatrix b L.integralPairing =
      Matrix.fromBlocks 0 (Matrix.diagonal d) (-Matrix.diagonal d) 0) :
    L.polarizationType = d ∘ Fin.cast hg :=
  L.integralPairing_isAlt.polarizationType_eq _ hg hd hdd hb

/-- **The dual index is the square of the product of the polarization type**:
`[L^# : L] = (d₁ ⋯ d_g)²`. -/
theorem dualIndex_eq_prod_polarizationType_sq :
    (L.dualIndex : ℤ) = (∏ i, L.polarizationType i) ^ 2 := by
  classical
  let b := Free.chooseBasis ℤ L.lattice
  rw [L.dualIndex_eq_natAbs_det b, Int.natCast_natAbs,
    L.integralPairing_isAlt.det_toMatrix_eq_prod_polarizationType_sq _ b, polarizationType_def,
    abs_sq]

/-- A symplectic lattice is self-dual exactly when every entry of its polarization type is one. -/
theorem dualIndex_eq_one_iff_forall_polarizationType_eq_one :
    L.dualIndex = 1 ↔ ∀ i, L.polarizationType i = 1 := by
  have hpos : 0 ≤ ∏ i, L.polarizationType i :=
    Finset.prod_nonneg fun i _ ↦ (L.polarizationType_pos i).le
  rw [← Nat.cast_inj (R := ℤ), L.dualIndex_eq_prod_polarizationType_sq, Nat.cast_one,
    pow_eq_one_iff_of_nonneg hpos two_ne_zero]
  refine ⟨fun h i ↦ Int.eq_one_of_dvd_one (L.polarizationType_pos i).le ?_,
    fun h ↦ Finset.prod_eq_one fun i _ ↦ h i⟩
  exact h ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

end TauCeti.SymplecticOLattice
