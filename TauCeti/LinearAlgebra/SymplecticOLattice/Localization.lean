/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymplecticOLattice.Basic
public import TauCeti.NumberTheory.Padics.LatticeIndex
import TauCeti.LinearAlgebra.BilinearForm.Dual.BaseChange
-- The defining equation of `dualIndex` as a relative index is private to Basic.
import all TauCeti.LinearAlgebra.SymplecticOLattice.Basic

/-!
# Local self-duality of symplectic order-lattices

Inside the completed rational space, the localization of the dual lattice is the dual
for the extended pairing. Thus the lattice is self-dual at a prime precisely when that
prime does not divide the dual index. This is the lattice condition in passing from
integral to good reduction data.

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, §1.2.1
  and Definition 1.4.1.1.
-/

public section

namespace TauCeti.SymplecticOLattice

variable {O V : Type*} [Ring O] [StarRing O] [AddCommGroup V] [Module ℚ V] [Module O V]
  (L : SymplecticOLattice O V) (p : ℕ) [Fact p.Prime]

/-- A symplectic order-lattice is self-dual at `p` when it and its dual have the same
`ℤ_p`-span in `ℚ_p ⊗[ℚ] V`. -/
def IsSelfDualAt : Prop :=
  L.lattice.padicLocalization p = (L.dual.restrictScalars ℤ).padicLocalization p

theorem isSelfDualAt_def :
    L.IsSelfDualAt p ↔
      L.lattice.padicLocalization p = (L.dual.restrictScalars ℤ).padicLocalization p :=
  Iff.rfl

/-- Taking the dual for the extended pairing commutes with localization. -/
theorem dualSubmodule_padicLocalization :
    (L.pairing.baseChange ℚ_[p]).dualSubmodule (L.lattice.padicLocalization p) =
      (L.dual.restrictScalars ℤ).padicLocalization p := by
  rw [L.dual_restrictScalars, Submodule.padicLocalization_def, Submodule.padicLocalization_def]
  let b := Module.Free.chooseBasis ℤ L.lattice
  exact L.pairing.dualSubmodule_baseChange_of_basis L.nondegenerate L.lattice
    (b.extendOfIsFullLattice ℚ) (b.span_range_extendOfIsFullLattice (K := ℚ)).symm

/-- Local self-duality can be tested entirely inside the completed space. -/
theorem isSelfDualAt_iff_dualSubmodule_eq :
    L.IsSelfDualAt p ↔
      (L.pairing.baseChange ℚ_[p]).dualSubmodule (L.lattice.padicLocalization p) =
        L.lattice.padicLocalization p := by
  rw [L.dualSubmodule_padicLocalization, isSelfDualAt_def, eq_comm]

/-- The primes of failure of self-duality are exactly the prime divisors of the dual index. -/
theorem isSelfDualAt_iff_not_dvd_dualIndex : L.IsSelfDualAt p ↔ ¬p ∣ L.dualIndex := by
  have h : L.lattice ≤ L.dual.restrictScalars ℤ :=
    fun _ hx ↦ L.le_dual (L.mem_lattice.mp hx)
  have hdual : (L.dual.restrictScalars ℤ).toAddSubgroup = L.dual.toAddSubgroup := by
    ext x
    exact Submodule.restrictScalars_mem ℤ L.dual x
  unfold dualIndex
  rw [isSelfDualAt_def, le_antisymm_iff, and_iff_right (Submodule.padicLocalization_mono h),
    Submodule.padicLocalization_le_iff_not_dvd_relIndex, hdual]

/-- Self-duality at every prime is equivalent to integral self-duality. -/
@[simp]
theorem forall_isSelfDualAt_iff :
    (∀ p : Nat.Primes, L.IsSelfDualAt p) ↔ L.dual = L.toSubmodule := by
  simp_rw [isSelfDualAt_def]
  rw [← Submodule.eq_iff_forall_padicLocalization_eq, eq_comm]
  simp only [SetLike.ext_iff, Submodule.restrictScalars_mem, mem_lattice]

end TauCeti.SymplecticOLattice
