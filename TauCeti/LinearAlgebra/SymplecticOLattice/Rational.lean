/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice
public import TauCeti.LinearAlgebra.SymplecticOLattice.Basic

/-!
# Symplectic `O`-lattices over `ℚ`-algebras

Let `L` be a symplectic `O`-lattice in the rational vector space `V` and let `R` be a commutative
`ℚ`-algebra. Since `L` spans `V`, the scalar extension `R ⊗[ℤ] L` is `R ⊗[ℚ] V`
(`SymplecticOLattice.rationalExtensionEquiv`), and this identification carries the extended integral
pairing to the extended rational one
(`SymplecticOLattice.pairing_baseChange_rationalExtensionEquiv`) and the action of `O` on the
lattice to that on `V`. So over `ℚ`-algebras the extension of `L` with
its pairing and its action depends on `V` only, and not on the lattice.

## Main definitions

* `SymplecticOLattice.rationalExtensionEquiv`: the `R`-linear equivalence `R ⊗[ℤ] L ≃ R ⊗[ℚ] V`.

## Main results

* `SymplecticOLattice.pairing_baseChange_rationalExtensionEquiv`: it respects the pairings.
* `SymplecticOLattice.rationalExtensionEquiv_baseChangeToModuleEnd`: it respects the actions of `O`.
* `SymplecticOLattice.rationalExtensionEquiv_rTensor`: it is natural in `R`.

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, §1.2.1.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.SymplecticOLattice

variable {O V : Type*} [Ring O] [StarRing O] [AddCommGroup V] [Module ℚ V] [Module O V]
  (L : SymplecticOLattice O V) (R : Type*) [CommRing R] [Algebra ℚ R]

/-- **Over a `ℚ`-algebra the extension of a lattice is that of its ambient space**: the `R`-linear
equivalence `R ⊗[ℤ] L ≃ R ⊗[ℚ] V`, `r ⊗ x ↦ r ⊗ x`. -/
def rationalExtensionEquiv : R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℚ] V :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ R R L.lattice).symm ≪≫ₗ
    (Submodule.rationalizationEquiv (K := ℚ) L.lattice).baseChange ℚ R _ _

@[simp]
theorem rationalExtensionEquiv_tmul (r : R) (x : L.lattice) :
    L.rationalExtensionEquiv R (r ⊗ₜ x) = r ⊗ₜ (x : V) := by
  simp [rationalExtensionEquiv]

/-- The extended integral pairing is the extended rational pairing. -/
@[simp]
theorem pairing_baseChange_rationalExtensionEquiv (x y : R ⊗[ℤ] L.lattice) :
    L.pairing.baseChange R (L.rationalExtensionEquiv R x) (L.rationalExtensionEquiv R y) =
      L.baseChange R x y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul r x =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul s y =>
      rw [rationalExtensionEquiv_tmul, rationalExtensionEquiv_tmul,
        LinearMap.BilinForm.baseChange_tmul, baseChange_tmul, ← integralPairing_spec,
        Int.cast_smul_eq_zsmul]

/-- The equivalence with the extension of the ambient space commutes with the action of `O`. -/
theorem rationalExtensionEquiv_baseChangeToModuleEnd (a : O)
    (x : R ⊗[ℤ] L.lattice) :
    L.rationalExtensionEquiv R (baseChangeToModuleEnd ℤ R O L.lattice a x) =
      (DistribSMul.toLinearMap ℚ V a).baseChange R (L.rationalExtensionEquiv R x) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, hx, hx']
  | tmul r x => simp

variable {R} {S : Type*} [CommRing S] [Algebra ℚ S]

/-- The equivalence with the extension of the ambient space is natural in the `ℚ`-algebra. -/
theorem rationalExtensionEquiv_rTensor (φ : R →ₐ[ℚ] S) (x : R ⊗[ℤ] L.lattice) :
    L.rationalExtensionEquiv S ((φ : R →+* S).toIntAlgHom.toLinearMap.rTensor L.lattice x) =
      φ.toLinearMap.rTensor V (L.rationalExtensionEquiv R x) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, hx, hx']
  | tmul r x => simp

end TauCeti.SymplecticOLattice
