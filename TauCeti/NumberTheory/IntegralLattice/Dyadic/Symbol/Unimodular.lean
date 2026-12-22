/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Characteristic.Basic
public import TauCeti.NumberTheory.IntegralLattice.Dyadic.Symbol.JordanSplitting
import TauCeti.NumberTheory.IntegralLattice.Dyadic.Unimodular
import TauCeti.NumberTheory.IntegralLattice.Localization.Characteristic

/-!
# The `2`-adic symbol of a lattice of odd determinant

Over `ℤ_[2]` a form has many Jordan splittings, and their Conway–Sloane `2`-adic symbols
(`LinearMap.BilinForm.IsJordanSplitting.twoAdicSymbol`) differ by sign walking and oddity fusion.

When the determinant of an integral lattice `L` is odd, its dyadic localization is unimodular, and
it has only one Jordan splitting, with the whole localization as constituent of scale `1`
(`LinearMap.BilinForm.IsModular.eq_ite_of_isJordanSplitting`). Its symbol is then determined by
`L` alone, and is Conway and Sloane's `1_t^{ε n}` for odd `L` and `1_{II}^{ε n}` for even `L`:

* the rank `n` of `L` at scale `1`, and nothing at the other scales
  (`TauCeti.IntegralLattice.twoAdicSymbol_ranks_of_isUnit_determinant`);
* type I exactly when `L` is odd
  (`TauCeti.IntegralLattice.mem_twoAdicSymbol_typeI_iff_of_isUnit_determinant`);
* the sign `ε = χ₈(det L)` (`TauCeti.IntegralLattice.twoAdicSymbol_sign_of_isUnit_determinant`);
* the oddity `t`, the norm of a characteristic vector of `L` modulo `8`, which is `0` for even
  `L` (`TauCeti.IntegralLattice.twoAdicSymbol_oddity_of_isUnit_determinant`).

For instance `U` has the symbol `1_{II}^{+2}`, since `det U = -1` and `χ₈(-1) = 1`, `E₈` has
`1_{II}^{+8}`, and the standard lattice `I₈` has `1_0^{+8}`, its characteristic vector
`(1, …, 1)` having norm `8`.

## Main results

* `TauCeti.IntegralLattice.twoAdicSymbol_ranks_of_isUnit_determinant`,
  `TauCeti.IntegralLattice.mem_twoAdicSymbol_typeI_iff_of_isUnit_determinant`,
  `TauCeti.IntegralLattice.twoAdicSymbol_sign_of_isUnit_determinant`,
  `TauCeti.IntegralLattice.twoAdicSymbol_oddity_of_isUnit_determinant`: the symbol of a lattice
  of odd determinant.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 15, §7.
* D. Allcock, I. Gal and A. Mark, *The Conway–Sloane calculus for 2-adic lattices*,
  L'Enseignement Math. 66 (2020), Theorem 5.1.
-/

public section

open Module ZMod

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}
  {N : ℕ → Submodule ℤ_[2] (L.LocalCarrier 2)}

/-- A Jordan splitting of the dyadic localization of a lattice of odd determinant is the single
constituent of scale `1`. -/
private theorem eq_ite_of_isUnit_determinant (hdet : IsUnit (L.determinant : ℤ_[2]))
    (hN : (L.localIntegralForm 2).IsJordanSplitting 2 N) :
    N = fun j ↦ if j = 0 then ⊤ else ⊥ := by
  have hmod : (L.localIntegralForm 2).IsModular (2 ^ 0) :=
    (pow_zero (2 : ℤ_[2])).symm ▸ L.isModular_one_localIntegralForm_of_isUnit_determinant 2 hdet
  exact hmod.eq_ite_of_isJordanSplitting hN two_ne_zero PadicInt.not_isUnit_two

variable (hdet : IsUnit (L.determinant : ℤ_[2]))
  (hN : (L.localIntegralForm 2).IsJordanSplitting 2 N)
include hdet hN

/-- **The ranks of the symbol of a lattice of odd determinant.** The whole rank of `L` sits at
scale `1`. -/
theorem twoAdicSymbol_ranks_of_isUnit_determinant :
    (hN.twoAdicSymbol (L.isSymm_localIntegralForm 2)).ranks = Finsupp.single 0 (finrank ℤ L) := by
  have hN' := eq_ite_of_isUnit_determinant hdet hN
  ext j
  rw [LinearMap.BilinForm.IsJordanSplitting.twoAdicSymbol_toDyadicJordanProfile,
    LinearMap.BilinForm.IsJordanSplitting.dyadicJordanProfile_ranks,
    LinearMap.BilinForm.IsJordanSplitting.ranks_apply]
  subst hN'
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [hj, Finsupp.single_eq_of_ne hj]

/-- **The type of the symbol of a lattice of odd determinant.** The only constituent is of type I
exactly when `L` is odd. -/
theorem mem_twoAdicSymbol_typeI_iff_of_isUnit_determinant {i : ℕ} :
    i ∈ (hN.twoAdicSymbol (L.isSymm_localIntegralForm 2)).typeI ↔ i = 0 ∧ ¬L.IsEven := by
  have hN' := eq_ite_of_isUnit_determinant hdet hN
  rw [LinearMap.BilinForm.IsJordanSplitting.twoAdicSymbol_toDyadicJordanProfile,
    LinearMap.BilinForm.IsJordanSplitting.mem_dyadicJordanProfile_typeI_iff_exists]
  subst hN'
  rcases eq_or_ne i 0 with rfl | hi
  · simp [isEven_iff_forall_two_dvd_localIntegralForm_apply_self]
  · simp [hi]

/-- **The sign of the symbol of a lattice of odd determinant** is `χ₈(det L)` at scale `1`, and
`+1` at the other, empty, scales. The sign is encoded as `true` for `-1`. -/
theorem twoAdicSymbol_sign_of_isUnit_determinant (i : ℕ) :
    (hN.twoAdicSymbol (L.isSymm_localIntegralForm 2)).sign i =
      decide (i = 0 ∧ χ₈ (L.determinant : ZMod (2 ^ 3)) = -1) := by
  have hN' := eq_ite_of_isUnit_determinant hdet hN
  rw [LinearMap.BilinForm.IsJordanSplitting.twoAdicSymbol_sign, Bool.eq_iff_iff,
    LinearMap.BilinForm.IsJordanSplitting.constituentSignBool_eq_true_iff, decide_eq_true_iff]
  rcases eq_or_ne i 0 with rfl | hi
  · have h0 : N 0 = ⊤ := by simp [hN']
    let b := (Module.finBasis ℤ L).baseChange ℤ_[2]
    let d := b.map (LinearEquiv.ofTop (N 0) h0).symm
    have hmat : (((L.localIntegralForm 2).restrict (N 0)).toMatrix d) =
        (L.localIntegralForm 2).toMatrix b := by
      ext j k
      simp [d, LinearMap.BilinForm.toMatrix_apply]
    rw [hN.constituentSign_eq (by rw [pow_zero, one_smul]) d, hmat,
      L.det_toMatrix_localIntegralForm, map_intCast]
    simp
  · simp [hN.constituentSign_of_eq_bot (i := i) (by simp [hN', hi]), hi]

/-- **The oddity of the symbol of a lattice of odd determinant** is the norm of any characteristic
vector `w` of `L` modulo `8` at scale `1`, and `0` at the other scales. -/
theorem twoAdicSymbol_oddity_of_isUnit_determinant {w : L} (hw : L.IsCharacteristicVector w)
    (i : ℕ) :
    (hN.twoAdicSymbol (L.isSymm_localIntegralForm 2)).oddity i =
      if i = 0 then (L.integralNorm w : ZMod (2 ^ 3)) else 0 := by
  have hN' := eq_ite_of_isUnit_determinant hdet hN
  rw [LinearMap.BilinForm.IsJordanSplitting.twoAdicSymbol_oddity]
  rcases eq_or_ne i 0 with rfl | hi
  · have h0 : N 0 = ⊤ := by simp [hN']
    have hwN : (1 : ℤ_[2]) ⊗ₜ[ℤ] w ∈ N 0 := h0 ▸ Submodule.mem_top
    rw [hN.constituentOddity_eq _ (by rw [pow_zero, one_smul])
      (hw.isCharacteristic_localIntegralForm.restrict hwN), ite_eq_left rfl]
    simp [localIntegralForm_tmul, L.integralNorm_apply]
  · rw [hN.constituentOddity_of_eq_bot _ (by simp [hN', hi]), ite_eq_right hi]

end TauCeti.IntegralLattice
