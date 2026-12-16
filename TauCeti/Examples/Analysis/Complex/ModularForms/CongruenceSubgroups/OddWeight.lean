/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.OddWeight
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Genus
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.Basic

/-!
# Checks for the dimension formulas in odd weight

The formulas `dim M_k = (k - 1) (g - 1) + ⌊k / 3⌋ ε₃ + (k / 2) c_reg + ((k - 1) / 2) c_irr` and
`dim S_k = (k - 1) (g - 1) + ⌊k / 3⌋ ε₃ + ((k - 2) / 2) c_reg + ((k - 1) / 2) c_irr` for odd
`k ≥ 3` and `-1 ∉ H` (`Subgroup.finrank_modularForm_map_mapGL_of_odd` and
`Subgroup.finrank_cuspForm_map_mapGL_of_odd`), and the weight-one values `dim M_1 = c_reg / 2` and
`dim S_1 = 0` for `c_reg > 2 g - 2` (`Subgroup.finrank_modularForm_map_mapGL_one` and
`Subgroup.finrank_cuspForm_map_mapGL_one_eq_zero`), evaluated on `Γ(3)`. The curve `X(3)` has
genus `0`, no elliptic points and four cusps, all regular, so
`(g, ε₃, c_reg, c_irr) = (0, 0, 4, 0)`.

* `finrank_modularForm_Gamma_three_three`, `finrank_cuspForm_Gamma_three_three`:
  `dim M₃(Γ(3)) = -2 + 6 = 4` and `dim S₃(Γ(3)) = -2 + 2 = 0`.
* `finrank_modularForm_Gamma_three_one`, `finrank_cuspForm_Gamma_three_one`: as
  `c_reg = 4 > 2 g - 2 = -2`, `dim M₁(Γ(3)) = 4 / 2 = 2` and `dim S₁(Γ(3)) = 0`.

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in
  Mathematics 228, Springer, 2005, Theorem 3.6.1 and §3.9.
-/

public section

open MulAction UpperHalfPlane CongruenceSubgroup TauCeti TauCeti.RiemannSurface
open scoped MatrixGroups

namespace TauCeti.Examples.OddWeight

/-- `-I ∉ Γ(3)`, as `3 ∤ 2`. -/
private theorem neg_one_notMem_Gamma_three : (-1 : SL(2, ℤ)) ∉ Gamma 3 := by
  rw [neg_one_mem_Gamma_iff]
  decide

/-! ### Weight `3` -/

/-- **`dim M₃(Γ(3)) = 4`**: `-2 + 6`, for `(g, ε₃, c_reg, c_irr) = (0, 0, 4, 0)`. -/
theorem finrank_modularForm_Gamma_three_three :
    Module.finrank ℂ (ModularForm (Gamma 3) 3) = 4 := by
  have h := (Gamma 3).finrank_modularForm_map_mapGL_of_odd neg_one_notMem_Gamma_three
    (k := 3) ⟨1, by norm_num⟩ le_rfl
  rw [genus_compactifiedQuotient_Gamma_three, card_orderThreeElliptic_Gamma,
    card_isRegular_cuspOrbit_Gamma, card_not_isRegular_cuspOrbit_Gamma,
    card_cuspOrbit_Gamma_three] at h
  norm_num at h
  exact_mod_cast h

/-- **`dim S₃(Γ(3)) = 0`**: `-2 + 2`, for `(g, ε₃, c_reg, c_irr) = (0, 0, 4, 0)`. -/
theorem finrank_cuspForm_Gamma_three_three : Module.finrank ℂ (CuspForm (Gamma 3) 3) = 0 := by
  have h := (Gamma 3).finrank_cuspForm_map_mapGL_of_odd neg_one_notMem_Gamma_three
    (k := 3) ⟨1, by norm_num⟩ le_rfl
  rw [genus_compactifiedQuotient_Gamma_three, card_orderThreeElliptic_Gamma,
    card_isRegular_cuspOrbit_Gamma, card_not_isRegular_cuspOrbit_Gamma,
    card_cuspOrbit_Gamma_three] at h
  norm_num at h
  exact_mod_cast h

/-! ### Weight `1` -/

/-- `c_reg = 4` exceeds `2 g - 2 = -2` on `X(3)`. -/
private theorem two_mul_genus_sub_two_lt_card_isRegular_Gamma_three :
    2 * (genus ((Gamma 3).map sl2zToPSL2R).CompactifiedQuotient : ℤ) - 2 <
      Nat.card {C : ((Gamma 3).map sl2zToPSL2R).CuspOrbit //
        C.IsRegular ((Gamma 3).map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))} := by
  rw [genus_compactifiedQuotient_Gamma_three, card_isRegular_cuspOrbit_Gamma,
    card_cuspOrbit_Gamma_three]
  norm_num

/-- **`dim M₁(Γ(3)) = 2`**: `c_reg / 2`, as `c_reg = 4 > 2 g - 2`. -/
theorem finrank_modularForm_Gamma_three_one :
    Module.finrank ℂ (ModularForm (Gamma 3) 1) = 2 := by
  have h := (Gamma 3).finrank_modularForm_map_mapGL_one neg_one_notMem_Gamma_three
    two_mul_genus_sub_two_lt_card_isRegular_Gamma_three
  rw [card_isRegular_cuspOrbit_Gamma, card_cuspOrbit_Gamma_three] at h
  norm_num at h
  exact_mod_cast h

/-- **`dim S₁(Γ(3)) = 0`**, as `c_reg = 4 > 2 g - 2`. -/
theorem finrank_cuspForm_Gamma_three_one : Module.finrank ℂ (CuspForm (Gamma 3) 1) = 0 :=
  (Gamma 3).finrank_cuspForm_map_mapGL_one_eq_zero
    two_mul_genus_sub_two_lt_card_isRegular_Gamma_three

end TauCeti.Examples.OddWeight
