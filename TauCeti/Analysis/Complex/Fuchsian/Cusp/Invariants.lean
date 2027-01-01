/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Cusp.Conj
public import TauCeti.Analysis.Complex.Fuchsian.Cusp.Regular
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Conj.Act

/-!
# Regular and irregular cusps under conjugation

The odd-weight dimension formulas distinguish regular and irregular cusps
(Diamond–Shurman, *A First Course in Modular Forms*, §§3.6, 3.8). The effective
group determines the cusp orbits, but regularity also depends on the subgroup
of SL₂(ℝ) in which we look for lifts of trace two. Conjugating both groups
preserves this distinction under the orbit correspondence
`Subgroup.cuspOrbitConjEquiv`, hence preserves the two counts separately.
-/

public section

open Matrix
open scoped MatrixGroups Pointwise

namespace Subgroup.CuspOrbit

variable {Γ Δ : Subgroup PSL(2, ℝ)} {H : Subgroup SL(2, ℝ)} {g : SL(2, ℝ)}
  {C : Γ.CuspOrbit}

private theorem of_isRegular_cuspOrbitConjEquiv
    (h : ConjAct.toConjAct (g : PSL(2, ℝ)) • Γ = Δ)
    (hC : (cuspOrbitConjEquiv h C).IsRegular (ConjAct.toConjAct g • H)) :
    C.IsRegular H := by
  refine isRegular_iff.mpr fun D hD ↦ ?_
  obtain ⟨x, hx, he, ht⟩ := isRegular_iff.mp hC (D.conj h) (by rw [D.cuspOrbit_conj, hD])
  rw [mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    ConjAct.toConjAct_smul, inv_inv] at hx
  refine ⟨g⁻¹ * x * g, hx, ?_, ?_⟩
  · rw [CuspDatum.coe_conj_generator] at he
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, he]
    group
  · simpa only [inv_inv] using (SpecialLinearGroup.trace_mul_mul_inv g⁻¹ x).trans ht

/-- Conjugation preserves and reflects regularity when the subgroup of lifts is
conjugated by the same matrix. -/
@[simp]
theorem isRegular_cuspOrbitConjEquiv_iff
    (h : ConjAct.toConjAct (g : PSL(2, ℝ)) • Γ = Δ) (C : Γ.CuspOrbit) :
    (cuspOrbitConjEquiv h C).IsRegular (ConjAct.toConjAct g • H) ↔ C.IsRegular H := by
  refine ⟨of_isRegular_cuspOrbitConjEquiv h, fun hC ↦ ?_⟩
  have hi : ConjAct.toConjAct (↑(g⁻¹) : PSL(2, ℝ)) • Δ = Γ := by
    rw [QuotientGroup.mk_inv, ← h, map_inv, inv_smul_smul]
  apply of_isRegular_cuspOrbitConjEquiv hi
  have he : cuspOrbitConjEquiv hi = (cuspOrbitConjEquiv h).symm := by
    rw [cuspOrbitConjEquiv_symm]
    congr 1
  rw [he, Equiv.symm_apply_apply, map_inv, inv_smul_smul]
  exact hC

variable (H) in
/-- The regular cusp count is invariant under conjugation. -/
theorem card_isRegular_eq_of_conjAct_smul_eq
    (h : ConjAct.toConjAct (g : PSL(2, ℝ)) • Γ = Δ) :
    Nat.card {C : Γ.CuspOrbit // C.IsRegular H} =
      Nat.card {C : Δ.CuspOrbit // C.IsRegular (ConjAct.toConjAct g • H)} :=
  Nat.card_congr ((cuspOrbitConjEquiv h).subtypeEquiv fun C ↦
    (isRegular_cuspOrbitConjEquiv_iff h C).symm)

variable (H) in
/-- The irregular cusp count is invariant under conjugation. -/
theorem card_not_isRegular_eq_of_conjAct_smul_eq
    (h : ConjAct.toConjAct (g : PSL(2, ℝ)) • Γ = Δ) :
    Nat.card {C : Γ.CuspOrbit // ¬C.IsRegular H} =
      Nat.card {C : Δ.CuspOrbit // ¬C.IsRegular (ConjAct.toConjAct g • H)} :=
  Nat.card_congr ((cuspOrbitConjEquiv h).subtypeEquiv fun C ↦
    not_congr (isRegular_cuspOrbitConjEquiv_iff h C).symm)

end Subgroup.CuspOrbit
