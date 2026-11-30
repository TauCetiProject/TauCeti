/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Signature
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.RiemannHurwitz
public import TauCeti.NumberTheory.Modular.Invariants.Geometry.Cusps
public import TauCeti.NumberTheory.Modular.Invariants.Geometry.Elliptic
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Signature

/-!
# Topological Euler characteristic and genus comparison for modular-triple invariants

For a finite-index subgroup `Γ' ≤ PSL(2, ℤ)` with coset enumeration `e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n`,
this file identifies the finite-CW Euler characteristic and topological genus of the compactified
modular curve `X(Γ') = (Γ'.map psl2zToPSL2R).CompactifiedQuotient` with the combinatorial Euler
characteristic of `modularTriple Γ' e` and `genus Γ' e`
(`eulerChar_compactifiedQuotient_eq_eulerChar`, `genus_eq_riemannSurface_genus`), using Fuchsian
Riemann–Hurwitz together with the cusp and elliptic comparisons from
`TauCeti.NumberTheory.Modular.Invariants.Geometry.Cusps` and
`TauCeti.NumberTheory.Modular.Invariants.Geometry.Elliptic`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM 228, Springer, 2005, §3.1.
* S. Katok, *Fuchsian Groups*, Chicago Lectures in Mathematics, Univ. of Chicago Press, 1992, §4.3.
-/

public section

noncomputable section

open Matrix Matrix.ProjectiveSpecialLinearGroup Subgroup
open scoped MatrixGroups

namespace TauCeti.ModularGroup

variable {n : ℕ}

/-- **Comparison of Euler characteristics.** The finite-CW Euler characteristic of the
compactified modular curve `X(Γ')` equals the combinatorial Euler characteristic of the modular
triple `modularTriple Γ' e`. -/
theorem eulerChar_compactifiedQuotient_eq_eulerChar (Γ' : Subgroup PSL(2, ℤ))
    (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    letI := Γ'.finiteIndex_of_equiv e
    eulerChar (Γ'.map psl2zToPSL2R).CompactifiedQuotient = (modularTriple Γ' e).eulerChar := by
  let : Γ'.FiniteIndex := Γ'.finiteIndex_of_equiv e
  have hle : Γ'.map psl2zToPSL2R ≤ psl2zToPSL2R.range := Γ'.map_le_range psl2zToPSL2R
  have hidx : ((Γ'.map psl2zToPSL2R).subgroupOf psl2zToPSL2R.range).index = n := by
    rw [← Subgroup.relIndex, Γ'.relIndex_map_psl2zToPSL2R, Γ'.index_eq_of_equiv e]
  have hRH := congrArg (Int.cast (R := ℝ))
    (TauCeti.Fuchsian.eulerChar_compactifiedQuotient_eq_index_mul_sub_ramificationDegree hle)
  rw [hidx, eulerChar_compactifiedQuotient] at hRH
  have hR := TauCeti.Fuchsian.ramificationDegree_eq_index_mul_cusps_add_elliptic_sub hle
    isCofinite_psl2zToPSL2RRange
  have hcusp : cuspCount Γ' e = Nat.card (Γ'.map psl2zToPSL2R).CuspOrbit :=
    (cuspCount_eq_card_cuspOrbit Γ' e).trans (by rw [Γ'.map_liftSL_sl2zToPSL2R])
  rw [hidx, Nat.card_unique, finsum_mem_ellipticOrbits_psl2zToPSL2RRange, ← hcusp,
    finsum_mem_ellipticOrbits_map_psl2zToPSL2R Γ' e] at hR
  have hcomb := congrArg (Int.cast (R := ℝ)) (six_mul_eulerChar_modularTriple Γ' e)
  push_cast at hRH hcomb
  exact_mod_cast mul_left_cancel₀ (by norm_num : (6 : ℝ) ≠ 0) (by linarith :
    (6 : ℝ) * (eulerChar (Γ'.map psl2zToPSL2R).CompactifiedQuotient : ℝ) =
      (6 : ℝ) * ((modularTriple Γ' e).eulerChar : ℝ))

/-- **Comparison of combinatorial and topological genus.** For every finite-index subgroup
`Γ' ≤ PSL(2, ℤ)`, the combinatorial genus `genus Γ' e` agrees with the topological genus
`TauCeti.RiemannSurface.genus` of the compactified modular curve `X(Γ')`. -/
theorem genus_eq_riemannSurface_genus (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    letI := Γ'.finiteIndex_of_equiv e
    genus Γ' e = RiemannSurface.genus (Γ'.map psl2zToPSL2R).CompactifiedQuotient := by
  let : Γ'.FiniteIndex := Γ'.finiteIndex_of_equiv e
  exact (RiemannSurface.genus_eq_of_eulerChar_eq <|
    (eulerChar_compactifiedQuotient_eq_eulerChar Γ' e).trans
      (two_sub_two_mul_genus Γ' e).symm).symm

end TauCeti.ModularGroup
