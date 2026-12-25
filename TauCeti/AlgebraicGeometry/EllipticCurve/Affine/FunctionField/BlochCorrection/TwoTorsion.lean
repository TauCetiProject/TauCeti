/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.BlochCorrection.Class
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.VerticalLine
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus

/-!
# Bloch's classes for `C = 2`

On an elliptic curve with origin `O`, the functions `f_a` with divisor `2(a) - 2(O)`, for the
rational points `a` with `2 a = 0`, are `1` and the functions `x - x(a)`, up to constants. Two such
functions differ by a constant, up to constant factors, so by the Steinberg relation every symbol
`{f_a, f_b}` is a combination of symbols with a constant entry. The square of a function `ρ` with
divisor `∑_b ((O) - (b))` is a constant multiple of `∏_b f_b⁻¹`, so the same holds for `2 {ρ, f_a}`,
and Bloch's classes for `C = 2` are all zero.

## Main results

* `WeierstrassCurve.Affine.toK2_single_torsionFunction_two_mem_constantEntrySymbols`: the symbols
  `{f_a, f_b}` for points killed by two are combinations of symbols with a constant entry.
* `WeierstrassCurve.Affine.blochClass_two_eq_zero`: Bloch's classes for `C = 2` are zero.
-/

public section

namespace WeierstrassCurve.Affine

open TauCeti AlgebraicGeometry SymbolCandidate

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F) [DecidableEq F] [W.IsElliptic]

omit [DecidableEq F] in
/-- The function `f_T` for `n = 2` is a constant multiple of `1` or of `x - x(T)`. -/
private theorem exists_torsionFunction_two_eq (T : W.Point) :
    ∃ c : Fˣ, W.torsionFunction 2 T =
        Units.map (algebraMap F W.FunctionField : F →* W.FunctionField) c ∨
      ∃ (e : F) (u : W.FunctionFieldˣ),
        (u : W.FunctionField) = W.genericX - algebraMap F W.FunctionField e ∧
          W.torsionFunction 2 T =
            Units.map (algebraMap F W.FunctionField : F →* W.FunctionField) c * u := by
  classical
  by_cases hT : (2 : ℤ) • T = 0
  swap
  · exact ⟨1, .inl (by rw [torsionFunction_eq_one hT, map_one])⟩
  have hdiv := principal_torsionFunction hT
  rcases T with _ | ⟨e, t, h⟩
  · rw [coe_pointEquivDegreeOnePlace_zero, sub_self, smul_zero,
      ← Divisor.principal_one W.isFunctionField] at hdiv
    obtain ⟨c, hc⟩ := Divisor.exists_units_algebraMap_mul_of_principal_eq W.isFunctionField
      W.isIntegrallyClosedIn_functionField hdiv
    exact ⟨c, .inl (Units.ext (by simpa using hc))⟩
  · let u := Units.mk0 _ (sub_ne_zero.2 (W.genericX_ne_algebraMap e))
    have hu := W.principal_eq_of_eq_genericX_sub_algebraMap h (z := u) (Units.val_mk0 _)
    rw [neg_eq_of_add_eq_zero_left ((two_zsmul _).symm.trans hT), ← two_zsmul, ← smul_sub,
      ← hdiv] at hu
    obtain ⟨c, hc⟩ := Divisor.exists_units_algebraMap_mul_of_principal_eq W.isFunctionField
      W.isIntegrallyClosedIn_functionField hu.symm
    exact ⟨c, .inr ⟨e, u, Units.val_mk0 _, Units.ext (by simpa using hc)⟩⟩

omit [DecidableEq F] in
/-- The symbol of the functions `f_S` and `f_T`, with divisors `2(S) - 2(O)` and `2(T) - 2(O)` for
points killed by two, is a combination of symbols with a constant entry. -/
theorem toK2_single_torsionFunction_two_mem_constantEntrySymbols (S T : W.Point) (n : ℤ) :
    toK2 (Finsupp.single (W.torsionFunction 2 S, W.torsionFunction 2 T) n) ∈
      constantEntrySymbols F W.FunctionField := by
  obtain ⟨c, hc | ⟨e, u, hu, hc⟩⟩ := W.exists_torsionFunction_two_eq S
  · rw [hc]
    exact toK2_single_map_algebraMap_left_mem_constantEntrySymbols _ _ n
  obtain ⟨d, hd | ⟨e', v, hv, hd⟩⟩ := W.exists_torsionFunction_two_eq T
  · rw [hd]
    exact toK2_single_map_algebraMap_right_mem_constantEntrySymbols _ _ n
  -- `(x - e) - (x - e')` is a constant
  have huv := toK2_single_mem_constantEntrySymbols_of_sub_eq_algebraMap (f := u) (g := v)
    (c := e' - e) (by rw [hu, hv, map_sub]; ring) n
  rw [hc, hd]
  simpa using add_mem (toK2_single_mul_sub_mem_constantEntrySymbols c d u v n) huv

/-- **Bloch's classes for `C = 2` are zero**: `2 {ρ, f_a}` is a combination of symbols with a
constant entry, by the Steinberg relation. -/
theorem blochClass_two_eq_zero [Fintype (AddSubgroup.torsionBy W.Point ((2 : ℕ) : ℤ))]
    (a : AddSubgroup.torsionBy W.Point ((2 : ℕ) : ℤ)) : W.blochClass 2 a = 0 := by
  have htor (b : AddSubgroup.torsionBy W.Point ((2 : ℕ) : ℤ)) : (2 : ℤ) • (b : W.Point) = 0 :=
    (ofNat_zsmul _ 2).trans (AddSubgroup.torsionBy.nsmul_iff.1 b.property)
  refine W.blochClass_eq_zero_of_mem_constantEntrySymbols ?_
  by_cases h : ∃ z : W.FunctionFieldˣ, Divisor.principal W.isFunctionField z =
      ∑ a : AddSubgroup.torsionBy W.Point ((2 : ℕ) : ℤ),
        (WeilDivisor.ofPoint (Place.infinity W) -
          WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace a).val)
  swap
  · rw [blochRho_eq_one h]
    simpa using toK2_single_map_algebraMap_left_mem_constantEntrySymbols (1 : Fˣ) _ 2
  obtain ⟨z, hz⟩ := h
  -- `ρ²` and `∏ f_b` have opposite divisors, so their product is a constant
  have hdiv : Divisor.principal W.isFunctionField
      (W.blochRho 2 * W.blochRho 2 *
        ∏ b : AddSubgroup.torsionBy W.Point ((2 : ℕ) : ℤ), W.torsionFunction 2 b) =
        Divisor.principal W.isFunctionField 1 := by
    have hprod : Divisor.principal W.isFunctionField
        (∏ b : AddSubgroup.torsionBy W.Point ((2 : ℕ) : ℤ), W.torsionFunction 2 b) =
        ∑ b : AddSubgroup.torsionBy W.Point ((2 : ℕ) : ℤ),
          Divisor.principal W.isFunctionField (W.torsionFunction 2 b) := by
      simp only [← Divisor.principalHom_ofMul, ofMul_prod, map_sum]
    rw [Divisor.principal_mul, Divisor.principal_mul, hprod,
      principal_blochRho_of_principal_eq hz, Divisor.principal_one, ← two_zsmul, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [principal_torsionFunction (htor b), ← smul_add, sub_add_sub_cancel, sub_self, smul_zero]
  obtain ⟨c, hc⟩ := Divisor.exists_units_algebraMap_mul_of_principal_eq W.isFunctionField
    W.isIntegrallyClosedIn_functionField hdiv
  have hconst :=
    toK2_single_map_algebraMap_left_mem_constantEntrySymbols c (W.torsionFunction 2 a) 1
  rw [(Units.ext (by simpa using hc.symm) : Units.map (algebraMap F W.FunctionField :
      F →* W.FunctionField) c = W.blochRho 2 * W.blochRho 2 *
        ∏ b : AddSubgroup.torsionBy W.Point ((2 : ℕ) : ℤ), W.torsionFunction 2 b),
    toK2_single_mul_left, toK2_single_mul_left] at hconst
  have hprod : toK2 (Finsupp.single (∏ b : AddSubgroup.torsionBy W.Point ((2 : ℕ) : ℤ),
      W.torsionFunction 2 b, W.torsionFunction 2 a) 1) ∈
        constantEntrySymbols F W.FunctionField := by
    refine Finset.prod_induction _ (fun u ↦ toK2 (Finsupp.single (u, W.torsionFunction 2 a) 1) ∈
      constantEntrySymbols F W.FunctionField) (fun u v hu hv ↦ ?_) ?_ fun b _ ↦
        W.toK2_single_torsionFunction_two_mem_constantEntrySymbols b a 1
    · rw [toK2_single_mul_left]
      exact add_mem hu hv
    · simpa using toK2_single_map_algebraMap_left_mem_constantEntrySymbols (1 : Fˣ) _ 1
  rw [← Finsupp.smul_single_one, map_zsmul]
  simpa [two_zsmul] using (add_mem_cancel_right hprod).1 hconst

end WeierstrassCurve.Affine
