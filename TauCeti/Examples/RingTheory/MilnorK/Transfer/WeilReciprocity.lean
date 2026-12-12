/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.RingTheory.MilnorK.Transfer.WeilReciprocity

/-!
# Checks for Weil reciprocity on the projective line

Weil reciprocity on the projective line, `Σ_v N_v ∂_v(y) = 0` over the places `v` of `F(t) / F`
(`TauCeti.MilnorK.finsum_ratFuncTransferResidue`), is checked here as follows.

* For `a ∈ Fˣ` and `b ∈ F`, the class `{a, t - b}` of `K_2ᴹ(F(t))` has term `{a}` at the place of
  `t - b`, term `-{a} = {a⁻¹}` at infinity, and term zero at every other place. The roadmap's
  normalisation of the residue is used here; the normalisation of Weibel's *K-book* inverts both
  terms.
* The place at infinity is needed: over `ℚ` the terms of `{2, t}` at the finite places add up to
  `{2}`, which is not zero; the term `-{2}` at infinity cancels them.
* For a class `{f}` of degree one, whose residues are the orders of `f` in `K_0ᴹ = ℤ` and on which
  `N_π` is multiplication by `deg π`, the formula says that the principal divisor of `f` on the
  projective line has degree zero, `Σ_v deg(v) ord_v(f) = 0`. This is the case `F(t)` of the
  product formula `TauCeti.Divisor.degree_principal` for function fields.
-/

public section

open Polynomial TauCeti.Place

namespace TauCeti.MilnorK.WeilReciprocityChecks

variable {F : Type*} [Field F]

/-! ### The class `{a, t - b}` -/

/-- The class `{a, t - b}` of `K_2ᴹ(F(t))`, for `a ∈ Fˣ` and `b ∈ F`, written `{a} {t - b}`. -/
noncomputable def constSymbol (a : Fˣ) (b : F) : degree (RatFunc F) (1 + 1) :=
  ⟨map RatFunc.C (ofUnit a) * ofUnit (RatFunc.polyUnit (X - C b) (X_sub_C_ne_zero b)),
    SetLike.mul_mem_graded (map_mem_degree _ (ofUnit_mem_degree_one a)) (ofUnit_mem_degree_one _)⟩

/-- The class `{a, t - b}` is `{a} {t - b}`. -/
theorem coe_constSymbol (a : Fˣ) (b : F) :
    (constSymbol a b : MilnorK (RatFunc F)) =
      map RatFunc.C (ofUnit a) * ofUnit (RatFunc.polyUnit (X - C b) (X_sub_C_ne_zero b)) :=
  (rfl)

/-- `t - b` as a monic irreducible polynomial. -/
noncomputable def linear (b : F) : {π : F[X] // π.Monic ∧ Irreducible π} :=
  ⟨X - C b, monic_X_sub_C b, irreducible_X_sub_C b⟩

/-- **The term at `t - b`**: `N_{t-b} ∂_{t-b}{a, t - b} = {a}`. -/
theorem ratFuncTransferResidue_linear_constSymbol (a : Fˣ) (b : F) :
    (ratFuncTransferResidue F 1 (adicOfIrreducible (linear b).property.2) (constSymbol a b) :
      MilnorK F) = ofUnit a := by
  -- The residue at `t - b` is the image of `{a}`, on which `N_{t-b}` is multiplication by `1`.
  have h : ratFuncTotalResidue F 1 (constSymbol a b) (linear b) =
      degreeMap (algebraMap F _) 1 ⟨ofUnit a, ofUnit_mem_degree_one a⟩ :=
    Subtype.ext (by
      rw [coe_ratFuncTotalResidue_apply, coe_degreeMap]
      exact ratFuncResidue_map_C_mul_ofUnit_self (linear b) (ofUnit a))
  rw [ratFuncTransferResidue_adicOfIrreducible, h, ratFuncPlaceTransfer_degreeMap_algebraMap]
  simp [linear]

/-- **The term at infinity**: `∂_∞{a, t - b} = -{a}`, that is `{a⁻¹}`. -/
theorem ratFuncTransferResidue_infty_constSymbol (a : Fˣ) (b : F) :
    (ratFuncTransferResidue F 1 (infty F) (constSymbol a b) : MilnorK F) = -ofUnit a := by
  rw [ratFuncTransferResidue_infty, coe_degreeRatFuncInftyResidue_apply, coe_constSymbol,
    ratFuncInftyResidue_map_C_mul, ratFuncInftyResidue_ofUnit, RatFunc.coe_polyUnit,
    RatFunc.intDegree_polynomial, natDegree_X_sub_C]
  simp

/-- **The other terms vanish**: at every place other than `t - b` and infinity, the term of
`{a, t - b}` is zero. -/
theorem ratFuncTransferResidue_constSymbol_eq_zero (a : Fˣ) (b : F) {v : Place F (RatFunc F)}
    (hv : v ≠ infty F) (hb : v ≠ adicOfIrreducible (linear b).property.2) :
    ratFuncTransferResidue F 1 v (constSymbol a b) = 0 := by
  obtain ⟨_ | p, rfl⟩ := (ratFuncEquivMonicIrreducible F).surjective v
  · exact absurd (ratFuncEquivMonicIrreducible_none F) hv
  · have hp : p ≠ linear b := by
      rintro rfl
      exact hb (ratFuncEquivMonicIrreducible_some F _)
    have h : ratFuncTotalResidue F 1 (constSymbol a b) p = 0 :=
      Subtype.ext (by
        rw [coe_ratFuncTotalResidue_apply, ZeroMemClass.coe_zero]
        exact ratFuncResidue_map_C_mul_ofUnit_of_ne hp (ofUnit a))
    rw [ratFuncEquivMonicIrreducible_some, ratFuncTransferResidue_adicOfIrreducible, h, map_zero]

/-! ### The place at infinity is needed -/

/-- **The place at infinity is needed**: over `ℚ` the terms of `{2, t}` at the finite places add
up to `{2}`; the term `-{2}` at infinity cancels them. -/
theorem finsum_ratFuncPlaceTransfer_constSymbol_two_zero :
    ∑ᶠ π : {π : ℚ[X] // π.Monic ∧ Irreducible π}, (ratFuncPlaceTransfer ℚ 1 π
      (ratFuncTotalResidue ℚ 1 (constSymbol (Units.mk0 2 two_ne_zero) 0) π) : MilnorK ℚ) =
      ofUnit (Units.mk0 2 two_ne_zero) := by
  rw [← neg_ratFuncInftyResidue_eq_finsum, ← coe_degreeRatFuncInftyResidue_apply,
    ← ratFuncTransferResidue_infty, ratFuncTransferResidue_infty_constSymbol, neg_neg]

/-- The class `{2}` of `K_1ᴹ(ℚ)` is not zero, so the terms of `{2, t}` at the finite places do not
add up to zero on their own. -/
theorem ofUnit_two_ne_zero : ofUnit (Units.mk0 (2 : ℚ) two_ne_zero) ≠ 0 := by
  rw [← ofUnit_one]
  exact fun h ↦ absurd (congrArg Units.val (ofUnit_injective h)) (by norm_num)

/-! ### Degree one: principal divisors have degree zero -/

/-- For a class `{f}` of degree one, the term at a place `v` is `deg(v) ord_v(f)` in
`K_0ᴹ(F) = ℤ`. -/
theorem ratFuncTransferResidue_zero_ofUnit (f : (RatFunc F)ˣ) (v : Place F (RatFunc F)) :
    ratFuncTransferResidue F 0 v ⟨ofUnit f, ofUnit_mem_degree_one f⟩ =
      degreeZeroEquiv ((v.degree : ℤ) * v.ord (f : RatFunc F)) := by
  obtain ⟨_ | π, rfl⟩ := (ratFuncEquivMonicIrreducible F).surjective v
  · apply Subtype.ext
    simp [ratFuncInftyResidue_ofUnit, ord_infty, degree_infty, coe_degreeZeroEquiv]
  · -- The residue at `π` is the order of `f`, on which `N_π` is multiplication by `deg π`.
    have h : ratFuncTotalResidue F 0 ⟨ofUnit f, ofUnit_mem_degree_one f⟩ π =
        degreeMap (algebraMap F _) 0 (degreeZeroEquiv ((adicOfIrreducible π.property.2).ord f)) :=
      Subtype.ext (by
        simp [coe_ratFuncTotalResidue_apply, ratFuncResidue_ofUnit, coe_degreeMap,
          coe_degreeZeroEquiv])
    rw [ratFuncEquivMonicIrreducible_some, ratFuncTransferResidue_adicOfIrreducible, h,
      ratFuncPlaceTransfer_degreeMap_algebraMap, degree_adicOfIrreducible, ← map_nsmul,
      nsmul_eq_mul]

/-- **Degree one**: Weil reciprocity for a class `{f}` says `Σ_v deg(v) ord_v(f) = 0`. -/
theorem finsum_degree_mul_ord (f : (RatFunc F)ˣ) :
    ∑ᶠ v : Place F (RatFunc F), (v.degree : ℤ) * v.ord (f : RatFunc F) = 0 := by
  have h := congrArg (degreeZeroEquiv (R := F)).symm
    (finsum_ratFuncTransferResidue (n := 0) ⟨ofUnit f, ofUnit_mem_degree_one f⟩)
  rw [map_zero, AddEquivClass.map_finsum] at h
  simpa [ratFuncTransferResidue_zero_ofUnit] using h

/-- The sum `Σ_v deg(v) ord_v(f)` is the degree of the principal divisor of `f`. -/
theorem finsum_degree_mul_ord_eq_degree_principal (f : (RatFunc F)ˣ) :
    ∑ᶠ v : Place F (RatFunc F), (v.degree : ℤ) * v.ord (f : RatFunc F) =
      Divisor.degree (Divisor.principal (IsFunctionField.ratFunc F) f) := by
  have hD (v : Place F (RatFunc F)) :
      Divisor.principal (IsFunctionField.ratFunc F) f v = v.ord (f : RatFunc F) := by
    rw [← AlgebraicGeometry.WeilDivisor.coeff_eq_apply, Divisor.coeff_principal]
  rw [Divisor.degree_apply, Finsupp.sum, finsum_eq_sum_of_support_subset
    (s := (Divisor.principal (IsFunctionField.ratFunc F) f).support) _ fun v hv ↦ ?_]
  · exact Finset.sum_congr rfl fun v _ ↦ by rw [hD, mul_comm]
  · rw [Finset.mem_coe, Finsupp.mem_support_iff, hD]
    exact right_ne_zero_of_mul hv

/-- **The product formula on the projective line**: the principal divisor of `f` has degree zero.
Here it follows from Weil reciprocity; `TauCeti.Divisor.degree_principal` proves it for every
function field. -/
theorem degree_principal_ratFunc (f : (RatFunc F)ˣ) :
    Divisor.degree (Divisor.principal (IsFunctionField.ratFunc F) f) = 0 := by
  rw [← finsum_degree_mul_ord_eq_degree_principal, finsum_degree_mul_ord]

end TauCeti.MilnorK.WeilReciprocityChecks
