/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExchangeRelations
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.End.OrderTwoThree

/-!
# Exchange relations for Popa–Zagier's explicit element

Popa–Zagier's explicit element satisfies the exchange relations: its right symmetrization by
`1 + S` is invariant under left multiplication by `U = T S`, and its right symmetrization by
`1 + U + U²` is invariant under left multiplication by `S`. The finite order projection
identities identify these fixed spaces with the ranges in the exchange relations.

The proof uses the integer weights of the explicit element, including the boundary fractions.
Its auxiliary weights are twelve times the coefficients of Popa–Zagier's `F` and `G`. Each of the
two lines of eq. (16) is an identity between the weights at a single matrix `(a b; c d)`, where
both sides are given by linear inequalities in `a`, `b`, `c`, `d` (`FirstExchange.factor` and
`SecondExchange.factor`). Adding the identities at `(a b; c d)` and at its negative gives the
coefficient of the class of `±(a b; c d)`, and the two invariances follow by reordering terms.

## References

* A. Popa and D. Zagier, *An elementary proof of the Eichler–Selberg trace formula*,
  J. Reine Angew. Math. **762** (2020), 105–122, arXiv:1711.00327, §4, Theorem 4(a),
  eqs. (15)–(16).
-/

public section

open MonoidAlgebra Representation ModularGroup
open scoped MatrixGroups RightActions

namespace TauCeti.TraceFormulaMatrixModule

open PopaZagier

/-- Twelve times the coefficient of the class of `±(a b; c d)` in the explicit element. -/
private def symWeight (a b c d : ℤ) :=
  weight !![a, b; c, d] + weight !![-a, -b; -c, -d]

namespace FirstExchange

/-- Twelve times the coefficient of `(a b; c d)` in the auxiliary element `F` of Popa–Zagier's
eq. (16). The two upper equalities overlap, so their common boundary has weight `4` rather than
`3`. -/
private def f0 (a b c d : ℤ) : ℤ :=
  if d ≤ b ∧ b < 0 ∧ 0 < c ∧ 0 ≤ a - d ∧ a - d ≤ c ∧ a - d ≤ -b then
    if a - d = c ∧ a - d = -b then 4
    else if a = d ∨ a - d = c ∨ a - d = -b then 6 else 12
  else 0

/-- The first line of eq. (16), in the form `T₂ + T₃ + T₄ = F + U F S + U² F + T₁ S`: both sides
have the same coefficient at `M = (a b; c d)`. On the right these are the coefficients of `F` at
`M`, `-U⁻¹ M S⁻¹` and `U M`, and that of `T₁` at `M S⁻¹`. -/
private theorem factor (a b c d : ℤ) :
    weight₂ a b c d + weight₃ a b c d + weight₄ a b c d =
      f0 a b c d + f0 d (-c) (d - b) (a - c) + f0 (a - c) (b - d) a b + weight₁ (-b) a (-d) c := by
  simp only [f0, weight₁, weight₂, weight₃, weight₄, chainWeight₃, chainWeight₄]
  grind

/-- The coefficient of the class of `±(a b; c d)` in `F`, times twelve. -/
private def f (a b c d : ℤ) := f0 a b c d + f0 (-a) (-b) (-c) (-d)

/-- The coefficient of the class of `±(a b; c d)` in `T₁`, times twelve. -/
private def t (a b c d : ℤ) := weight₁ a b c d + weight₁ (-a) (-b) (-c) (-d)

/-- `factor` summed over `±(a b; c d)` and solved for the explicit element. -/
private theorem sym_factor (a b c d : ℤ) :
    symWeight a b c d = -f a b c d - f (-d) c (b - d) (c - a) - f (c - a) (d - b) (-a) (-b) +
      t a b c d - t (-b) a (-d) c := by
  have h₁ := factor a b c d
  have h₂ := factor (-a) (-b) (-c) (-d)
  simp only [symWeight, weight, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, f, t]
  simp only [neg_neg, neg_sub, neg_sub_neg] at h₁ h₂ ⊢
  linear_combination -h₁ - h₂

/-- The coefficients of the right symmetrization by `1 + S` agree at `U⁻¹ M` and `M`, for
`M = (a b; c d)`: by `sym_factor` the terms from `T₁` cancel, and those from `F` are permuted. -/
private theorem weight_relation (a b c d : ℤ) :
    symWeight c d (c - a) (d - b) + symWeight (-d) c (b - d) (c - a) =
      symWeight a b c d + symWeight (-b) a (-d) c := by
  rw [sym_factor, sym_factor, sym_factor, sym_factor]
  simp only [f, t]
  ring_nf

end FirstExchange

namespace SecondExchange

/-- Twelve times the coefficient of `(a b; c d)` in the auxiliary element `G` of Popa–Zagier's
eq. (16). -/
private def g (a b c d : ℤ) : ℤ :=
  if a ≤ 0 ∧ b < 0 ∧ 0 < c ∧ 0 ≤ a - d ∧ a - d ≤ c ∧ a - d ≤ -b ∧ a ≤ -b - c then
    if (a - d = c ∧ c = -b) ∨ (a = d ∧ d = -b - c) then 3
    else if a = d ∨ a - d = c ∨ a - d = -b ∨ a = -b - c then 6 else 12
  else 0

/-- Twelve times the coefficient of `(a b; c d)` in the boundary correction
`B = 1/12 [a - d = c = -b; d ≤ 0 < a]` of eq. (16). -/
private def β (a b c d : ℤ) : ℤ :=
  if a - d = c ∧ c = -b ∧ d ≤ 0 ∧ 0 < a then 1 else 0

/-- The second line of eq. (16), in the form `T₃ + T₄ = G + S G U + B U - B`: both sides have the
same coefficient at `M = (a b; c d)`. On the right these are the coefficients of `G` at `M` and
`-S⁻¹ M U⁻¹`, and those of `B` at `M U⁻¹` and `M`. -/
private theorem factor (a b c d : ℤ) :
    weight₃ a b c d + weight₄ a b c d = g a b c d + g d (-c - d) (-b) (a + b) +
      β (-b) (a + b) (-d) (c + d) - β a b c d := by
  simp only [g, β, weight₃, weight₄, chainWeight₄]
  grind

/-- The coefficient of the class of `±(a b; c d)` in `G`, times twelve. -/
private def gg (a b c d : ℤ) := g a b c d + g (-a) (-b) (-c) (-d)

/-- Twelve times the coefficient of `(a b; c d)` in `T₁ + B`. -/
private def r0 (a b c d : ℤ) := weight₁ a b c d + β a b c d

/-- The coefficient of the class of `±(a b; c d)` in `T₁ + B`, times twelve. -/
private def rr (a b c d : ℤ) := r0 a b c d + r0 (-a) (-b) (-c) (-d)

/-- `factor` summed over `±(a b; c d)` and solved for the explicit element, with `T₂ = T₁ U`. -/
private theorem sym_factor (a b c d : ℤ) :
    symWeight a b c d = -gg a b c d - gg (-d) (c + d) b (-a - b) +
      rr a b c d - rr (-b) (a + b) (-d) (c + d) := by
  have h₁ := factor a b c d
  have h₂ := factor (-a) (-b) (-c) (-d)
  simp only [symWeight, weight, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, gg, rr, r0]
  rw [weight₂_eq_weight₁, weight₂_eq_weight₁]
  simp only [neg_neg, neg_add, sub_eq_add_neg] at h₁ h₂ ⊢
  linear_combination -h₁ - h₂

/-- The coefficients of the right symmetrization by `1 + U + U²` agree at `S⁻¹ M` and `M`, for
`M = (a b; c d)`: by `sym_factor` the terms from `T₁ + B` cancel, and those from `G` are
permuted. -/
private theorem weight_relation (a b c d : ℤ) :
    symWeight c d (-a) (-b) + symWeight (-d) (c + d) b (-a - b) +
        symWeight (-d - c) c (b + a) (-a) =
      symWeight a b c d + symWeight (-b) (a + b) (-d) (c + d) +
        symWeight (-b - a) a (-d - c) c := by
  rw [sym_factor, sym_factor, sym_factor, sym_factor, sym_factor, sym_factor]
  simp only [gg, rr]
  ring_nf

end SecondExchange

variable {k : Type*} [DivisionRing k] {n : ℤ}

local notation "ℳ" => TraceFormulaMatrixModule
local notation "ρL" => ofMulAction k SL(2, ℤ) (ℳ n)
local notation "ρR" => ofMulAction k PSL(2, ℤ)ᵐᵒᵖ (ℳ n)

private theorem popaZagierElement_one_add_S_fixed :
    ρL (T * S) ((1 + ρR (.op ↑S)) (popaZagierElement k n)) =
      (1 + ρR (.op ↑S)) (popaZagierElement k n) := by
  ext x
  induction x using TraceFormulaMatrixModule.induction with | h A => ?_
  simp only [LinearMap.add_apply, one_apply_eq_self, map_add, coeff_add,
    add_apply, coeff_ofMulAction]
  simp only [smul_mk, inv_op_smul_mk, coeff_popaZagierElement_mk,
    FixedDetMatrices.smul_coe, val_traceFormulaMatrixRight]
  rw [Matrix.eta_fin_two A.val]
  simpa [symWeight, add_div, neg_add_eq_sub, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, ModularGroup.coe_T, ModularGroup.coe_S,
    Matrix.adjugate_fin_two] using congrArg (fun z : ℤ ↦ (z : k) / 12)
      (FirstExchange.weight_relation (A.val 0 0) (A.val 0 1) (A.val 1 0) (A.val 1 1))

private theorem popaZagierElement_one_add_U_add_U_sq_fixed :
    ρL S ((1 + ρR (.op ((T : PSL(2, ℤ)) * S)) +
        ρR (.op ((T : PSL(2, ℤ)) * S)) ^ 2 : Module.End k k[ℳ n]) (popaZagierElement k n)) =
      (1 + ρR (.op ((T : PSL(2, ℤ)) * S)) +
        ρR (.op ((T : PSL(2, ℤ)) * S)) ^ 2 : Module.End k k[ℳ n]) (popaZagierElement k n) := by
  ext x
  induction x using TraceFormulaMatrixModule.induction with | h A => ?_
  simp only [LinearMap.add_apply, one_apply_eq_self, map_add, coeff_add,
    add_apply, sq, mul_apply_eq_comp, coeff_ofMulAction]
  simp only [← QuotientGroup.mk_mul, smul_mk, inv_op_smul_mk, coeff_popaZagierElement_mk,
    FixedDetMatrices.smul_coe, val_traceFormulaMatrixRight]
  rw [Matrix.eta_fin_two A.val]
  simpa [symWeight, add_div, sub_eq_add_neg, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, ModularGroup.coe_T, ModularGroup.coe_S,
    Matrix.adjugate_fin_two] using congrArg (fun z : ℤ ↦ (z : k) / 12)
      (SecondExchange.weight_relation (A.val 0 0) (A.val 0 1) (A.val 1 0) (A.val 1 1))

variable (k n) in
/-- **Popa–Zagier's explicit element satisfies the exchange relations**
(Theorem 4(a) of their paper). This holds over every coefficient division ring; when `12 = 0`,
the element defined by the totalized inverse is zero. -/
theorem exchangeRelations_popaZagierElement :
    ExchangeRelations k n (popaZagierElement k n) := by
  by_cases h12 : (12 : k) = 0
  · rw [popaZagierElement_eq_inv_smul_ofWeight, h12, inv_zero, zero_smul]
    constructor <;> simp
  · have h2 : (2 : k) ≠ 0 := by
      intro h2
      apply h12
      calc
        (12 : k) = 6 * 2 := by norm_num
        _ = 0 := by rw [h2, mul_zero]
    have h3 : (3 : k) ≠ 0 := by
      intro h3
      apply h12
      calc
        (12 : k) = 4 * 3 := by norm_num
        _ = 0 := by rw [h3, mul_zero]
    let : Invertible (2 : k) := invertibleOfNonzero h2
    let : Invertible (3 : k) := invertibleOfNonzero h3
    constructor
    · rw [End.range_one_add_add_sq_eq_ker_one_sub (by simp)]
      exact LinearMap.mem_ker.mpr (by
        simpa [sub_eq_zero] using
          (popaZagierElement_one_add_S_fixed (k := k) (n := n)).symm)
    · rw [End.range_one_add_eq_ker_one_sub (by simp)]
      exact LinearMap.mem_ker.mpr (by
        simpa [sub_eq_zero] using
          (popaZagierElement_one_add_U_add_U_sq_fixed (k := k) (n := n)).symm)

end TauCeti.TraceFormulaMatrixModule
