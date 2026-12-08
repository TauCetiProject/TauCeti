/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.OqSL2.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Algebra.Algebra.Basic
import Mathlib.Tactic.Module

/-!
# The ordered monomial basis of `O_q(SL₂)`

For a nonzero parameter `q`, the quantum coordinate algebra `OqSL2 q` has the ordered monomials

`a ^ n * b ^ j * c ^ k`  (`n, j, k ≥ 0`)  and  `d ^ n * b ^ j * c ^ k`  (`n ≥ 1`, `j, k ≥ 0`)

as a basis over `ℂ`. They are indexed together by `(n, j, k) : ℤ × ℕ × ℕ`, a nonnegative `n` giving
a power of `a` and a negative `n` a power of `d`; this is `TauCeti.OqSL2.monomial`. For real
nonzero `q`, where `b = -q c*` and `d = a*` in the star structure of `SU_q(2)`, these are, up to
the nonzero factor `(-q) ^ j`, the monomials `a ^ n (c*) ^ j c ^ k` and `(a*) ^ n (c*) ^ j c ^ k`.

The proof builds the left regular representation of `OqSL2 q` on the free vector space over the
index set. Left multiplication by a generator sends a monomial to a combination of at most two
monomials (`TauCeti.OqSL2.a_mul_monomial_natCast` and its companions): `b` and `c` only rescale,
while `a` and `d` lower the power of the other, producing an extra term from the quantum
determinant `a d = 1 + q b c`, `d a = 1 + q⁻¹ b c`. These formulas define four operators on the
free vector space that satisfy the defining relations of `OqSL2 q`, so the universal property of
the presentation gives an action. Evaluating that action at the basis vector of the unit monomial
is inverse to the map sending each basis vector to its monomial.

At `q = 0` the relations force `b = c = 0` and `a d = d a = 1`, so the monomials are not linearly
independent and the hypothesis `q ≠ 0` cannot be dropped.

## Main definitions

* `TauCeti.OqSL2.monomial`: the ordered monomial with a given index.
* `TauCeti.OqSL2.monomialBasis`: the ordered monomials, as a basis of `OqSL2 q`.

## Main results

* `TauCeti.OqSL2.a_mul_monomial_natCast`, `a_mul_monomial_neg_succ`, `b_mul_monomial`,
  `c_mul_monomial`, `d_mul_monomial_neg`, `d_mul_monomial_natCast_succ`: left multiplication by
  the generators in the monomial basis.
* `TauCeti.OqSL2.linearIndependent_monomial` and `TauCeti.OqSL2.span_range_monomial`.

## References

* A. Klimyk and K. Schmüdgen, *Quantum Groups and Their Representations*, Springer, 1997,
  Section 4.1, for the monomial basis of `O_q(SL(2))`.
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Chapter IV, for the monomial
  bases of the quantum matrix algebra and of `SL_q(2)`.
-/

public section

namespace TauCeti.OqSL2

variable {q : ℂ}

/-- The ordered monomial of `OqSL2 q` with index `(n, j, k)`: `a ^ n * b ^ j * c ^ k` when
`n ≥ 0`, and `d ^ (-n) * b ^ j * c ^ k` when `n < 0`. -/
def monomial (q : ℂ) (x : ℤ × ℕ × ℕ) : OqSL2 q :=
  a q ^ x.1.toNat * d q ^ (-x.1).toNat * b q ^ x.2.1 * c q ^ x.2.2

/-- The ordered monomial `a ^ n⁺ * d ^ n⁻ * b ^ j * c ^ k`, where at most one of the exponents
`n⁺ = max n 0` and `n⁻ = max (-n) 0` is nonzero. -/
theorem monomial_def (x : ℤ × ℕ × ℕ) :
    monomial q x = a q ^ x.1.toNat * d q ^ (-x.1).toNat * b q ^ x.2.1 * c q ^ x.2.2 := (rfl)

/-- The ordered monomial with a nonnegative first index is `a ^ n * b ^ j * c ^ k`. -/
@[simp]
theorem monomial_natCast (n j k : ℕ) :
    monomial q (n, j, k) = a q ^ n * b q ^ j * c q ^ k := by
  simp [monomial_def]

/-- The ordered monomial with a nonpositive first index is `d ^ n * b ^ j * c ^ k`. -/
@[simp]
theorem monomial_neg_natCast (n j k : ℕ) :
    monomial q (-n, j, k) = d q ^ n * b q ^ j * c q ^ k := by
  simp [monomial_def]

/-- The ordered monomial with index zero is `1`. -/
@[simp]
theorem monomial_zero : monomial q 0 = 1 := by
  simp [monomial_def]

/-! ### Moving a generator past powers of another -/

private theorem c_mul_b_pow (j : ℕ) : c q * b q ^ j = b q ^ j * c q :=
  ((show Commute (c q) (b q) from b_mul_c.symm).pow_right j).eq

private theorem b_mul_d_pow (n : ℕ) : b q * d q ^ n = q ^ n • (d q ^ n * b q) :=
  mul_pow_of_mul_eq_smul_mul b_mul_d n

private theorem c_mul_d_pow (n : ℕ) : c q * d q ^ n = q ^ n • (d q ^ n * c q) :=
  mul_pow_of_mul_eq_smul_mul c_mul_d n

private theorem b_mul_a_pow (hq : q ≠ 0) (n : ℕ) : b q * a q ^ n = q⁻¹ ^ n • (a q ^ n * b q) := by
  refine mul_pow_of_mul_eq_smul_mul ?_ n
  rw [a_mul_b, smul_smul, inv_mul_cancel₀ hq, one_smul]

private theorem c_mul_a_pow (hq : q ≠ 0) (n : ℕ) : c q * a q ^ n = q⁻¹ ^ n • (a q ^ n * c q) := by
  refine mul_pow_of_mul_eq_smul_mul ?_ n
  rw [a_mul_c, smul_smul, inv_mul_cancel₀ hq, one_smul]

/-- The product `b c` moves past a power of `d` with the factor `q ^ (2 n)`. -/
private theorem b_mul_c_mul_d_pow (n : ℕ) :
    b q * c q * d q ^ n = q ^ (2 * n) • (d q ^ n * (b q * c q)) := by
  rw [mul_assoc, c_mul_d_pow, mul_smul_comm, ← mul_assoc, b_mul_d_pow, smul_mul_assoc, smul_smul,
    mul_assoc, ← pow_add, two_mul]

/-- The product `b c` moves past a power of `a` with the factor `q⁻¹ ^ (2 n)`. -/
private theorem b_mul_c_mul_a_pow (hq : q ≠ 0) (n : ℕ) :
    b q * c q * a q ^ n = q⁻¹ ^ (2 * n) • (a q ^ n * (b q * c q)) := by
  rw [mul_assoc, c_mul_a_pow hq, mul_smul_comm, ← mul_assoc, b_mul_a_pow hq, smul_mul_assoc,
    smul_smul, mul_assoc, ← pow_add, two_mul]

/-- Multiplying `b ^ j * c ^ k` on the left by `b c` gives `b ^ (j + 1) * c ^ (k + 1)`. -/
private theorem b_mul_c_mul_b_pow_mul_c_pow (j k : ℕ) :
    b q * (c q * (b q ^ j * c q ^ k)) = b q ^ (j + 1) * c q ^ (k + 1) := by
  rw [← mul_assoc (c q), c_mul_b_pow, mul_assoc, ← mul_assoc, ← pow_succ', ← pow_succ']

/-! ### Left multiplication by the generators -/

/-- Left multiplication by `a` raises the power of `a` in a monomial without `d`. -/
theorem a_mul_monomial_natCast (n j k : ℕ) :
    a q * monomial q (n, j, k) = monomial q ((n + 1 : ℕ), j, k) := by
  simp only [monomial_natCast, ← mul_assoc, ← pow_succ']

/-- Left multiplication by `a` lowers the power of `d` in a monomial, with the correction term
`q ^ (2 n + 1) b c` coming from `a d = 1 + q b c`. -/
theorem a_mul_monomial_neg_succ (n j k : ℕ) :
    a q * monomial q (-(n + 1 : ℕ), j, k) =
      monomial q (-n, j, k) + q ^ (2 * n + 1) • monomial q (-n, j + 1, k + 1) := by
  have h : a q * d q ^ (n + 1) = d q ^ n + q ^ (2 * n + 1) • (d q ^ n * (b q * c q)) := by
    rw [pow_succ', ← mul_assoc, a_mul_d, add_mul, one_mul, smul_mul_assoc, b_mul_c_mul_d_pow,
      smul_smul, ← pow_succ']
  simp only [monomial_neg_natCast]
  rw [← mul_assoc, ← mul_assoc, h]
  simp only [add_mul, smul_mul_assoc, mul_assoc, b_mul_c_mul_b_pow_mul_c_pow]

/-- Left multiplication by `d` raises the power of `d` in a monomial without `a`. -/
theorem d_mul_monomial_neg (n j k : ℕ) :
    d q * monomial q (-n, j, k) = monomial q (-(n + 1 : ℕ), j, k) := by
  simp only [monomial_neg_natCast, ← mul_assoc, ← pow_succ']

/-- Left multiplication by `d` lowers the power of `a` in a monomial, with the correction term
`q⁻¹ ^ (2 n + 1) b c` coming from `d a = 1 + q⁻¹ b c`. -/
theorem d_mul_monomial_natCast_succ (hq : q ≠ 0) (n j k : ℕ) :
    d q * monomial q ((n + 1 : ℕ), j, k) =
      monomial q (n, j, k) + q⁻¹ ^ (2 * n + 1) • monomial q (n, j + 1, k + 1) := by
  have h : d q * a q ^ (n + 1) = a q ^ n + q⁻¹ ^ (2 * n + 1) • (a q ^ n * (b q * c q)) := by
    rw [pow_succ', ← mul_assoc, d_mul_a, add_mul, one_mul, smul_mul_assoc, b_mul_c_mul_a_pow hq,
      smul_smul, ← pow_succ']
  simp only [monomial_natCast]
  rw [← mul_assoc, ← mul_assoc, h]
  simp only [add_mul, smul_mul_assoc, mul_assoc, b_mul_c_mul_b_pow_mul_c_pow]

/-- Left multiplication by `b` raises the power of `b` in a monomial, with the factor
`q ^ (-n)`. -/
theorem b_mul_monomial (hq : q ≠ 0) (x : ℤ × ℕ × ℕ) :
    b q * monomial q x = q ^ (-x.1) • monomial q (x.1, x.2.1 + 1, x.2.2) := by
  obtain ⟨n, j, k⟩ := x
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simp only [monomial_natCast, ← mul_assoc, b_mul_a_pow hq, smul_mul_assoc, zpow_neg,
      zpow_natCast, inv_pow]
    rw [mul_assoc _ (b q), ← pow_succ']
  · simp only [monomial_neg_natCast, ← mul_assoc, b_mul_d_pow, smul_mul_assoc, neg_neg,
      zpow_natCast]
    rw [mul_assoc _ (b q), ← pow_succ']

/-- Left multiplication by `c` raises the power of `c` in a monomial, with the factor
`q ^ (-n)`. -/
theorem c_mul_monomial (hq : q ≠ 0) (x : ℤ × ℕ × ℕ) :
    c q * monomial q x = q ^ (-x.1) • monomial q (x.1, x.2.1, x.2.2 + 1) := by
  obtain ⟨n, j, k⟩ := x
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simp only [monomial_natCast, ← mul_assoc, c_mul_a_pow hq, smul_mul_assoc, zpow_neg,
      zpow_natCast, inv_pow]
    rw [mul_assoc _ (c q), c_mul_b_pow, ← mul_assoc, mul_assoc _ (c q), ← pow_succ']
  · simp only [monomial_neg_natCast, ← mul_assoc, c_mul_d_pow, smul_mul_assoc, neg_neg,
      zpow_natCast]
    rw [mul_assoc _ (c q), c_mul_b_pow, ← mul_assoc, mul_assoc _ (c q), ← pow_succ']

/-! ### The regular representation on the free vector space of indices -/

/-- The coefficient of the correction term in the action of `a` on the basis vector with
first index `n`: `q ^ (-(2 n + 1))` when `n < 0`, and zero otherwise. -/
private noncomputable def aCoeff (q : ℂ) (n : ℤ) : ℂ := if n < 0 then q ^ (-(2 * n + 1)) else 0

/-- The coefficient of the correction term in the action of `d` on the basis vector with
first index `n`: `q ^ (1 - 2 n)` when `n > 0`, and zero otherwise. -/
private noncomputable def dCoeff (q : ℂ) (n : ℤ) : ℂ := if 0 < n then q ^ (1 - 2 * n) else 0

/-- The operator of left multiplication by `a` on the free vector space of indices. -/
private noncomputable def opA (q : ℂ) : Module.End ℂ (ℤ × ℕ × ℕ →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun x =>
    Finsupp.single (x.1 + 1, x.2.1, x.2.2) 1 +
      aCoeff q x.1 • Finsupp.single (x.1 + 1, x.2.1 + 1, x.2.2 + 1) 1

/-- The operator of left multiplication by `b` on the free vector space of indices. -/
private noncomputable def opB (q : ℂ) : Module.End ℂ (ℤ × ℕ × ℕ →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun x => q ^ (-x.1) • Finsupp.single (x.1, x.2.1 + 1, x.2.2) 1

/-- The operator of left multiplication by `c` on the free vector space of indices. -/
private noncomputable def opC (q : ℂ) : Module.End ℂ (ℤ × ℕ × ℕ →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun x => q ^ (-x.1) • Finsupp.single (x.1, x.2.1, x.2.2 + 1) 1

/-- The operator of left multiplication by `d` on the free vector space of indices. -/
private noncomputable def opD (q : ℂ) : Module.End ℂ (ℤ × ℕ × ℕ →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun x =>
    Finsupp.single (x.1 - 1, x.2.1, x.2.2) 1 +
      dCoeff q x.1 • Finsupp.single (x.1 - 1, x.2.1 + 1, x.2.2 + 1) 1

private theorem opA_single (n : ℤ) (j k : ℕ) :
    opA q (Finsupp.single (n, j, k) 1) =
      Finsupp.single (n + 1, j, k) 1 + aCoeff q n • Finsupp.single (n + 1, j + 1, k + 1) 1 := by
  simp [opA]

private theorem opB_single (n : ℤ) (j k : ℕ) :
    opB q (Finsupp.single (n, j, k) 1) = q ^ (-n) • Finsupp.single (n, j + 1, k) 1 := by
  simp [opB]

private theorem opC_single (n : ℤ) (j k : ℕ) :
    opC q (Finsupp.single (n, j, k) 1) = q ^ (-n) • Finsupp.single (n, j, k + 1) 1 := by
  simp [opC]

private theorem opD_single (n : ℤ) (j k : ℕ) :
    opD q (Finsupp.single (n, j, k) 1) =
      Finsupp.single (n - 1, j, k) 1 + dCoeff q n • Finsupp.single (n - 1, j + 1, k + 1) 1 := by
  simp [opD]

/-- Two operators on the free vector space of indices agree once they agree on every basis
vector. -/
private theorem end_ext {f g : Module.End ℂ (ℤ × ℕ × ℕ →₀ ℂ)}
    (h : ∀ (n : ℤ) (j k : ℕ), f (Finsupp.single (n, j, k) 1) = g (Finsupp.single (n, j, k) 1)) :
    f = g :=
  Finsupp.lhom_ext fun ⟨n, j, k⟩ r => by
    rw [← Finsupp.smul_single_one, map_smul, map_smul, h]

/-- Moving the first index by one multiplies the weight `q ^ (-n)` by `q`. -/
private theorem zpow_neg_sub_one (hq : q ≠ 0) (n : ℤ) : q ^ (-(n - 1)) = q * q ^ (-n) := by
  rw [show -(n - 1) = 1 + -n by ring, zpow_add₀ hq, zpow_one]

private theorem zpow_neg_add_one (hq : q ≠ 0) (n : ℤ) : q ^ (-n) = q * q ^ (-(n + 1)) := by
  rw [← zpow_neg_sub_one hq, add_sub_cancel_right]

/-- The two correction coefficients met by `a d` sum to `q ^ (1 - 2 n)`. -/
private theorem aCoeff_sub_one_add_dCoeff (hq : q ≠ 0) (n : ℤ) :
    aCoeff q (n - 1) + dCoeff q n = q * q ^ (-n) * q ^ (-n) := by
  rw [← zpow_one_add₀ hq, ← zpow_add₀ hq]
  unfold aCoeff dCoeff
  split_ifs with h₁ h₂ h₂ <;> first | omega | (simp only [add_zero, zero_add]; congr 1; ring)

private theorem dCoeff_mul_aCoeff_sub_one (n : ℤ) : dCoeff q n * aCoeff q (n - 1) = 0 := by
  unfold aCoeff dCoeff
  split_ifs <;> first | omega | simp

/-- The two correction coefficients met by `d a` sum to `q ^ (-(2 n + 1))`. -/
private theorem dCoeff_add_one_add_aCoeff (hq : q ≠ 0) (n : ℤ) :
    dCoeff q (n + 1) + aCoeff q n = q⁻¹ * q ^ (-n) * q ^ (-n) := by
  rw [← zpow_neg_one, ← zpow_add₀ hq, ← zpow_add₀ hq]
  unfold aCoeff dCoeff
  split_ifs with h₁ h₂ h₂ <;> first | omega | (simp only [add_zero, zero_add]; congr 1; ring)

private theorem aCoeff_mul_dCoeff_add_one (n : ℤ) : aCoeff q n * dCoeff q (n + 1) = 0 := by
  unfold aCoeff dCoeff
  split_ifs <;> first | omega | simp

private theorem opA_mul_opD (hq : q ≠ 0) : opA q * opD q = 1 + q • (opB q * opC q) := by
  refine end_ext fun n j k => ?_
  simp only [mul_apply_eq_comp, opD_single, map_add, map_smul, opA_single, opC_single,
    opB_single, sub_add_cancel, LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply,
    smul_add, smul_smul]
  rw [add_assoc, ← add_assoc (aCoeff q (n - 1) • _), ← add_smul, aCoeff_sub_one_add_dCoeff hq,
    dCoeff_mul_aCoeff_sub_one, zero_smul, add_zero, mul_assoc]

private theorem opD_mul_opA (hq : q ≠ 0) : opD q * opA q = 1 + q⁻¹ • (opB q * opC q) := by
  refine end_ext fun n j k => ?_
  simp only [mul_apply_eq_comp, opA_single, map_add, map_smul, opD_single, opC_single,
    opB_single, add_sub_cancel_right, LinearMap.add_apply, one_apply_eq_self,
    LinearMap.smul_apply, smul_add, smul_smul]
  rw [add_assoc, ← add_assoc (dCoeff q (n + 1) • _), ← add_smul, dCoeff_add_one_add_aCoeff hq,
    aCoeff_mul_dCoeff_add_one, zero_smul, add_zero, mul_assoc]

/-- The four operators satisfy the defining relations of `OqSL2 q`. -/
private noncomputable def regularTuple (hq : q ≠ 0) :
    GeneratorTuple q (Module.End ℂ (ℤ × ℕ × ℕ →₀ ℂ)) where
  a := opA q
  b := opB q
  c := opC q
  d := opD q
  a_mul_b := end_ext fun n j k => by
    simp only [mul_apply_eq_comp, opA_single, opB_single, map_add, map_smul, LinearMap.smul_apply,
      smul_add, smul_smul]
    rw [zpow_neg_add_one hq n]
    module
  a_mul_c := end_ext fun n j k => by
    simp only [mul_apply_eq_comp, opA_single, opC_single, map_add, map_smul, LinearMap.smul_apply,
      smul_add, smul_smul]
    rw [zpow_neg_add_one hq n]
    module
  b_mul_d := end_ext fun n j k => by
    simp only [mul_apply_eq_comp, opD_single, opB_single, map_add, map_smul, LinearMap.smul_apply,
      smul_add, smul_smul]
    rw [zpow_neg_sub_one hq n]
    module
  c_mul_d := end_ext fun n j k => by
    simp only [mul_apply_eq_comp, opD_single, opC_single, map_add, map_smul, LinearMap.smul_apply,
      smul_add, smul_smul]
    rw [zpow_neg_sub_one hq n]
    module
  b_mul_c := end_ext fun n j k => by
    simp only [mul_apply_eq_comp, opB_single, opC_single, map_smul, smul_smul]
  a_mul_d_sub_d_mul_a := by
    rw [opA_mul_opD hq, opD_mul_opA hq]
    module
  a_mul_d_sub_b_mul_c := by
    rw [opA_mul_opD hq]
    abel

/-- The left regular action of `OqSL2 q` on the free vector space of monomial indices. -/
private noncomputable def regularRep (hq : q ≠ 0) :
    OqSL2 q →ₐ[ℂ] Module.End ℂ (ℤ × ℕ × ℕ →₀ ℂ) :=
  lift (regularTuple hq)

/-- The linear map sending each basis vector to its monomial. -/
private noncomputable def toAlg (q : ℂ) : (ℤ × ℕ × ℕ →₀ ℂ) →ₗ[ℂ] OqSL2 q :=
  Finsupp.linearCombination ℂ (monomial q)

/-- Left multiplication by `a` on a monomial, in the uniform form of the operator `opA`. -/
private theorem a_mul_monomial (n : ℤ) (j k : ℕ) :
    a q * monomial q (n, j, k) =
      monomial q (n + 1, j, k) + aCoeff q n • monomial q (n + 1, j + 1, k + 1) := by
  rcases le_or_gt 0 n with h | h
  · lift n to ℕ using h
    rw [a_mul_monomial_natCast, show aCoeff q n = 0 by simp [aCoeff], zero_smul, add_zero,
      Nat.cast_succ]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
    rw [a_mul_monomial_neg_succ, show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring]
    simp only [aCoeff, h, ↓reduceIte]
    rw [show -(2 * -((m + 1 : ℕ) : ℤ) + 1) = ((2 * m + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]

/-- Left multiplication by `d` on a monomial, in the uniform form of the operator `opD`. -/
private theorem d_mul_monomial (hq : q ≠ 0) (n : ℤ) (j k : ℕ) :
    d q * monomial q (n, j, k) =
      monomial q (n - 1, j, k) + dCoeff q n • monomial q (n - 1, j + 1, k + 1) := by
  rcases le_or_gt n 0 with h | h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
    rw [d_mul_monomial_neg, show dCoeff q (-(m : ℤ)) = 0 by simp [dCoeff], zero_smul, add_zero,
      show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by push_cast; ring]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
    rw [d_mul_monomial_natCast_succ hq, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring]
    simp only [dCoeff, h, ↓reduceIte]
    rw [show 1 - 2 * ((m + 1 : ℕ) : ℤ) = -((2 * m + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, inv_pow]

/-- The map sending each basis vector to its monomial intertwines the regular action with left
multiplication. -/
private theorem toAlg_regularRep (hq : q ≠ 0) (x : OqSL2 q) (v : ℤ × ℕ × ℕ →₀ ℂ) :
    toAlg q (regularRep hq x v) = x * toAlg q v := by
  induction x using OqSL2.induction generalizing v with
  | algebraMap r => simp [regularRep, Algebra.smul_def]
  | generator g =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, mul_add, hv, hw]
    | single x r =>
      obtain ⟨n, j, k⟩ := x
      rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, mul_smul_comm]
      congr 1
      cases g
      · simp [regularRep, regularTuple, opA_single, toAlg, a_mul_monomial]
      · simp [regularRep, regularTuple, opB_single, toAlg, b_mul_monomial hq]
      · simp [regularRep, regularTuple, opC_single, toAlg, c_mul_monomial hq]
      · simp [regularRep, regularTuple, opD_single, toAlg, d_mul_monomial hq]
  | mul x y hx hy => rw [map_mul, mul_apply_eq_comp, hx, hy, mul_assoc]
  | add x y hx hy => rw [map_add, LinearMap.add_apply, map_add, hx, hy, add_mul]

/-- The regular action of a monomial sends the basis vector of the unit monomial to the basis
vector of that monomial. -/
private theorem regularRep_monomial (hq : q ≠ 0) (x : ℤ × ℕ × ℕ) :
    regularRep hq (monomial q x) (Finsupp.single 0 1) = Finsupp.single x 1 := by
  obtain ⟨n, j, k⟩ := x
  have hc (i : ℕ) : (opC q ^ i) (Finsupp.single (0, 0, 0) 1) = Finsupp.single (0, 0, i) 1 := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_apply_eq_comp, ih, opC_single, neg_zero, zpow_zero,
        one_smul]
  have hb (i : ℕ) : (opB q ^ i) (Finsupp.single (0, 0, k) 1) = Finsupp.single (0, i, k) 1 := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_apply_eq_comp, ih, opB_single, neg_zero, zpow_zero,
        one_smul]
  have hd (i : ℕ) :
      (opD q ^ i) (Finsupp.single (0, j, k) 1) = Finsupp.single (-(i : ℤ), j, k) 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, opD_single]
      simp [dCoeff, sub_eq_add_neg, add_comm]
  have ha (i : ℕ) :
      (opA q ^ i) (Finsupp.single (0, j, k) 1) = Finsupp.single ((i : ℤ), j, k) 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, opA_single]
      simp [aCoeff]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simp only [monomial_natCast, map_mul, map_pow, mul_apply_eq_comp, regularRep, lift_b,
      lift_c, lift_a, regularTuple]
    rw [Prod.zero_eq_mk, Prod.zero_eq_mk, hc, hb, ha]
  · simp only [monomial_neg_natCast, map_mul, map_pow, mul_apply_eq_comp, regularRep, lift_b,
      lift_c, lift_d, regularTuple]
    rw [Prod.zero_eq_mk, Prod.zero_eq_mk, hc, hb, hd]

/-- The linear equivalence between `OqSL2 q` and the free vector space of monomial indices that
sends each monomial to its basis vector. -/
private noncomputable def monomialEquiv (hq : q ≠ 0) : OqSL2 q ≃ₗ[ℂ] (ℤ × ℕ × ℕ →₀ ℂ) :=
  .ofLinearMap (LinearMap.applyₗ (Finsupp.single 0 1) ∘ₗ (regularRep hq).toLinearMap) (toAlg q)
    (Finsupp.lhom_ext fun x r => by simp [toAlg, regularRep_monomial hq])
    (LinearMap.ext fun x => by simpa [toAlg] using toAlg_regularRep hq x (Finsupp.single 0 1))

/-- The inverse of `monomialEquiv` sends each basis vector to its monomial. -/
private theorem monomialEquiv_symm_single (hq : q ≠ 0) (x : ℤ × ℕ × ℕ) :
    (monomialEquiv hq).symm (Finsupp.single x 1) = monomial q x := by
  simp [monomialEquiv, toAlg]

variable (q) [Fact (q ≠ 0)]

/-- The ordered monomials `a ^ n * b ^ j * c ^ k` (`n ≥ 0`) and `d ^ n * b ^ j * c ^ k` (`n ≥ 1`),
indexed by `ℤ × ℕ × ℕ` as in `TauCeti.OqSL2.monomial`, form a basis of `OqSL2 q` for `q ≠ 0`. -/
noncomputable def monomialBasis : Module.Basis (ℤ × ℕ × ℕ) ℂ (OqSL2 q) :=
  .ofRepr (monomialEquiv Fact.out)

/-- The basis vectors of `TauCeti.OqSL2.monomialBasis` are the ordered monomials. -/
@[simp]
theorem monomialBasis_apply (x : ℤ × ℕ × ℕ) : monomialBasis q x = monomial q x := by
  rw [monomialBasis, Module.Basis.coe_ofRepr]
  exact monomialEquiv_symm_single _ x

/-- The coordinates of an ordered monomial in `TauCeti.OqSL2.monomialBasis`. -/
@[simp]
theorem monomialBasis_repr_monomial (x : ℤ × ℕ × ℕ) :
    (monomialBasis q).repr (monomial q x) = Finsupp.single x 1 := by
  rw [← monomialBasis_apply, Module.Basis.repr_self]

/-- The ordered monomials of `OqSL2 q` are linearly independent for `q ≠ 0`. -/
theorem linearIndependent_monomial : LinearIndependent ℂ (monomial q) := by
  rw [← funext (monomialBasis_apply q)]
  exact (monomialBasis q).linearIndependent

/-- The ordered monomials span `OqSL2 q` for `q ≠ 0`. -/
theorem span_range_monomial : Submodule.span ℂ (Set.range (monomial q)) = ⊤ := by
  rw [← funext (monomialBasis_apply q)]
  exact (monomialBasis q).span_eq

end TauCeti.OqSL2
