/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Vertex.Module.Ordinary.Virasoro
public import TauCeti.RingTheory.Binomial
import Mathlib.Tactic.LinearCombination

/-!
# Finite comultiplication of the mode L(1)

The conformal-state commutator gives a finite formula for powers of L(1) acting on a
mode product in a weak module. The state index counts applications of L(1) to the
homogeneous state, and the module index counts applications to the module vector.

This adapts the L(1) calculation in Fedor K. Popov and Leonardo Rastelli's Lean_VOA,
revision 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1, in ContragredientFHLComul.lean
and ContragredientClose.lean. See the paper proof in their book (with Claude), p. 601.
The mode with index s is the Laurent coefficient of z to the power −s−1.

Source work aided by Muse Spark and Codex.
-/

public section

open scoped VertexOperator

namespace TauCeti.Contragredient

/-- The integer coefficient of the state term with a applications of L(1)
in the b-fold commutator with L(1). -/
def lOneCoefficient (p s : ℤ) : ℕ → ℕ → ℤ
  | 0, a => if a = 0 then 1 else 0
  | b + 1, 0 => (2 * p - s - b - 2) * lOneCoefficient p s b 0
  | b + 1, a + 1 =>
      (2 * p - s - (a + 1 : ℕ) - b - 2) * lOneCoefficient p s b (a + 1) +
        lOneCoefficient p s b a

@[simp]
theorem lOneCoefficient_zero (p s : ℤ) (a : ℕ) :
    lOneCoefficient p s 0 a = if a = 0 then 1 else 0 := by
  simp [lOneCoefficient]

/-- In the recurrence the predecessor term at index zero is zero. -/
theorem lOneCoefficient_succ (p s : ℤ) (b a : ℕ) :
    lOneCoefficient p s (b + 1) a =
      (2 * p - s - a - b - 2) * lOneCoefficient p s b a +
        (if a = 0 then 0 else lOneCoefficient p s b (a - 1)) := by
  cases a <;> simp [lOneCoefficient]

/-- The b-fold commutator has no term with more than b applications of L(1) to the state. -/
@[grind <=]
theorem lOneCoefficient_eq_zero_of_lt (p s : ℤ) {b a : ℕ} (h : b < a) :
    lOneCoefficient p s b a = 0 := by
  induction b generalizing a with
  | zero => simp [Nat.ne_of_gt h]
  | succ b ih =>
    have ha : a ≠ 0 := by omega
    rw [lOneCoefficient_succ, ite_eq_right ha, ih (by omega : b < a),
      ih (by omega : b < a - 1), mul_zero, add_zero]

/-- The term applying L(1) to the state at every step has coefficient one. -/
@[simp]
theorem lOneCoefficient_self (p s : ℤ) (b : ℕ) : lOneCoefficient p s b b = 1 := by
  induction b with
  | zero => simp
  | succ b ih =>
    simp [lOneCoefficient, lOneCoefficient_eq_zero_of_lt p s (Nat.lt_succ_self b), ih]

/-- Factorial normalization of the commutator coefficient using generalized binomial
coefficients, including when their upper index is negative. -/
theorem factorial_mul_lOneCoefficient (p s : ℤ) {b a : ℕ} (ha : a ≤ b) :
    (a.factorial : ℤ) * lOneCoefficient p s b a =
      (b.factorial : ℤ) * Ring.choose (2 * p - s - 2 - a : ℤ) (b - a) := by
  induction b generalizing a with
  | zero =>
    have : a = 0 := by omega
    subst a
    simp
  | succ b ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha₀
    · let x := 2 * p - s - 2
      have hstep : 2 * p - s - (b : ℤ) - 2 = x - b := by dsimp [x]; ring
      have hb := ih (a := 0) (Nat.zero_le b)
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.sub_zero, Nat.cast_zero,
        sub_zero] at hb ⊢
      rw [lOneCoefficient, hstep, hb, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      change (x - b) * ((b.factorial : ℤ) * Ring.choose x b) =
        ((b : ℤ) + 1) * b.factorial * Ring.choose x (b + 1)
      linear_combination -(b.factorial : ℤ) * TauCeti.Ring.succ_mul_choose_succ x b
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha₀)
      rw [lOneCoefficient_succ, ite_eq_right (Nat.succ_ne_zero a), Nat.succ_sub_one]
      by_cases hab : a + 1 ≤ b
      · let x := 2 * p - s - 2 - ((a + 1 : ℕ) : ℤ)
        let d := b - (a + 1)
        have hd : b - a = d + 1 := by omega
        have hd' : b + 1 - (a + 1) = d + 1 := by omega
        have hb : (b : ℤ) = (a : ℤ) + 1 + d := by omega
        have hx : 2 * p - s - 2 - (a : ℤ) = x + 1 := by push_cast [x]; ring
        have hx' : 2 * p - s - ((a + 1 : ℕ) : ℤ) - b - 2 = x - b := by
          dsimp [x]
          ring
        have hsame :
            (a + 1).factorial * ((x - b) * lOneCoefficient p s b (a + 1)) =
              (x - b) * ((b.factorial : ℤ) * Ring.choose x d) := by
          rw [mul_left_comm]
          exact congrArg ((x - b) * ·) (ih hab)
        have hprev : ((a + 1).factorial : ℤ) * lOneCoefficient p s b a =
            ((a : ℤ) + 1) * ((b.factorial : ℤ) * Ring.choose (x + 1) (d + 1)) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_assoc,
            ih (by omega : a ≤ b), hx, hd]
        change ((a + 1).factorial : ℤ) *
            ((2 * p - s - ((a + 1 : ℕ) : ℤ) - b - 2) * lOneCoefficient p s b (a + 1) +
              lOneCoefficient p s b a) =
            ((b + 1).factorial : ℤ) * Ring.choose x (b + 1 - (a + 1))
        rw [hx', mul_add, hsame, hprev, hd']
        simp only [Nat.factorial_succ b, Nat.cast_mul, Nat.cast_succ, Ring.choose_succ_succ]
        rw [hb]
        linear_combination -(b.factorial : ℤ) * TauCeti.Ring.succ_mul_choose_succ x d
      · have hab' : a = b := by omega
        subst a
        rw [lOneCoefficient_eq_zero_of_lt p s (Nat.lt_succ_self b), mul_zero, zero_add,
          Nat.sub_self, Ring.choose_zero_right, mul_one]
        simp


end TauCeti.Contragredient

namespace TauCeti.FormalVertexAxioms.WeakModule

open TauCeti.Contragredient

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K V M : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [AddCommGroup M] [Module K M]
  {A : VertexOperatorAlgebraAxioms K V} (B : A.WeakModule M)

/-- The iterated adjoint action of L(1) on a homogeneous state's mode. -/
theorem ad_L_one_pow_ncoeff_field {p : ℤ} {u : V} (hu : u ∈ A.grading p) (s : ℤ) (b : ℕ) :
    ((LieAlgebra.ad K (Module.End K M) (B.L 1)) ^ b) ((B.field u)[[s]]) =
      ∑ a ∈ Finset.range (b + 1), (lOneCoefficient p s b a : K) •
        (B.field ((A.L 1 ^ a) u))[[s + b - a]] := by
  let D := LieAlgebra.ad K (Module.End K M) (B.L 1)
  change (D ^ b) ((B.field u)[[s]]) = _
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
    let F : ℕ → Module.End K M := fun a ↦ (B.field ((A.L 1 ^ a) u))[[s + (b + 1 : ℕ) - a]]
    let c : ℕ → ℤ := fun a ↦ 2 * p - s - a - b - 2
    have hstep (a : ℕ) :
        D ((lOneCoefficient p s b a : K) • (B.field ((A.L 1 ^ a) u))[[s + b - a]]) =
          ((c a * lOneCoefficient p s b a : ℤ) : K) • F a +
            (lOneCoefficient p s b a : K) • F (a + 1) := by
      rw [map_smul, LieAlgebra.ad_apply, B.lie_L_one_ncoeff_field
        (by simpa using A.L_pow_apply_mem_grading 1 a hu), smul_add, smul_smul]
      have h₁ : s + (b : ℤ) - a + 1 = s + (b + 1 : ℕ) - a := by push_cast; ring
      have h₂ : s + (b : ℤ) - a = s + (b + 1 : ℕ) - (a + 1 : ℕ) := by push_cast; ring
      have h₃ : 2 * (p - (a : ℤ)) - (s + b - a) - 2 = c a := by dsimp [c]; ring
      rw [h₁, h₃, Int.cast_mul, mul_comm (c a : K), add_comm]
      simp only [F, ← h₂, pow_succ', mul_apply_eq_comp]
    simp_rw [hstep, Finset.sum_add_distrib]
    have hpad :
        (∑ a ∈ Finset.range (b + 1), ((c a * lOneCoefficient p s b a : ℤ) : K) • F a) =
          ∑ a ∈ Finset.range (b + 1 + 1), ((c a * lOneCoefficient p s b a : ℤ) : K) • F a := by
      rw [Finset.sum_range_succ _ (b + 1)]
      simp [lOneCoefficient_eq_zero_of_lt p s (Nat.lt_succ_self b)]
    have hshift :
        (∑ a ∈ Finset.range (b + 1), (lOneCoefficient p s b a : K) • F (a + 1)) =
          ∑ a ∈ Finset.range (b + 1 + 1),
            ((if a = 0 then 0 else lOneCoefficient p s b (a - 1) : ℤ) : K) • F a := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp
    rw [hpad, hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← add_smul, ← Int.cast_add, lOneCoefficient_succ]

/-- The finite Hadamard expansion of L(1) acting on a mode product in a weak module. -/
theorem L_one_pow_ncoeff_field_apply {p : ℤ} {u : V} (hu : u ∈ A.grading p) (s : ℤ)
    (t : ℕ) (x : M) :
    (B.L 1 ^ t) (((B.field u)[[s]]) x) =
      ∑ b ∈ Finset.range (t + 1), ∑ a ∈ Finset.range (b + 1),
        ((t.choose b : K) * (lOneCoefficient p s b a : K)) •
          ((B.field ((A.L 1 ^ a) u))[[s + b - a]]) ((B.L 1 ^ (t - b)) x) := by
  let X := B.L 1
  let Y := (B.field u)[[s]]
  have h := LieModule.toEnd_pow_lie K X Y x t
  simp only [LieModule.toEnd_module_end, LieHom.id_apply, Module.End.lie_apply] at h
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun b j ↦ t.choose b • ((LieAlgebra.ad K (Module.End K M) X ^ b) Y) ((X ^ j) x))] at h
  change (X ^ t) (Y x) = _
  rw [h]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  dsimp only [X, Y]
  rw [B.ad_L_one_pow_ncoeff_field hu, LinearMap.sum_apply,
    ← Nat.cast_smul_eq_nsmul K, Finset.smul_sum]
  simp only [LinearMap.smul_apply, smul_smul]

private theorem choose_mul_lOneCoefficient (p s : ℤ) {t b a : ℕ} (ha : a ≤ b) (hb : b ≤ t) :
    (t.choose b : K) * (lOneCoefficient p s b a : K) =
      (t.factorial : K) / ((a.factorial : K) * (t - b).factorial) *
        (Ring.choose (2 * p - s - 2 - a : ℤ) (b - a) : K) := by
  have h₁ : (a.factorial : K) * (lOneCoefficient p s b a : K) =
      (b.factorial : K) * (Ring.choose (2 * p - s - 2 - a : ℤ) (b - a) : K) := by
    have h := congrArg (fun z : ℤ ↦ (z : K)) (factorial_mul_lOneCoefficient p s ha)
    simpa only [Int.cast_mul, Int.cast_natCast, TauCeti.Ring.choose_intCast] using h
  have h₂ : (t.choose b : K) * (b.factorial : K) * ((t - b).factorial : K) =
      (t.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hb
  have ha₀ : (a.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hb₀ : ((t - b).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← h₂, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero ha₀ hb₀)]
  linear_combination ((t.choose b : K) * ((t - b).factorial : K)) * h₁

/-- The same expansion indexed by the exponent on the module vector. This is the mode
comultiplication block for a homogeneous state in the contragredient Jacobi calculation. -/
theorem L_one_pow_ncoeff_field_apply_eq_sum_choose {p : ℤ} {u : V}
    (hu : u ∈ A.grading p) (s : ℤ) (t : ℕ) (x : M) :
    (B.L 1 ^ t) (((B.field u)[[s]]) x) =
      ∑ j ∈ Finset.range (t + 1), ∑ a ∈ Finset.range (t - j + 1),
        ((t.factorial : K) / ((a.factorial : K) * j.factorial) *
          (Ring.choose (2 * p - s - 2 - a : ℤ) (t - j - a) : K)) •
          ((B.field ((A.L 1 ^ a) u))[[s + (t - j : ℕ) - a]]) ((B.L 1 ^ j) x) := by
  rw [B.L_one_pow_ncoeff_field_apply hu]
  conv_rhs => rw [← Finset.sum_range_reflect (n := t + 1)]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hbt : b ≤ t := by simpa using Finset.mem_range.mp hb
  have h₁ : t + 1 - 1 - b = t - b := by omega
  have h₂ : t - (t - b) = b := by omega
  simp only [h₁, h₂]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [choose_mul_lOneCoefficient p s (by simpa using Finset.mem_range.mp ha) hbt]

end

end TauCeti.FormalVertexAxioms.WeakModule

namespace TauCeti.VertexOperatorAlgebraAxioms

variable {K V : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] (A : VertexOperatorAlgebraAxioms K V)

/-- The two-sided mode comultiplication formula on the canonical adjoint module. -/
theorem L_one_pow_ncoeff_field_apply_eq_sum_choose {p : ℤ} {u : V}
    (hu : u ∈ A.grading p) (s : ℤ) (t : ℕ) (v : V) :
    (A.L 1 ^ t) (((A.field u)[[s]]) v) =
      ∑ j ∈ Finset.range (t + 1), ∑ a ∈ Finset.range (t - j + 1),
        ((t.factorial : K) / ((a.factorial : K) * j.factorial) *
          (Ring.choose (2 * p - s - 2 - a : ℤ) (t - j - a) : K)) •
          ((A.field ((A.L 1 ^ a) u))[[s + (t - j : ℕ) - a]]) ((A.L 1 ^ j) v) := by
  let : Module ℚ V := Module.compHom V (algebraMap ℚ K)
  have : HasUniqueDiv V := HasUniqueDiv.of_module_rat V
  simpa only [A.L_adjointWeakModule, TauCeti.FormalVertexAxioms.adjointWeakModule_field] using
    A.adjointWeakModule.L_one_pow_ncoeff_field_apply_eq_sum_choose hu s t v

end TauCeti.VertexOperatorAlgebraAxioms
