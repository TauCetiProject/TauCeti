/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Vertex.Module.Identities
public import TauCeti.Algebra.Vertex.Module.Ordinary.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Lie.OfAssociative
import TauCeti.Algebra.Ring.Commutator.Binomial
import TauCeti.Algebra.BigOperators.Finprod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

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

namespace TauCeti.VertexOperatorAlgebraAxioms

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (A : VertexOperatorAlgebraAxioms ℂ V)

/-- The first Virasoro operator lowers the weight of a homogeneous state by one. -/
theorem L_one_apply_mem_grading {p : ℤ} {u : V} (hu : u ∈ A.grading p) :
    A.L 1 u ∈ A.grading (p - 1) := by
  rw [A.grading_eq_eigenspace_L_zero, Module.End.mem_eigenspace_iff]
  have hLie : ⁅A.L 0, A.L 1⁆ = -A.L 1 := by simpa using A.lie_L 0 1
  have h : A.L 0 (A.L 1 u) - (p : ℂ) • A.L 1 u = -A.L 1 u := by
    simpa [LieRing.of_associative_ring_bracket, mul_apply_eq_comp, A.L_zero_apply hu] using
      LinearMap.congr_fun hLie u
  push_cast
  rw [sub_smul, one_smul]
  exact (sub_eq_iff_eq_add.mp h).trans (by abel)

/-- Applying the first Virasoro operator repeatedly lowers the weight by the exponent. -/
theorem L_one_pow_apply_mem_grading {p : ℤ} {u : V} (hu : u ∈ A.grading p) (a : ℕ) :
    (A.L 1 ^ a) u ∈ A.grading (p - a) := by
  induction a with
  | zero => simpa using hu
  | succ a ih =>
    rw [pow_succ', mul_apply_eq_comp, Nat.cast_succ,
      show p - ((a : ℤ) + 1) = p - a - 1 by ring]
    exact A.L_one_apply_mem_grading ih

end TauCeti.VertexOperatorAlgebraAxioms

namespace TauCeti.FormalVertexAxioms.WeakModule

noncomputable section

variable {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  {A : VertexOperatorAlgebraAxioms ℂ V} (B : A.WeakModule M)

/-- The L(1) commutator with a mode of a homogeneous state in a weak module. -/
theorem lie_L_one_ncoeff_field {p : ℤ} {u : V} (hu : u ∈ A.grading p) (s : ℤ) :
    ⁅B.L 1, (B.field u)[[s]]⁆ =
      (B.field (A.L 1 u))[[s]] + ((2 * p - s - 2 : ℤ) : ℂ) • (B.field u)[[s + 1]] := by
  apply LinearMap.ext
  intro x
  simp only [B.L_def, one_add_one_eq_two, LieRing.of_associative_ring_bracket,
    LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply]
  rw [B.ncoeff_field_comp_apply_sub_eq_finsum,
    TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := 3) (fun i hi ↦ by
      have hchoose : Ring.choose (2 : ℤ) i = (Nat.choose 2 i : ℤ) := Ring.choose_natCast 2 i
      rw [hchoose, Nat.choose_eq_zero_of_lt (show 2 < i from hi)]
      simp)]
  have hL (i : ℤ) : (A.field A.conformalVector)[[i]] = A.L (i - 1) := by
    rw [A.L_def, sub_add_cancel]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [hL]
  have hc (i : ℕ) : Ring.choose (2 : ℤ) i = (Nat.choose 2 i : ℤ) :=
    Ring.choose_natCast 2 i
  norm_num [hc, A.L_neg_one_eq_translation, A.L_zero_apply hu,
    B.ncoeff_field_translation, map_smul, Pi.smul_apply,
    LinearMap.smul_apply, two_smul, add_comm (2 : ℤ) s, add_sub_assoc]
  simp only [← Int.cast_smul_eq_zsmul ℂ]
  module

end

end TauCeti.FormalVertexAxioms.WeakModule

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
theorem lOneCoefficient_eq_zero_of_lt (p s : ℤ) {b a : ℕ} (h : b < a) :
    lOneCoefficient p s b a = 0 := by
  induction b generalizing a with
  | zero => simp [Nat.ne_of_gt h]
  | succ b ih =>
    have ha : a ≠ 0 := by omega
    rw [lOneCoefficient_succ, ite_eq_right ha, ih (by omega : b < a),
      ih (by omega : b < a - 1), mul_zero, add_zero]

private theorem mul_choose_succ (x : ℤ) (d : ℕ) :
    ((d : ℤ) + 1) * Ring.choose x (d + 1) = (x - d) * Ring.choose x d := by
  rw [TauCeti.Ring.add_one_mul_choose_add_one, mul_comm x, mul_comm (x - d)]
  simpa only [sub_add_cancel] using TauCeti.Ring.choose_mul_add_one_eq (x - 1) d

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
      linear_combination -(b.factorial : ℤ) * mul_choose_succ x b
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
        rw [hx', mul_add,
          show ∀ z k f : ℤ, f * (z * k) = z * (f * k) by intros; ring, ih hab,
          Nat.factorial_succ a, Nat.cast_mul, mul_assoc, ih (by omega : a ≤ b),
          hx, hd, hd', Nat.factorial_succ b, Nat.cast_mul, Nat.cast_succ, Nat.cast_succ]
        change (x - b) * ((b.factorial : ℤ) * Ring.choose x d) +
          ((a : ℤ) + 1) * (b.factorial * Ring.choose (x + 1) (d + 1)) =
          ((b : ℤ) + 1) * b.factorial * Ring.choose x (d + 1)
        rw [Ring.choose_succ_succ, hb]
        linear_combination -(b.factorial : ℤ) * mul_choose_succ x d
      · have hab' : a = b := by omega
        subst a
        rw [lOneCoefficient_eq_zero_of_lt p s (Nat.lt_succ_self b), mul_zero, zero_add,
          Nat.sub_self, Ring.choose_zero_right, mul_one]
        have hdiag : (b.factorial : ℤ) * lOneCoefficient p s b b = b.factorial := by
          simpa only [Nat.sub_self, Ring.choose_zero_right, mul_one] using ih (a := b) le_rfl
        simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_assoc, hdiag]

end TauCeti.Contragredient

namespace TauCeti.FormalVertexAxioms.WeakModule

open TauCeti.Contragredient

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  {A : VertexOperatorAlgebraAxioms ℂ V} (B : A.WeakModule M)

/-- The iterated adjoint action of L(1) on a homogeneous state's mode. -/
theorem ad_L_one_pow_ncoeff_field {p : ℤ} {u : V} (hu : u ∈ A.grading p) (s : ℤ) (b : ℕ) :
    ((LieAlgebra.ad ℂ (Module.End ℂ M) (B.L 1)) ^ b) ((B.field u)[[s]]) =
      ∑ a ∈ Finset.range (b + 1), (lOneCoefficient p s b a : ℂ) •
        (B.field ((A.L 1 ^ a) u))[[s + b - a]] := by
  let D := LieAlgebra.ad ℂ (Module.End ℂ M) (B.L 1)
  change (D ^ b) ((B.field u)[[s]]) = _
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
    let F : ℕ → Module.End ℂ M := fun a ↦ (B.field ((A.L 1 ^ a) u))[[s + (b + 1 : ℕ) - a]]
    let c : ℕ → ℤ := fun a ↦ 2 * p - s - a - b - 2
    have hstep (a : ℕ) :
        D ((lOneCoefficient p s b a : ℂ) • (B.field ((A.L 1 ^ a) u))[[s + b - a]]) =
          ((c a * lOneCoefficient p s b a : ℤ) : ℂ) • F a +
            (lOneCoefficient p s b a : ℂ) • F (a + 1) := by
      rw [map_smul, LieAlgebra.ad_apply, B.lie_L_one_ncoeff_field
        (A.L_one_pow_apply_mem_grading hu a), smul_add, smul_smul]
      have h₁ : s + (b : ℤ) - a + 1 = s + (b + 1 : ℕ) - a := by push_cast; ring
      have h₂ : s + (b : ℤ) - a = s + (b + 1 : ℕ) - (a + 1 : ℕ) := by push_cast; ring
      have h₃ : 2 * (p - (a : ℤ)) - (s + b - a) - 2 = c a := by dsimp [c]; ring
      rw [h₁, h₃, Int.cast_mul, mul_comm (c a : ℂ), add_comm]
      simp only [F, ← h₂, pow_succ', mul_apply_eq_comp]
    simp_rw [hstep, Finset.sum_add_distrib]
    have hpad :
        (∑ a ∈ Finset.range (b + 1), ((c a * lOneCoefficient p s b a : ℤ) : ℂ) • F a) =
          ∑ a ∈ Finset.range (b + 1 + 1), ((c a * lOneCoefficient p s b a : ℤ) : ℂ) • F a := by
      rw [Finset.sum_range_succ _ (b + 1)]
      simp [lOneCoefficient_eq_zero_of_lt p s (Nat.lt_succ_self b)]
    have hshift :
        (∑ a ∈ Finset.range (b + 1), (lOneCoefficient p s b a : ℂ) • F (a + 1)) =
          ∑ a ∈ Finset.range (b + 1 + 1),
            ((if a = 0 then 0 else lOneCoefficient p s b (a - 1) : ℤ) : ℂ) • F a := by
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
        ((t.choose b : ℂ) * (lOneCoefficient p s b a : ℂ)) •
          ((B.field ((A.L 1 ^ a) u))[[s + b - a]]) ((B.L 1 ^ (t - b)) x) := by
  let X := B.L 1
  let Y := (B.field u)[[s]]
  let f (b : ℕ) := (LieAlgebra.ad ℂ (Module.End ℂ M) X ^ b) Y
  have hstep (b : ℕ) : X * f b = f b * X + f (b + 1) := by
    simp only [f, pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply,
      LieRing.of_associative_ring_bracket]
    abel
  have h := TauCeti.Associative.pow_mul_eq_sum_of_mul_eq_add hstep t
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun b j ↦ t.choose b • (f b * X ^ j))] at h
  have h₀ : f 0 = Y := by simp [f]
  rw [h₀] at h
  change (X ^ t * Y) x = _
  rw [h, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [LinearMap.smul_apply, mul_apply_eq_comp]
  change t.choose b • f b ((X ^ (t - b)) x) = _
  dsimp only [f, X, Y]
  rw [B.ad_L_one_pow_ncoeff_field hu,
    LinearMap.sum_apply, ← Nat.cast_smul_eq_nsmul ℂ, Finset.smul_sum]
  simp only [LinearMap.smul_apply, smul_smul]

private theorem choose_mul_lOneCoefficient (p s : ℤ) {t b a : ℕ} (ha : a ≤ b) (hb : b ≤ t) :
    (t.choose b : ℂ) * (lOneCoefficient p s b a : ℂ) =
      (t.factorial : ℂ) / ((a.factorial : ℂ) * (t - b).factorial) *
        (Ring.choose (2 * p - s - 2 - a : ℤ) (b - a) : ℂ) := by
  have h₁ : (a.factorial : ℂ) * (lOneCoefficient p s b a : ℂ) =
      (b.factorial : ℂ) * (Ring.choose (2 * p - s - 2 - a : ℤ) (b - a) : ℂ) := by
    have h := congrArg (fun z : ℤ ↦ (z : ℂ)) (factorial_mul_lOneCoefficient p s ha)
    simpa only [Int.cast_mul, Int.cast_natCast, TauCeti.Ring.choose_intCast] using h
  have h₂ : (t.choose b : ℂ) * (b.factorial : ℂ) * ((t - b).factorial : ℂ) =
      (t.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hb
  have ha₀ : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hb₀ : ((t - b).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← h₂, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero ha₀ hb₀)]
  linear_combination ((t.choose b : ℂ) * ((t - b).factorial : ℂ)) * h₁

/-- The same expansion indexed by the exponent on the module vector. This is the mode
comultiplication block for a homogeneous state in the contragredient Jacobi calculation. -/
theorem L_one_pow_ncoeff_field_apply_eq_sum_choose {p : ℤ} {u : V}
    (hu : u ∈ A.grading p) (s : ℤ) (t : ℕ) (x : M) :
    (B.L 1 ^ t) (((B.field u)[[s]]) x) =
      ∑ j ∈ Finset.range (t + 1), ∑ a ∈ Finset.range (t - j + 1),
        ((t.factorial : ℂ) / ((a.factorial : ℂ) * j.factorial) *
          (Ring.choose (2 * p - s - 2 - a : ℤ) (t - j - a) : ℂ)) •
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

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (A : VertexOperatorAlgebraAxioms ℂ V)

/-- The two-sided mode comultiplication formula on the canonical adjoint module. -/
theorem L_one_pow_ncoeff_field_apply_eq_sum_choose {p : ℤ} {u : V}
    (hu : u ∈ A.grading p) (s : ℤ) (t : ℕ) (v : V) :
    (A.L 1 ^ t) (((A.field u)[[s]]) v) =
      ∑ j ∈ Finset.range (t + 1), ∑ a ∈ Finset.range (t - j + 1),
        ((t.factorial : ℂ) / ((a.factorial : ℂ) * j.factorial) *
          (Ring.choose (2 * p - s - 2 - a : ℤ) (t - j - a) : ℂ)) •
          ((A.field ((A.L 1 ^ a) u))[[s + (t - j : ℕ) - a]]) ((A.L 1 ^ j) v) := by
  let : Module ℚ V := Module.compHom V (algebraMap ℚ ℂ)
  have : HasUniqueDiv V := HasUniqueDiv.of_module_rat V
  simpa only [A.L_adjointWeakModule, TauCeti.FormalVertexAxioms.adjointWeakModule_field] using
    A.adjointWeakModule.L_one_pow_ncoeff_field_apply_eq_sum_choose hu s t v

end TauCeti.VertexOperatorAlgebraAxioms
