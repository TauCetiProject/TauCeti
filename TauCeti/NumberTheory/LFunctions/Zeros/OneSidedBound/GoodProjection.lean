/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.ClassSum
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ProjectionBudget
public import TauCeti.RepresentationTheory.GroupAlgebra.CentralProjection
import TauCeti.GroupTheory.DoubleCoset.Norm

/-!
# The archimedean cost of the good projection

A pointwise bound on a lifted form and its translates gives a bound for the weighted class
sum of squared norms after the group-order-scaled projection. The coefficients are bounded
at each complex embedding; the size bounds for the finite reduction group and the class set
absorb the resulting cost into `x^99` on admissible data.

This comparison is the class-sum argument of `New.Data.normSqAt_goodProjTranslate_le` in
`New/UpperBound/Size/ArchimedeanSize.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src).
-/

public section

open NumberField Real
open scoped MatrixGroups NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

/-- The order-scaled central projection of any translate satisfies a weighted class-sum
squared norm bound of `exp (B + x^99)`. The evaluations can be semilinear for any fixed
complex automorphism; only values at the chosen class representatives are needed. The input
is a bound `exp B` on the squared norms of the evaluated orbit in the lifted representation. -/
theorem doubleCosetClassSum_norm_sq_card_smul_asAlgebraHom_le
    {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)
    {i : Type*} [Fintype i] (R : i → Type*) [∀ j, Semiring (R j)] [∀ j, Finite (R j)]
    {H V W : Type*} [Group H] {Γ K : Subgroup H}
    [Finite (DoubleCoset.Quotient (Γ : Set H) K)] [AddCommMonoid V] [Module ℂ V]
    [SeminormedAddCommGroup W] [Module ℂ W] [IsBoundedSMul ℂ W]
    (ρ : Representation ℂ (∀ j, GL (Fin (3 ^ D.e')) (R j)) V)
    (σ : ℂ ≃+* ℂ) (ev : H → V →ₛₗ[σ.toRingHom] W)
    {e : MonoidAlgebra ℂ (∀ j, GL (Fin (3 ^ D.e')) (R j))}
    (he : e ∈ centralIdempotents (MonoidAlgebra ℂ (∀ j, GL (Fin (3 ^ D.e')) (R j))))
    (hclass : (Nat.card (DoubleCoset.Quotient (Γ : Set H) K) : ℝ) ≤ exp ((x : ℝ) ^ 30))
    (hres : (∏ j, Nat.card (R j)) ≤
      (D.p₀ * D.p₁) ^ Fintype.card (InfinitePlace (P.hostField (22 * D.e))))
    (s : ∀ j, GL (Fin (3 ^ D.e')) (R j)) {z : V} {B : ℝ}
    (hz : ∀ g (q : DoubleCoset.Quotient (Γ : Set H) K), ‖ev q.out (ρ g z)‖ ^ 2 ≤ exp B) :
    doubleCosetClassSum Γ K (fun h ↦
      ‖ev h ((Nat.card (∀ j, GL (Fin (3 ^ D.e')) (R j)) : ℂ) • ρ.asAlgebraHom e (ρ s z))‖ ^ 2) ≤
        exp (B + (x : ℝ) ^ 99) := by
  let G := ∀ j, GL (Fin (3 ^ D.e')) (R j)
  let C := DoubleCoset.Quotient (Γ : Set H) K
  let n : ℝ := Nat.card G
  let f (h : H) : ℝ := ‖ev h ((Nat.card G : ℂ) • ρ.asAlgebraHom e (ρ s z))‖ ^ 2
  have hn : 0 < n := Nat.cast_pos.mpr Nat.card_pos
  have hC : (0 : ℝ) < Nat.card C := Nat.cast_pos.mpr Nat.card_pos
  have hpoint (q : C) : ‖f q.out‖ ≤ n ^ 4 * exp B := by
    have horbit (g : G) : ‖ev q.out (ρ g (ρ s z))‖ ≤ √(exp B) := by
      rw [← mul_apply_eq_comp, ← map_mul, le_sqrt (norm_nonneg _) (exp_pos B).le]
      exact hz (g * s) q
    have hp := ρ.norm_map_card_smul_asAlgebraHom_le_of_mem_centralIdempotents σ (ev q.out)
      he horbit
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hp 2
    rw [mul_pow, ← pow_mul, sq_sqrt (exp_pos B).le] at hsq
    simpa only [f, Real.norm_of_nonneg (sq_nonneg _), Nat.reduceMul] using hsq
  have hcost : (Nat.card C : ℝ) * n ^ 4 ≤ exp ((x : ℝ) ^ 99) := by
    apply le_exp_of_log_le
    rw [log_mul hC.ne' (pow_ne_zero _ hn.ne'), log_pow, Nat.cast_ofNat]
    exact D.log_classCount_add_four_mul_log_reductionOrder_le R hclass hres
  calc
    doubleCosetClassSum Γ K f ≤ ‖doubleCosetClassSum Γ K f‖ := le_abs_self _
    _ ≤ (Nat.card C : ℝ) * (n ^ 4 * exp B) := norm_doubleCosetClassSum_le_natCard_mul hpoint
    _ = ((Nat.card C : ℝ) * n ^ 4) * exp B := (mul_assoc ..).symm
    _ ≤ exp (B + (x : ℝ) ^ 99) := by
      rw [add_comm, exp_add]
      exact mul_le_mul_of_nonneg_right hcost (exp_pos B).le

end TauCeti.OneSidedBound.AdmissibleData
