/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Serre.TypeATwo.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Algebra.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Ladder
import TauCeti.QuantumGroups.HalfAlgebra.RankOne
import TauCeti.QuantumGroups.HalfAlgebra.Serre.Decomposition

/-!
# The basis of ordered monomials of the half quantum algebra in type `A₂`

Let `D` be a Cartan datum, let `i`, `j` be indices with `aᵢⱼ = -1`, and put
`t = θⱼ θᵢ - qᵢ⁻¹ θᵢ θⱼ`. If `qᵢ` is generic, the monomials `θᵢ^x t^y θⱼ^z` in the half quantum
algebra are linearly independent. If moreover `aⱼᵢ = -1` and `i` and `j` are the only indices, they
span, so they are a basis. For the spanning it is enough that `[2]_(qᵢ)! ≠ 0`.

The proof of independence uses three lowering operators: the left skew derivative at `i`, which
kills `t` and `θⱼ`; the right skew derivative at `j`, which kills `t`; and the composite of the left
skew derivatives at `j` and `i`, which sends `t^(y + 1)` to a nonzero multiple of `t^y`.

## Main results

* `TauCeti.halfRemove_pow_mul_pow_of_cartan_eq_neg_one`: if `aᵢⱼ = -1`, the left skew derivative at
  `i` kills `t^y θⱼ^z`.
* `TauCeti.linearIndependent_halfGenerator_of_cartan_eq_neg_one`: if `aᵢⱼ = -1` and `qᵢ` is generic,
  the monomials are linearly independent.
* `TauCeti.span_halfGenerator_typeATwo`: if `aᵢⱼ = aⱼᵢ = -1`, `[2]_(qᵢ)! ≠ 0` and there are no other
  indices, the monomials span.
-/

public section

namespace TauCeti

open Finset

variable {I X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq I]
  {D : CartanDatum I X Y} {q : K} {i j : I}

local notation "χ" => cartanBraiding D q
local notation "hχ" => cartanBraiding_symm D q
local notation "θ" => halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "qᵢ" => q ^ D.symmetrizer i
local notation "t" => θ j * θ i - (qᵢ)⁻¹ • (θ i * θ j)

/-! ### Linear independence -/

section Independent

variable (hij : D.cartan i j = -1)
include hij

omit [DecidableEq I] in
private theorem braiding_eq : χ i j = (qᵢ)⁻¹ := by
  rw [cartanBraiding_apply, hij, zpow_neg_one]

omit [DecidableEq I] in
private theorem braiding_swap_eq : χ j i = (qᵢ)⁻¹ := by
  rw [cartanBraiding_symm, braiding_eq hij]

private theorem halfRemove_t : halfRemove χ hχ i t = 0 := by
  have h : i ≠ j := D.ne_of_cartan_ne_two (by omega)
  simp [-cartanBraiding_apply, SigmaDerivation.leibniz, h, braiding_eq hij]

private theorem halfRemoveRight_t : halfRemoveRight χ hχ j t = 0 := by
  have h : j ≠ i := (D.ne_of_cartan_ne_two (by omega)).symm
  simp [-cartanBraiding_apply, halfRemoveRight_mul, h, braiding_swap_eq hij]

/-- If `aᵢⱼ = -1`, then the left skew derivative at `i` kills `t^y θⱼ^z`, where
`t = θⱼ θᵢ - qᵢ⁻¹ θᵢ θⱼ`. -/
theorem halfRemove_pow_mul_pow_of_cartan_eq_neg_one (y z : ℕ) :
    halfRemove χ hχ i (t ^ y * θ j ^ z) = 0 := by
  have hmul {x y : Half χ hχ} (hx : halfRemove χ hχ i x = 0) (hy : halfRemove χ hχ i y = 0) :
      halfRemove χ hχ i (x * y) = 0 := by
    rw [SigmaDerivation.leibniz, hx, hy, mul_zero, zero_mul, add_zero]
  have hpow {x : Half χ hχ} (hx : halfRemove χ hχ i x = 0) (n : ℕ) :
      halfRemove χ hχ i (x ^ n) = 0 := by
    induction n with
    | zero => rw [pow_zero, SigmaDerivation.map_one]
    | succ n ih => rw [pow_succ, hmul ih hx]
  refine hmul (hpow (halfRemove_t hij) y) (hpow ?_ z)
  rw [halfRemove_generator, ite_eq_right (D.ne_of_cartan_ne_two (by omega))]

private theorem halfRemoveRight_t_pow (y : ℕ) : halfRemoveRight χ hχ j (t ^ y) = 0 := by
  induction y with
  | zero => rw [pow_zero, halfRemoveRight_one]
  | succ y ih =>
    rw [pow_succ, halfRemoveRight_mul, ih, halfRemoveRight_t hij, mul_zero, zero_mul, add_zero]

/-- The left skew derivative at `j` sends `t^(y + 1)` to a multiple of `θᵢ t^y`. -/
private theorem halfRemove_t_pow_succ (hq : IsGenericQuantumParameter qᵢ) (y : ℕ) :
    halfRemove χ hχ j (t ^ (y + 1)) =
      ((1 - (qᵢ)⁻¹ ^ 2) * ∑ m ∈ range (y + 1), χ j j ^ m) • (θ i * t ^ y) := by
  have hne : j ≠ i := (D.ne_of_cartan_ne_two (by omega)).symm
  have hb := braiding_swap_eq (q := q) hij
  have ht : halfRemove χ hχ j t = (1 - (qᵢ)⁻¹ ^ 2) • θ i := by
    simp [-cartanBraiding_apply, SigmaDerivation.leibniz, hne, hb, sub_smul, pow_two, mul_smul]
  have hs : halfScale χ hχ (χ j) t = (χ j j * (qᵢ)⁻¹) • t := by
    simp only [map_sub, map_smul, map_mul, halfScale_generator, hb, smul_mul_smul_comm]
    rw [smul_sub, mul_comm (qᵢ)⁻¹, smul_comm]
  -- The Serre relation at `i` moves `θᵢ` to the left of `t`.
  have hta : t * θ i = qᵢ • (θ i * t) := by
    simpa only [inv_inv] using halfGenerator_sub_smul_mul hij (quantumFactorial_ne_zero hq 2)
      (u := (qᵢ)⁻¹) (by rw [inv_inv, add_comm])
  induction y with
  | zero => simp [ht]
  | succ y ih =>
    have hmove : t * (θ i * t ^ y) = qᵢ • (θ i * t ^ (y + 1)) := by
      rw [← mul_assoc, hta, smul_mul_assoc, mul_assoc, ← pow_succ']
    have hstep : halfRemove χ hχ j (t ^ (y + 1 + 1)) =
        halfScale χ hχ (χ j) t * halfRemove χ hχ j (t ^ (y + 1)) +
          halfRemove χ hχ j t * t ^ (y + 1) := by
      rw [pow_succ' _ (y + 1), SigmaDerivation.leibniz]
    rw [hstep, ih, ht, hs, smul_mul_smul_comm, hmove, smul_mul_assoc, smul_smul, ← add_smul]
    congr 1
    rw [sum_range_succ' _ (y + 1), pow_zero, sum_congr rfl fun m _ => pow_succ (χ j j) m, ← sum_mul]
    field_simp [hq.ne_zero]

private theorem linearIndependent_t_pow (hi : IsGenericQuantumParameter qᵢ)
    (hj : IsGenericQuantumParameter (q ^ D.symmetrizer j)) :
    LinearIndependent K fun y : ℕ => t ^ y := by
  suffices h : LinearIndependent K fun p : ℕ × Unit => t ^ p.1 from
    h.comp (fun y : ℕ => (y, ())) fun a b h => (Prod.ext_iff.1 h).1
  refine linearIndependent_of_lowering
    (T := (halfRemove χ hχ i).toLinearMap ∘ₗ (halfRemove χ hχ j).toLinearMap)
    (fun y _ => (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero
      (sub_ne_zero.2 (hi.inv.pow_ne_one two_pos).symm)
      (geom_sum_cartanBraiding_self_ne_zero hj y))).2)
    (fun _ => by simp) (fun y _ => ?_) (by simp)
  have h : halfRemove χ hχ i (t ^ y) = 0 := by
    simpa using halfRemove_pow_mul_pow_of_cartan_eq_neg_one (q := q) hij y 0
  simp only [LinearMap.comp_apply, SigmaDerivation.coe_toLinearMap]
  rw [halfRemove_t_pow_succ hij hi, map_smul, halfRemove_generator_mul, ite_eq_left rfl, h,
    mul_zero, smul_zero, add_zero]

/-- **The ordered monomials are linearly independent.** If `aᵢⱼ = -1` and `qᵢ` is generic, then the
elements `θᵢ^x t^y θⱼ^z`, with `t = θⱼ θᵢ - qᵢ⁻¹ θᵢ θⱼ`, of the half quantum algebra are linearly
independent. The entry `aⱼᵢ` and the other indices are arbitrary. -/
theorem linearIndependent_halfGenerator_of_cartan_eq_neg_one
    (hq : IsGenericQuantumParameter qᵢ) :
    LinearIndependent K fun p : ℕ × ℕ × ℕ => θ i ^ p.1 * t ^ p.2.1 * θ j ^ p.2.2 := by
  have hj : IsGenericQuantumParameter (q ^ D.symmetrizer j) := hq.of_pow.pow (D.symmetrizer_pos j)
  -- First the products `t^y θⱼ^z`, with the right skew derivative at `j`.
  have h2 : LinearIndependent K fun p : ℕ × ℕ => t ^ p.2 * θ j ^ p.1 := by
    refine linearIndependent_of_lowering (T := halfRemoveRight χ hχ j)
      (fun n _ => (mem_nonZeroDivisors_of_ne_zero (geom_sum_cartanBraiding_self_ne_zero hj n)).2)
      (fun y => by simpa using halfRemoveRight_t_pow hij y) (fun z y => ?_)
      (by simpa using linearIndependent_t_pow hij hq hj)
    exact halfRemoveRight_mul_halfGenerator_pow_succ (halfRemoveRight_t_pow hij y) z
  -- Then all the monomials, with the left skew derivative at `i`.
  have h3 : LinearIndependent K fun p : ℕ × ℕ × ℕ => θ i ^ p.1 * (t ^ p.2.2 * θ j ^ p.2.1) := by
    refine linearIndependent_of_lowering (T := (halfRemove χ hχ i).toLinearMap)
      (fun n _ => (mem_nonZeroDivisors_of_ne_zero (geom_sum_cartanBraiding_self_ne_zero hq n)).2)
      (fun p => by simpa using halfRemove_pow_mul_pow_of_cartan_eq_neg_one hij p.2 p.1)
      (fun x p => ?_) (by simpa using h2)
    simp only [SigmaDerivation.coe_toLinearMap]
    rw [SigmaDerivation.leibniz, halfRemove_pow_mul_pow_of_cartan_eq_neg_one hij, mul_zero,
      zero_add, halfRemove_generator_pow_succ, smul_mul_assoc]
  simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, Prod.fst_swap, Prod.snd_swap, id,
    mul_assoc] using
    h3.comp (Prod.map id Prod.swap) (Function.injective_id.prodMap Prod.swap_injective)

end Independent

/-! ### Spanning -/

section Span

variable (D q i j) in
/-- The span of the ordered monomials `θᵢ^x t^y θⱼ^z`. -/
private noncomputable abbrev monomialSpan : Submodule K (Half χ hχ) :=
  Submodule.span K (Set.range fun p : ℕ × ℕ × ℕ => θ i ^ p.1 * t ^ p.2.1 * θ j ^ p.2.2)

local notation "S" => monomialSpan D q i j

private theorem monomial_mem (x y z : ℕ) : θ i ^ x * t ^ y * θ j ^ z ∈ S :=
  Submodule.subset_span ⟨(x, y, z), rfl⟩

/-- To show that right multiplication by `w` preserves the span, it is enough to look at the
monomials. -/
private theorem mul_mem_of_forall {w x : Half χ hχ}
    (h : ∀ x y z, θ i ^ x * t ^ y * θ j ^ z * w ∈ S) (hx : x ∈ S) : x * w ∈ S := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨x, y, z⟩, rfl⟩ := hx
    exact h x y z
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

private theorem mul_generator_right_mem {x : Half χ hχ} (hx : x ∈ S) : x * θ j ∈ S := by
  refine mul_mem_of_forall (fun x y z => ?_) hx
  rw [mul_assoc, ← pow_succ]
  exact monomial_mem x y (z + 1)

private theorem mul_generator_left_mem (hij : D.cartan i j = -1) (hji : D.cartan j i = -1)
    (h2 : quantumFactorial qᵢ 2 ≠ 0) {x : Half χ hχ} (hx : x ∈ S) : x * θ i ∈ S := by
  have hu : (qᵢ)⁻¹ - (qᵢ)⁻¹⁻¹ ≠ 0 := by
    rw [inv_inv, ← neg_sub]
    exact neg_ne_zero.2 (sub_inv_ne_zero_of_quantumFactorial_ne_zero two_ne_zero h2)
  have hu' : (qᵢ)⁻¹ + (qᵢ)⁻¹⁻¹ = qᵢ + (qᵢ)⁻¹ := by rw [inv_inv, add_comm]
  have hbt := halfGenerator_mul_sub_smul_left hij hji h2 hu'
  have hpow := pow_mul_of_mul_eq_smul_mul (halfGenerator_sub_smul_mul hij h2 hu')
  refine mul_mem_of_forall (fun x y z => ?_) hx
  have key (z : ℕ) : θ i ^ x * t ^ y * (θ i * θ j ^ z) ∈ S := by
    have h : θ i ^ x * t ^ y * (θ i * θ j ^ z) =
        ((qᵢ)⁻¹⁻¹) ^ y • (θ i ^ (x + 1) * t ^ y * θ j ^ z) := by
      rw [← mul_assoc, mul_assoc (θ i ^ x) (t ^ y), hpow, mul_smul_comm, smul_mul_assoc,
        ← mul_assoc, ← pow_succ]
    exact h ▸ Submodule.smul_mem _ _ (monomial_mem _ _ _)
  cases z with
  | zero => simpa using key 0
  | succ z =>
    rw [mul_assoc, pow_succ_mul_of_mul_eq_smul_mul_add hu (by abel) hbt, mul_add,
      mul_smul_comm, mul_smul_comm]
    refine add_mem (Submodule.smul_mem _ _ (key _)) (Submodule.smul_mem _ _ ?_)
    rw [← mul_assoc, mul_assoc (θ i ^ x), ← pow_succ]
    exact monomial_mem _ _ _

/-- **The ordered monomials span.** If `aᵢⱼ = aⱼᵢ = -1`, there are no indices besides `i` and `j`,
and `[2]_(qᵢ)! ≠ 0`, then the elements `θᵢ^x t^y θⱼ^z`, with `t = θⱼ θᵢ - qᵢ⁻¹ θᵢ θⱼ`, span the
half quantum algebra. -/
theorem span_halfGenerator_typeATwo (hij : D.cartan i j = -1) (hji : D.cartan j i = -1)
    (hI : ∀ k, k = i ∨ k = j) (h2 : quantumFactorial qᵢ 2 ≠ 0) :
    Submodule.span K (Set.range fun p : ℕ × ℕ × ℕ => θ i ^ p.1 * t ^ p.2.1 * θ j ^ p.2.2) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  have hx : x ∈ Algebra.adjoin K (Set.range (halfGenerator χ hχ)) := by
    rw [adjoin_range_halfGenerator]
    exact Algebra.mem_top
  -- The span contains `1` and is stable under right multiplication by the generators.
  suffices h : ∀ y ∈ S, y * x ∈ S by simpa using h 1 (by simpa using monomial_mem (q := q) 0 0 0)
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    rcases hI k with rfl | rfl
    exacts [fun _ => mul_generator_left_mem hij hji h2, fun _ => mul_generator_right_mem]
  | algebraMap r =>
    intro y hy
    rw [← Algebra.commutes, ← Algebra.smul_def]
    exact Submodule.smul_mem _ r hy
  | add x y _ _ hx hy => intro z hz; rw [mul_add]; exact add_mem (hx z hz) (hy z hz)
  | mul x y _ _ hx hy => intro z hz; rw [← mul_assoc]; exact hy _ (hx z hz)

end Span

end TauCeti
