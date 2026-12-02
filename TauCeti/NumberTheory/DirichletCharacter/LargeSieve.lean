/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.NumberTheory.DirichletCharacter.GaussSum

/-!
# Primitive character sums and exponential sums at one modulus

Let `χ` be a primitive Dirichlet character modulo `q`. Its values are recovered from the additive
characters of `ZMod q` through the Gauss sum of `χ⁻¹`:
`τ(χ⁻¹) χ(n) = ∑_{u ∈ (ZMod q)ˣ} χ⁻¹(u) e(u n / q)`
(`DirichletCharacter.IsPrimitive.gaussSum_inv_mul_apply_eq_sum_units`). Hence a weighted character
sum `∑_i a_i χ(n_i)` over finitely many integer frequencies `n_i`, multiplied by `τ(χ⁻¹)`, is the
`χ⁻¹`-transform of the values `S(u / q)` of the exponential sum `S(t) = ∑_i a_i e(n_i t)` at the
reduced fractions with denominator `q`. Orthogonality of the characters modulo `q` and
`|τ(χ⁻¹)| ^ 2 = q` then give
`(q / φ(q)) ∑_{χ primitive mod q} |∑_i a_i χ(n_i)| ^ 2 ≤ ∑_{u ∈ (ZMod q)ˣ} |S(u / q)| ^ 2`,
the single-modulus step of the Bombieri–Davenport reduction of the large sieve for primitive
characters to the additive large sieve. The frequencies are arbitrary integers: the statements
cover intervals `M + 1, …, M + H` in any indexing.

## Main results

* `DirichletCharacter.IsPrimitive.gaussSum_inv_mul_sum_eq`: the Gauss expansion of a weighted
  character sum, with the standard additive character.
* `DirichletCharacter.sum_norm_sum_units_inv_mul_sq`: Parseval's identity
  `∑_χ |∑_u χ⁻¹(u) F(u)| ^ 2 = φ(q) ∑_u |F(u)| ^ 2` over all characters modulo `q`.
* `DirichletCharacter.div_totient_mul_sum_isPrimitive_norm_sum_sq_le`: the inequality displayed
  above.

## References

* K. S. Kedlaya, *Notes on analytic number theory*, Chapter 16, §16.2, proof of Theorem 16.2.
-/

public section

open Finset

namespace DirichletCharacter

variable {q : ℕ} [NeZero q]

/-- **Gauss expansion of a finite character sum.** For a primitive Dirichlet character `χ` modulo
`q`, a finite set `s` of indices, coefficients `a i` and integer frequencies `n i`,
`τ(χ⁻¹) ∑_{i ∈ s} a_i χ(n_i) = ∑_u χ⁻¹(u) S(u.val / q)`, where `τ` is the Gauss sum for the
standard additive character and `S(t) = ∑_{i ∈ s} a_i e(n_i t)`. -/
theorem IsPrimitive.gaussSum_inv_mul_sum_eq {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    {ι : Type*} (s : Finset ι) (a : ι → ℂ) (n : ι → ℤ) :
    gaussSum χ⁻¹ ZMod.stdAddChar * ∑ i ∈ s, a i * χ (n i : ZMod q) =
      ∑ u : (ZMod q)ˣ, χ⁻¹ u * ∑ i ∈ s, a i *
        (Real.fourierChar ((n i : ℝ) * (((u : ZMod q).val : ℝ) / q)) : ℂ) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, hχ.gaussSum_inv_mul_apply_eq_sum_units, mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [ZMod.stdAddChar_mul_intCast, mul_left_comm]

/-- **Parseval's identity over the Dirichlet characters modulo `q`.** For every function `F` on
the units of `ZMod q`, `∑_χ |∑_u χ⁻¹(u) F(u)| ^ 2 = φ(q) ∑_u |F(u)| ^ 2`, the outer sum being over
all Dirichlet characters modulo `q`. -/
theorem sum_norm_sum_units_inv_mul_sq (F : (ZMod q)ˣ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ u : (ZMod q)ˣ, χ⁻¹ u * F u‖ ^ 2 =
      q.totient * ∑ u : (ZMod q)ˣ, ‖F u‖ ^ 2 := by
  have key : ∑ χ : DirichletCharacter ℂ q,
      (∑ u : (ZMod q)ˣ, χ⁻¹ u * F u) * (starRingEnd ℂ) (∑ v : (ZMod q)ˣ, χ⁻¹ v * F v) =
        q.totient * ∑ u : (ZMod q)ˣ, F u * (starRingEnd ℂ) (F u) := by
    have hterm (χ : DirichletCharacter ℂ q) :
        (∑ u : (ZMod q)ˣ, χ⁻¹ u * F u) * (starRingEnd ℂ) (∑ v : (ZMod q)ˣ, χ⁻¹ v * F v) =
          ∑ u : (ZMod q)ˣ, ∑ v : (ZMod q)ˣ,
            F u * (starRingEnd ℂ) (F v) * (χ ((u : ZMod q))⁻¹ * χ v) := by
      rw [map_sum, sum_mul_sum]
      refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
      have hconj : (starRingEnd ℂ) (χ⁻¹ (v : ZMod q)) = χ v := by
        rw [starRingEnd_apply, MulChar.star_apply', inv_inv]
      have hinv : χ⁻¹ (u : ZMod q) = χ (u : ZMod q)⁻¹ := by
        rw [MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
      rw [map_mul, hconj, hinv]
      ring
    simp_rw [hterm]
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset (DirichletCharacter ℂ q))), ← mul_sum,
      sum_char_inv_mul_char_eq ℂ (Units.isUnit _), Units.val_inj, mul_ite, mul_zero,
      sum_ite_eq, mem_univ, ite_true, mul_sum]
    exact sum_congr rfl fun u _ ↦ mul_comm _ _
  have hcast : ((∑ χ : DirichletCharacter ℂ q, ‖∑ u : (ZMod q)ˣ, χ⁻¹ u * F u‖ ^ 2 : ℝ) : ℂ) =
      ((q.totient * ∑ u : (ZMod q)ˣ, ‖F u‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [← Complex.mul_conj']
    exact key
  exact_mod_cast hcast

/-- **Primitive character energy at one modulus.** For every finite set `s` of indices,
coefficients `a i` and integer frequencies `n i`,
`(q / φ(q)) ∑_χ |∑_{i ∈ s} a_i χ(n_i)| ^ 2 ≤ ∑_u |S(u.val / q)| ^ 2`, where `χ` runs over the
primitive Dirichlet characters modulo `q`, `u` over the units of `ZMod q`, and
`S(t) = ∑_{i ∈ s} a_i e(n_i t)`. -/
theorem div_totient_mul_sum_isPrimitive_norm_sum_sq_le
    [DecidablePred fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive] {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) (n : ι → ℤ) :
    (q : ℝ) / q.totient * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
        ‖∑ i ∈ s, a i * χ (n i : ZMod q)‖ ^ 2 ≤
      ∑ u : (ZMod q)ˣ, ‖∑ i ∈ s, a i *
        (Real.fourierChar ((n i : ℝ) * (((u : ZMod q).val : ℝ) / q)) : ℂ)‖ ^ 2 := by
  set S : (ZMod q)ˣ → ℂ := fun u ↦ ∑ i ∈ s, a i *
    (Real.fourierChar ((n i : ℝ) * (((u : ZMod q).val : ℝ) / q)) : ℂ)
  have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.2 (Nat.totient_pos.2 (NeZero.pos q))
  have hprim (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
      (q : ℝ) * ‖∑ i ∈ s, a i * χ (n i : ZMod q)‖ ^ 2 =
        ‖∑ u : (ZMod q)ˣ, χ⁻¹ u * S u‖ ^ 2 := by
    rw [← hχ.gaussSum_inv_mul_sum_eq, norm_mul, mul_pow,
      hχ.inv.norm_gaussSum (ZMod.isPrimitive_stdAddChar q), Real.sq_sqrt (Nat.cast_nonneg q)]
  calc (q : ℝ) / q.totient * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
        (·.IsPrimitive), ‖∑ i ∈ s, a i * χ (n i : ZMod q)‖ ^ 2
      = (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
          ‖∑ u : (ZMod q)ˣ, χ⁻¹ u * S u‖ ^ 2) / q.totient := by
        rw [div_mul_eq_mul_div, mul_sum]
        exact congrArg (· / (q.totient : ℝ))
          (sum_congr rfl fun χ hχ ↦ hprim χ (mem_filter.1 hχ).2)
    _ ≤ (∑ χ : DirichletCharacter ℂ q, ‖∑ u : (ZMod q)ˣ, χ⁻¹ u * S u‖ ^ 2) / q.totient :=
        div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ ↦ sq_nonneg _) hφ.le
    _ = ∑ u : (ZMod q)ˣ, ‖S u‖ ^ 2 := by
        rw [sum_norm_sum_units_inv_mul_sq, mul_div_cancel_left₀ _ hφ.ne']

open Classical in
/-- The energy inequality for the consecutive frequencies `M + 1, …, M + H`, the form of the
large sieve for intervals: the index set is `Finset.range H` and `n j = M + j + 1`. -/
example (M : ℤ) (H : ℕ) (a : ℕ → ℂ) :
    (q : ℝ) / q.totient * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
        ‖∑ j ∈ range H, a j * χ ((M + j + 1 : ℤ) : ZMod q)‖ ^ 2 ≤
      ∑ u : (ZMod q)ˣ, ‖∑ j ∈ range H, a j *
        (Real.fourierChar (((M + j + 1 : ℤ) : ℝ) * (((u : ZMod q).val : ℝ) / q)) : ℂ)‖ ^ 2 :=
  div_totient_mul_sum_isPrimitive_norm_sum_sq_le (range H) a fun j ↦ M + j + 1

end DirichletCharacter
