/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Inductions

/-!
# Algebraic identities for the resolvent

For an element `a` of an `R`-algebra `A`, Mathlib's resolvent is `resolvent a r = (r1 - a)⁻¹`,
with the junk value `0` on the spectrum. This file records algebraic identities used when
integrating resolvents: on the resolvent set, multiplication by the scalar `r` gives
`r (r1 - a)⁻¹ = 1 + a (r1 - a)⁻¹`, so that over a field `(r1 - a)⁻¹ - r⁻¹1 = r⁻¹ a (r1 - a)⁻¹`
for `r ≠ 0`. The first resolvent identity
`(r1 - a)⁻¹ - (s1 - a)⁻¹ = (s - r) (r1 - a)⁻¹ (s1 - a)⁻¹` turns products of resolvents into
differences. For a polynomial `q`, `q(r) (r1 - a)⁻¹` differs from `q(a) (r1 - a)⁻¹` by a polynomial
in `r` of degree less than that of `q`; so if `q(a) = 0`, the resolvent is this polynomial divided
by `q(r)` wherever `q(r)` is a unit. Every element commuting with `a` commutes with all resolvents
of `a`, unital algebra homomorphisms preserve the resolvent on the resolvent set, and conjugation by
a unit conjugates the resolvent. Over a field the resolvent of a scalar `c1` at `r` is
`(r - c)⁻¹1`.
-/

public section

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

namespace spectrum

/-- On the resolvent set, `r (r1 - a)⁻¹ = 1 + a (r1 - a)⁻¹`. -/
theorem smul_resolvent_eq_one_add_mul_resolvent {a : A} {r : R} (hr : r ∈ resolventSet R a) :
    r • resolvent a r = 1 + a * resolvent a r := by
  have h := Ring.mul_inverse_cancel _ (mem_resolventSet_iff.mp hr)
  rw [← resolvent, sub_mul, ← Algebra.smul_def, sub_eq_iff_eq_add] at h
  exact h

/-- Over a field, on the resolvent set and away from `0`,
`(r1 - a)⁻¹ - r⁻¹1 = r⁻¹ a (r1 - a)⁻¹`. -/
theorem resolvent_sub_inv_smul_one {𝕜 : Type*} [Field 𝕜] [Algebra 𝕜 A] {a : A} {r : 𝕜}
    (hr : r ∈ resolventSet 𝕜 a) (hr0 : r ≠ 0) :
    resolvent a r - r⁻¹ • (1 : A) = r⁻¹ • (a * resolvent a r) := by
  have h : a * resolvent a r = r • resolvent a r - 1 := by
    rw [smul_resolvent_eq_one_add_mul_resolvent hr]
    abel
  rw [h, smul_sub, smul_smul, inv_mul_cancel₀ hr0, one_smul]

/-- Over a field, the resolvent of a scalar is a scalar: `(r1 - c1)⁻¹ = (r - c)⁻¹1`, also for
`r = c`, where both sides are `0`. -/
@[simp]
theorem resolvent_algebraMap {𝕜 : Type*} [Field 𝕜] [Algebra 𝕜 A] (c r : 𝕜) :
    resolvent (algebraMap 𝕜 A c) r = algebraMap 𝕜 A (r - c)⁻¹ := by
  rcases eq_or_ne r c with rfl | h
  · simp [resolvent]
  · rw [resolvent, ← map_sub, ← (isUnit_iff_ne_zero.2 (sub_ne_zero.2 h)).map_ringInverse,
      Ring.inverse_eq_inv']

/-- **The first resolvent identity.** For `r` and `s` in the resolvent set of `a`,
`(r1 - a)⁻¹ - (s1 - a)⁻¹ = (s - r) (r1 - a)⁻¹ (s1 - a)⁻¹`. -/
theorem resolvent_sub_resolvent_eq_smul_mul {S : Type*} [CommRing S] [Algebra S A] {a : A}
    {r s : S} (hr : r ∈ resolventSet S a) (hs : s ∈ resolventSet S a) :
    resolvent a r - resolvent a s = (s - r) • (resolvent a r * resolvent a s) := by
  rw [resolvent, resolvent, Ring.inverse_sub_inverse
      (iff_of_true (mem_resolventSet_iff.mp hr) (mem_resolventSet_iff.mp hs)),
    sub_sub_sub_cancel_right, ← map_sub, Algebra.smul_def, mul_assoc, Algebra.left_comm]

open Polynomial in
/-- **The resolvent as a rational function.** For a polynomial `q` of degree at most `n` and `r` in
the resolvent set of `a`,
`q(r) (r1 - a)⁻¹ = q(a) (r1 - a)⁻¹ + ∑_{i < n} rⁱ qᵢ₊₁(a)`,
where `qⱼ = divX^[j] q` is `q` with its `j` lowest coefficients removed and the others shifted
down. If `q(a) = 0` and `q(r)` is a unit, this writes the resolvent as a polynomial in `r` divided
by `q(r)`. -/
theorem eval_smul_resolvent {a : A} {r : R} (hr : r ∈ resolventSet R a) {q : R[X]} {n : ℕ}
    (hq : q.natDegree ≤ n) :
    q.eval r • resolvent a r = aeval a q * resolvent a r +
      ∑ i ∈ Finset.range n, r ^ i • aeval a (divX^[i + 1] q) := by
  induction n generalizing q with
  | zero =>
    rw [eq_C_of_natDegree_le_zero hq]
    simp [Algebra.smul_def]
  | succ n ih =>
    have hd : q.divX.natDegree ≤ n := by
      rw [natDegree_divX_eq_natDegree_tsub_one]
      omega
    -- Split `q = divX q * X + C (q.coeff 0)` and evaluate at `r` and at `a`.
    have hqr : q.eval r = q.divX.eval r * r + q.coeff 0 := by
      simpa using (congrArg (eval r) (divX_mul_X_add q)).symm
    have hqa : aeval a q = aeval a q.divX * a + algebraMap R A (q.coeff 0) := by
      simpa using (congrArg (aeval a) (divX_mul_X_add q)).symm
    set S := ∑ i ∈ Finset.range n, r ^ i • aeval a (divX^[i + 1] q.divX)
    calc q.eval r • resolvent a r
        = r • (q.divX.eval r • resolvent a r) + q.coeff 0 • resolvent a r := by
          rw [hqr, add_smul, mul_comm, mul_smul]
      _ = aeval a q.divX * (r • resolvent a r) + r • S + q.coeff 0 • resolvent a r := by
          rw [ih hd, smul_add, mul_smul_comm]
      -- Use `r (r1 - a)⁻¹ = 1 + a (r1 - a)⁻¹` and recombine `q(a)`.
      _ = aeval a q * resolvent a r + (aeval a q.divX + r • S) := by
          rw [smul_resolvent_eq_one_add_mul_resolvent hr, hqa, mul_add, mul_one, add_mul,
            mul_assoc, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
          abel
      -- Shift the index of the sum.
      _ = _ := by
          simp only [S, Finset.sum_range_succ', Finset.smul_sum, smul_smul, ← pow_succ',
            Function.iterate_succ_apply, Function.iterate_zero_apply, pow_zero, one_smul]
          abel

/-- The resolvent of a conjugate `u a u⁻¹` by a unit `u` is the conjugate of the resolvent:
`(r1 - u a u⁻¹)⁻¹ = u (r1 - a)⁻¹ u⁻¹`, also on the spectrum, where both sides are `0`. -/
@[simp]
theorem resolvent_units_conjugate (a : A) (u : Aˣ) (r : R) :
    resolvent (↑u * a * ↑u⁻¹) r = ↑u * resolvent a r * ↑u⁻¹ := by
  have hconj : algebraMap R A r - ↑u * a * ↑u⁻¹ = ↑u * (algebraMap R A r - a) * ↑u⁻¹ := by
    rw [mul_sub, sub_mul, ← Algebra.commutes, Units.mul_inv_cancel_right]
  rw [resolvent, resolvent, hconj]
  by_cases hu : IsUnit (algebraMap R A r - a)
  · obtain ⟨v, hv⟩ := hu
    rw [← hv, ← Units.val_mul, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit]
    simp [mul_assoc]
  · rw [Ring.inverse_non_unit _ hu, mul_zero, zero_mul, Ring.inverse_non_unit]
    rwa [Units.isUnit_mul_units, Units.isUnit_units_mul]

end spectrum

/-- An element commuting with `a` commutes with every resolvent of `a`. -/
theorem Commute.resolvent_right {a b : A} (h : Commute b a) (r : R) :
    Commute b (resolvent a r) := by
  have h' : Commute b (algebraMap R A r - a) := (Algebra.commute_algebraMap_right r b).sub_right h
  rw [resolvent]
  by_cases hu : IsUnit (algebraMap R A r - a)
  · obtain ⟨u, hu⟩ := hu
    rw [← hu] at h' ⊢
    rw [Ring.inverse_unit]
    exact h'.units_inv_right
  · rw [Ring.inverse_non_unit _ hu]
    exact Commute.zero_right b

/-- A unital algebra homomorphism preserves the resolvent on the resolvent set. -/
theorem AlgHom.map_resolvent {F B : Type*} [Ring B] [Algebra R B] [FunLike F A B]
    [AlgHomClass F R A B] (φ : F) {a : A} {r : R} (hr : r ∈ resolventSet R a) :
    φ (resolvent a r) = resolvent (φ a) r := by
  rw [resolvent, resolvent, (spectrum.mem_resolventSet_iff.mp hr).map_ringInverse φ,
    map_sub, AlgHomClass.commutes]
