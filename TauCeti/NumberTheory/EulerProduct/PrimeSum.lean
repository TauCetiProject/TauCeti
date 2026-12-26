/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.EulerProduct.NormSum

/-!
# Prime sums of Satake parameters from the analytic behaviour of an Euler product

Fix for every rational prime `p` finitely many complex numbers `α p j`, `j ∈ ι`, of modulus at
most `1`; these are the (unitarily normalized) Satake parameters of a unitary representation `ρ`
of a compact group at the Frobenius class `x_p`, and `∑ j, α p j` is the character value
`χ_ρ(x_p)`. Their Euler product is

`L(s) = ∏_p ∏_j (1 - α p j p ^ (-s))⁻¹`,

which converges absolutely on `Re s > 1`. Suppose that `L(s) = (s - 1) ^ (-c) M(s)` there, with
`c ∈ ℤ` and `M` holomorphic and nonvanishing at every point of the closed half-plane `Re s ≥ 1`:
so `L` continues to a neighbourhood of `Re s ≥ 1` with no zeros or poles there except one of order
`-c` at `s = 1`. Then

`∑_{p ≤ x} ∑ j, α p j = c x / log x + o(x / log x)`.

This is the analytic half of Serre's equidistribution criterion (Kedlaya, Theorem 24.2), for the
sequence indexed by the rational primes: applied to every nontrivial irreducible representation of
the compact group, with `c = 0`, it gives the vanishing of the averages of the nontrivial
characters over the Frobenius classes. For the trivial character, `ζ(s)` has `c = 1`, and the
statement is the prime number theorem.

It is the case `N p = p` of `TauCeti.tendsto_finsum_mul_log_div_of_hasProd_inv_prod_one_sub`, for
families with arbitrary integer norms: the scalar Euler product is then `ζ(s)`, which is
`(s - 1)⁻¹` times the entire function `riemannZeta₁`, nonvanishing on `Re s ≥ 1`.

## Main results

* `TauCeti.tendsto_sum_primesLE_mul_log_div_of_hasProd_inv_prod_one_sub`: under the hypotheses
  above, `(∑_{p ≤ x} ∑ j, α p j) · log x / x → c`.

## References

* K. S. Kedlaya, *Notes on analytic number theory*, §24.2.
* J.-P. Serre, *Abelian `l`-adic representations and elliptic curves*, Chapter I, Appendix.
-/

public section

open Filter Finset Complex
open scoped Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] {α : Nat.Primes → ι → ℂ}

/-- `riemannZeta₁ = (s - 1) ζ(s)` does not vanish on the closed half-plane `Re s ≥ 1`. -/
private lemma riemannZeta₁_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta₁ s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · simp [riemannZeta₁_one]
  · intro h
    exact riemannZeta_ne_zero_of_one_le_re hs (by rw [riemannZeta_eq_inv_sub_mul hs1, h, mul_zero])

/-- **Prime sums of Satake parameters from the Euler product** (Kedlaya, Theorem 24.2, for the
sequence indexed by the rational primes). Let `α p j`, `j ∈ ι`, be complex numbers of modulus at
most `1`, and suppose that the Euler product `∏_p ∏_j (1 - α p j p ^ (-s))⁻¹` equals
`(s - 1) ^ (-c) M(s)` on `Re s > 1`, where `c ∈ ℤ` and `M` is holomorphic and nonvanishing at
every point of the closed half-plane `Re s ≥ 1`. Then the sums `∑_{p ≤ x} ∑ j, α p j` over the
primes `p ≤ x` are `c x / log x + o(x / log x)`. -/
theorem tendsto_sum_primesLE_mul_log_div_of_hasProd_inv_prod_one_sub (hα : ∀ p j, ‖α p j‖ ≤ 1)
    {M : ℂ → ℂ} {c : ℤ}
    (hM : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ M s) (hM0 : ∀ s : ℂ, 1 ≤ s.re → M s ≠ 0)
    (hprod : ∀ s : ℂ, 1 < s.re →
      HasProd (fun p : Nat.Primes ↦ (∏ j, (1 - α p j * (p : ℂ) ^ (-s)))⁻¹)
        ((s - 1) ^ (-c) * M s)) :
    Tendsto (fun x : ℝ ↦
      (∑ p ∈ ((Nat.primesLE ⌊x⌋₊).subtype Nat.Prime : Finset Nat.Primes), ∑ j, α p j) *
        (Real.log x : ℂ) / x)
      atTop (𝓝 c) := by
  have h := tendsto_finsum_mul_log_div_of_hasProd_inv_prod_one_sub (N := fun p : Nat.Primes ↦ p)
    (fun p ↦ p.prop.ne_zero) hα (fun s _ ↦ differentiable_riemannZeta₁.analyticAt s)
    (fun s hs ↦ riemannZeta₁_ne_zero_of_one_le_re hs) (fun s hs ↦ ?_) hM hM0 hprod
  · refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [← finsum_mem_coe_finset]
    refine congrArg (· * (Real.log x : ℂ) / x) (finsum_congr fun p ↦ finsum_congr_Prop ?_
      fun _ ↦ rfl)
    have : p ∈ ((Nat.primesLE ⌊x⌋₊).subtype Nat.Prime : Finset Nat.Primes) ↔
        ((p : ℕ) : ℝ) ≤ x :=
      ⟨fun h ↦ (Nat.le_floor_iff hx).1 (Nat.mem_primesLE.1 (Finset.mem_subtype.1 h)).1,
        fun h ↦ Finset.mem_subtype.2 (Nat.mem_primesLE.2 ⟨(Nat.le_floor_iff hx).2 h, p.prop⟩)⟩
    exact propext (Finset.mem_coe.trans this).symm
  · have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
    rw [← riemannZeta_eq_inv_sub_mul hs1]
    exact riemannZeta_eulerProduct_hasProd hs

end TauCeti
