/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.GroupTheory.Torsion
import Mathlib.RingTheory.Ideal.Maps

/-!
# Torsion in direct sums and products

A direct sum of torsion additive commutative monoids is torsion: a finite sum of torsion elements
has finite order. Thus a family needs no uniform bound on the orders of its elements.

In contrast, a direct sum or a product of modules `R ⧸ (r ^ e i)` is killed by a single power of `r`
when the exponents `e i` are bounded.

## Main results

* `IsAddTorsion.directSum`: direct sums of torsion additive commutative monoids are torsion.
* `Module.isTorsionBy_directSum_quotient_span_pow`: `⨁ i, R ⧸ (r ^ e i)` is killed by `r ^ n` when
  `e i ≤ n` for all `i`.
* `Module.isTorsionBy_pi_quotient_span_pow`: the same for the product `∀ i, R ⧸ (r ^ e i)`.

## References

* `Module.isTorsionBy_directSum_quotient_span_pow` generalizes `pow_smul_pi_quotient_eq_zero` in the
  file `EnumerativeCombinatorics/FiniteFieldMatrix/CycleIndicator.lean` (C. Defant) of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics) at
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0).
-/

public section

open scoped DirectSum

namespace TauCeti

/-- A direct sum of torsion additive commutative monoids is torsion. -/
theorem _root_.IsAddTorsion.directSum {ι : Type*} {A : ι → Type*}
    [∀ i, AddCommMonoid (A i)] (hA : ∀ i, IsAddTorsion (A i)) :
    IsAddTorsion (⨁ i, A i) := by
  classical
  intro x
  induction x using DirectSum.induction_on with
  | zero => exact IsOfFinAddOrder.zero
  | of i x => exact (DirectSum.of A i).isOfFinAddOrder (hA i x)
  | add x y hx hy => exact hx.add hy

end TauCeti

namespace Module

/-- If `e i ≤ n` for all `i`, the module `⨁ i, R ⧸ (r ^ e i)` is killed by `r ^ n`. -/
theorem isTorsionBy_directSum_quotient_span_pow {R ι : Type*} [CommRing R] (r : R) {e : ι → ℕ}
    {n : ℕ} (he : ∀ i, e i ≤ n) :
    IsTorsionBy R (⨁ i, R ⧸ Ideal.span {r ^ e i}) (r ^ n) := by
  simp_rw [isTorsionBy_iff_mem_annihilator, DirectSum, annihilator_dfinsupp, Submodule.mem_iInf]
  intro i
  rw [Ideal.annihilator_quotient, Ideal.mem_span_singleton]
  exact pow_dvd_pow r (he i)

/-- If `e i ≤ n` for all `i`, the product `∀ i, R ⧸ (r ^ e i)` is killed by `r ^ n`, even when there
are infinitely many factors. -/
theorem isTorsionBy_pi_quotient_span_pow {R ι : Type*} [CommRing R] (r : R) {e : ι → ℕ}
    {n : ℕ} (he : ∀ i, e i ≤ n) :
    IsTorsionBy R (∀ i, R ⧸ Ideal.span {r ^ e i}) (r ^ n) := fun q => funext fun i =>
  (isTorsionBy_quotient_iff _ _).2 (fun x => Ideal.mul_mem_right x _
    (Ideal.mem_span_singleton.2 (pow_dvd_pow r (he i)))) (x := q i)

end Module
