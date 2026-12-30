/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.Solvable

/-!
# Brackets and the derived series under extension of scalars

Let `L` be a Lie algebra over a commutative ring `R`, and let `A` be a commutative `R`-algebra.
In the extension of scalars `A ⊗[R] L`:

* For any Lie ideal `I` of `L`, any Lie submodule `N` of an `L`-module `M`, and any coefficients
  `a, b ∈ A`, pushing `⁅I, N⁆` forward along `m ↦ (a * b) ⊗ m` gives the `R`-span of the brackets
  `⁅a ⊗ y, b ⊗ n⁆` with `y ∈ I` and `n ∈ N`. In particular, for every `x ∈ ⁅L, L⁆`, the tensor
  `(a * b) ⊗ x` is an `R`-linear combination of brackets `⁅a ⊗ y, b ⊗ z⁆`. The coefficient
  factorization `a * b` is arbitrary, which is what lets loop and current algebras split a mode or
  a current of high order into brackets of modes or currents of lower order.
* Viewed as a Lie algebra over the base ring `R`, the `k`-th term of the derived series of
  `A ⊗[R] L` has the same elements as `(derivedSeries R L k).baseChange A`. In particular, if
  `derivedSeries R L k = ⊤` then `derivedSeries R (A ⊗[R] L) k = ⊤`; for `k = 1`, extension of
  scalars preserves perfection (`derivedSeries R L 1 = ⊤`) over `R`, not only over `A`.

## Main results

* `TauCeti.LieAlgebra.ExtendScalars.map_mk_mul_lie`: pushing `⁅I, N⁆` forward along
  `m ↦ (a * b) ⊗ m` gives the `R`-span of `{⁅a ⊗ y, b ⊗ n⁆ | y ∈ I, n ∈ N}`.
* `TauCeti.LieAlgebra.ExtendScalars.mul_tmul_mem_span_lie`: for `x ∈ ⁅L, L⁆`, `(a * b) ⊗ x` lies
  in the `R`-span of the brackets `⁅a ⊗ y, b ⊗ z⁆`.
* `TauCeti.LieAlgebra.ExtendScalars.mem_derivedSeries_iff_mem_baseChange`: membership in
  `derivedSeries R (A ⊗[R] L) k` agrees with membership in `(derivedSeries R L k).baseChange A`.
* `TauCeti.LieAlgebra.ExtendScalars.derivedSeries_eq_top`: if `derivedSeries R L k = ⊤`, then
  `derivedSeries R (A ⊗[R] L) k = ⊤`.
-/

public section

open scoped TensorProduct

namespace TauCeti.LieAlgebra.ExtendScalars

open _root_.LieAlgebra

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L]

/-- Pushing the bracket submodule `⁅I, N⁆` forward along `m ↦ (a * b) ⊗ m` gives the `R`-span of
the brackets `⁅a ⊗ y, b ⊗ n⁆` with `y ∈ I` and `n ∈ N`. -/
theorem map_mk_mul_lie {M : Type*} [AddCommGroup M] [Module R M] [LieRingModule L M]
    [LieModule R L M] (a b : A) (I : LieIdeal R L) (N : LieSubmodule R L M) :
    (⁅I, N⁆).toSubmodule.map (TensorProduct.mk R A M (a * b)) =
      Submodule.span R {u | ∃ y ∈ I, ∃ n ∈ N, ⁅(a ⊗ₜ[R] y : A ⊗[R] L), b ⊗ₜ[R] n⁆ = u} := by
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.map_span]
  congr 1
  ext u
  simp [TensorProduct.mk_apply, ExtendScalars.bracket_tmul]

/-- **Tensors from the derived ideal are sums of brackets with prescribed coefficients.** For any
`x ∈ ⁅L, L⁆` and coefficients `a, b ∈ A`, the pure tensor `(a * b) ⊗ x` lies in the `R`-span of
the brackets `⁅a ⊗ y, b ⊗ z⁆`. -/
theorem mul_tmul_mem_span_lie (a b : A) {x : L} (hx : x ∈ derivedSeries R L 1) :
    ((a * b) ⊗ₜ[R] x : A ⊗[R] L) ∈
      Submodule.span R {u | ∃ y z : L, ⁅(a ⊗ₜ[R] y : A ⊗[R] L), b ⊗ₜ[R] z⁆ = u} := by
  have h := map_mk_mul_lie a b (⊤ : LieIdeal R L) (⊤ : LieSubmodule R L L)
  simp only [LieSubmodule.mem_top, true_and] at h
  rw [← h]
  exact Submodule.mem_map_of_mem <| (LieSubmodule.mem_toSubmodule ..).mpr <| by
    simpa only [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero] using hx

/-- **Membership in the derived series of a scalar extension over the base ring.** Viewed as a Lie
algebra over `R`, the `k`-th term of the derived series of `A ⊗[R] L` has the same elements as
`(derivedSeries R L k).baseChange A` (which Mathlib's `LieAlgebra.derivedSeries_baseChange`
identifies with `derivedSeries A (A ⊗[R] L) k`). -/
@[simp]
theorem mem_derivedSeries_iff_mem_baseChange (k : ℕ) (x : A ⊗[R] L) :
    x ∈ derivedSeries R (A ⊗[R] L) k ↔ x ∈ (derivedSeries R L k).baseChange A := by
  rw [← SetLike.mem_coe, LieIdeal.coe_derivedSeries_eq_int,
    ← LieIdeal.coe_derivedSeries_eq_int (R := A), derivedSeries_baseChange, SetLike.mem_coe]

/-- If the `k`-th term of the derived series of `L` is `⊤`, then so is the `k`-th term of the
derived series of `A ⊗[R] L` viewed as a Lie algebra over `R`. In particular, for `k = 1`,
extension of scalars preserves perfection (`derivedSeries R L 1 = ⊤`) over the base ring. -/
theorem derivedSeries_eq_top {k : ℕ} (hL : derivedSeries R L k = ⊤) :
    derivedSeries R (A ⊗[R] L) k = ⊤ := by
  ext x
  simp [hL]

end TauCeti.LieAlgebra.ExtendScalars
