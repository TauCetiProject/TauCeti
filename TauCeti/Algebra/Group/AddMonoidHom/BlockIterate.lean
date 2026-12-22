/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Iterates of block-triangular additive endomorphisms

Given additive monoid homomorphisms `L₀ : M →+ M`, `L₁ : N →+ N`, and `ι : M →+ N`, where `M`
is an additive monoid and `N` is a commutative additive monoid, the block-triangular endomorphism
`T : M × N →+ M × N`, `(x, y) ↦ (L₀ x, ι x + L₁ y)` has explicit `n`-th iterate:

* `(T^[n] (x, y)).1 = L₀^[n] x`,
* `(T^[n] (x, y)).2 = L₁^[n] y + ∑ k ∈ Finset.range n, L₁^[n - 1 - k] (ι (L₀^[k] x))`.

This is the abstract algebraic core of Katz's iterated Čech–Lie–interior expansion
([Kat72, Lemma 3.4.2]) for the lifted Gauss–Manin operator `∇(D)` on the Čech–de Rham total
complex.

## Main definitions

* `AddMonoidHom.blockLowerTriangular`: the block-triangular endomorphism
  `(x, y) ↦ (L₀ x, ι x + L₁ y)` of `M × N`.

## Main results

* `AddMonoidHom.iterate_blockLowerTriangular_fst`: first component of `T^[n] (x, y)` is `L₀^[n] x`.
* `AddMonoidHom.iterate_blockLowerTriangular_snd`: second component of `T^[n] (x, y)` is
  `L₁^[n] y + ∑ k ∈ Finset.range n, L₁^[n - 1 - k] (ι (L₀^[k] x))`.
* `AddMonoidHom.iterate_blockLowerTriangular_snd_zero`: specialization to `y = 0`.
* `AddMonoidHom.iterate_blockLowerTriangular_snd_rev`: equivalent sum indexed by
  `∑ k ∈ Finset.range n, L₁^[k] (ι (L₀^[n - 1 - k] x))`.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), Lemma 3.4.2.
-/

public section

namespace AddMonoidHom

variable {M N : Type*} [AddMonoid M] [AddCommMonoid N]

/-- The block-lower-triangular additive endomorphism `(x, y) ↦ (L₀ x, ι x + L₁ y)` on `M × N`. -/
def blockLowerTriangular (L₀ : M →+ M) (L₁ : N →+ N) (ι : M →+ N) : M × N →+ M × N where
  toFun p := (L₀ p.1, ι p.1 + L₁ p.2)
  map_zero' := by simp
  map_add' p q := by
    ext
    · exact map_add L₀ p.1 q.1
    · simp only [Prod.fst_add, Prod.snd_add, map_add]
      exact add_add_add_comm _ _ _ _

/-- First component of `blockLowerTriangular L₀ L₁ ι (x, y)`. -/
@[simp]
theorem blockLowerTriangular_apply_fst (L₀ : M →+ M) (L₁ : N →+ N) (ι : M →+ N) (p : M × N) :
    (blockLowerTriangular L₀ L₁ ι p).1 = L₀ p.1 :=
  (rfl)

/-- Second component of `blockLowerTriangular L₀ L₁ ι (x, y)`. -/
@[simp]
theorem blockLowerTriangular_apply_snd (L₀ : M →+ M) (L₁ : N →+ N) (ι : M →+ N) (p : M × N) :
    (blockLowerTriangular L₀ L₁ ι p).2 = ι p.1 + L₁ p.2 :=
  (rfl)

/-- The first component of the `n`-th iterate of `blockLowerTriangular L₀ L₁ ι` is `L₀^[n] p.1`. -/
@[simp]
theorem iterate_blockLowerTriangular_fst (L₀ : M →+ M) (L₁ : N →+ N) (ι : M →+ N) (n : ℕ)
    (p : M × N) :
    ((blockLowerTriangular L₀ L₁ ι)^[n] p).1 = L₀^[n] p.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      blockLowerTriangular_apply_fst, ih]

/-- The second component of the `n`-th iterate of `blockLowerTriangular L₀ L₁ ι`:
`(T^[n] p).2 = L₁^[n] p.2 + ∑ k ∈ Finset.range n, L₁^[n - 1 - k] (ι (L₀^[k] p.1))`
([Kat72, Lemma 3.4.2]). -/
theorem iterate_blockLowerTriangular_snd (L₀ : M →+ M) (L₁ : N →+ N) (ι : M →+ N) (n : ℕ)
    (p : M × N) :
    ((blockLowerTriangular L₀ L₁ ι)^[n] p).2 =
      L₁^[n] p.2 + ∑ k ∈ Finset.range n, L₁^[n - 1 - k] (ι (L₀^[k] p.1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', blockLowerTriangular_apply_snd,
      iterate_blockLowerTriangular_fst, ih, map_add, map_sum, Finset.sum_range_succ]
    have hsum : ∑ k ∈ Finset.range n, L₁ (L₁^[n - 1 - k] (ι (L₀^[k] p.1))) =
        ∑ k ∈ Finset.range n, L₁^[n - k] (ι (L₀^[k] p.1)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hlt : k < n := Finset.mem_range.mp hk
      rw [← Function.iterate_succ_apply' L₁, show (n - 1 - k).succ = n - k by omega]
    simp only [Nat.add_sub_cancel, Nat.sub_self, Function.iterate_zero_apply,
      ← Function.iterate_succ_apply' L₁ n p.2, hsum]
    rw [add_comm, add_assoc]

/-- Specialization of `iterate_blockLowerTriangular_snd` to `p = (x, 0)`. -/
theorem iterate_blockLowerTriangular_snd_zero (L₀ : M →+ M) (L₁ : N →+ N) (ι : M →+ N) (n : ℕ)
    (x : M) :
    ((blockLowerTriangular L₀ L₁ ι)^[n] (x, 0)).2 =
      ∑ k ∈ Finset.range n, L₁^[n - 1 - k] (ι (L₀^[k] x)) := by
  have hzero : L₁^[n] 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
  rw [iterate_blockLowerTriangular_snd, hzero, zero_add]

/-- Reversed-index form of `iterate_blockLowerTriangular_snd`:
`(T^[n] p).2 = L₁^[n] p.2 + ∑ k ∈ Finset.range n, L₁^[k] (ι (L₀^[n - 1 - k] p.1))`. -/
theorem iterate_blockLowerTriangular_snd_rev (L₀ : M →+ M) (L₁ : N →+ N) (ι : M →+ N) (n : ℕ)
    (p : M × N) :
    ((blockLowerTriangular L₀ L₁ ι)^[n] p).2 =
      L₁^[n] p.2 + ∑ k ∈ Finset.range n, L₁^[k] (ι (L₀^[n - 1 - k] p.1)) := by
  rw [iterate_blockLowerTriangular_snd, ← Finset.sum_range_reflect]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hlt : k < n := Finset.mem_range.mp hk
  rw [show n - 1 - (n - 1 - k) = k by omega]

end AddMonoidHom
