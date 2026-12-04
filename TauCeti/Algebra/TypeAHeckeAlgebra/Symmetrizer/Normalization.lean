/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Basic
public import TauCeti.GroupTheory.Perm.Poincare

/-!
# The quantum-factorial normalization of the full Hecke symmetrizer

For the symmetric group on all `n` letters, the weighted parabolic sum at any root `a`
of the Hecke quadratic relation has quasi-idempotence scalar
`∏ d ∈ Icc 1 n, (1 + a² + ⋯ + a^(2*(d-1)))`. In particular, this gives the
normalization of the row q-symmetrizer at `a = q`.
This formula also holds when this quantum factorial vanishes: no invertibility
or genericity hypothesis is imposed.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, Section 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

/-- The full weighted parabolic sum at a root of the Hecke quadratic relation squares to
the quantum factorial at `a²` times itself, even when this scalar is zero. -/
theorem parabolicEigenSum_univ_mul_self_eq_prod {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ)
    {a : R} (ha : a * a = ((q : R) - ↑q⁻¹) * a + 1) :
    parabolicEigenSum (permCoxeterSystem n) Set.univ a *
        parabolicEigenSum (permCoxeterSystem n) Set.univ a =
      (∏ d ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range d, a ^ (2 * j)) •
        parabolicEigenSum (q := q) (permCoxeterSystem n) Set.univ a := by
  rw [parabolicEigenSum_univ_mul_self _ ha]
  congr 1
  simpa only [pow_mul] using sum_pow_permCoxeterSystem_length (a ^ 2) n

/-- The full row q-symmetrizer squares to the quantum factorial times itself,
including at parameters for which the quantum factorial is zero. -/
theorem parabolicEigenSum_univ_q_mul_self {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) :
    parabolicEigenSum (permCoxeterSystem n) Set.univ (q : R) *
        parabolicEigenSum (permCoxeterSystem n) Set.univ (q : R) =
      (∏ d ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range d, (q : R) ^ (2 * j)) •
        parabolicEigenSum (q := q) (permCoxeterSystem n) Set.univ (q : R) := by
  apply parabolicEigenSum_univ_mul_self_eq_prod
  simp [sub_mul]

/-- On two strands, the full weighted symmetrizer is `1 + a • T₀`, for every weight `a`. -/
theorem parabolicEigenSum_univ_two {R : Type*} [CommRing R] {q : Rˣ} (a : R) :
    parabolicEigenSum (q := q) (permCoxeterSystem 2) Set.univ a =
      1 + a • T q (0 : Fin (2 - 1)) := by
  classical
  let cs := permCoxeterSystem 2
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, cs.simple 0} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair (cs.simple_ne_one 0).symm, Fintype.card_perm,
      Fintype.card_fin, Nat.factorial_two]
  let := Fintype.ofFinite (cs.parabolic Set.univ)
  rw [parabolicEigenSum_eq_sum,
    cs.sum_parabolic_univ (fun w ↦ a ^ cs.length w • Tw q cs w), hu]
  rw [Finset.sum_insert (Finset.notMem_singleton.mpr (cs.simple_ne_one 0).symm),
    Finset.sum_singleton]
  simp only [CoxeterSystem.length_one, pow_zero, Tw_one, one_smul,
    CoxeterSystem.length_simple, pow_one, Tw_simple]

end TauCeti.TypeAHeckeAlgebra
