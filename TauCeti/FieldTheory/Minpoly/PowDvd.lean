/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.Separable

/-!
# Powers of a separable minimal polynomial

Let `K` be a field, `L` a commutative `K`-algebra (for instance a field extension of `K`), and
`x ∈ L` separable over `K`. Then `x` is a simple root of `minpoly K x`, so the multiplicity of `x`
as a root of a polynomial `p ∈ K[X]` is the multiplicity of `minpoly K x` as a factor of `p`:
`minpoly K x ^ m` divides `p` if and only if `(X - x) ^ m` divides `p` in `L[X]`.
For `m = 1` this reduces to `minpoly.dvd_iff`.

Comparing degrees, the multiplicity of `x` as a root of a nonzero `p` times the degree of
`minpoly K x` is at most the degree of `p`. Over a perfect field every algebraic element is
separable, so a root of `p` whose multiplicity exceeds half the degree of `p` has a minimal
polynomial of degree one, and lies in `K`. This is how a rational matrix with an eigenspace of
dimension more than half its size is seen to have a rational eigenvalue.

In Thue's method of Diophantine approximation this turns high-order vanishing of a polynomial with
rational coefficients at an algebraic number `α` into divisibility by a power of the minimal
polynomial of `α`, and hence into a lower bound for its degree.

Separability is needed: over a field `K` of characteristic `p` containing an element `a` which is
not a `p`-th power, a `p`-th root `x` of `a` has `minpoly K x = X ^ p - a = (X - x) ^ p`, so
`(X - x) ^ p` divides `minpoly K x` while `minpoly K x ^ p` does not.

## Main results

* `minpoly.pow_dvd_iff`: for `x` separable over `K`, a polynomial `p ∈ K[X]` is divisible by
  `minpoly K x ^ m` if and only if `(X - x) ^ m` divides `p` in `L[X]`.
* `minpoly.rootMultiplicity_mul_natDegree_le`: for `x` separable over `K` and `p ≠ 0`, the
  multiplicity of `x` as a root of `p` times the degree of `minpoly K x` is at most `p.natDegree`.
* `TauCeti.mem_range_algebraMap_of_natDegree_lt_two_mul_rootMultiplicity`: over a perfect field
  `K`, a root of a nonzero `p ∈ K[X]` of multiplicity more than half the degree of `p` lies in `K`.

## References

* J.-H. Evertse, *Diophantine Approximation*, lecture notes (2019), ch. 6, Lemma 6.11.
-/

public section

open Polynomial

namespace minpoly

variable {K L : Type*} [Field K] [CommRing L] [Algebra K L] {x : L}

/-- For `x` separable over `K`, a polynomial `p ∈ K[X]` is divisible by `minpoly K x ^ m` if and
only if `(X - x) ^ m` divides `p` in `L[X]`. -/
theorem pow_dvd_iff (hx : IsSeparable K x) {p : K[X]} {m : ℕ} :
    minpoly K x ^ m ∣ p ↔ (X - C x) ^ m ∣ p.map (algebraMap K L) := by
  obtain ⟨q, hq⟩ : X - C x ∣ (minpoly K x).map (algebraMap K L) := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_map_algebraMap, minpoly.aeval]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (pow_dvd_pow_of_dvd (Dvd.intro q hq.symm) m).trans ?_
    rw [← Polynomial.map_pow]
    exact Polynomial.map_dvd _ h
  -- `x` is a simple root of `minpoly K x`, so `X - C x` is coprime to the cofactor `q`.
  have hcop : IsCoprime (X - C x) q := (hq ▸ Separable.map hx).isCoprime
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    obtain ⟨g, rfl⟩ := minpoly.dvd K x (p := p) <| by
      rw [← eval_map_algebraMap, ← IsRoot.def, ← dvd_iff_isRoot]
      exact (dvd_pow_self _ m.succ_ne_zero).trans h
    have h' : (X - C x) ^ m ∣ q * g.map (algebraMap K L) := by
      rw [pow_succ', Polynomial.map_mul, hq, mul_assoc] at h
      exact (monic_X_sub_C x).isRegular.left.dvd_cancel_left.1 h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih (hcop.pow_left.dvd_of_dvd_mul_left h'))

/-- For `x` separable over `K` and a nonzero `p ∈ K[X]`, the multiplicity of `x` as a root of `p`
times the degree of `minpoly K x` is at most the degree of `p`. -/
theorem rootMultiplicity_mul_natDegree_le (hx : IsSeparable K x) {p : K[X]} (hp : p ≠ 0) :
    (p.map (algebraMap K L)).rootMultiplicity x * (minpoly K x).natDegree ≤ p.natDegree := by
  have h : minpoly K x ^ (p.map (algebraMap K L)).rootMultiplicity x ∣ p :=
    (pow_dvd_iff hx).2 (pow_rootMultiplicity_dvd _ _)
  simpa [natDegree_pow] using natDegree_le_of_dvd h hp

end minpoly

namespace TauCeti

variable {K L : Type*} [Field K] [CommRing L] [IsDomain L] [Algebra K L] {x : L}

/-- Over a perfect field `K`, a root `x` of a nonzero polynomial `p ∈ K[X]` whose multiplicity is
more than half the degree of `p` lies in `K`. -/
theorem mem_range_algebraMap_of_natDegree_lt_two_mul_rootMultiplicity [PerfectField K]
    {p : K[X]} (hp : p ≠ 0) (h : p.natDegree < 2 * (p.map (algebraMap K L)).rootMultiplicity x) :
    x ∈ (algebraMap K L).range := by
  have hroot : 0 < (p.map (algebraMap K L)).rootMultiplicity x := by omega
  have hint : IsIntegral K x := by
    refine IsAlgebraic.isIntegral ⟨p, hp, ?_⟩
    rw [← eval_map_algebraMap]
    exact (rootMultiplicity_pos (Polynomial.map_ne_zero hp)).1 hroot
  have hle := minpoly.rootMultiplicity_mul_natDegree_le
    (PerfectField.separable_of_irreducible (minpoly.irreducible hint)) hp
  have hlt : (minpoly K x).natDegree < 2 :=
    Nat.lt_of_mul_lt_mul_left (a := (p.map (algebraMap K L)).rootMultiplicity x) (by omega)
  rw [← minpoly.natDegree_eq_one_iff]
  have := minpoly.natDegree_pos hint
  omega

end TauCeti
