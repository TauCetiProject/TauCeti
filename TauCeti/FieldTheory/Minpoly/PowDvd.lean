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

Consequently the multiplicity of `x` as a root of `p` times the degree of `minpoly K x` is at most
the degree of `p`. Over a perfect field `K`, a root in a domain `L` whose multiplicity exceeds half
the degree of `p` therefore has a minimal polynomial of degree one, so it lies in `K`.

In Thue's method of Diophantine approximation this turns high-order vanishing of a polynomial with
rational coefficients at an algebraic number `α` into divisibility by a power of the minimal
polynomial of `α`, and hence into a lower bound for its degree.

Separability is needed: over a field `K` of characteristic `p` containing an element `a` which is
not a `p`-th power, a `p`-th root `x` of `a` has `minpoly K x = X ^ p - a = (X - x) ^ p`, so
`(X - x) ^ p` divides `minpoly K x` while `minpoly K x ^ p` does not.

## Main results

* `minpoly.pow_dvd_iff`: for `x` separable over `K`, a polynomial `p ∈ K[X]` is divisible by
  `minpoly K x ^ m` if and only if `(X - x) ^ m` divides `p` in `L[X]`.
* `minpoly.rootMultiplicity_map_mul_natDegree_le`: the multiplicity of a separable `x` as a root
  of `p` times the degree of `minpoly K x` is at most the degree of `p`.
* `Polynomial.mem_range_algebraMap_of_natDegree_lt_two_mul_rootMultiplicity`: over a perfect field
  `K`, a root of `p ∈ K[X]` in a domain whose multiplicity exceeds half the degree of `p` lies in
  `K`.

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

/-- The multiplicity of a separable element `x` as a root of a polynomial `p ∈ K[X]`, times the
degree of `minpoly K x`, is at most the degree of `p`: `minpoly K x` raised to that multiplicity
divides `p`. For `p = 0` both sides are `0`. -/
theorem rootMultiplicity_map_mul_natDegree_le (hx : IsSeparable K x) (p : K[X]) :
    (p.map (algebraMap K L)).rootMultiplicity x * (minpoly K x).natDegree ≤ p.natDegree := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have h := natDegree_le_of_dvd
    ((pow_dvd_iff hx).2 (pow_rootMultiplicity_dvd (p.map (algebraMap K L)) x)) hp
  rwa [natDegree_pow] at h

end minpoly

namespace Polynomial

/-- Over a perfect field `K`, a root `x` in a domain `L` of a polynomial `f ∈ K[X]` with
multiplicity greater than half the degree of `f` lies in `K`: its minimal polynomial is separable,
and a power of it with exponent the multiplicity divides `f`, so it has degree one.

Perfectness is needed: over `K = 𝔽_p(t)`, the polynomial `X ^ p - t` has a root of multiplicity
`p` outside `K`. -/
theorem mem_range_algebraMap_of_natDegree_lt_two_mul_rootMultiplicity {K L : Type*} [Field K]
    [PerfectField K] [CommRing L] [IsDomain L] [Algebra K L] {f : K[X]} {x : L}
    (h : f.natDegree < 2 * (f.map (algebraMap K L)).rootMultiplicity x) :
    x ∈ (algebraMap K L).range := by
  have hpos : 0 < (f.map (algebraMap K L)).rootMultiplicity x := by omega
  obtain ⟨hf', hroot⟩ := rootMultiplicity_pos'.1 hpos
  have hf : f ≠ 0 := fun h0 ↦ hf' (by simp [h0])
  have haeval : aeval x f = 0 := by rwa [IsRoot, eval_map_algebraMap] at hroot
  have hint : IsIntegral K x := isAlgebraic_iff_isIntegral.1 ⟨f, hf, haeval⟩
  have hsep : IsSeparable K x := PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have hle := minpoly.rootMultiplicity_map_mul_natDegree_le hsep f
  have hdeg := minpoly.natDegree_pos hint
  rw [← minpoly.natDegree_eq_one_iff]
  by_contra hne
  have h2 : 2 ≤ (minpoly K x).natDegree := by omega
  have := Nat.mul_le_mul_left ((f.map (algebraMap K L)).rootMultiplicity x) h2
  omega

end Polynomial
