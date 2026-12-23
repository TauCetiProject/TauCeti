/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Algebra.Ring.CyclicDilog.KMS
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.Analysis.MvPolynomial.KMSHypersurface

/-!
# Descent of the Kashaev–Mangazeev–Stroganov identity from a complex neighbourhood

The identity of Kashaev, Mangazeev and Stroganov for the cyclic dilogarithm holds at points
`(x, y, z)` of the hypersurface `(1 - yⁿ) zⁿ = 1 - xⁿ`. Once denominators are cleared
(`TauCeti.kms_iff_cleared`) it is an identity between polynomials in a root of unity and `x, y, z`
with integer coefficients, so integral cyclotomic descent
(`TauCeti.eval₂_aeval_eq_zero_of_eval_kmsRelation_eq_zero_of_eventually`) applies to it. It
therefore holds over every field, in any characteristic, if it holds near one complex point. That
local statement is a hypothesis here.

## Main results

* `TauCeti.kms_of_eventually`: the Kashaev–Mangazeev–Stroganov identity over every field follows
  from the identity near one complex point, for one primitive `n`-th root of unity.

## References

* R. M. Kashaev, V. V. Mangazeev and Yu. G. Stroganov, *Star-square and tetrahedron equations in
  the Baxter–Bazhanov model*, Internat. J. Modern Phys. A 8 (1993), 1399–1409.
* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55
  (2021), 219–238, Appendix A.
-/

public section

open Filter MvPolynomial Topology

namespace TauCeti

variable {n : ℕ} {p : Fin 3 → ℂ}

/-- The difference of the two sides of the Kashaev–Mangazeev–Stroganov identity with denominators
cleared (`TauCeti.kms_iff_cleared`), as a polynomial in `x, y, z` over `ℤ[t]`, with `t` in place of
the root of unity. -/
private noncomputable def kmsCleared (n : ℕ) : MvPolynomial (Fin 3) (Polynomial ℤ) :=
  let ζ := C Polynomial.X
  cyclicHypergeomNumerator n ζ (X 0) (X 1) (X 2) ^ n * cyclicDilogHomogenized n ζ (X 0) 1 *
      cyclicDilog n ζ (ζ * X 1) * cyclicDilogHomogenized n ζ (X 2) ζ -
    ζ ^ (n * (n - 1) / 2) * (1 - X 0 ^ n) ^ n * cyclicDilog n ζ 1 *
      cyclicDilogHomogenized n ζ (X 0) (ζ * X 1) * cyclicDilogHomogenized n ζ (X 1 * X 2) (X 0)

/-- The specializations of `kmsCleared n` vanish exactly where the cleared identity holds. -/
private theorem eval₂_kmsCleared_eq_zero_iff {B : Type*} [CommRing B] (n : ℕ) (ζ : B)
    (v : Fin 3 → B) :
    eval₂ (Polynomial.aeval ζ : Polynomial ℤ →ₐ[ℤ] B).toRingHom v (kmsCleared n) = 0 ↔
      cyclicHypergeomNumerator n ζ (v 0) (v 1) (v 2) ^ n * cyclicDilogHomogenized n ζ (v 0) 1 *
          cyclicDilog n ζ (ζ * v 1) * cyclicDilogHomogenized n ζ (v 2) ζ =
        ζ ^ (n * (n - 1) / 2) * (1 - v 0 ^ n) ^ n * cyclicDilog n ζ 1 *
          cyclicDilogHomogenized n ζ (v 0) (ζ * v 1) *
          cyclicDilogHomogenized n ζ (v 1 * v 2) (v 0) := by
  rw [← coe_eval₂Hom, kmsCleared, map_sub, sub_eq_zero]
  simp only [map_mul, map_pow, map_sub, map_one, map_cyclicHypergeomNumerator,
    map_cyclicDilogHomogenized, map_cyclicDilog, eval₂Hom_X', eval₂Hom_C, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, Polynomial.aeval_X]

/-- The specializations of the factor `x y (1 - xⁿ)`. -/
private theorem eval₂_X_mul_X_mul_one_sub_X_pow {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (n : ℕ) (v : Fin 3 → B) :
    eval₂ φ v (X 0 * X 1 * (1 - X 0 ^ n)) = v 0 * v 1 * (1 - v 0 ^ n) := by
  simp

/-- **The Kashaev–Mangazeev–Stroganov identity descends from one complex neighbourhood to every
field.** Suppose that for one primitive `n`-th root of unity `ζ₀ ∈ ℂ` the identity holds at the
points `(x, y, z)` with `x, y ≠ 0` and `xⁿ ≠ 1` of the hypersurface `(1 - yⁿ) zⁿ = 1 - xⁿ` which
lie near one point `p` of the hypersurface. Then it holds at all such points over every field `K`,
for every primitive `n`-th root of unity `ζ ∈ K`. At these points `z ≠ 0`. The field `K` may have
positive characteristic; that `n` is invertible in `K` follows from the existence of `ζ`. -/
theorem kms_of_eventually {ζ₀ : ℂ} (hζ₀ : IsPrimitiveRoot ζ₀ n)
    (hp : (1 - p 1 ^ n) * p 2 ^ n = 1 - p 0 ^ n)
    (H : ∀ᶠ v in 𝓝 p, v 0 ≠ 0 → v 1 ≠ 0 → v 0 ^ n ≠ 1 →
      (1 - v 1 ^ n) * v 2 ^ n = 1 - v 0 ^ n →
      cyclicHypergeom n ζ₀ (v 0) (v 1) (v 2) ^ n * cyclicDilog n ζ₀ (v 0)⁻¹ *
          cyclicDilog n ζ₀ (ζ₀ * v 1) * cyclicDilog n ζ₀ (ζ₀ / v 2) =
        (ζ₀ * v 1) ^ (n * (n - 1) / 2) * cyclicDilog n ζ₀ 1 * cyclicDilog n ζ₀ (ζ₀ * v 1 / v 0) *
          cyclicDilog n ζ₀ (v 0 / (v 1 * v 2)))
    {K : Type*} [Field K] {ζ x y z : K} (hζ : IsPrimitiveRoot ζ n) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxn : x ^ n ≠ 1) (hrel : (1 - y ^ n) * z ^ n = 1 - x ^ n) :
    cyclicHypergeom n ζ x y z ^ n * cyclicDilog n ζ x⁻¹ * cyclicDilog n ζ (ζ * y) *
        cyclicDilog n ζ (ζ / z) =
      (ζ * y) ^ (n * (n - 1) / 2) * cyclicDilog n ζ 1 * cyclicDilog n ζ (ζ * y / x) *
        cyclicDilog n ζ (x / (y * z)) := by
  have hn : n ≠ 0 := fun h ↦ hxn (by rw [h, pow_zero])
  have hζ' : Polynomial.aeval ζ (Polynomial.cyclotomic n ℤ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hζ.isRoot_cyclotomic (Nat.pos_of_ne_zero hn)
  -- The factor `x y (1 - xⁿ)` removes the points at which nothing is assumed.
  have key := eval₂_aeval_eq_zero_of_eval_kmsRelation_eq_zero_of_eventually hζ₀
    ((eval_kmsRelation_eq_zero_iff n p).mpr hp)
    (g := X 0 * X 1 * (1 - X 0 ^ n) * kmsCleared n) ?_ hζ' (v := ![x, y, z])
    ((eval_kmsRelation_eq_zero_iff n _).mpr hrel)
  · rw [kms_iff_cleared hζ.pow_eq_one hx hy (ne_zero_of_one_sub_pow_mul_pow_eq hxn hrel) hxn]
    refine (eval₂_kmsCleared_eq_zero_iff n ζ ![x, y, z]).mp ?_
    rw [eval₂_mul, eval₂_X_mul_X_mul_one_sub_X_pow] at key
    exact (mul_eq_zero.mp key).resolve_left
      (mul_ne_zero (mul_ne_zero hx hy) (sub_ne_zero.mpr hxn.symm))
  · filter_upwards [H] with v hv hvrel
    rw [eval_kmsRelation_eq_zero_iff] at hvrel
    rw [eval₂_mul, eval₂_X_mul_X_mul_one_sub_X_pow, mul_eq_zero, or_iff_not_imp_left]
    intro h
    obtain ⟨h01, h0n⟩ := mul_ne_zero_iff.mp h
    obtain ⟨h0, h1⟩ := mul_ne_zero_iff.mp h01
    replace h0n := (sub_ne_zero.mp h0n).symm
    exact (eval₂_kmsCleared_eq_zero_iff n ζ₀ v).mpr <|
      (kms_iff_cleared hζ₀.pow_eq_one h0 h1 (ne_zero_of_one_sub_pow_mul_pow_eq h0n hvrel)
        h0n).mp (hv h0 h1 h0n hvrel)

end TauCeti
