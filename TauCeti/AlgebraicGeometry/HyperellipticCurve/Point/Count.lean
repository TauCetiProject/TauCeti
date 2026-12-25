/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.HyperellipticCurve.FrobeniusMoments
public import TauCeti.AlgebraicGeometry.HyperellipticCurve.Point.Basic
-- Proof-only: `N(N - 1)` and `N(N - 1)(N - 2)` as integer polynomials in `N`.
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Point counts of hyperelliptic curves with up to three markings

Let `K` be a field and `g ≥ 0`. A binary form `F(x, z)` of degree `2g + 2` with
dehomogenization `f(x) = F(x, 1)` defines the curve `C_f : y² = F(x, z)` in the weighted projective
plane `ℙ(1, g + 1, 1)`. Its `K`-points are those of the affine chart `z = 1`, the solutions of
`y² = f(x)`, together with those of the chart `x = 1` on the line `z = 0`, the solutions of
`y² = F(1, 0) = f_{2g+2}`, where `f_{2g+2}` is the coefficient of `x ^ (2g + 2)` in `f`. The number
of these points is `TauCeti.hyperellipticPointCount g f`, written `#C_f(K)`. For `f` squarefree of
degree `2g + 2` or `2g + 1` and `2 ≠ 0` in `K`, the curve `C_f` is smooth of genus `g`
(hyperelliptic for `g ≥ 2`).

Over a finite field `K` of odd characteristic with `q` elements, each `x ∈ K` carries
`1 + χ(f(x))` points and the line `z = 0` carries `1 + χ(f_{2g+2})`, with `χ` the quadratic
character, so that `#C_f(K) = q + 1 - a_f` with `a_f` the Frobenius trace
`TauCeti.hyperellipticTrace g f`. The number of ordered `n`-tuples of distinct points of `C_f(K)`
is the falling factorial `#C_f(K) (#C_f(K) - 1) ⋯ (#C_f(K) - n + 1)`, that is
`(hyperellipticPointCount g f).descFactorial n` (`Fintype.card_embedding_eq`). Expanding it in
powers of `a_f` and summing over the set `P_g = TauCeti.hyperellipticPolynomials K g` of
squarefree polynomials of degree `2g + 2` or `2g + 1`, the moments `∑ a_f ^ k` for `k ≤ 3`
(`TauCeti.sum_hyperellipticTrace_pow_of_odd`, `TauCeti.sum_hyperellipticTrace_sq`) give, for
`g ≥ 1` and with `#G = (q² - 1)(q² - q)`:

* `#P_g = #G · q ^ (2g - 1)` (`TauCeti.card_hyperellipticPolynomials_eq_mul_pow`);
* `∑_{f ∈ P_g} #C_f(K) = #G · (q + 1) q ^ (2g - 1)`;
* `∑_{f ∈ P_g} #C_f(K) (#C_f(K) - 1) = #G · ((q + 2) q ^ (2g) - 1)`;
* `∑_{f ∈ P_g} #C_f(K) (#C_f(K) - 1) (#C_f(K) - 2) = #G · ((q² + 3q - 1) q ^ (2g) - 3q)`.

For odd `q` and `g ≥ 2`, the groupoid of hyperelliptic curves of genus `g` over `K` is the
quotient of `P_g` by a connected group `G` with `#G` points (Bergström–Faber–Payne, §5), so that
dividing by `#G` gives the numbers `q ^ (2g - 1)`, `(q + 1) q ^ (2g - 1)`, `(q + 2) q ^ (2g) - 1`
and `(q² + 3q - 1) q ^ (2g) - 3q` of `𝔽_q`-points of the moduli of hyperelliptic curves of genus
`g` with zero to three ordered distinct markings, each point weighted by the inverse order of its
automorphism group. This file does not construct that groupoid.

In characteristic two every element of `K` has exactly one square root, so `#C_f(K) = q + 1` for
every `f`; the equation `y² = F(x, z)` is then not a hyperelliptic curve. The sum of the counts
over `P_g` is still `#G · (q + 1) q ^ (2g - 1)`, but the sums for two and three markings differ
from those above.

## Main definitions

* `TauCeti.hyperellipticPointCount g f`: the number of `K`-points of `y² = F(x, z)` in
  `ℙ(1, g + 1, 1)`. For a Weierstrass model without cross term it is the count
  `TauCeti.HyperellipticCurve.Model.pointCount` of that model
  (`TauCeti.HyperellipticCurve.Model.pointCount_of_h_eq_zero`).

## Main results

* `TauCeti.hyperellipticPointCount_eq_card_add_one_sub_hyperellipticTrace`: in odd characteristic,
  `#C_f(K) = q + 1 - a_f`.
* `TauCeti.hyperellipticPointCount_of_ringChar_eq_two`: in characteristic two, `#C_f(K) = q + 1`.
* `TauCeti.sum_hyperellipticPointCount`, `TauCeti.sum_descFactorial_two_hyperellipticPointCount`
  and `TauCeti.sum_descFactorial_three_hyperellipticPointCount`: the sums over `P_g` of the
  numbers of ordered one, two and three distinct points of `C_f(K)`.

## References

* J. Bergström, C. Faber, S. Payne, *Polynomial point counts and odd cohomology vanishing on
  moduli spaces of stable curves*, Ann. of Math. 199 (2024), §5, Proposition 5.1 and Lemma 5.2.
-/

public section

open Finset Polynomial

namespace TauCeti

section Field

variable {K : Type*} [Field K]

/-- **The number of `K`-points of the hyperelliptic curve** `y² = F(x, z)` in the weighted
projective plane `ℙ(1, g + 1, 1)`, where `F(x, z) = z ^ (2g + 2) f(x / z)` is the binary form of
degree `2g + 2` with dehomogenization `f`: the solutions of `y² = f(x)` in the chart `z = 1`, plus
the solutions of `y² = f_{2g+2}` in the chart `x = 1` on the line `z = 0`, with `f_{2g+2}` the
coefficient of `x ^ (2g + 2)`. It is the honest count whenever these solution types are finite,
for instance over a finite field. -/
noncomputable def hyperellipticPointCount (g : ℕ) (f : K[X]) : ℕ :=
  Nat.card {p : K × K // p.2 ^ 2 = f.eval p.1} + Nat.card {y : K // y ^ 2 = f.coeff (2 * g + 2)}

/-- The defining formula of `TauCeti.hyperellipticPointCount`. -/
theorem hyperellipticPointCount_def (g : ℕ) (f : K[X]) :
    hyperellipticPointCount g f =
      Nat.card {p : K × K // p.2 ^ 2 = f.eval p.1} +
        Nat.card {y : K // y ^ 2 = f.coeff (2 * g + 2)} := (rfl)

/-- For a Weierstrass model `y² = f(x)` without cross term, the number of points
`HyperellipticCurve.Model.pointCount` of its weighted projective closure is
`TauCeti.hyperellipticPointCount g f`. -/
theorem HyperellipticCurve.Model.pointCount_of_h_eq_zero {g : ℕ}
    {W : HyperellipticCurve.Model K g} (hW : W.h = 0) :
    W.pointCount = hyperellipticPointCount g W.f := by
  have hpt : W.AffinePoint ≃ {p : K × K // p.2 ^ 2 = W.f.eval p.1} :=
    { toFun P := ⟨(P.x, P.y), by simpa [hW] using P.equation⟩
      invFun p := ⟨p.val.1, p.val.2, by simpa [hW] using p.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [pointCount_def, hyperellipticPointCount_def, Nat.card_congr hpt, hW]
  simp

end Field

variable {K : Type*} [Field K] [Fintype K]

section DecidableEq

variable [DecidableEq K]

/-- **The point count of a hyperelliptic curve through its Frobenius trace.** Over a finite field
`K` of odd characteristic with `q` elements, the curve `y² = F(x, z)` in `ℙ(1, g + 1, 1)` has
`q + 1 - a_f` points, where `a_f = TauCeti.hyperellipticTrace g f`. No condition on `f` is
needed. -/
theorem hyperellipticPointCount_eq_card_add_one_sub_hyperellipticTrace (hK : ringChar K ≠ 2)
    (g : ℕ) (f : K[X]) :
    (hyperellipticPointCount g f : ℤ) = Fintype.card K + 1 - hyperellipticTrace g f := by
  -- `a ∈ K` has `1 + χ(a)` square roots.
  have hsq (a : K) : (Nat.card {y : K // y ^ 2 = a} : ℤ) = quadraticChar K a + 1 := by
    rw [← quadraticChar_card_sqrts hK, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Set.toFinset_ofPred]
  rw [hyperellipticPointCount_def, Nat.card_congr
    (Equiv.subtypeProdEquivSigmaSubtype fun x y ↦ y ^ 2 = f.eval x), Nat.card_sigma]
  push_cast
  simp_rw [hsq, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
    hyperellipticTrace_def]
  ring

end DecidableEq

/-- **The point count in characteristic two.** Over a finite field `K` of characteristic two with
`q` elements, squaring is a bijection of `K`, so the equation `y² = F(x, z)` in `ℙ(1, g + 1, 1)`
has exactly one point over each point of `ℙ¹(K)`, `q + 1` in all. -/
theorem hyperellipticPointCount_of_ringChar_eq_two (hK : ringChar K = 2) (g : ℕ) (f : K[X]) :
    hyperellipticPointCount g f = Fintype.card K + 1 := by
  have : CharP K 2 := ringChar.of_eq hK
  have hsq (a : K) : Nat.card {y : K // y ^ 2 = a} = 1 := by
    obtain ⟨y, hy, huniq⟩ := (PerfectRing.bijective_frobenius (R := K) (p := 2)).existsUnique a
    exact Nat.card_eq_one_iff_exists.2 ⟨⟨y, hy⟩, fun z ↦ Subtype.ext (huniq z.val z.property)⟩
  rw [hyperellipticPointCount_def, Nat.card_congr
    (Equiv.subtypeProdEquivSigmaSubtype fun x y ↦ y ^ 2 = f.eval x), Nat.card_sigma]
  simp [hsq]

/-- **Hyperelliptic curves with one marked point, over binary forms.** Over a finite field `K` with
`q` elements and for `g ≥ 1`, the numbers of `K`-points of the curves `y² = F(x, z)` with `F`
squarefree of degree `2g + 2` sum to `(q² - 1)(q² - q)(q + 1) q ^ (2g - 1)`. -/
theorem sum_hyperellipticPointCount {g : ℕ} (hg : 1 ≤ g) :
    ∑ f ∈ hyperellipticPolynomials K g, (hyperellipticPointCount g f : ℤ) =
      ((Fintype.card K : ℤ) ^ 2 - 1) * (Fintype.card K ^ 2 - Fintype.card K) *
        ((Fintype.card K + 1) * Fintype.card K ^ (2 * g - 1)) := by
  classical
  -- In odd characteristic the traces sum to zero; in characteristic two every count is `q + 1`.
  have h : ∑ f ∈ hyperellipticPolynomials K g, (hyperellipticPointCount g f : ℤ) =
      #(hyperellipticPolynomials K g) * ((Fintype.card K : ℤ) + 1) := by
    by_cases hK : ringChar K = 2
    · simp [hyperellipticPointCount_of_ringChar_eq_two hK]
    · simp only [hyperellipticPointCount_eq_card_add_one_sub_hyperellipticTrace hK,
        sum_sub_distrib, sum_const, nsmul_eq_mul, sum_hyperellipticTrace hK, sub_zero]
  rw [h, card_hyperellipticPolynomials_eq_mul_pow hg, Nat.card_eq_fintype_card]
  ring

/-- **Hyperelliptic curves with two marked points, over binary forms.** Over a finite field `K` of
odd characteristic with `q` elements and for `g ≥ 1`, the numbers `#C(#C - 1)` of ordered pairs of
distinct `K`-points of the curves `C : y² = F(x, z)` with `F` squarefree of degree `2g + 2` sum to
`(q² - 1)(q² - q)((q + 2) q ^ (2g) - 1)`. -/
theorem sum_descFactorial_two_hyperellipticPointCount (hK : ringChar K ≠ 2) {g : ℕ}
    (hg : 1 ≤ g) :
    ∑ f ∈ hyperellipticPolynomials K g, ((hyperellipticPointCount g f).descFactorial 2 : ℤ) =
      ((Fintype.card K : ℤ) ^ 2 - 1) * (Fintype.card K ^ 2 - Fintype.card K) *
        ((Fintype.card K + 2) * Fintype.card K ^ (2 * g) - 1) := by
  classical
  -- With `N = q + 1 - a`, `N (N - 1) = (q² + q) - (2q + 1) a + a²`.
  have h (f : K[X]) : ((hyperellipticPointCount g f).descFactorial 2 : ℤ) =
      ((Fintype.card K : ℤ) ^ 2 + Fintype.card K) -
        (2 * Fintype.card K + 1) * hyperellipticTrace g f + hyperellipticTrace g f ^ 2 := by
    rw [Nat.cast_descFactorial_two,
      hyperellipticPointCount_eq_card_add_one_sub_hyperellipticTrace hK]
    ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [sum_hyperellipticTrace hK, sum_hyperellipticTrace_sq hK,
    card_hyperellipticPolynomials_eq_mul_pow hg, Nat.card_eq_fintype_card]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hg
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
  ring

/-- **Hyperelliptic curves with three marked points, over binary forms.** Over a finite field `K`
of odd characteristic with `q` elements and for `g ≥ 1`, the numbers `#C(#C - 1)(#C - 2)` of
ordered triples of distinct `K`-points of the curves `C : y² = F(x, z)` with `F` squarefree of
degree `2g + 2` sum to `(q² - 1)(q² - q)((q² + 3q - 1) q ^ (2g) - 3q)`. -/
theorem sum_descFactorial_three_hyperellipticPointCount (hK : ringChar K ≠ 2) {g : ℕ}
    (hg : 1 ≤ g) :
    ∑ f ∈ hyperellipticPolynomials K g, ((hyperellipticPointCount g f).descFactorial 3 : ℤ) =
      ((Fintype.card K : ℤ) ^ 2 - 1) * (Fintype.card K ^ 2 - Fintype.card K) *
        ((Fintype.card K ^ 2 + 3 * Fintype.card K - 1) * Fintype.card K ^ (2 * g) -
          3 * Fintype.card K) := by
  classical
  -- With `N = q + 1 - a`, `N (N - 1) (N - 2) = (q³ - q) - (3q² - 1) a + 3q a² - a³`.
  have h (f : K[X]) : ((hyperellipticPointCount g f).descFactorial 3 : ℤ) =
      ((Fintype.card K : ℤ) ^ 3 - Fintype.card K) -
        (3 * (Fintype.card K : ℤ) ^ 2 - 1) * hyperellipticTrace g f +
          3 * Fintype.card K * hyperellipticTrace g f ^ 2 - hyperellipticTrace g f ^ 3 := by
    rw [← descPochhammer_eval_eq_descFactorial ℤ, descPochhammer_succ_eval,
      descPochhammer_succ_eval, descPochhammer_one, eval_X,
      hyperellipticPointCount_eq_card_add_one_sub_hyperellipticTrace hK]
    push_cast
    ring
  simp only [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [sum_hyperellipticTrace hK, sum_hyperellipticTrace_sq hK,
    sum_hyperellipticTrace_pow_of_odd hK g (by decide : Odd 3),
    card_hyperellipticPolynomials_eq_mul_pow hg, Nat.card_eq_fintype_card]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hg
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
  ring

end TauCeti
