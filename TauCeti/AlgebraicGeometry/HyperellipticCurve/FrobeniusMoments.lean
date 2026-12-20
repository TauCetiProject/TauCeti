/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.SquarefreePolynomial
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# Moments of the Frobenius traces of hyperelliptic curves

Let `K` be a finite field with `q` elements and quadratic character `χ`, and let `g ≥ 0`. A
squarefree binary form `F(x, z)` of degree `2g + 2` over `K` is determined by its dehomogenization
`f(x) = F(x, 1)`, a squarefree polynomial of degree `2g + 2` or `2g + 1`; these polynomials form
the finite set `TauCeti.hyperellipticPolynomials K g`, written `P_g`. In odd characteristic the
curve `C : y² = F(x, z)` in the weighted projective plane `ℙ(1, g + 1, 1)` is smooth of genus `g`
(hyperelliptic for `g ≥ 2`), with `1 + χ(F(x, z))` points over each point `(x : z)` of `ℙ¹(K)`.
Its trace of Frobenius `a_f = q + 1 - #C(K)` is therefore `-∑_{t ∈ ℙ¹(K)} χ(F(t))`, which is the
definition of `TauCeti.hyperellipticTrace g f`; the point at infinity contributes `χ` of the
coefficient of `x ^ (2g + 2)`.

This file computes the first moments of `a_f` over `P_g`:

* `#P_g = (q - 1)(q ^ (2g + 2) - q ^ (2g)) = (q² - 1)(q² - q) q ^ (2g - 1)` for `g ≥ 1`, in every
  characteristic;
* `∑_{f ∈ P_g} a_f ^ k = 0` for odd `k`, in odd characteristic;
* `∑_{f ∈ P_g} a_f ^ 2 = (q² - 1)(q² - q)(q ^ (2g) - 1)`, in odd characteristic.

Here `(q² - 1)(q² - q) = #GL₂(K)`. For odd `q` and `g ≥ 2`, the groupoid of hyperelliptic curves
of genus `g` over `K` is the quotient of `P_g` by a connected group with that many points
(Bergström–Faber–Payne, §5), so dividing by it turns these sums into the moments `q ^ (2g - 1)`,
`0` and `q ^ (2g) - 1` of the Frobenius traces of those curves, each weighted by the inverse order
of its automorphism group; this file does not construct that groupoid.

The scaling `f ↦ c f` by `c ≠ 0` multiplies `a_f` by `χ(c)`, which reduces the sums to monic `f`.
Expanding `a_f ^ 2` gives the sum over pairs `s, t ∈ ℙ¹(K)` of `χ(F(s)) χ(F(t))`. The diagonal
terms count the forms not vanishing at `s`; in odd characteristic, the terms with `t = ∞ ≠ s` are
the sums of `χ(f(s))` over monic squarefree `f` of degree `2g + 2`, equal to `1 - q`
(`TauCeti.Polynomial.sum_quadraticChar_eval_monicSquarefree_of_even`), and those with `s ≠ t` both
finite are the correlations of `χ(f(s))` and `χ(f(t))`, which also total `1 - q` over the two
degrees (`TauCeti.Polynomial.sum_quadraticChar_eval_mul_eval_monicSquarefree_two_mul`).

## Main definitions

* `TauCeti.hyperellipticPolynomials K g`: the squarefree polynomials of degree `2g + 2` or
  `2g + 1` over `K`.
* `TauCeti.hyperellipticTrace g f`: the Frobenius trace `-(∑_{x ∈ K} χ(f(x)) + χ(f_{2g+2}))`.

## Main results

* `TauCeti.card_hyperellipticPolynomials`: `#P_g = (q - 1)(q ^ (2g + 2) - q ^ (2g))` for `g ≥ 1`,
  and `TauCeti.card_hyperellipticPolynomials_eq_mul_pow`: `#P_g = (q² - 1)(q² - q) q ^ (2g - 1)`.
* `TauCeti.sum_hyperellipticTrace_pow_of_odd`: in odd characteristic, the odd moments vanish;
  `TauCeti.sum_hyperellipticTrace` is the case `k = 1`.
* `TauCeti.sum_hyperellipticTrace_sq`: in odd characteristic, the second moment is
  `(q² - 1)(q² - q)(q ^ (2g) - 1)`.

## References

* J. Bergström, C. Faber, S. Payne, *Polynomial point counts and odd cohomology vanishing on
  moduli spaces of stable curves*, Ann. of Math. 199 (2024), §5, Lemma 5.2.
-/

public section

open Finset Polynomial TauCeti.Polynomial

namespace TauCeti

section Finite

variable (K : Type*) [Field K] [Finite K]

/-- There are finitely many squarefree polynomials of degree `2g + 2` or `2g + 1` over a finite
field. -/
theorem finite_setOf_squarefree_natDegree_eq_or (g : ℕ) :
    {f : K[X] | Squarefree f ∧ (f.natDegree = 2 * g + 2 ∨ f.natDegree = 2 * g + 1)}.Finite := by
  refine (Set.finite_range (Subtype.val : degreeLT K (2 * g + 3) → K[X])).subset fun f hf ↦ ?_
  have hlt : f.natDegree < 2 * g + 3 := by rcases hf.2 with h | h <;> omega
  exact ⟨⟨f, mem_degreeLT.2 (degree_le_natDegree.trans_lt (by exact_mod_cast hlt))⟩, rfl⟩

/-- The **squarefree binary forms of degree `2g + 2`** over a finite field `K`, read through
their dehomogenizations `f(x) = F(x, 1)`: the squarefree polynomials of degree `2g + 2` or
`2g + 1`. In odd characteristic these are the equations `y² = f(x)` of the smooth curves of genus
`g` (hyperelliptic for `g ≥ 2`) over `K`. -/
noncomputable def hyperellipticPolynomials (g : ℕ) : Finset K[X] :=
  (finite_setOf_squarefree_natDegree_eq_or K g).toFinset

variable {K}

@[simp]
theorem mem_hyperellipticPolynomials {g : ℕ} {f : K[X]} :
    f ∈ hyperellipticPolynomials K g ↔
      Squarefree f ∧ (f.natDegree = 2 * g + 2 ∨ f.natDegree = 2 * g + 1) := by
  rw [hyperellipticPolynomials, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- **The number of squarefree binary forms of degree `2g + 2`.** Over a finite field with `q`
elements there are `(q - 1)(q ^ (2g + 2) - q ^ (2g))` squarefree polynomials of degree `2g + 2` or
`2g + 1`, for `g ≥ 1`. -/
theorem card_hyperellipticPolynomials {g : ℕ} (hg : 1 ≤ g) :
    #(hyperellipticPolynomials K g) =
      (Nat.card K - 1) * (Nat.card K ^ (2 * g + 2) - Nat.card K ^ (2 * g)) := by
  have hset : {f : K[X] | Squarefree f ∧ (f.natDegree = 2 * g + 2 ∨ f.natDegree = 2 * g + 1)} =
      {f | Squarefree f ∧ f.natDegree = 2 * g + 2} ∪ {f | Squarefree f ∧ f.natDegree = 2 * g + 1} :=
    by ext f; simp [and_or_left]
  have hpred : 2 * g + 2 - 1 = 2 * g + 1 := by omega
  have hfin := finite_setOf_squarefree_natDegree_eq_or K g
  have hdisj : Disjoint {f : K[X] | Squarefree f ∧ f.natDegree = 2 * g + 2}
      {f | Squarefree f ∧ f.natDegree = 2 * g + 1} :=
    Set.disjoint_left.2 fun f (h₁ : _ ∧ _) (h₂ : _ ∧ _) ↦ by omega
  rw [hyperellipticPolynomials, ← Set.ncard_eq_toFinset_card _ hfin, hset,
    Set.ncard_union_eq hdisj (hfin.subset fun f (hf : _ ∧ _) ↦ ⟨hf.1, .inl hf.2⟩)
      (hfin.subset fun f (hf : _ ∧ _) ↦ ⟨hf.1, .inr hf.2⟩),
    ncard_setOf_squarefree_natDegree_eq, ncard_setOf_squarefree_natDegree_eq,
    ncard_monicSquarefreePolysOfDegree K (n := 2 * g + 2) (by omega),
    ncard_monicSquarefreePolysOfDegree K (n := 2 * g + 1) (by omega), ← Nat.mul_add, hpred,
    Nat.add_sub_cancel,
    tsub_add_tsub_cancel (Nat.pow_le_pow_right Nat.card_pos (by omega))
      (Nat.pow_le_pow_right Nat.card_pos (by omega))]

/-- **The number of squarefree binary forms of degree `2g + 2`, through `#GL₂`.** Over a finite
field with `q` elements and for `g ≥ 1`, there are `(q² - 1)(q² - q) q ^ (2g - 1)` squarefree
polynomials of degree `2g + 2` or `2g + 1`. -/
theorem card_hyperellipticPolynomials_eq_mul_pow {g : ℕ} (hg : 1 ≤ g) :
    (#(hyperellipticPolynomials K g) : ℤ) =
      ((Nat.card K : ℤ) ^ 2 - 1) * (Nat.card K ^ 2 - Nat.card K) * Nat.card K ^ (2 * g - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hg
  rw [card_hyperellipticPolynomials hg, Nat.cast_mul, Nat.cast_sub Nat.card_pos,
    Nat.cast_sub (Nat.pow_le_pow_right Nat.card_pos (by omega)),
    show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  push_cast
  ring

end Finite

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The **Frobenius trace** attached to the equation `y² = f(x)` in genus `g`,
`a_f = -(∑_{x ∈ K} χ(f(x)) + χ(f_{2g+2}))` with `χ` the quadratic character of `K` and `f_{2g+2}`
the coefficient of `x ^ (2g + 2)`: minus the sum of `χ` over the values at the points of `ℙ¹(K)`
of the binary form of degree `2g + 2` with dehomogenization `f`. In odd characteristic, for `f`
squarefree of degree `2g + 2` or `2g + 1`, the smooth projective model `C` of `y² = f(x)`, a curve
of genus `g` (hyperelliptic for `g ≥ 2`), has `1 + χ(f(x))` points above each `x ∈ K` and
`1 + χ(f_{2g+2})` points at infinity, so that `#C(K) = q + 1 - a_f`. -/
noncomputable def hyperellipticTrace (g : ℕ) (f : K[X]) : ℤ :=
  -(∑ x, quadraticChar K (f.eval x) + quadraticChar K (f.coeff (2 * g + 2)))

/-- The defining formula of `TauCeti.hyperellipticTrace`. -/
theorem hyperellipticTrace_def (g : ℕ) (f : K[X]) :
    hyperellipticTrace g f =
      -(∑ x, quadraticChar K (f.eval x) + quadraticChar K (f.coeff (2 * g + 2))) := (rfl)

/-- Scaling the equation by `c` multiplies the trace by `χ(c)`; for `c ≠ 0` this is the quadratic
twist of the curve by `c`. -/
theorem hyperellipticTrace_C_mul (g : ℕ) (c : K) (f : K[X]) :
    hyperellipticTrace g (C c * f) = quadraticChar K c * hyperellipticTrace g f := by
  simp only [hyperellipticTrace_def, eval_mul, eval_C, coeff_C_mul, map_mul, ← mul_sum]
  ring

/-- A sum over `P_g` is a sum over the nonzero scalars `c` and the monic squarefree polynomials
`d` of degree `2g + 2` or `2g + 1` of the terms at `c d`
(`TauCeti.Polynomial.squarefreeEquivUnitsProdMonic`). -/
private theorem sum_hyperellipticPolynomials {M : Type*} [AddCommMonoid M] (g : ℕ)
    (φ : K[X] → M) :
    ∑ f ∈ hyperellipticPolynomials K g, φ f =
      ∑ c ∈ univ.erase 0, ∑ d ∈ (finite_monicSquarefreePolysOfDegree K (2 * g + 2)).toFinset ∪
        (finite_monicSquarefreePolysOfDegree K (2 * g + 1)).toFinset, φ (C c * d) := by
  set D := (finite_monicSquarefreePolysOfDegree K (2 * g + 2)).toFinset ∪
    (finite_monicSquarefreePolysOfDegree K (2 * g + 1)).toFinset
  have hD (d : K[X]) : d ∈ D ↔
      d.Monic ∧ Squarefree d ∧ (d.natDegree = 2 * g + 2 ∨ d.natDegree = 2 * g + 1) := by
    simp only [D, mem_union, Set.Finite.mem_toFinset, mem_monicSquarefreePolysOfDegree_iff]
    tauto
  -- Pass to sums over the subtypes on both sides of `squarefreeEquivUnitsProdMonic`.
  let _ := Fintype.subtype _ fun f ↦ mem_hyperellipticPolynomials (K := K) (g := g) (f := f)
  let _ := Fintype.subtype D hD
  rw [sum_subtype _ fun _ ↦ mem_hyperellipticPolynomials,
    ← (squarefreeEquivUnitsProdMonic fun n ↦ n = 2 * g + 2 ∨ n = 2 * g + 1).symm.sum_comp,
    Fintype.sum_prod_type, sum_subtype (p := (· ≠ 0)) (univ.erase (0 : K)) fun _ ↦ by simp,
    ← (unitsEquivNeZero (G₀ := K)).sum_comp]
  simp_rw [sum_subtype D hD, coe_squarefreeEquivUnitsProdMonic_symm_apply,
    unitsEquivNeZero_apply_coe]

/-- **The odd moments of the hyperelliptic Frobenius traces vanish.** Over a finite field `K` of
odd characteristic, `∑_{f ∈ P_g} a_f ^ k = 0` for every odd `k`. -/
theorem sum_hyperellipticTrace_pow_of_odd (hK : ringChar K ≠ 2) (g : ℕ) {k : ℕ} (hk : Odd k) :
    ∑ f ∈ hyperellipticPolynomials K g, hyperellipticTrace g f ^ k = 0 := by
  have hχ (c : K) : quadraticChar K c ^ k = quadraticChar K c := by
    rw [← MulChar.pow_apply' _ hk.pos.ne', (quadraticChar_isQuadratic K).pow_odd hk]
  simp only [sum_hyperellipticPolynomials, hyperellipticTrace_C_mul, mul_pow, hχ, ← mul_sum,
    ← sum_mul]
  rw [sum_erase _ (quadraticChar K).map_zero, quadraticChar_sum_zero hK, zero_mul]

/-- **The hyperelliptic Frobenius traces sum to zero.** Over a finite field `K` of odd
characteristic, `∑_{f ∈ P_g} a_f = 0`: the case `k = 1` of
`TauCeti.sum_hyperellipticTrace_pow_of_odd`. -/
theorem sum_hyperellipticTrace (hK : ringChar K ≠ 2) (g : ℕ) :
    ∑ f ∈ hyperellipticPolynomials K g, hyperellipticTrace g f = 0 := by
  simpa using sum_hyperellipticTrace_pow_of_odd hK g odd_one

/-- The square of the trace, expanded over pairs of points of `K`. -/
private theorem hyperellipticTrace_sq_eq (g : ℕ) (d : K[X]) :
    hyperellipticTrace g d ^ 2 =
      ∑ x, ∑ y, quadraticChar K (d.eval x) * quadraticChar K (d.eval y) +
        2 * quadraticChar K (d.coeff (2 * g + 2)) * ∑ x, quadraticChar K (d.eval x) +
          quadraticChar K (d.coeff (2 * g + 2)) ^ 2 := by
  rw [hyperellipticTrace_def, neg_sq, add_sq, sq, sum_mul_sum]
  ring

/-- For fixed `x`, the correlations `χ(d(x)) χ(d(y))` summed over `y` and over the monic squarefree
`d` of degrees `2g + 2` and `2g + 1`: the diagonal `y = x` counts the `d` with `d(x) ≠ 0`, and each
of the `q - 1` other `y` contributes `1 - q`. -/
private theorem sum_sum_quadraticChar_eval_mul_eval (hK : ringChar K ≠ 2) (g : ℕ) (x : K) :
    ∑ y, (∑ d ∈ (finite_monicSquarefreePolysOfDegree K (2 * g + 2)).toFinset,
        quadraticChar K (d.eval x) * quadraticChar K (d.eval y) +
      ∑ d ∈ (finite_monicSquarefreePolysOfDegree K (2 * g + 1)).toFinset,
        quadraticChar K (d.eval x) * quadraticChar K (d.eval y)) =
      (Fintype.card K : ℤ) ^ (2 * g + 2) - Fintype.card K ^ (2 * g + 1) +
        (Fintype.card K - 1) * (1 - Fintype.card K) := by
  rw [Fintype.sum_eq_add_sum_compl x]
  congr 1
  · simp only [← sq]
    exact sum_quadraticChar_eval_sq_monicSquarefree_add x (2 * g)
  · rw [sum_congr rfl fun y hy ↦ ?_, sum_const, card_compl, card_singleton, nsmul_eq_mul,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    have hxy : x ≠ y := fun h ↦ by simp [h] at hy
    have h := sum_quadraticChar_eval_mul_eval_monicSquarefree_two_mul hK hxy (g + 1)
    rw [mul_add, mul_one] at h
    rw [h, sum_quadraticChar_eval_mul_eval_monicSquarefree_two_mul_add_one hK hxy]
    push_cast
    ring

/-- The second moment over the monic `d ∈ P_g`: `(q² - 1)(q ^ (2g + 1) - q)`. -/
private theorem sum_hyperellipticTrace_sq_monic (hK : ringChar K ≠ 2) (g : ℕ) :
    ∑ d ∈ (finite_monicSquarefreePolysOfDegree K (2 * g + 2)).toFinset,
        hyperellipticTrace g d ^ 2 +
      ∑ d ∈ (finite_monicSquarefreePolysOfDegree K (2 * g + 1)).toFinset,
        hyperellipticTrace g d ^ 2 =
      ((Fintype.card K : ℤ) ^ 2 - 1) * (Fintype.card K ^ (2 * g + 1) - Fintype.card K) := by
  set M := (finite_monicSquarefreePolysOfDegree K (2 * g + 2)).toFinset
  set M' := (finite_monicSquarefreePolysOfDegree K (2 * g + 1)).toFinset
  have hM : (#M : ℤ) = (Fintype.card K : ℤ) ^ (2 * g + 2) - Fintype.card K ^ (2 * g + 1) := by
    have hpred : 2 * g + 2 - 1 = 2 * g + 1 := by omega
    rw [← Set.ncard_eq_toFinset_card _ (finite_monicSquarefreePolysOfDegree K _),
      ncard_monicSquarefreePolysOfDegree K (by omega), Nat.card_eq_fintype_card,
      Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos (by omega)), Nat.cast_pow,
      Nat.cast_pow, hpred]
  have hcomm (s : Finset K[X]) : ∑ d ∈ s, ∑ x, ∑ y,
      quadraticChar K (d.eval x) * quadraticChar K (d.eval y) =
        ∑ x, ∑ y, ∑ d ∈ s, quadraticChar K (d.eval x) * quadraticChar K (d.eval y) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_comm
  -- On monic `d`, the coefficient of `x ^ (2g + 2)` is `1` in degree `2g + 2` and `0` below.
  have h₁ : ∑ d ∈ M, hyperellipticTrace g d ^ 2 = ∑ d ∈ M,
      (∑ x, ∑ y, quadraticChar K (d.eval x) * quadraticChar K (d.eval y) +
        2 * ∑ x, quadraticChar K (d.eval x) + 1) := by
    refine sum_congr rfl fun d hd ↦ ?_
    simp only [M, Set.Finite.mem_toFinset, mem_monicSquarefreePolysOfDegree_iff] at hd
    rw [hyperellipticTrace_sq_eq, ← hd.2.2, hd.1.coeff_natDegree, map_one]
    ring
  have h₂ : ∑ d ∈ M', hyperellipticTrace g d ^ 2 =
      ∑ d ∈ M', ∑ x, ∑ y, quadraticChar K (d.eval x) * quadraticChar K (d.eval y) := by
    refine sum_congr rfl fun d hd ↦ ?_
    simp only [M', Set.Finite.mem_toFinset, mem_monicSquarefreePolysOfDegree_iff] at hd
    rw [hyperellipticTrace_sq_eq, coeff_eq_zero_of_natDegree_lt (by omega), MulChar.map_zero]
    ring
  have hpairs : ∑ x, ∑ y, ∑ d ∈ M, quadraticChar K (d.eval x) * quadraticChar K (d.eval y) +
      ∑ x, ∑ y, ∑ d ∈ M', quadraticChar K (d.eval x) * quadraticChar K (d.eval y) =
        Fintype.card K * ((Fintype.card K : ℤ) ^ (2 * g + 2) - Fintype.card K ^ (2 * g + 1) +
          (Fintype.card K - 1) * (1 - Fintype.card K)) := by
    rw [← sum_add_distrib]
    simp only [M, M', ← sum_add_distrib, sum_sum_quadraticChar_eval_mul_eval hK, sum_const,
      card_univ, nsmul_eq_mul]
  have hlin : ∑ x, ∑ d ∈ M, quadraticChar K (d.eval x) =
      Fintype.card K * (1 - (Fintype.card K : ℤ)) := by
    simp only [M, sum_quadraticChar_eval_monicSquarefree_of_even hK _ (n := 2 * g + 2)
      ⟨g + 1, by ring⟩ (by omega), sum_const, card_univ, nsmul_eq_mul]
  rw [h₁, h₂, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one,
    hcomm, hcomm, sum_comm (s := M)]
  linear_combination hpairs + 2 * hlin + hM

/-- **The second moment of the hyperelliptic Frobenius traces.** Over a finite field `K` of odd
characteristic with `q` elements, `∑_{f ∈ P_g} a_f ^ 2 = (q² - 1)(q² - q)(q ^ (2g) - 1)`. -/
theorem sum_hyperellipticTrace_sq (hK : ringChar K ≠ 2) (g : ℕ) :
    ∑ f ∈ hyperellipticPolynomials K g, hyperellipticTrace g f ^ 2 =
      ((Fintype.card K : ℤ) ^ 2 - 1) * (Fintype.card K ^ 2 - Fintype.card K) *
        (Fintype.card K ^ (2 * g) - 1) := by
  have hunits : ∑ c ∈ univ.erase (0 : K), quadraticChar K c ^ 2 = Fintype.card K - 1 := by
    rw [sum_erase _ (by simp), sum_quadraticChar_sq]
  have hdisj : Disjoint (finite_monicSquarefreePolysOfDegree K (2 * g + 2)).toFinset
      (finite_monicSquarefreePolysOfDegree K (2 * g + 1)).toFinset :=
    disjoint_left.2 fun d h₁ h₂ ↦ by
      simp only [Set.Finite.mem_toFinset, mem_monicSquarefreePolysOfDegree_iff] at h₁ h₂
      omega
  simp only [sum_hyperellipticPolynomials, hyperellipticTrace_C_mul, mul_pow, ← mul_sum,
    ← sum_mul, hunits]
  rw [sum_union hdisj, sum_hyperellipticTrace_sq_monic hK]
  ring

end TauCeti
