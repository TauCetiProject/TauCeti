/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.LFunction

/-!
# Comparing formal Euler products coefficientwise

Mathlib's `ArithmeticFunction.eulerProduct f` is the formal product of a family of arithmetic
functions, and `ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo` and
`ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries` say that, at each coefficient, the finite
partial products are eventually equal to it. This file turns that eventual equality into three
coefficientwise comparisons of Euler products, each obtained from the same comparison of the
factors.

* **Domination.** If every factor of `f` is bounded by the corresponding factor of a real family
  `g`, up to a completely multiplicative weight `w`, then the Euler product of `f` is bounded by
  the Euler product of `g`, up to the same weight. This bounds the coefficients of an
  `L`-function by those of a simpler one; with `w n = √n` it is how the Hasse bound on local
  factors gives the coefficient bound of the `L`-function of an elliptic curve.
* **Ring homomorphisms.** A ring homomorphism carrying every factor of `f` to the corresponding
  factor of `g` carries the Euler product of `f` to the Euler product of `g`.
* **Products.** The Euler product of the factorwise Dirichlet convolution of two families is the
  Dirichlet convolution of their Euler products.

Each statement takes, for every family whose Euler product it mentions, the eventual equality of
partial products as a hypothesis, which is what the two Mathlib theorems above provide.

## Main results

* `ArithmeticFunction.norm_prod_apply_le`, `ArithmeticFunction.norm_eulerProduct_apply_le`:
  domination of finite and of formal Euler products.
* `ArithmeticFunction.map_eulerProduct_apply`: compatibility with a ring homomorphism.
* `ArithmeticFunction.eulerProduct_mul`: the Euler product of factorwise products.
-/

public section

open Filter

namespace ArithmeticFunction

variable {ι : Type*}

section Norm

variable {R : Type*} [NormedCommRing R] [NormOneClass R]

/-- **Domination of finite products.** If `‖f i n‖ ≤ w n * g i n` for every factor, where the
weight `w` is completely multiplicative and `g` has real coefficients, then the same bound holds
for the Dirichlet convolution of the factors over any finite set. -/
theorem norm_prod_apply_le {f : ι → ArithmeticFunction R} {g : ι → ArithmeticFunction ℝ}
    {w : ℕ → ℝ} (hw₁ : w 1 = 1) (hw : ∀ m n, w (m * n) = w m * w n)
    (hfg : ∀ i n, ‖f i n‖ ≤ w n * g i n) (s : Finset ι) (n : ℕ) :
    ‖(∏ i ∈ s, f i) n‖ ≤ w n * (∏ i ∈ s, g i) n := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.prod_empty, ArithmeticFunction.one_apply]
    split_ifs with hn
    · simp [hn, hw₁]
    · simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ArithmeticFunction.mul_apply,
      ArithmeticFunction.mul_apply, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx ↦ ?_)
    rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, hw]
    calc ‖f i x.1 * (∏ i ∈ s, f i) x.2‖
        ≤ ‖f i x.1‖ * ‖(∏ i ∈ s, f i) x.2‖ := norm_mul_le _ _
      _ ≤ (w x.1 * g i x.1) * (w x.2 * (∏ i ∈ s, g i) x.2) :=
          mul_le_mul (hfg i x.1) (ih x.2) (norm_nonneg _)
            ((norm_nonneg _).trans (hfg i x.1))
      _ = w x.1 * w x.2 * (g i x.1 * (∏ i ∈ s, g i) x.2) := by ring

/-- **Domination of Euler products.** If `‖f i n‖ ≤ w n * g i n` for every factor, where the
weight `w` is completely multiplicative and `g` has real coefficients, then
`‖eulerProduct f n‖ ≤ w n * eulerProduct g n`. The hypotheses `hf` and `hg` say that the partial
products of both families eventually compute their Euler products, as
`ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries` provides for local factors. -/
theorem norm_eulerProduct_apply_le {f : ι → ArithmeticFunction R} {g : ι → ArithmeticFunction ℝ}
    {w : ℕ → ℝ} (hw₁ : w 1 = 1) (hw : ∀ m n, w (m * n) = w m * w n)
    (hfg : ∀ i n, ‖f i n‖ ≤ w n * g i n)
    (hf : ∀ n, ∀ᶠ s in atTop, (∏ i ∈ s, f i) n = eulerProduct f n)
    (hg : ∀ n, ∀ᶠ s in atTop, (∏ i ∈ s, g i) n = eulerProduct g n) (n : ℕ) :
    ‖eulerProduct f n‖ ≤ w n * eulerProduct g n := by
  obtain ⟨s, hfs, hgs⟩ := ((hf n).and (hg n)).exists
  rw [← hfs, ← hgs]
  exact norm_prod_apply_le hw₁ hw hfg s n

end Norm

section CommSemiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- A ring homomorphism carrying every factor of `f` to the corresponding factor of `g` carries
each coefficient of a finite product of the `f i` to that of the `g i`. -/
theorem map_prod_apply (φ : R →+* S) {f : ι → ArithmeticFunction R} {g : ι → ArithmeticFunction S}
    (hfg : ∀ i n, φ (f i n) = g i n) (s : Finset ι) (n : ℕ) :
    φ ((∏ i ∈ s, f i) n) = (∏ i ∈ s, g i) n := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.prod_empty, ArithmeticFunction.one_apply]
    split_ifs <;> simp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, ArithmeticFunction.mul_apply, map_sum, map_mul, hfg, ih]

/-- **Euler products and ring homomorphisms.** A ring homomorphism carrying every factor of `f` to
the corresponding factor of `g` carries each coefficient of `eulerProduct f` to that of
`eulerProduct g`. The hypotheses `hf` and `hg` say that the partial products of both families
eventually compute their Euler products. -/
theorem map_eulerProduct_apply (φ : R →+* S) {f : ι → ArithmeticFunction R}
    {g : ι → ArithmeticFunction S} (hfg : ∀ i n, φ (f i n) = g i n)
    (hf : ∀ n, ∀ᶠ s in atTop, (∏ i ∈ s, f i) n = eulerProduct f n)
    (hg : ∀ n, ∀ᶠ s in atTop, (∏ i ∈ s, g i) n = eulerProduct g n) (n : ℕ) :
    φ (eulerProduct f n) = eulerProduct g n := by
  obtain ⟨s, hfs, hgs⟩ := ((hf n).and (hg n)).exists
  rw [← hfs, ← hgs, map_prod_apply φ hfg]

/-- **The Euler product of factorwise products** is the Dirichlet convolution of the two Euler
products. The hypotheses say that the partial products of the three families eventually compute
their Euler products. -/
theorem eulerProduct_mul {f g : ι → ArithmeticFunction R}
    (hf : ∀ n, ∀ᶠ s in atTop, (∏ i ∈ s, f i) n = eulerProduct f n)
    (hg : ∀ n, ∀ᶠ s in atTop, (∏ i ∈ s, g i) n = eulerProduct g n)
    (hfg : ∀ n, ∀ᶠ s in atTop,
      (∏ i ∈ s, (f i * g i)) n = eulerProduct (fun i ↦ f i * g i) n) :
    eulerProduct (fun i ↦ f i * g i) = eulerProduct f * eulerProduct g := by
  ext n
  -- choose one finite set on which the three families are already exact at all divisors of `n`
  obtain ⟨s, hs, hfs, hgs⟩ := ((hfg n).and (((eventually_all_finset n.divisors).mpr
    fun d _ ↦ hf d).and ((eventually_all_finset n.divisors).mpr fun d _ ↦ hg d))).exists
  rw [← hs, Finset.prod_mul_distrib, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [hfs x.1 (Nat.fst_mem_divisors_of_mem_antidiagonal hx),
    hgs x.2 (Nat.snd_mem_divisors_of_mem_antidiagonal hx)]

end CommSemiring

end ArithmeticFunction
