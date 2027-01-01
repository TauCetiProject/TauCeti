/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Algebra.InfiniteSum.Field

/-!
# Sharp and exponential bounds for products in normed rings

For any finite family `u : ι → R` in a seminormed commutative ring `R`, the distance from
`∏ i ∈ s, (1 + u i)` to `1` satisfies the sharp majorant

`‖∏ i ∈ s, (1 + u i) - 1‖ ≤ ∏ i ∈ s, (1 + ‖u i‖) - 1`

(`Finset.norm_prod_one_add_sub_one_le_prod_one_add_norm_sub_one`). This bound requires neither
`NormOneClass R` nor nonvanishing of `1 + u i`, so it applies uniformly to `ℂ`, `p`-adic rings,
submultiplicative rescalings with `‖1‖ > 1`, and the zero ring, and is attained at `u = ![1, 1]`
and `u = ![-1, 0]`.

More generally, `HasProd.norm_le_exp_of_sum_le` bounds any supplied infinite product from real
exponential bounds on its factors and a common bound on all finite sums of the exponents, and
`TauCeti.norm_tprod_le_exp_of_sum_le` gives the corresponding totalized product bound.

For infinite products with `Summable (fun i ↦ ‖f i‖)`, these estimates give the sharp majorants
`‖∏' i, (1 + f i) - 1‖ ≤ (∏' i, (1 + ‖f i‖)) - 1` and `‖∏' i, (1 + f i)‖ ≤ ∏' i, (1 + ‖f i‖)`,
together with the exponential corollaries `‖∏' i, (1 + f i)‖ ≤ exp (∑' i, ‖f i‖)` (in a seminormed
commutative ring) and `‖∏' i, (1 + f i) - 1‖ ≤ exp (∑' i, ‖f i‖) - 1` used to bound theta products
and Siegel functions on the upper half-plane, the exact zero-set characterization
`(∏' i, (1 + f i)) = 0 ↔ ∃ i, 1 + f i = 0`, and the finite-head times cofinite-tail splitting
`(∏ i ∈ t, (1 + f i)) * (∏' i : {i // i ∉ t}, (1 + f i)) = ∏' i, (1 + f i)`.

## Main declarations

* `Finset.norm_prod_one_add_sub_one_le_prod_one_add_norm_sub_one`: sharp finite-product majorant
  `‖∏ i ∈ s, (1 + u i) - 1‖ ≤ ∏ i ∈ s, (1 + ‖u i‖) - 1` in any `SeminormedCommRing`.
* `Finset.norm_prod_one_sub_sub_one_le_prod_one_add_norm_sub_one`: subtracted-term variant for
  `∏ i ∈ s, (1 - u i)`.
* `Finset.norm_prod_one_add_le_prod_one_add_norm`: `‖∏ i ∈ s, (1 + u i)‖ ≤ ∏ i ∈ s, (1 + ‖u i‖)`
  under `NormOneClass`.
* `Finset.norm_prod_le_exp_sum_mul`: factor bounds `‖x i‖ ≤ exp (K i t)` give
  `‖∏ i ∈ s, x i‖ ≤ exp ((∑ i ∈ s, K i) t)` under `NormOneClass`.
* `Finset.sum_one_sub_norm_sq_le_two`: a lower bound of one half on the norm of a product
  bounds the sum of the deficits `1 - ‖z i‖ ^ 2` by two.
* `TauCeti.norm_pow_sub_one_le`: the power case `‖xⁿ - 1‖ ≤ (1 + ‖x - 1‖)ⁿ - 1`, in any
  seminormed ring.
* `TauCeti.norm_one_add_pow_sub_one_le_mul_exp`: `‖(1 + z)ⁿ - 1‖ ≤ n ‖z‖ exp (n ‖z‖)`, in any
  seminormed ring.
* `TauCeti.norm_one_add_pow_sub_one_le_of_mul_norm_le`: if `n ‖z‖ ≤ A`, then
  `‖(1 + z)ⁿ - 1‖ ≤ A exp A`.
* `HasProd.norm_le_exp_of_sum_le`: exponential norm bound for a supplied infinite product from
  factor bounds `‖f i‖ ≤ exp (b i)` and finite-sum bounds `∑ i ∈ s, b i ≤ B`.
* `TauCeti.norm_tprod_one_add_sub_one_le_tprod_one_add_norm_sub_one`: sharp infinite-product
  distance-to-one majorant in any `SeminormedCommRing`.
* `TauCeti.norm_tprod_one_add_le_tprod_one_add_norm`: sharp infinite-product norm bound under
  `NormOneClass`.
* `TauCeti.norm_tprod_le_exp_of_sum_le`: totalized infinite-product norm bound from factor bounds
  `‖f i‖ ≤ exp (b i)` and finite-sum bounds `∑ i ∈ s, b i ≤ B`.
* `TauCeti.norm_tprod_one_add_le_exp_tsum`, `TauCeti.norm_tprod_one_add_sub_one_le`: exponential
  upper bounds in terms of `exp (∑' i, ‖f i‖)`.
* `TauCeti.tprod_norm_one_add_ne_zero_of_summable`: if the norms of the terms are summable
  and no factor vanishes, the product of the factor norms is nonzero.
* `TauCeti.tprod_one_add_eq_zero_iff`, `TauCeti.tprod_one_sub_eq_zero_iff`: for summable
  `‖f i‖` and multiplicative norm, `∏' i, (1 ± f i)` vanishes exactly when a factor vanishes.
* `TauCeti.hasProd_one_sub_zero_iff`: for `u i ∈ [0, 1]`, the partial products of the `1 - u i`
  tend to `0` if and only if one factor vanishes or `∑ i, u i` diverges.
* `TauCeti.prod_mul_tprod_compl_one_add`: finite-head times cofinite-tail factorization of an
  absolutely convergent product `∏' i, (1 + f i)` in any complete normed commutative ring.

## References

* A. Rainer, *Advanced Complex Analysis*, Proposition 14.2.
-/

public section

open Filter
open scoped BigOperators Topology

namespace Finset

section SeminormedCommRing

variable {ι R : Type*} [SeminormedCommRing R]

/-- **Sharp finite-product majorant.** For every finite family in a seminormed commutative ring,
`‖∏ i ∈ s, (1 + u i) - 1‖ ≤ ∏ i ∈ s, (1 + ‖u i‖) - 1`, with no condition on `‖1‖` and no
nonvanishing assumption on the factors. -/
theorem norm_prod_one_add_sub_one_le_prod_one_add_norm_sub_one (s : Finset ι) (u : ι → R) :
    ‖∏ i ∈ s, (1 + u i) - 1‖ ≤ ∏ i ∈ s, (1 + ‖u i‖) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hstep :
        (1 + u a) * ∏ i ∈ s, (1 + u i) - 1 =
          (∏ i ∈ s, (1 + u i) - 1) + u a * (∏ i ∈ s, (1 + u i) - 1) + u a := by ring
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hstep]
    calc ‖(∏ i ∈ s, (1 + u i) - 1) + u a * (∏ i ∈ s, (1 + u i) - 1) + u a‖
        ≤ ‖∏ i ∈ s, (1 + u i) - 1‖ + ‖u a * (∏ i ∈ s, (1 + u i) - 1)‖ + ‖u a‖ :=
          norm_add₃_le
      _ ≤ (∏ i ∈ s, (1 + ‖u i‖) - 1) + ‖u a‖ * (∏ i ∈ s, (1 + ‖u i‖) - 1) + ‖u a‖ := by
          gcongr
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
      _ = (1 + ‖u a‖) * (∏ i ∈ s, (1 + ‖u i‖)) - 1 := by ring

/-- Subtracted-term form of `Finset.norm_prod_one_add_sub_one_le_prod_one_add_norm_sub_one`:
`‖∏ i ∈ s, (1 - u i) - 1‖ ≤ ∏ i ∈ s, (1 + ‖u i‖) - 1` in any seminormed commutative ring. -/
theorem norm_prod_one_sub_sub_one_le_prod_one_add_norm_sub_one (s : Finset ι) (u : ι → R) :
    ‖∏ i ∈ s, (1 - u i) - 1‖ ≤ ∏ i ∈ s, (1 + ‖u i‖) - 1 := by
  simpa [sub_eq_add_neg] using s.norm_prod_one_add_sub_one_le_prod_one_add_norm_sub_one (-u)

/-- In a seminormed commutative ring with `‖1‖ = 1`,
`‖∏ i ∈ s, (1 + u i)‖ ≤ ∏ i ∈ s, (1 + ‖u i‖)`. -/
theorem norm_prod_one_add_le_prod_one_add_norm [NormOneClass R] (s : Finset ι) (u : ι → R) :
    ‖∏ i ∈ s, (1 + u i)‖ ≤ ∏ i ∈ s, (1 + ‖u i‖) := by
  have h := s.norm_prod_one_add_sub_one_le_prod_one_add_norm_sub_one u
  have h1 := norm_le_norm_sub_add (∏ i ∈ s, (1 + u i)) 1
  rw [norm_one] at h1
  linarith

/-- Exponential bounds `‖x i‖ ≤ exp (K i * t)` multiply over a finite product, adding the
constants. -/
theorem norm_prod_le_exp_sum_mul [NormOneClass R] (s : Finset ι) {x : ι → R} {K : ι → ℝ} {t : ℝ}
    (h : ∀ i ∈ s, ‖x i‖ ≤ Real.exp (K i * t)) :
    ‖∏ i ∈ s, x i‖ ≤ Real.exp ((∑ i ∈ s, K i) * t) := by
  rw [sum_mul, Real.exp_sum]
  exact (le_prod_of_submultiplicative_of_nonneg (norm : R → ℝ) norm_nonneg norm_one.le
    norm_mul_le s x).trans (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) h)

/-- If a finite product has norm at least one half, the sum of the deficits
`1 - ‖z i‖ ^ 2` is at most two. -/
theorem sum_one_sub_norm_sq_le_two (s : Finset ι) {z : ι → R} (h : 1 / 2 ≤ ‖∏ i ∈ s, z i‖) :
    ∑ i ∈ s, (1 - ‖z i‖ ^ 2) ≤ 2 := by
  rcases s.eq_empty_or_nonempty with he | hs
  · simp [he]
  have hfactor (i : ι) : ‖z i‖ ^ 2 ≤
      Real.exp (-(1 - ‖z i‖ ^ 2)) := by
    linarith [Real.add_one_le_exp (-(1 - ‖z i‖ ^ 2))]
  have hprod : ‖∏ i ∈ s, z i‖ ^ 2 ≤
      Real.exp (-(∑ i ∈ s, (1 - ‖z i‖ ^ 2))) := by
    calc
      _ ≤ (∏ i ∈ s, ‖z i‖) ^ 2 := by gcongr; exact s.norm_prod_le' hs z
      _ ≤ _ := by
        rw [← Finset.prod_pow, ← Finset.sum_neg_distrib, Real.exp_sum]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun i _ ↦ hfactor i
  set S := ∑ i ∈ s, (1 - ‖z i‖ ^ 2)
  -- If `S > 2`, then `exp (-S) < 1 / 4`; use `exp (S / 2) ≥ 1 + S / 2`.
  by_contra hlt
  have hlt' : 2 < S := not_le.1 hlt
  have he : 4 < Real.exp S := by
    have h2 : Real.exp S = Real.exp (S / 2) * Real.exp (S / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [h2]
    have hlarge : 2 < Real.exp (S / 2) := by linarith only [hlt', Real.add_one_le_exp (S / 2)]
    nlinarith [sq_nonneg (Real.exp (S / 2) - 2)]
  have hlow : (1 / 4 : ℝ) ≤ ‖∏ i ∈ s, z i‖ ^ 2 := by nlinarith
  have : Real.exp (-S) < 1 / 4 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) he
  linarith

end SeminormedCommRing

end Finset

/-- A supplied infinite product has norm at most `exp B` if each factor has norm at most
`exp (b i)` and every finite sum of the real exponents is at most `B`. -/
theorem HasProd.norm_le_exp_of_sum_le {ι R : Type*} [SeminormedCommRing R] [NormOneClass R]
    {f : ι → R} {a : R} (hf : HasProd f a) {b : ι → ℝ} {B : ℝ}
    (hb : ∀ i, ‖f i‖ ≤ Real.exp (b i))
    (hB : ∀ s : Finset ι, ∑ i ∈ s, b i ≤ B) : ‖a‖ ≤ Real.exp B := by
  refine le_of_tendsto' (Filter.Tendsto.norm hf) fun s ↦ ?_
  exact (Finset.le_prod_of_submultiplicative_of_nonneg (Norm.norm : R → ℝ) norm_nonneg
    norm_one.le norm_mul_le s f).trans <|
    (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hb i).trans <|
      (Real.exp_sum s b).symm.trans_le (Real.exp_le_exp.mpr (hB s))

namespace TauCeti

/-- **The distance of a power from one.** In any seminormed ring,
`‖xⁿ - 1‖ ≤ (1 + ‖x - 1‖)ⁿ - 1`. This is the finite-product majorant
`Finset.norm_prod_one_add_sub_one_le_prod_one_add_norm_sub_one` for `n` equal factors
`1 + (x - 1)`, without commutativity. -/
theorem norm_pow_sub_one_le {R : Type*} [SeminormedRing R] (x : R) (n : ℕ) :
    ‖x ^ n - 1‖ ≤ (1 + ‖x - 1‖) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : x ^ (n + 1) - 1 = (x ^ n - 1) + (x ^ n - 1) * (x - 1) + (x - 1) := by noncomm_ring
    calc ‖x ^ (n + 1) - 1‖ ≤ ‖x ^ n - 1‖ + ‖(x ^ n - 1) * (x - 1)‖ + ‖x - 1‖ :=
          h ▸ norm_add₃_le
      _ ≤ ((1 + ‖x - 1‖) ^ n - 1) + ((1 + ‖x - 1‖) ^ n - 1) * ‖x - 1‖ + ‖x - 1‖ := by
          gcongr
          exact (norm_mul_le _ _).trans (by gcongr)
      _ = (1 + ‖x - 1‖) ^ (n + 1) - 1 := by ring

/-- **The distance of a power of `1 + z` from one.** In any seminormed ring,
`‖(1 + z)ⁿ - 1‖ ≤ n ‖z‖ exp (n ‖z‖)`. -/
theorem norm_one_add_pow_sub_one_le_mul_exp {R : Type*} [SeminormedRing R] (z : R) (n : ℕ) :
    ‖(1 + z) ^ n - 1‖ ≤ n * ‖z‖ * Real.exp (n * ‖z‖) := by
  have hpow : (1 + ‖z‖) ^ n ≤ Real.exp (n * ‖z‖) := by
    rw [Real.exp_natCast_mul, add_comm]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) n
  -- `exp t - 1 ≤ t exp t`, from `1 - t ≤ exp (-t)` multiplied by `exp t`.
  have hexp : Real.exp (n * ‖z‖) - 1 ≤ n * ‖z‖ * Real.exp (n * ‖z‖) := by
    have h := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg (n * ‖z‖))
      (Real.exp_pos (n * ‖z‖)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith
  calc ‖(1 + z) ^ n - 1‖ ≤ (1 + ‖z‖) ^ n - 1 := by
        simpa only [add_sub_cancel_left] using norm_pow_sub_one_le (1 + z) n
    _ ≤ Real.exp (n * ‖z‖) - 1 := sub_le_sub_right hpow 1
    _ ≤ n * ‖z‖ * Real.exp (n * ‖z‖) := hexp

/-- In any seminormed ring, if `n ‖z‖ ≤ A`, then `‖(1 + z)ⁿ - 1‖ ≤ A exp A`. -/
theorem norm_one_add_pow_sub_one_le_of_mul_norm_le {R : Type*} [SeminormedRing R] {z : R}
    {n : ℕ} {A : ℝ} (h : n * ‖z‖ ≤ A) : ‖(1 + z) ^ n - 1‖ ≤ A * Real.exp A :=
  (norm_one_add_pow_sub_one_le_mul_exp z n).trans
    (mul_le_mul h (Real.exp_le_exp.2 h) (Real.exp_pos _).le
      ((by positivity : (0 : ℝ) ≤ n * ‖z‖).trans h))

section SeminormedCommRing

variable {ι R : Type*} [SeminormedCommRing R]

/-- **Sharp infinite-product distance-to-one majorant.** In a seminormed commutative ring,
`‖∏' i, (1 + f i) - 1‖ ≤ (∏' i, (1 + ‖f i‖)) - 1` whenever `∑' i, ‖f i‖` converges, with no
condition on `‖1‖`. -/
theorem norm_tprod_one_add_sub_one_le_tprod_one_add_norm_sub_one {f : ι → R}
    (hf : Summable fun i ↦ ‖f i‖) :
    ‖∏' i, (1 + f i) - 1‖ ≤ (∏' i, (1 + ‖f i‖)) - 1 := by
  have hm : Multipliable fun i ↦ 1 + ‖f i‖ := Real.multipliable_one_add_of_summable hf
  by_cases h : Multipliable fun i ↦ 1 + f i
  · exact le_of_tendsto_of_tendsto' ((h.hasProd.sub_const 1).norm) (hm.hasProd.sub_const 1)
      fun s ↦ s.norm_prod_one_add_sub_one_le_prod_one_add_norm_sub_one f
  · rw [tprod_eq_one_of_not_multipliable h, sub_self, norm_zero, sub_nonneg]
    refine ge_of_tendsto' hm.hasProd fun s ↦ ?_
    simpa using Finset.prod_le_prod₀ (s := s) (f := fun _ ↦ (1 : ℝ)) (g := fun i ↦ 1 + ‖f i‖)
      (fun _ _ ↦ zero_le_one) fun i _ ↦ le_add_of_nonneg_right (norm_nonneg (f i))

variable [NormOneClass R]

/-- In a seminormed commutative ring with `‖1‖ = 1`,
`‖∏' i, (1 + f i)‖ ≤ ∏' i, (1 + ‖f i‖)` whenever `∑' i, ‖f i‖` converges. -/
theorem norm_tprod_one_add_le_tprod_one_add_norm {f : ι → R}
    (hf : Summable fun i ↦ ‖f i‖) :
    ‖∏' i, (1 + f i)‖ ≤ ∏' i, (1 + ‖f i‖) := by
  have hm : Multipliable fun i ↦ 1 + ‖f i‖ := Real.multipliable_one_add_of_summable hf
  by_cases h : Multipliable fun i ↦ 1 + f i
  · exact le_of_tendsto_of_tendsto' (Filter.Tendsto.norm h.hasProd) hm.hasProd
      fun s ↦ s.norm_prod_one_add_le_prod_one_add_norm f
  · rw [tprod_eq_one_of_not_multipliable h, norm_one]
    refine ge_of_tendsto' hm.hasProd fun s ↦ ?_
    simpa using Finset.prod_le_prod₀ (s := s) (f := fun _ ↦ (1 : ℝ)) (g := fun i ↦ 1 + ‖f i‖)
      (fun _ _ ↦ zero_le_one) fun i _ ↦ le_add_of_nonneg_right (norm_nonneg (f i))

/-- The totalized infinite product has norm at most `exp B` if each factor has norm at most
`exp (b i)` and every finite sum of the real exponents is at most `B`. -/
theorem norm_tprod_le_exp_of_sum_le {f : ι → R} {b : ι → ℝ} {B : ℝ}
    (hb : ∀ i, ‖f i‖ ≤ Real.exp (b i))
    (hB : ∀ s : Finset ι, ∑ i ∈ s, b i ≤ B) : ‖∏' i, f i‖ ≤ Real.exp B := by
  by_cases h : Multipliable f
  · exact h.hasProd.norm_le_exp_of_sum_le hb hB
  · rw [tprod_eq_one_of_not_multipliable h, norm_one]
    exact Real.one_le_exp (by simpa using hB ∅)

/-- In a seminormed commutative ring, `‖∏' i, (1 + f i)‖ ≤ exp (∑' i, ‖f i‖)` whenever
`‖f i‖` is summable. -/
theorem norm_tprod_one_add_le_exp_tsum {f : ι → R} (hf : Summable fun i ↦ ‖f i‖) :
    ‖∏' i, (1 + f i)‖ ≤ Real.exp (∑' i, ‖f i‖) := by
  refine norm_tprod_le_exp_of_sum_le (b := fun i ↦ ‖f i‖) ?_ ?_
  · intro i
    calc
      ‖1 + f i‖ ≤ 1 + ‖f i‖ := (norm_add_le _ _).trans_eq (by rw [norm_one])
      _ ≤ Real.exp ‖f i‖ := by simpa only [add_comm] using Real.add_one_le_exp ‖f i‖
  · exact fun s ↦ hf.sum_le_tsum s fun _ _ ↦ norm_nonneg _

end SeminormedCommRing

section NormedCommRing

variable {ι R : Type*} [NormedCommRing R] [NormOneClass R]

/-- In a normed commutative ring, `‖∏' i, (1 + f i) - 1‖ ≤ exp (∑' i, ‖f i‖) - 1` whenever the
norms `‖f i‖` are summable. -/
theorem norm_tprod_one_add_sub_one_le {f : ι → R} (hf : Summable fun i ↦ ‖f i‖) :
    ‖∏' i, (1 + f i) - 1‖ ≤ Real.exp (∑' i, ‖f i‖) - 1 := by
  by_cases h : Multipliable fun i ↦ 1 + f i
  · refine le_of_tendsto' ((h.hasProd.sub_const 1).norm) fun s ↦ ?_
    exact (s.norm_prod_one_add_sub_one_le f).trans <| sub_le_sub_right
      (Real.exp_le_exp.2 (hf.sum_le_tsum s fun _ _ ↦ norm_nonneg _)) 1
  · rw [tprod_eq_one_of_not_multipliable h, sub_self, norm_zero, sub_nonneg]
    exact Real.one_le_exp (tsum_nonneg fun _ ↦ norm_nonneg _)

/-- If the norms of the terms are summable and every `1 + f i` is nonzero, the product
of their norms is nonzero. -/
theorem tprod_norm_one_add_ne_zero_of_summable {f : ι → R} (hf : Summable fun i ↦ ‖f i‖)
    (h : ∀ i, 1 + f i ≠ 0) : ∏' i, ‖1 + f i‖ ≠ 0 := by
  have hp (i : ι) := norm_pos_iff.mpr (h i)
  rw [← Real.rexp_tsum_eq_tprod hp hf.summable_log_norm_one_add]
  exact Real.exp_ne_zero _

/-- With multiplicative norm and summable `‖f i‖`, the product of the `1 + f i` vanishes
exactly when a factor vanishes. In an incomplete ring a nonmultipliable family has product
one by convention. -/
theorem tprod_one_add_eq_zero_iff [NormMulClass R] {f : ι → R}
    (hf : Summable fun i ↦ ‖f i‖) :
    (∏' i, (1 + f i)) = 0 ↔ ∃ i, 1 + f i = 0 := by
  refine ⟨fun h ↦ ?_, tprod_of_exists_eq_zero⟩
  by_contra! hne
  by_cases hm : Multipliable fun i ↦ 1 + f i
  · apply tprod_norm_one_add_ne_zero_of_summable hf hne
    rw [← Multipliable.norm_tprod hm, h, norm_zero]
  · have : Nontrivial R := NormOneClass.nontrivial
    exact one_ne_zero ((tprod_eq_one_of_not_multipliable hm).symm.trans h)

/-- Subtracted-term form of `TauCeti.tprod_one_add_eq_zero_iff`: for summable `‖f i‖`,
`∏' i, (1 - f i)` vanishes if and only if `f i = 1` for some `i`. -/
theorem tprod_one_sub_eq_zero_iff [NormMulClass R] {f : ι → R}
    (hf : Summable fun i ↦ ‖f i‖) :
    (∏' i, (1 - f i)) = 0 ↔ ∃ i, f i = 1 := by
  have h := tprod_one_add_eq_zero_iff (f := fun i ↦ -f i) (by simpa using hf)
  simp only [← sub_eq_add_neg, sub_eq_zero, eq_comm (a := (1 : R))] at h
  exact h

/-- In a complete normed commutative ring, any absolutely convergent product `∏' i, (1 + f i)`
splits into the finite product over `t : Finset ι` times the complementary infinite product over
`{i // i ∉ t}`, even when factors in `t` vanish. -/
theorem prod_mul_tprod_compl_one_add [CompleteSpace R] {f : ι → R}
    (hf : Summable fun i ↦ ‖f i‖) (t : Finset ι) :
    (∏ i ∈ t, (1 + f i)) * (∏' i : {i // i ∉ t}, (1 + f i)) = ∏' i, (1 + f i) := by
  have hs : Multipliable (fun i : (t : Set ι) ↦ 1 + f i) := (hasProd_fintype _).multipliable
  have hsc : Multipliable (fun i : ↑(t : Set ι)ᶜ ↦ 1 + f i) :=
    multipliable_one_add_of_summable (hf.subtype _)
  have hmul := hs.tprod_mul_tprod_compl (s := (t : Set ι)) (f := fun i ↦ 1 + f i) hsc
  rw [t.tprod_subtype' fun i ↦ 1 + f i] at hmul
  have heq : (∏' i : ↑(t : Set ι)ᶜ, (1 + f i)) = ∏' i : {i // i ∉ t}, (1 + f i) :=
    (Equiv.subtypeEquivRight (p := (· ∈ (t : Set ι)ᶜ)) (q := (· ∉ t)) fun i ↦ by simp).tprod_eq
      fun i ↦ 1 + f i
  rwa [heq] at hmul

end NormedCommRing

/-- For real numbers `u i ∈ [0, 1]`, the partial products of the `1 - u i` tend to `0` if and only
if some `u i` is `1` or `∑ i, u i` diverges. -/
theorem hasProd_one_sub_zero_iff {ι : Type*} {u : ι → ℝ} (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1) :
    HasProd (fun i ↦ 1 - u i) 0 ↔ (∃ i, u i = 1) ∨ ¬Summable u := by
  refine ⟨fun h ↦ or_iff_not_imp_right.2 fun hu ↦
    (tprod_one_sub_eq_zero_iff (not_not.1 hu).norm).1 h.tprod_eq, ?_⟩
  rintro (⟨i, hi⟩ | hu)
  · exact hasProd_zero_of_exists_eq_zero ⟨i, by rw [hi, sub_self]⟩
  -- The partial products are at most `exp (-∑ i ∈ s, u i)`.
  have hsum : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, u i) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (Finset.sum_mono_set_of_nonneg h0) fun B ↦ by
      by_contra! hB
      exact hu (summable_of_sum_le h0 fun s ↦ (hB s).le)
  refine squeeze_zero (fun s ↦ Finset.prod_nonneg fun i _ ↦ sub_nonneg.2 (h1 i)) (fun s ↦ ?_)
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsum)
  rw [Function.comp_apply, ← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.2 (h1 i)) fun i _ ↦ Real.one_sub_le_exp_neg _

end TauCeti

/-! ### Examples

The sharp bound `Finset.norm_prod_one_add_sub_one_le_prod_one_add_norm_sub_one` is an equality at
`u = ![1, 1]` (where both sides equal `3`, strictly below `exp 2 - 1`) and at `u = ![-1, 0]`
(where a factor vanishes and both sides equal `1`). -/

example :
    ‖∏ i : Fin 2, (1 + (![1, 1] i : ℂ)) - 1‖ = 3 ∧
      ∏ i : Fin 2, (1 + ‖(![1, 1] i : ℂ)‖) - 1 = 3 := by
  norm_num [Fin.prod_univ_two]

example :
    ‖∏ i : Fin 2, (1 + (![-1, 0] i : ℂ)) - 1‖ = 1 ∧
      ∏ i : Fin 2, (1 + ‖(![-1, 0] i : ℂ)‖) - 1 = 1 := by
  norm_num [Fin.prod_univ_two]

