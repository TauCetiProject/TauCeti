/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.LFunction

/-!
# Euler products of arithmetic functions: products, ring maps and majorants

Mathlib's `ArithmeticFunction.eulerProduct f` is the formal product of a family `f i` of
arithmetic functions. When `f i` agrees with `1` at each fixed index for all but finitely many
`i`, each of its coefficients is the corresponding coefficient of a finite partial product
(`ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo`). This file draws three consequences:

* the Euler product of a pointwise product of families is the product of the Euler products
  (`ArithmeticFunction.eulerProduct_mul`);
* a ring homomorphism applied coefficientwise commutes with Euler products
  (`ArithmeticFunction.map_eulerProduct_apply`);
* a majorant of the factors, up to a completely multiplicative weight `w`, is a majorant of the
  Euler product (`ArithmeticFunction.norm_eulerProduct_apply_le`). Together with its local form
  for factors `f(q⁻ˢ)` (`ArithmeticFunction.norm_ofPowerSeries_apply_le`), this reduces a bound on
  the coefficients of an Euler product to bounds on the coefficients of its local power series.

The majorant is how one bounds the coefficients of an `L`-function by those of a simpler Euler
product: for instance, a bound `|a_{p^m}| ≤ (m + 1) p^{m/2}` on every local factor gives
`|a_n| ≤ √n · d(n)` for the whole Dirichlet series.
-/

public section

open Filter

namespace ArithmeticFunction

variable {ι R : Type*}

section CommSemiring

variable [CommSemiring R]

/-- If every coefficient of `f i` is eventually that of `1`, then for each `n`, the finite partial
products of `f` agree with the Euler product at every index up to `n`, for all large finite sets
of factors. -/
theorem eventually_forall_le_prod_apply_eq_eulerProduct_apply (f : ι → ArithmeticFunction R)
    (hf : ∀ n, ∀ᶠ i in cofinite, f i n = (1 : ArithmeticFunction R) n) (n : ℕ) :
    ∀ᶠ s in atTop, ∀ m ≤ n, (∏ i ∈ s, f i) m = eulerProduct f m :=
  (eventually_all_finite (Set.finite_Iic n)).mpr fun m _ ↦
    tendsTo_eulerProduct_of_tendsTo f hf m

/-- If every coefficient of each of `f i` and `g i` is eventually that of `1`, then so is every
coefficient of `f i * g i`. -/
theorem eventually_mul_apply_eq_one_apply {f g : ι → ArithmeticFunction R}
    (hf : ∀ n, ∀ᶠ i in cofinite, f i n = (1 : ArithmeticFunction R) n)
    (hg : ∀ n, ∀ᶠ i in cofinite, g i n = (1 : ArithmeticFunction R) n) (n : ℕ) :
    ∀ᶠ i in cofinite, (f i * g i) n = (1 : ArithmeticFunction R) n := by
  -- the coefficient at `n` of a product only involves the coefficients at the divisors of `n`
  have hle (h : ι → ArithmeticFunction R)
      (hh : ∀ n, ∀ᶠ i in cofinite, h i n = (1 : ArithmeticFunction R) n) :
      ∀ᶠ i in cofinite, ∀ m ∈ n.divisors, h i m = (1 : ArithmeticFunction R) m :=
    (eventually_all_finset n.divisors).mpr fun m _ ↦ hh m
  filter_upwards [hle f hf, hle g hg] with i hfi hgi
  rw [← one_mul (1 : ArithmeticFunction R), ArithmeticFunction.mul_apply,
    ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [hfi x.1 (Nat.fst_mem_divisors_of_mem_antidiagonal hx),
    hgi x.2 (Nat.snd_mem_divisors_of_mem_antidiagonal hx)]

/-- **The Euler product of a product of families** is the product of their Euler products, when
every coefficient of each factor is eventually that of `1`. -/
theorem eulerProduct_mul {f g : ι → ArithmeticFunction R}
    (hf : ∀ n, ∀ᶠ i in cofinite, f i n = (1 : ArithmeticFunction R) n)
    (hg : ∀ n, ∀ᶠ i in cofinite, g i n = (1 : ArithmeticFunction R) n) :
    eulerProduct (fun i ↦ f i * g i) = eulerProduct f * eulerProduct g := by
  ext n
  obtain ⟨s, hfs, hgs, hfgs⟩ :=
    ((eventually_forall_le_prod_apply_eq_eulerProduct_apply f hf n).and <|
      (eventually_forall_le_prod_apply_eq_eulerProduct_apply g hg n).and <|
        eventually_forall_le_prod_apply_eq_eulerProduct_apply _
          (eventually_mul_apply_eq_one_apply hf hg) n).exists
  rw [← hfgs n le_rfl, Finset.prod_mul_distrib, ArithmeticFunction.mul_apply,
    ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [hfs x.1 (Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hx)),
    hgs x.2 (Nat.divisor_le (Nat.snd_mem_divisors_of_mem_antidiagonal hx))]

/-- **Ring homomorphisms commute with Euler products.** If `φ` carries every coefficient of `f i`
to the corresponding coefficient of `f' i`, and every coefficient of `f i` is eventually that of
`1`, then `φ` carries every coefficient of the Euler product of `f` to that of `f'`. -/
theorem map_eulerProduct_apply {S : Type*} [CommSemiring S] (φ : R →+* S)
    {f : ι → ArithmeticFunction R} {f' : ι → ArithmeticFunction S}
    (h : ∀ i n, φ (f i n) = f' i n)
    (hf : ∀ n, ∀ᶠ i in cofinite, f i n = (1 : ArithmeticFunction R) n) (n : ℕ) :
    φ (eulerProduct f n) = eulerProduct f' n := by
  have hφ1 (m : ℕ) : φ ((1 : ArithmeticFunction R) m) = (1 : ArithmeticFunction S) m := by
    rw [ArithmeticFunction.one_apply, ArithmeticFunction.one_apply]
    split_ifs <;> simp
  have hf' (m : ℕ) : ∀ᶠ i in cofinite, f' i m = (1 : ArithmeticFunction S) m :=
    (hf m).mono fun i hi ↦ by rw [← h, hi, hφ1]
  -- `φ` commutes with every finite partial product
  have hprod (s : Finset ι) (m : ℕ) : φ ((∏ i ∈ s, f i) m) = (∏ i ∈ s, f' i) m := by
    classical
    induction s using Finset.induction_on generalizing m with
    | empty => simpa using hφ1 m
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi, ArithmeticFunction.mul_apply, map_sum, map_mul, h, ih]
  obtain ⟨s, hs, hs'⟩ := ((tendsTo_eulerProduct_of_tendsTo f hf n).and
    (tendsTo_eulerProduct_of_tendsTo f' hf' n)).exists
  rw [← hs, ← hs', hprod]

/-- **The factors `f(q⁻ˢ)` are eventually trivial at each index.** If `q i → ∞` (a Northcott
family) and every power series `f i` has constant coefficient `1`, then for each `n` all but
finitely many of the arithmetic functions `f i (q i ⁻ˢ)` have the coefficient of `1` at `n`. This is
the hypothesis under which the finite partial products compute the Euler product; the argument is
the one inside Mathlib's `ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries`. -/
theorem eventually_ofPowerSeries_apply_eq_one_apply (q : ι → ℕ) [Northcott q]
    (f : ι → PowerSeries R) (hf : ∀ i, (f i).constantCoeff = 1) (n : ℕ) :
    ∀ᶠ i in cofinite, ofPowerSeries (q i) (f i) n = (1 : ArithmeticFunction R) n := by
  -- only the finitely many `i` with `q i ≤ n` can contribute at the index `n ≥ 2`
  refine (tendsto_atTop.mp ((northcott_iff_tendsto q).mp ‹_›) (n + 1)).mono fun i hi ↦ ?_
  rcases n with _ | _ | n
  · simp
  · simp [hf]
  · rw [ofPowerSeries_apply (by lia), Function.extend_apply', Pi.zero_apply,
      one_apply_ne (by lia)]
    rintro ⟨k, hk⟩
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp at hk
    have := Nat.le_self_pow hk0 (q i)
    lia

/-- **Ring homomorphisms commute with `ofPowerSeries`**: applying `φ` to a coefficient of
`F(q⁻ˢ)` gives the corresponding coefficient of `(φ F)(q⁻ˢ)`. -/
theorem map_ofPowerSeries_apply {S : Type*} [CommSemiring S] (φ : R →+* S) (q : ℕ)
    (F : PowerSeries R) (n : ℕ) :
    φ (ofPowerSeries q F n) = ofPowerSeries q (PowerSeries.map φ F) n := by
  by_cases hq : 1 < q
  · rw [ofPowerSeries_apply hq, ofPowerSeries_apply hq, Function.apply_extend φ]
    congr 1
    ext m
    simp
  · -- for `q ≤ 1`, `ofPowerSeries` is the junk value `algebraMap _ _ constantCoeff`, which is
    -- supported at `1`; Mathlib states no `apply` lemma for it away from `1`, so we unfold it
    rcases eq_or_ne n 1 with rfl | hn
    · rw [ofPowerSeries_apply_one, ofPowerSeries_apply_one,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
    · simp [ofPowerSeries, hq, Algebra.algebraMap_eq_smul_one, one_apply_ne hn]

end CommSemiring

section Majorant

variable [SeminormedCommRing R] [NormOneClass R]

omit [NormOneClass R] in
/-- **A local majorant of a factor `f(q⁻ˢ)`.** If the coefficients of the power series `F` are
bounded by `w q ^ m` times those of `G`, for a completely multiplicative weight `w`, then the
coefficients of the arithmetic function `F(q⁻ˢ)` are bounded by `w` times those of `G(q⁻ˢ)`. -/
theorem norm_ofPowerSeries_apply_le (w : ℕ →* ℝ) (q : ℕ) {F : PowerSeries R}
    {G : PowerSeries ℝ} (h : ∀ m, ‖PowerSeries.coeff m F‖ ≤ w q ^ m * PowerSeries.coeff m G)
    (n : ℕ) :
    ‖ofPowerSeries q F n‖ ≤ w n * ofPowerSeries q G n := by
  by_cases hq : 1 < q
  · by_cases hn : ∃ m, q ^ m = n
    · obtain ⟨m, rfl⟩ := hn
      rw [ofPowerSeries_apply_pow hq, ofPowerSeries_apply_pow hq, map_pow]
      exact h m
    · rw [ofPowerSeries_apply hq, ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hn,
        Function.extend_apply' _ _ _ hn]
      simp
  · -- for `q ≤ 1`, `ofPowerSeries` is the junk value `algebraMap _ _ constantCoeff`, which is
    -- supported at `1`; Mathlib states no `apply` lemma for it away from `1`, so we unfold it
    rcases eq_or_ne n 1 with rfl | hn
    · simpa using h 0
    · simp [ofPowerSeries, hq, Algebra.algebraMap_eq_smul_one, one_apply_ne hn]

/-- **A majorant of the factors is a majorant of the Euler product.** If the coefficients of each
`f i` are bounded in norm by those of `g i` up to a completely multiplicative weight `w`, then so
are those of the Euler product of `f` by those of the Euler product of `g`, provided every
coefficient of `f i` and of `g i` is eventually that of `1`. No sign condition on `g` is needed:
the hypotheses force its coefficients to be nonnegative wherever `w` is positive. -/
theorem norm_eulerProduct_apply_le (w : ℕ →* ℝ) {f : ι → ArithmeticFunction R}
    {g : ι → ArithmeticFunction ℝ} (hfg : ∀ i n, ‖f i n‖ ≤ w n * g i n)
    (hf : ∀ n, ∀ᶠ i in cofinite, f i n = (1 : ArithmeticFunction R) n)
    (hg : ∀ n, ∀ᶠ i in cofinite, g i n = (1 : ArithmeticFunction ℝ) n) (n : ℕ) :
    ‖eulerProduct f n‖ ≤ w n * eulerProduct g n := by
  -- the bound passes to every finite partial product, by induction on the set of factors
  have hprod (s : Finset ι) (m : ℕ) : ‖(∏ i ∈ s, f i) m‖ ≤ w m * (∏ i ∈ s, g i) m := by
    classical
    induction s using Finset.induction_on generalizing m with
    | empty =>
      simp only [Finset.prod_empty, ArithmeticFunction.one_apply]
      split_ifs with hm
      · simp [hm]
      · simp
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi, ArithmeticFunction.mul_apply, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx ↦ ?_)
      rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, map_mul]
      calc ‖f i x.1 * (∏ i ∈ s, f i) x.2‖
          ≤ ‖f i x.1‖ * ‖(∏ i ∈ s, f i) x.2‖ := norm_mul_le _ _
        _ ≤ (w x.1 * g i x.1) * (w x.2 * (∏ i ∈ s, g i) x.2) :=
          mul_le_mul (hfg i x.1) (ih x.2) (norm_nonneg _) ((norm_nonneg _).trans (hfg i x.1))
        _ = w x.1 * w x.2 * (g i x.1 * (∏ i ∈ s, g i) x.2) := by ring
  obtain ⟨s, hs, hs'⟩ := ((tendsTo_eulerProduct_of_tendsTo f hf n).and
    (tendsTo_eulerProduct_of_tendsTo g hg n)).exists
  rw [← hs, ← hs']
  exact hprod s n

end Majorant

end ArithmeticFunction
