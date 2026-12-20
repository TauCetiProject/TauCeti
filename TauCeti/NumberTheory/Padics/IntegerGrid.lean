/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Schwarz
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.NumberTheory.Padics.MahlerBasis
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.PowerSeries.Weierstrass.ApproximateZeros
import TauCeti.RingTheory.PowerSeries.HasseDeriv.Eval

/-!
# Interpolation on grids of p-adic integers

In the `p`-adic method of linear forms in logarithms, an auxiliary function `f` analytic on a
closed disc of radius `c ≥ 1` over a field `K ⊇ ℚ_p` vanishes to order `T` at the points of a grid
of `p`-adic integers, typically rational integers. The Schwarz lemma for restricted series bounds
`f` at every other `p`-adic integer `x` by the interpolation denominator `∏_{b} (x - b)`:

```text
‖f(x)‖ ≤ ‖f‖_c * (‖∏_{b ∈ s} (x - b)‖ / c ^ #s) ^ T.
```

This file makes the denominators explicit for the grids of the method.

* For an arithmetic progression `a, a + d, …, a + (n - 1) d` with unit step `d`, rescaling by `d`
  turns the denominator into a value `y (y - 1) ⋯ (y - n + 1)` of the descending Pochhammer
  polynomial on `ℤ_p`, which Mathlib bounds by `‖n!‖` (`PadicInt.norm_ascPochhammer_le`). Hence
  `‖∏_{j < n} (x - (a + j d))‖ ≤ ‖n!‖`, whatever the position of `x`.
* For the integers `0 ≤ j < N` not divisible by an auxiliary integer `q` prime to `p`, the grid
  contains the `q - 1` progressions `r + q m`, `1 ≤ r < q`, `m < ⌊N / q⌋`, each with unit step
  `q`. Hence the denominator has norm at most `‖⌊N / q⌋!‖ ^ (q - 1)`.

When the auxiliary function only nearly vanishes on the grid, as happens after a logarithm has
been eliminated from it, the Schwarz lemma with approximate zeros
(`PowerSeries.IsRestricted.norm_evalAt_le_max_gaussNorm_mul_prod_pow`) applies instead. Its
interpolation denominators on the integers `0 ≤ j < N` are bounded through the separation of these
integers: the distances from `j` to the other integers `0 ≤ i < N` multiply to `j! (N - 1 - j)!`
up to sign, a divisor of `(N - 1)!`.

The extrapolation steps of the method also need the Hasse derivatives of `f` at new points. Since
`D⁽ᵏ⁾ f` vanishes to order `T - k` on the grid and `‖D⁽ᵏ⁾ f‖_c ≤ c⁻ᵏ ‖f‖_c`, each bound holds for
`D⁽ᵏ⁾ f` with the exponent `T - k` and an extra factor `c⁻ᵏ`:

```text
‖(D⁽ᵏ⁾ f)(x)‖ ≤ c⁻ᵏ * ‖f‖_c * (‖∏_{b ∈ s} (x - b)‖ / c ^ #s) ^ (T - k).
```

## Main results

* `PadicInt.norm_prod_range_sub_add_mul_le`: the factorial bound for a progression with unit step.
* `PadicInt.norm_prod_filter_not_dvd_sub_le`: the bound for the integers not divisible by `q`.
* `PowerSeries.IsRestricted.norm_evalAt_le_gaussNorm_mul_norm_prod`: the Schwarz lemma on a grid
  of `p`-adic integers, with the interpolation denominator.
* `PowerSeries.IsRestricted.norm_evalAt_le_gaussNorm_mul_norm_factorial`,
  `PowerSeries.IsRestricted.norm_evalAt_le_gaussNorm_mul_norm_factorial_pow`: its explicit
  forms on a progression and on the integers not divisible by `q`.
* `PadicInt.norm_factorial_le_prod_norm_sub`: the distances from `j` to the other integers
  `0 ≤ i < N` multiply to a `p`-adic integer of norm at least `‖(N - 1)!‖`.
* `PowerSeries.IsRestricted.norm_evalAt_le_max_gaussNorm_mul_norm_factorial_pow`: the Schwarz
  lemma with approximate zeros on the integers not divisible by `q`.
* `PowerSeries.IsRestricted.norm_evalAt_hasseDeriv_le_gaussNorm_mul_norm_prod`,
  `PowerSeries.IsRestricted.norm_evalAt_hasseDeriv_le_gaussNorm_mul_norm_factorial`,
  `PowerSeries.IsRestricted.norm_evalAt_hasseDeriv_le_gaussNorm_mul_norm_factorial_pow`: the same
  three bounds for the Hasse derivatives `D⁽ᵏ⁾ f`.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113, §1.
-/

public section

open Finset

namespace PadicInt

variable {p : ℕ} [Fact p.Prime]

/-- **Interpolation denominators on a progression.** For `p`-adic integers `x` and `a` and a unit
step `d`, the product of the distances from `x` to the `n` points `a + j d`, `j < n`, has norm at
most `‖n!‖`. -/
theorem norm_prod_range_sub_add_mul_le (x a : ℤ_[p]) {d : ℤ_[p]} (hd : IsUnit d) (n : ℕ) :
    ‖∏ j ∈ range n, (x - (a + j * d))‖ ≤ ‖(n.factorial : ℤ_[p])‖ := by
  obtain ⟨u, rfl⟩ := hd
  -- rescaling by the unit `u` turns the progression into `0, 1, …, n - 1`
  have hprod : ∏ j ∈ range n, (x - (a + j * u)) =
      (u : ℤ_[p]) ^ n * (descPochhammer ℤ_[p] n).eval (↑u⁻¹ * (x - a)) := by
    have h := pow_card_mul_prod (s := range n) (b := (u : ℤ_[p]))
      (f := fun j : ℕ ↦ ↑u⁻¹ * (x - a) - j)
    rw [card_range] at h
    rw [descPochhammer_eval_eq_prod_range, h]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [mul_sub, ← mul_assoc, Units.mul_inv, one_mul]
    ring
  rw [hprod, norm_mul, norm_pow, norm_units, one_pow, one_mul,
    descPochhammer_eval_eq_ascPochhammer]
  exact norm_ascPochhammer_le n _

/-- **Interpolation denominators on the integers not divisible by `q`.** Let `q` be prime to
`p`. For a `p`-adic integer `x`, the product of the distances from `x` to the integers
`0 ≤ j < N` not divisible by `q` has norm at most `‖⌊N / q⌋!‖ ^ (q - 1)`. -/
theorem norm_prod_filter_not_dvd_sub_le (x : ℤ_[p]) {q : ℕ} (hq : p.Coprime q) (N : ℕ) :
    ‖∏ j ∈ (range N).filter (¬q ∣ ·), (x - j)‖ ≤ ‖((N / q).factorial : ℤ_[p])‖ ^ (q - 1) := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact (Nat.Prime.one_lt Fact.out).ne' (Nat.coprime_zero_right p |>.mp hq)
  -- the `q - 1` progressions `r + q m`, `1 ≤ r < q`, `m < ⌊N / q⌋`, inside the grid
  set g : ℕ × ℕ → ℕ := fun rm ↦ rm.1 + q * rm.2
  have hinj : Set.InjOn g (Ico 1 q ×ˢ range (N / q) : Finset (ℕ × ℕ)) := by
    rintro ⟨r, m⟩ hrm ⟨r', m'⟩ hrm' h
    simp only [coe_product, coe_Ico, coe_range, Set.mem_prod, Set.mem_Ico, Set.mem_Iio] at hrm hrm'
    obtain ⟨⟨-, hr⟩, -⟩ := hrm
    obtain ⟨⟨-, hr'⟩, -⟩ := hrm'
    have hmod := congrArg (· % q) h
    simp only [g, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at hmod
    subst hmod
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq0) (by simpa [g] using h))
  have hsub : (Ico 1 q ×ˢ range (N / q)).image g ⊆ (range N).filter (¬q ∣ ·) := by
    simp only [subset_iff, mem_image, mem_product, mem_Ico, mem_range, mem_filter]
    rintro _ ⟨⟨r, m⟩, ⟨⟨hr1, hrq⟩, hm⟩, rfl⟩
    dsimp only at hr1 hrq hm
    refine ⟨?_, fun h ↦ ?_⟩
    · have h1 := Nat.div_mul_le_self N q
      have h2 : q * (m + 1) ≤ q * (N / q) := Nat.mul_le_mul_left q hm
      simp only [g]
      nlinarith
    · have := (Nat.dvd_add_right (dvd_mul_right q m)).mp (by simpa [g, add_comm] using h)
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
  obtain ⟨c, hc⟩ := prod_dvd_prod_of_subset _ _ (fun j : ℕ ↦ x - j) hsub
  rw [hc, norm_mul, prod_image hinj, prod_product]
  refine (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one c)).trans ?_
  rw [norm_prod, ← Nat.card_Ico 1 q, ← prod_const]
  refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦ ?_
  simpa [g, mul_comm] using norm_prod_range_sub_add_mul_le x r (isUnit_natCast_of_coprime hq) _

/-- **Separation of the integers `0 ≤ i < N`.** The product of the distances from an integer
`0 ≤ j < N` to the other integers `0 ≤ i < N` is `j! (N - 1 - j)!` up to sign, a divisor of
`(N - 1)!`, so its norm is at least `‖(N - 1)!‖`. -/
theorem norm_factorial_le_prod_norm_sub {N j : ℕ} (hj : j < N) :
    ‖((N - 1).factorial : ℤ_[p])‖ ≤ ∏ i ∈ (range N).erase j, ‖(j : ℤ_[p]) - i‖ := by
  have hsplit : (range N).erase j = range j ∪ Ico (j + 1) N := by
    ext i
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hdisj : Disjoint (range j) (Ico (j + 1) N) :=
    disjoint_left.2 fun i hi hi' ↦ by simp only [mem_range, mem_Ico] at hi hi'; omega
  -- the points below `j` give `j!`, those above give `(N - 1 - j)!`
  have hbelow : ∏ i ∈ range j, ‖(j : ℤ_[p]) - i‖ = ‖(j.factorial : ℤ_[p])‖ := by
    rw [← prod_range_reflect, ← prod_range_add_one_eq_factorial, Nat.cast_prod, norm_prod]
    refine prod_congr rfl fun i hi ↦ ?_
    rw [mem_range] at hi
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring_nf
  have habove : ∏ i ∈ Ico (j + 1) N, ‖(j : ℤ_[p]) - i‖ = ‖((N - 1 - j).factorial : ℤ_[p])‖ := by
    rw [prod_Ico_eq_prod_range, show N - (j + 1) = N - 1 - j by omega,
      ← prod_range_add_one_eq_factorial, Nat.cast_prod, norm_prod]
    refine prod_congr rfl fun k _ ↦ ?_
    rw [show (j : ℤ_[p]) - ((j + 1 + k : ℕ) : ℤ_[p]) = -((k + 1 : ℕ) : ℤ_[p]) by push_cast; ring,
      norm_neg]
  rw [hsplit, prod_union hdisj, hbelow, habove, ← norm_mul, ← Nat.cast_mul]
  obtain ⟨m, hm⟩ := Nat.factorial_mul_factorial_dvd_factorial (show j ≤ N - 1 by omega)
  rw [hm, Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_le_one _)

end PadicInt

namespace PowerSeries

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
  [CompleteSpace K] {c : ℝ} {f : PowerSeries K}

/-- **The Schwarz lemma on a grid of `p`-adic integers.** Let `K` be a complete normed field
extension of `ℚ_p` and `f` a power series over `K` restricted at a radius `c ≥ 1`. If the Hasse
derivatives `(D⁽ᵗ⁾ f)(b)` vanish for `t < T` at every point `b` of a finite set `s` of `p`-adic
integers, then at every `p`-adic integer `x`

```text
‖f(x)‖ ≤ ‖f‖_c * (‖∏_{b ∈ s} (x - b)‖ / c ^ #s) ^ T.
``` -/
theorem IsRestricted.norm_evalAt_le_gaussNorm_mul_norm_prod (hf : f.IsRestricted c)
    (hc : 1 ≤ c) {s : Finset ℤ_[p]} {T : ℕ}
    (hzero : ∀ b ∈ s, ∀ t < T, (PowerSeries.hasseDeriv t f).evalAt (algebraMap ℚ_[p] K b) = 0)
    (x : ℤ_[p]) :
    ‖f.evalAt (algebraMap ℚ_[p] K x)‖ ≤
      f.gaussNorm norm c * (‖∏ b ∈ s, (x - b)‖ / c ^ s.card) ^ T := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  classical
  -- the embedding `ℤ_p → K` is isometric and injective
  have hinj : Function.Injective fun b : ℤ_[p] ↦ algebraMap ℚ_[p] K b := fun y z h ↦
    Subtype.ext ((algebraMap ℚ_[p] K).injective h)
  have hdist (b : ℤ_[p]) : ‖algebraMap ℚ_[p] K x - algebraMap ℚ_[p] K b‖ = ‖x - b‖ := by
    rw [← map_sub, ← PadicInt.coe_sub, norm_algebraMap', ← PadicInt.norm_def]
  have h := hf.norm_evalAt_le_gaussNorm_mul_prod_pow (L := K) (zero_lt_one.trans_le hc)
    (s := s.image fun b : ℤ_[p] ↦ algebraMap ℚ_[p] K b) (T := fun _ ↦ T)
    (forall_mem_image.mpr fun b _ ↦ (PadicInt.norm_algebraMap_le_one b).trans hc)
    (by simpa using hzero)
    ((PadicInt.norm_algebraMap_le_one x).trans hc)
  refine h.trans_eq ?_
  rw [prod_image hinj.injOn]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, hdist]
  rw [prod_pow, prod_div_distrib, prod_const, ← norm_prod]

/-- **The Schwarz lemma on a progression of `p`-adic integers.** Let `K` be a complete normed field
extension of `ℚ_p` and `f` a power series over `K` restricted at a radius `c ≥ 1`. If the Hasse
derivatives `(D⁽ᵗ⁾ f)(a + j d)` vanish for `t < T` and `j < n`, where `d` is a unit of `ℤ_p`, then
at every `p`-adic integer `x`

```text
‖f(x)‖ ≤ ‖f‖_c * (‖n!‖ / c ^ n) ^ T.
``` -/
theorem IsRestricted.norm_evalAt_le_gaussNorm_mul_norm_factorial (hf : f.IsRestricted c)
    (hc : 1 ≤ c) (a : ℤ_[p]) {d : ℤ_[p]} (hd : IsUnit d) {n T : ℕ}
    (hzero : ∀ j < n, ∀ t < T,
      (PowerSeries.hasseDeriv t f).evalAt (algebraMap ℚ_[p] K ↑(a + j * d)) = 0)
    (x : ℤ_[p]) :
    ‖f.evalAt (algebraMap ℚ_[p] K x)‖ ≤
      f.gaussNorm norm c * (‖(n.factorial : ℤ_[p])‖ / c ^ n) ^ T := by
  classical
  have hinj : Set.InjOn (fun j : ℕ ↦ a + (j : ℤ_[p]) * d) (range n : Set ℕ) := fun i _ j _ h ↦ by
    simpa [hd.ne_zero] using h
  have h := hf.norm_evalAt_le_gaussNorm_mul_norm_prod hc
    (s := (range n).image fun j : ℕ ↦ a + (j : ℤ_[p]) * d) (T := T)
    (by simpa using hzero) x
  rw [prod_image hinj, card_image_of_injOn hinj, card_range] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (gaussNorm_nonneg _ _ f fun _ ↦ norm_nonneg _))
  gcongr
  exact PadicInt.norm_prod_range_sub_add_mul_le x a hd n

/-- **The Schwarz lemma on the integers not divisible by `q`.** Let `K` be a complete normed field
extension of `ℚ_p`, `f` a power series over `K` restricted at a radius `c ≥ 1`, and `q` an integer
prime to `p`. If the Hasse derivatives `(D⁽ᵗ⁾ f)(j)` vanish for `t < T` at every integer
`0 ≤ j < N` not divisible by `q`, a grid of `S` points, then at every `p`-adic integer `x`

```text
‖f(x)‖ ≤ ‖f‖_c * (‖⌊N / q⌋!‖ ^ (q - 1) / c ^ S) ^ T.
``` -/
theorem IsRestricted.norm_evalAt_le_gaussNorm_mul_norm_factorial_pow (hf : f.IsRestricted c)
    (hc : 1 ≤ c) {q : ℕ} (hq : p.Coprime q) {N T : ℕ}
    (hzero : ∀ j < N, ¬q ∣ j → ∀ t < T, (PowerSeries.hasseDeriv t f).evalAt (j : K) = 0)
    (x : ℤ_[p]) :
    ‖f.evalAt (algebraMap ℚ_[p] K x)‖ ≤
      f.gaussNorm norm c *
        (‖((N / q).factorial : ℤ_[p])‖ ^ (q - 1) / c ^ ((range N).filter (¬q ∣ ·)).card) ^ T := by
  classical
  have hinj : Set.InjOn (Nat.cast : ℕ → ℤ_[p]) ((range N).filter (¬q ∣ ·) : Set ℕ) :=
    Nat.cast_injective.injOn
  have h := hf.norm_evalAt_le_gaussNorm_mul_norm_prod hc
    (s := ((range N).filter (¬q ∣ ·)).image (Nat.cast : ℕ → ℤ_[p])) (T := T) (fun b hb ↦ by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
      rw [mem_filter, mem_range] at hj
      simpa using hzero j hj.1 hj.2) x
  rw [prod_image hinj, card_image_of_injOn hinj] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (gaussNorm_nonneg _ _ f fun _ ↦ norm_nonneg _))
  gcongr
  exact PadicInt.norm_prod_filter_not_dvd_sub_le x hq N

omit [CompleteSpace K] in
/-- In a normed field over `ℚ_p`, the distance between two integers is their `p`-adic distance. -/
private theorem norm_natCast_sub_natCast (i j : ℕ) : ‖(i : K) - (j : K)‖ = ‖(i : ℤ_[p]) - j‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), ← map_natCast (algebraMap ℚ_[p] K), ← map_sub,
    norm_algebraMap', PadicInt.norm_def]
  push_cast
  rfl

omit [CompleteSpace K] in
include p in
/-- Two distinct integers `0 ≤ i, j < N` have distance at least `1 / N` in a normed field over
`ℚ_p`. -/
private theorem inv_le_norm_natCast_sub {N i j : ℕ} (hi : i < N) (hj : j < N) (hij : i ≠ j) :
    ((max N 1 : ℕ) : ℝ)⁻¹ ≤ ‖(i : K) - (j : K)‖ := by
  have hij' : (i : ℤ) - j ≠ 0 := sub_ne_zero.2 fun h ↦ hij (by exact_mod_cast h)
  have h := TauCeti.inv_abs_le_norm_intCast p (K := K) ((i : ℤ) - j)
  push_cast at h
  refine le_trans (inv_anti₀ (by exact_mod_cast abs_pos.2 hij') ?_) h
  have : |(i : ℤ) - j| ≤ max N 1 := by
    rw [abs_le]
    constructor <;> omega
  exact_mod_cast this

omit [CompleteSpace K] in
/-- The interpolation denominator at a point `j` of the integers `0 ≤ j < N` not divisible by `q`,
weighted at the radius `c ≥ 0`, is at most `c ^ (S - 1) / ‖(N - 1)!‖`, where `S` is the number of
points. -/
private theorem prod_div_norm_sub_pow_le [DecidableEq K] [CharZero K] {c : ℝ} (hc : 0 ≤ c)
    {q N j : ℕ} (hj : j ∈ (range N).filter (¬q ∣ ·)) (T : ℕ) :
    ∏ b ∈ (((range N).filter (¬q ∣ ·)).image (Nat.cast : ℕ → K)).erase (j : K),
        (c / ‖(j : K) - b‖) ^ T ≤
      (c ^ (((range N).filter (¬q ∣ ·)).card - 1) / ‖((N - 1).factorial : ℤ_[p])‖) ^ T := by
  have hNpos : (0 : ℝ) < ‖((N - 1).factorial : ℤ_[p])‖ :=
    norm_pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  have hlow : ‖((N - 1).factorial : ℤ_[p])‖ ≤
      ∏ i ∈ ((range N).filter (¬q ∣ ·)).erase j, ‖(j : K) - i‖ := by
    simp only [norm_natCast_sub_natCast (p := p)]
    refine (PadicInt.norm_factorial_le_prod_norm_sub (mem_range.1 (mem_filter.1 hj).1)).trans
      (prod_le_prod_of_subset_of_le_one₀ (erase_subset_erase _ (filter_subset _ _))
        (fun _ _ ↦ norm_nonneg _) fun _ _ _ ↦ PadicInt.norm_le_one _)
  rw [← image_erase Nat.cast_injective, prod_image Nat.cast_injective.injOn, prod_pow,
    prod_div_distrib, prod_const, card_erase_of_mem hj]
  gcongr

/-- **The Schwarz lemma with approximate zeros on the integers not divisible by `q`.** Let `K` be
a complete normed field extension of `ℚ_p`, `f` a power series over `K` restricted at a radius
`c ≥ 1`, and `q` an integer prime to `p`. Let the grid of the integers `0 ≤ j < N` not divisible by
`q` have `S` points. If at every point `j` of the grid the Hasse derivatives of `f` of the orders
`k < T` satisfy

```text
‖(D⁽ᵏ⁾ f)(j)‖ * c ^ k * (c ^ (S - 1) / ‖(N - 1)!‖) ^ T * (c N) ^ (T - 1 - k) ≤ ε,
```

then at every `p`-adic integer `x`

```text
‖f(x)‖ ≤ max (‖f‖_c * (‖⌊N / q⌋!‖ ^ (q - 1) / c ^ S) ^ T) ε.
```

For `ε = 0` this is `PowerSeries.IsRestricted.norm_evalAt_le_gaussNorm_mul_norm_factorial_pow`. The
exponents `S - 1` and `T - 1 - k` are truncated subtractions. -/
theorem IsRestricted.norm_evalAt_le_max_gaussNorm_mul_norm_factorial_pow (hf : f.IsRestricted c)
    (hc : 1 ≤ c) {q : ℕ} (hq : p.Coprime q) {N T : ℕ} {ε : ℝ}
    (hjet : ∀ j < N, ¬q ∣ j → ∀ k < T, ‖(PowerSeries.hasseDeriv k f).evalAt (j : K)‖ * c ^ k *
      ((c ^ (((range N).filter (¬q ∣ ·)).card - 1) / ‖((N - 1).factorial : ℤ_[p])‖) ^ T *
        (c * N) ^ (T - 1 - k)) ≤ ε)
    (x : ℤ_[p]) :
    ‖f.evalAt (algebraMap ℚ_[p] K x)‖ ≤ max (f.gaussNorm norm c *
      (‖((N / q).factorial : ℤ_[p])‖ ^ (q - 1) / c ^ ((range N).filter (¬q ∣ ·)).card) ^ T) ε := by
  classical
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  set G := (range N).filter (¬q ∣ ·) with hG
  have hinj : Set.InjOn (Nat.cast : ℕ → K) (G : Set ℕ) := Nat.cast_injective.injOn
  set ϱ : ℝ := ((max N 1 : ℕ) : ℝ)⁻¹ with hϱ
  have hN1 : (1 : ℝ) ≤ (max N 1 : ℕ) := by exact_mod_cast le_max_right N 1
  have hϱ0 : 0 < ϱ := inv_pos.2 (zero_lt_one.trans_le hN1)
  have hϱc : ϱ ≤ c := (inv_le_one_of_one_le₀ hN1).trans hc
  -- two points of the grid are `1 / N`-separated
  have hsep : ∀ b ∈ G.image (Nat.cast : ℕ → K), ∀ b' ∈ G.image (Nat.cast : ℕ → K), b ≠ b' →
      ϱ ≤ ‖b - b'‖ := by
    simp only [mem_image, hG, mem_filter, mem_range]
    rintro _ ⟨i, ⟨hi, -⟩, rfl⟩ _ ⟨j, ⟨hj, -⟩, rfl⟩ hij
    exact inv_le_norm_natCast_sub (p := p) hi hj fun h ↦ hij (h ▸ rfl)
  -- the interpolation denominators
  have hjet' : ∀ b ∈ G.image (Nat.cast : ℕ → K), ∀ k < T,
      ‖(PowerSeries.hasseDeriv k f).evalAt b‖ * c ^ k *
        ((∏ b' ∈ (G.image (Nat.cast : ℕ → K)).erase b, (c / ‖b - b'‖) ^ T) *
          (c / ϱ) ^ (T - 1 - k)) ≤ ε := by
    refine forall_mem_image.2 fun j hjG k hk ↦ ?_
    have hj := hjG
    rw [hG, mem_filter, mem_range] at hj
    refine le_trans ?_ (hjet j hj.1 hj.2 k hk)
    rw [show c / ϱ = c * N by rw [hϱ, div_inv_eq_mul, max_eq_left (by omega)]]
    gcongr
    exact prod_div_norm_sub_pow_le (K := K) (p := p) (zero_le_one.trans hc) hjG T
  have h := hf.norm_evalAt_le_max_gaussNorm_mul_prod_pow (L := K) (s := G.image (Nat.cast : ℕ → K))
    (T := fun _ ↦ T) (forall_mem_image.2 fun j _ ↦ by
      simpa using (norm_natCast_sub_natCast (K := K) (p := p) j 0).le.trans
        ((PadicInt.norm_le_one _).trans hc)) hϱ0 hϱc hsep
    hjet' (x := algebraMap ℚ_[p] K x) ((PadicInt.norm_algebraMap_le_one x).trans hc)
  -- the analytic factor
  refine h.trans (max_le_max_right _ (mul_le_mul_of_nonneg_left ?_
    (gaussNorm_nonneg _ _ f fun _ ↦ norm_nonneg _)))
  rw [prod_image hinj]
  have hdist (j : ℕ) : ‖algebraMap ℚ_[p] K x - (j : K)‖ = ‖x - j‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] K), ← map_sub, norm_algebraMap', PadicInt.norm_def]
    push_cast
    rfl
  simp only [Algebra.algebraMap_self, RingHom.id_apply, hdist]
  rw [prod_pow, prod_div_distrib, prod_const, ← norm_prod]
  gcongr
  exact PadicInt.norm_prod_filter_not_dvd_sub_le x hq N

/-- **The Schwarz lemma for Hasse derivatives on a grid of `p`-adic integers.** Let `K` be a
complete normed field extension of `ℚ_p` and `f` a power series over `K` restricted at a radius
`c ≥ 1`. If the Hasse derivatives `(D⁽ᵗ⁾ f)(b)` vanish for `t < T` at every point `b` of a finite
set `s` of `p`-adic integers, then for every `k` and every `p`-adic integer `x`

```text
‖(D⁽ᵏ⁾ f)(x)‖ ≤ c⁻ᵏ * ‖f‖_c * (‖∏_{b ∈ s} (x - b)‖ / c ^ #s) ^ (T - k).
``` -/
theorem IsRestricted.norm_evalAt_hasseDeriv_le_gaussNorm_mul_norm_prod (hf : f.IsRestricted c)
    (hc : 1 ≤ c) {s : Finset ℤ_[p]} {T : ℕ}
    (hzero : ∀ b ∈ s, ∀ t < T, (PowerSeries.hasseDeriv t f).evalAt (algebraMap ℚ_[p] K b) = 0)
    (k : ℕ) (x : ℤ_[p]) :
    ‖(PowerSeries.hasseDeriv k f).evalAt (algebraMap ℚ_[p] K x)‖ ≤
      c⁻¹ ^ k * f.gaussNorm norm c * (‖∏ b ∈ s, (x - b)‖ / c ^ s.card) ^ (T - k) := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  -- `D⁽ᵏ⁾ f` vanishes to order `T - k` at each `b ∈ s`
  have h := (hf.hasseDeriv k).norm_evalAt_le_gaussNorm_mul_norm_prod hc (T := T - k)
    (fun b hb t ht ↦ by
      rw [hf.evalAt_hasseDeriv_hasseDeriv ((PadicInt.norm_algebraMap_le_one b).trans hc),
        hzero b hb _ (by omega), smul_zero]) x
  have hk := gaussNorm_hasseDeriv_le (R := K) (zero_lt_one.trans_le hc)
    (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted hf) k
  exact h.trans <| mul_le_mul_of_nonneg_right hk <|
    pow_nonneg (div_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans hc) _)) _

/-- **The Schwarz lemma for Hasse derivatives on a progression of `p`-adic integers.** Let `K` be
a complete normed field extension of `ℚ_p` and `f` a power series over `K` restricted at a radius
`c ≥ 1`. If the Hasse derivatives `(D⁽ᵗ⁾ f)(a + j d)` vanish for `t < T` and `j < n`, where `d` is
a unit of `ℤ_p`, then for every `k` and every `p`-adic integer `x`

```text
‖(D⁽ᵏ⁾ f)(x)‖ ≤ c⁻ᵏ * ‖f‖_c * (‖n!‖ / c ^ n) ^ (T - k).
``` -/
theorem IsRestricted.norm_evalAt_hasseDeriv_le_gaussNorm_mul_norm_factorial
    (hf : f.IsRestricted c) (hc : 1 ≤ c) (a : ℤ_[p]) {d : ℤ_[p]} (hd : IsUnit d) {n T : ℕ}
    (hzero : ∀ j < n, ∀ t < T,
      (PowerSeries.hasseDeriv t f).evalAt (algebraMap ℚ_[p] K ↑(a + j * d)) = 0)
    (k : ℕ) (x : ℤ_[p]) :
    ‖(PowerSeries.hasseDeriv k f).evalAt (algebraMap ℚ_[p] K x)‖ ≤
      c⁻¹ ^ k * f.gaussNorm norm c * (‖(n.factorial : ℤ_[p])‖ / c ^ n) ^ (T - k) := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  -- `D⁽ᵏ⁾ f` vanishes to order `T - k` at each `a + j d`
  have h := (hf.hasseDeriv k).norm_evalAt_le_gaussNorm_mul_norm_factorial hc a hd (T := T - k)
    (fun j hj t ht ↦ by
      rw [hf.evalAt_hasseDeriv_hasseDeriv ((PadicInt.norm_algebraMap_le_one _).trans hc),
        hzero j hj _ (by omega), smul_zero]) x
  have hk := gaussNorm_hasseDeriv_le (R := K) (zero_lt_one.trans_le hc)
    (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted hf) k
  exact h.trans <| mul_le_mul_of_nonneg_right hk <|
    pow_nonneg (div_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans hc) _)) _

/-- **The Schwarz lemma for Hasse derivatives on the integers not divisible by `q`.** Let `K` be a
complete normed field extension of `ℚ_p`, `f` a power series over `K` restricted at a radius
`c ≥ 1`, and `q` an integer prime to `p`. If the Hasse derivatives `(D⁽ᵗ⁾ f)(j)` vanish for `t < T`
at every integer `0 ≤ j < N` not divisible by `q`, a grid of `S` points, then for every `k` and
every `p`-adic integer `x`

```text
‖(D⁽ᵏ⁾ f)(x)‖ ≤ c⁻ᵏ * ‖f‖_c * (‖⌊N / q⌋!‖ ^ (q - 1) / c ^ S) ^ (T - k).
``` -/
theorem IsRestricted.norm_evalAt_hasseDeriv_le_gaussNorm_mul_norm_factorial_pow
    (hf : f.IsRestricted c) (hc : 1 ≤ c) {q : ℕ} (hq : p.Coprime q) {N T : ℕ}
    (hzero : ∀ j < N, ¬q ∣ j → ∀ t < T, (PowerSeries.hasseDeriv t f).evalAt (j : K) = 0)
    (k : ℕ) (x : ℤ_[p]) :
    ‖(PowerSeries.hasseDeriv k f).evalAt (algebraMap ℚ_[p] K x)‖ ≤
      c⁻¹ ^ k * f.gaussNorm norm c *
        (‖((N / q).factorial : ℤ_[p])‖ ^ (q - 1) / c ^ ((range N).filter (¬q ∣ ·)).card) ^
          (T - k) := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  -- `D⁽ᵏ⁾ f` vanishes to order `T - k` at each integer `j < N` not divisible by `q`
  have h := (hf.hasseDeriv k).norm_evalAt_le_gaussNorm_mul_norm_factorial_pow hc hq (N := N)
    (T := T - k)
    (fun j hj hqj t ht ↦ by
      rw [hf.evalAt_hasseDeriv_hasseDeriv ((IsUltrametricDist.norm_natCast_le_one K j).trans hc),
        hzero j hj hqj _ (by omega), smul_zero]) x
  have hk := gaussNorm_hasseDeriv_le (R := K) (zero_lt_one.trans_le hc)
    (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted hf) k
  exact h.trans <| mul_le_mul_of_nonneg_right hk <|
    pow_nonneg (div_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hc) _)) _

end PowerSeries
