/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.Block
public import TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.CycleWord
public import TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.Positive
public import TauCeti.Algebra.TypeAHeckeAlgebra.Cocenter.Limit
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination

/-!
# Positivity of the Ocneanu traces on Wenzl's interval

Let `q` be a real parameter with `Q = q ^ 2 ≠ 1`, and give the infinite type-A Hecke algebra over
`ℂ` the involution fixing every generator `T i`. For a Markov trace with parameter `z`, put
`s = q * z`; its native projection parameter is `η = (z + q⁻¹) / (q + q⁻¹) = (1 + s) / (1 + Q)`.
This file proves that the Ocneanu trace `tr_z` is positive whenever `s` is a real number between
`0` and `Q - 1`, that is, whenever `η` lies in the closed interval between `1 / (1 + Q)` and
`Q / (1 + Q)`:

* for `Q > 1` and `0 ≤ s ≤ Q - 1`
  (`TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace_star_mul_self_nonneg_of_one_lt`);
* for `Q < 1` and `Q - 1 ≤ s ≤ 0`
  (`TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace_star_mul_self_nonneg_of_lt_one`).

This is the sufficiency half of Wenzl's classification of the positive Markov traces at real
parameters on its continuous part; the classification adds the discrete parameters `a_d(Q)`, and
its necessity half is not proved here.

The Markov trace has the cycle values `tr (ζₘ) = s ^ (m - 1)`, with generating series
`1 + (Q - 1) * ∑ (m ≥ 1), s ^ (m - 1) * x ^ m = (1 + c * x) / (1 - s * x)`, where
`c = Q - 1 - s`. For `Q > 1` this is the telescoping cycle-trace product of the infinite atomic
model which gives the positive letters the weights `s / Q ^ i` and the negative letters the
weights `c / Q ^ i`, `i ≥ 1`. No infinite alphabet is used here. Truncating that model to `N`
letters of each sign gives a finite atomic model with nonnegative weights. Its atomic trace is
positive (`TauCeti.TypeAHeckeAlgebra.atomicTrace_star_mul_self_nonneg`), tracial and
multiplicative on disjoint blocks of strands. The product of its cycle-trace factors telescopes to
`(1 - s * t ^ N * x) * (1 + c * x) / ((1 - s * x) * (1 + c * t ^ N * x))` with `t = Q⁻¹`, so its
cycle values tend to `s ^ (m - 1)` as `N` grows. Since the elements `ζ_λ` span the cocenter, the
truncated atomic traces then tend to `tr_z` on every element
(`TauCeti.TypeAHeckeAlgebra.tendsto_apply_of_tendsto_cycleWord`), and positivity passes to the
limit (`TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace_star_mul_self_nonneg_of_tendsto`). For
`Q < 1` the roles of the two signs are exchanged, with the weights `-c * Q ^ i` on the positive
letters and `-s * Q ^ i` on the negative letters, `i ≥ 0`, and `t = Q`.

## Main results

* `TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace_star_mul_self_nonneg_of_tendsto`: the Ocneanu
  trace is positive as soon as it is a limit, on the cycle words, of positive block-multiplicative
  traces on the finite Hecke algebras.
* `TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace_star_mul_self_nonneg_of_one_lt` and
  `TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace_star_mul_self_nonneg_of_lt_one`: positivity of
  the Ocneanu traces on Wenzl's closed interval.

## References

* H. Wenzl, *Hecke algebras of type A_n and subfactors*, Invent. Math. 92 (1988), 349–383,
  Theorem 3.6(a), for the classification of the positive Markov traces at real parameters.
* Yu. A. Neretin, *Some remarks on traces on the infinite-dimensional Iwahori–Hecke algebra*,
  arXiv:2101.02133, §§1.6–1.7 and §3.1, for the product models and their cycle-trace generating
  function.
-/

public section

open Filter Topology PowerSeries

namespace TauCeti

namespace InfiniteTypeAHeckeAlgebra

variable {R : Type*} [CommRing R] [StarRing R] [PartialOrder R] [TopologicalSpace R]
  [IsTopologicalRing R] [ClosedIciTopology R] {q : Rˣ}
  [Fact (IsSelfAdjoint (q : R))]

/-- **Positivity of the Ocneanu trace by approximation.** Let `φ a` be families of trace
functionals on the finite Hecke algebras, multiplicative along the block maps and positive for
the real-parameter involution. If their values on every cycle word `ζₘ` tend to the value
`(q * z) ^ (m - 1)` of the Markov trace with parameter `z`, then the Ocneanu trace `tr_z` is
positive. -/
theorem ocneanuTrace_star_mul_self_nonneg_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {φ : α → ∀ n, TypeAHeckeAlgebra R q n →ₗ[R] R} {z : R}
    (hφ : ∀ a n x y, φ a n (x * y) = φ a n (y * x))
    (hφm : ∀ a b c x y, φ a (b + c) (TypeAHeckeAlgebra.castAdd R q b c x *
      TypeAHeckeAlgebra.natAdd R q b c y) = φ a b x * φ a c y)
    (hφ₀ : ∀ a n x, 0 ≤ φ a n (star x * x))
    (h : ∀ m, Tendsto (fun a ↦ φ a m (TypeAHeckeAlgebra.cycleWord q m)) l
      (𝓝 (((q : R) * z) ^ (m - 1))))
    (x : InfiniteTypeAHeckeAlgebra R q) :
    0 ≤ ocneanuTrace R q z (star x * x) := by
  have hτ := isMarkovTrace_ocneanuTrace (R := R) (q := q) z
  -- The Ocneanu trace, read on the finite Hecke algebras.
  let ψ (n : ℕ) : TypeAHeckeAlgebra R q n →ₗ[R] R :=
    ocneanuTrace R q z ∘ₗ (TypeAHeckeAlgebra.toInfinite R q n).toLinearMap
  have hψm (a b : ℕ) (x : TypeAHeckeAlgebra R q a) (y : TypeAHeckeAlgebra R q b) :
      ψ (a + b) (TypeAHeckeAlgebra.castAdd R q a b x * TypeAHeckeAlgebra.natAdd R q a b y) =
        ψ a x * ψ b y := by
    simp only [ψ, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      TypeAHeckeAlgebra.toInfinite_castAdd, TypeAHeckeAlgebra.toInfinite_natAdd]
    exact hτ.map_mul_shift
      (TypeAHeckeAlgebra.range_toInfinite (R := R) (q := q) ▸ AlgHom.mem_range_self _ x) _
  obtain ⟨n, hn⟩ := exists_mem_stage x
  rw [← TypeAHeckeAlgebra.range_toInfinite] at hn
  obtain ⟨y, rfl⟩ := (AlgHom.mem_range _).1 hn
  have hlim := TypeAHeckeAlgebra.tendsto_apply_of_tendsto_cycleWord (ψ := ψ) hφ
    (fun n x y ↦ by simp only [ψ, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      hτ.map_mul_comm]) hφm hψm
    (fun m ↦ by
      simpa only [ψ, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        TypeAHeckeAlgebra.toInfinite_cycleWord, hτ.map_cycleWord] using h m)
    (star y * y)
  rw [← TypeAHeckeAlgebra.toInfinite_star, ← map_mul]
  exact ge_of_tendsto' hlim fun a ↦ hφ₀ a n _

end InfiniteTypeAHeckeAlgebra

namespace TypeAHeckeAlgebra

section TwoSign

variable {R : Type*} [CommRing R] {N : ℕ}

/-- A product over the alphabet of `N` positive letters followed by `N` negative letters, with
weights `Fin.append u v`, splits into the products over the two signs. -/
private theorem prod_append {α M : Type*} [CommMonoid M] (f g : α → M) (u v : Fin N → α) :
    ∏ a : Fin (N + N), (if (a : ℕ) < N then f (Fin.append u v a) else g (Fin.append u v a)) =
      (∏ i, f (u i)) * ∏ i, g (v i) := by
  rw [Fin.prod_univ_add]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_
  · rw [Fin.val_castAdd, Fin.append_left]
    simp [i.is_lt]
  · rw [Fin.val_natAdd, Fin.append_right]
    simp

variable (q : Rˣ) (u v : Fin N → R)

/-- The cycle-trace generating identity for the alphabet of `N` positive letters with weights `u`
followed by `N` negative letters with weights `v`. -/
private theorem generating_function_append :
    PowerSeries.mk (fun m ↦ if m = 0 then 1 else ((q : R) ^ 2 - 1) *
        atomicTrace (fun a : Fin (N + N) ↦ (a : ℕ) < N) q (Fin.append u v) m (cycleWord q m)) *
        ((∏ i, (1 - C ((q : R) ^ 2 * u i) * X)) * ∏ i, (1 + C (v i) * X)) =
      (∏ i, (1 - C (u i) * X)) * ∏ i, (1 + C ((q : R) ^ 2 * v i) * X) := by
  have h := atomicTrace_cycleWord_generating_function (fun a : Fin (N + N) ↦ (a : ℕ) < N) q
    (Fin.append u v)
  rwa [prod_append (fun r ↦ 1 - C ((q : R) ^ 2 * r) * X) (fun r ↦ 1 + C r * X),
    prod_append (fun r ↦ 1 - C r * X) (fun r ↦ 1 + C ((q : R) ^ 2 * r) * X)] at h

/-- **Telescoping of the truncated geometric products.** If the denominator and the numerator of
the cycle-trace generating identity of a model are the products of the factors `1 - s * t ^ i * X`
and `1 + c * t ^ i * X`, shifted by one step in opposite directions, then the generating series
`G` satisfies `G * (1 - s * X) * (1 + c * t ^ N * X) = (1 - s * t ^ N * X) * (1 + c * X)`. -/
private theorem mul_eq_of_telescope {G : R⟦X⟧} {s c t : R}
    (h : G * ((∏ i ∈ Finset.range N, (1 - C (s * t ^ i) * X)) *
        ∏ i ∈ Finset.range N, (1 + C (c * t ^ (i + 1)) * X)) =
      (∏ i ∈ Finset.range N, (1 - C (s * t ^ (i + 1)) * X)) *
        ∏ i ∈ Finset.range N, (1 + C (c * t ^ i) * X)) :
    G * ((1 - C s * X) * (1 + C (c * t ^ N) * X)) = (1 - C (s * t ^ N) * X) * (1 + C c * X) := by
  set A := ∏ i ∈ Finset.range N, (1 - C (s * t ^ (i + 1)) * X)
  set B := ∏ i ∈ Finset.range N, (1 + C (c * t ^ i) * X)
  -- Both shifted products extend to the same product over `N + 1` factors.
  have hA : A * (1 - C s * X) =
      (∏ i ∈ Finset.range N, (1 - C (s * t ^ i) * X)) * (1 - C (s * t ^ N) * X) := by
    rw [← Finset.prod_range_succ, Finset.prod_range_succ', pow_zero, mul_one]
  have hB : B * (1 + C (c * t ^ N) * X) =
      (∏ i ∈ Finset.range N, (1 + C (c * t ^ (i + 1)) * X)) * (1 + C c * X) := by
    rw [← Finset.prod_range_succ, Finset.prod_range_succ', pow_zero, mul_one]
  have hunit : IsUnit (A * B) := by
    rw [isUnit_iff_constantCoeff, map_mul, map_prod, map_prod]
    simp
  refine hunit.mul_left_cancel ?_
  linear_combination (1 - C (s * t ^ N) * X) * (1 + C c * X) * h +
    G * B * (1 + C (c * t ^ N) * X) * hA + G * (∏ i ∈ Finset.range N, (1 - C (s * t ^ i) * X)) *
      (1 - C (s * t ^ N) * X) * hB

/-- The coefficients of a power series times a polynomial `1 + a * X + b * X ^ 2`. -/
private theorem coeff_add_two_mul_quadratic (φ : R⟦X⟧) (a b : R) (k : ℕ) :
    coeff (k + 2) (φ * (1 + C a * X + C b * X ^ 2)) =
      coeff (k + 2) φ + a * coeff (k + 1) φ + b * coeff k φ := by
  have h : φ * (1 + C a * X + C b * X ^ 2) = φ + C a * (φ * X) + C b * (φ * X ^ 2) := by ring
  rw [h, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow,
    show k + 2 = k + 1 + 1 from rfl, coeff_succ_mul_X]

/-- The first coefficient of a power series times a polynomial `1 + a * X + b * X ^ 2`. -/
private theorem coeff_one_mul_quadratic (φ : R⟦X⟧) (a b : R) :
    coeff 1 (φ * (1 + C a * X + C b * X ^ 2)) = coeff 1 φ + a * coeff 0 φ := by
  have h : φ * (1 + C a * X + C b * X ^ 2) = φ + C a * (φ * X) + C b * (φ * X ^ 2) := by ring
  rw [h, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow',
    show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_mul_X]
  simp

variable [TopologicalSpace R] [IsTopologicalRing R]

/-- **Cycle values of the truncations.** Let the series `mk (g N)`, with constant coefficient `1`,
satisfy `mk (g N) * (1 - s * X) * (1 + c * ε N * X) = (1 - s * ε N * X) * (1 + c * X)`. If
`ε N` tends to `0`, then the coefficient of `X ^ (m + 1)` tends to that of
`(1 + c * X) / (1 - s * X)`, which is `(s + c) * s ^ m`. -/
private theorem tendsto_coeff_of_mul_eq {s c : R} {ε : ℕ → R} {g : ℕ → ℕ → R}
    (hε : Tendsto ε atTop (𝓝 0)) (hg₀ : ∀ N, g N 0 = 1)
    (hg : ∀ N, PowerSeries.mk (g N) * ((1 - C s * X) * (1 + C (c * ε N) * X)) =
      (1 - C (s * ε N) * X) * (1 + C c * X)) (m : ℕ) :
    Tendsto (fun N ↦ g N (m + 1)) atTop (𝓝 ((s + c) * s ^ m)) := by
  -- Both sides are written as `φ * (1 + a * X + b * X ^ 2)`.
  have hq (N : ℕ) : PowerSeries.mk (g N) *
      (1 + C (c * ε N - s) * X + C (-(s * (c * ε N))) * X ^ 2) =
      1 * (1 + C (c - s * ε N) * X + C (-(s * ε N * c)) * X ^ 2) := by
    calc _ = PowerSeries.mk (g N) * ((1 - C s * X) * (1 + C (c * ε N) * X)) := by
          congr 1
          simp only [map_sub, map_neg, map_mul]
          ring
      _ = (1 - C (s * ε N) * X) * (1 + C c * X) := hg N
      _ = _ := by
          simp only [map_sub, map_neg, map_mul]
          ring
  -- The limits of all coefficients, including the constant one.
  let L : ℕ → R := fun k ↦ if k = 0 then 1 else (s + c) * s ^ (k - 1)
  suffices H : ∀ k, Tendsto (fun N ↦ g N k) atTop (𝓝 (L k)) by simpa [L] using H (m + 1)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simpa [L, hg₀] using tendsto_const_nhds
    | 1 =>
      have h1 (N : ℕ) : g N 1 = (c - s * ε N) - (c * ε N - s) := by
        have := congrArg (coeff 1) (hq N)
        rw [coeff_one_mul_quadratic, coeff_one_mul_quadratic] at this
        simpa [hg₀] using eq_sub_of_add_eq this
      simp only [h1]
      convert (tendsto_const_nhds.sub (hε.const_mul s)).sub
        ((hε.const_mul c).sub (tendsto_const_nhds (x := s))) using 2
      simp [L]
      ring
    | k + 2 =>
      have h2 (N : ℕ) : g N (k + 2) = (if k = 0 then -(s * ε N * c) else 0) -
          (c * ε N - s) * g N (k + 1) - -(s * (c * ε N)) * g N k := by
        have := congrArg (coeff (k + 2)) (hq N)
        rw [coeff_add_two_mul_quadratic, coeff_add_two_mul_quadratic] at this
        rcases k with _ | k <;> simp at this ⊢ <;> linear_combination this
      simp only [h2]
      have hr : Tendsto (fun N ↦ if k = 0 then -(s * ε N * c) else 0) atTop (𝓝 0) := by
        split_ifs
        · simpa using ((hε.const_mul s).mul_const c).neg
        · exact tendsto_const_nhds
      convert (hr.sub (((hε.const_mul c).sub (tendsto_const_nhds (x := s))).mul
        (ih (k + 1) (by omega)))).sub
        (((hε.const_mul c).const_mul s).neg.mul (ih k (by omega))) using 2
      rcases k with _ | k <;> simp [L, pow_succ] <;> ring

end TwoSign

end TypeAHeckeAlgebra

namespace InfiniteTypeAHeckeAlgebra

open scoped ComplexOrder

open TypeAHeckeAlgebra in
/-- **Positivity of the two-sign truncations in the limit.** Let `s + c = Q - 1` with `Q ≠ 1`, and
`q * z = s`. Suppose that for every `N` there are nonnegative weights `u N` on `N` positive
letters and `v N` on `N` negative letters whose cycle-trace generating identity has as
denominator and numerator the products of the factors `1 - s * t ^ i * X` and
`1 + c * t ^ i * X`, shifted in opposite directions, with `‖t‖ < 1`. Then the Ocneanu trace `tr_z`
is positive. -/
private theorem ocneanuTrace_star_mul_self_nonneg_of_telescope (q : ℂˣ)
    [Fact (IsSelfAdjoint (q : ℂ))] {s c t z : ℂ} (hQ : (q : ℂ) ^ 2 - 1 ≠ 0)
    (hsc : s + c = (q : ℂ) ^ 2 - 1) (hqz : (q : ℂ) * z = s) (ht : ‖t‖ < 1)
    (u v : ∀ N, Fin N → ℂ) (hu : ∀ N i, 0 ≤ u N i) (hv : ∀ N i, 0 ≤ v N i)
    (hden : ∀ N, (∏ i, (1 - C ((q : ℂ) ^ 2 * u N i) * X)) * ∏ i, (1 + C (v N i) * X) =
      (∏ i ∈ Finset.range N, (1 - C (s * t ^ i) * X)) *
        ∏ i ∈ Finset.range N, (1 + C (c * t ^ (i + 1)) * X))
    (hnum : ∀ N, (∏ i, (1 - C (u N i) * X)) * ∏ i, (1 + C ((q : ℂ) ^ 2 * v N i) * X) =
      (∏ i ∈ Finset.range N, (1 - C (s * t ^ (i + 1)) * X)) *
        ∏ i ∈ Finset.range N, (1 + C (c * t ^ i) * X))
    (x : InfiniteTypeAHeckeAlgebra ℂ q) :
    0 ≤ ocneanuTrace ℂ q z (star x * x) := by
  let φ (N n : ℕ) : TypeAHeckeAlgebra ℂ q n →ₗ[ℂ] ℂ :=
    atomicTrace (fun a : Fin (N + N) ↦ (a : ℕ) < N) q (Fin.append (u N) (v N)) n
  refine ocneanuTrace_star_mul_self_nonneg_of_tendsto (l := atTop) (φ := φ)
    (fun N n ↦ atomicTrace_mul_comm _ q _) (fun N b c ↦ atomicTrace_castAdd_mul_natAdd _ q _)
    (fun N n y ↦ atomicTrace_star_mul_self_nonneg _ q _
      (Fin.addCases (fun i ↦ by rw [Fin.append_left]; exact hu N i)
        (fun i ↦ by rw [Fin.append_right]; exact hv N i)) y)
    (fun m ↦ ?_) x
  rcases m with _ | m
  · simp [φ, atomicTrace_one]
  -- The generating series of the `N`-th truncation, and its coefficients.
  let g (N k : ℕ) : ℂ :=
    if k = 0 then 1 else ((q : ℂ) ^ 2 - 1) * φ N k (TypeAHeckeAlgebra.cycleWord q k)
  have hg (N : ℕ) := mul_eq_of_telescope (G := PowerSeries.mk (g N)) (by
    rw [← hden, ← hnum]
    exact generating_function_append q (u N) (v N))
  have hlim := tendsto_coeff_of_mul_eq (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht)
    (fun N ↦ by simp [g]) hg m
  simp only [g, Nat.add_one_ne_zero, ite_false, hsc] at hlim
  have h := hlim.const_mul ((q : ℂ) ^ 2 - 1)⁻¹
  simp only [inv_mul_cancel_left₀ hQ] at h
  rwa [Nat.add_sub_cancel, hqz]

variable (q : ℂˣ) [hq : Fact (IsSelfAdjoint (q : ℂ))]

/-- **Positivity of the Ocneanu traces on Wenzl's interval, `Q > 1`.** Let `q` be real with
`Q = q ^ 2 > 1`. If `q * z` is a real number between `0` and `Q - 1`, that is, if the native
projection parameter `η = (1 + q * z) / (1 + Q)` lies between `1 / (1 + Q)` and `Q / (1 + Q)`, then
the Ocneanu trace `tr_z` is positive for the real-parameter involution. -/
theorem ocneanuTrace_star_mul_self_nonneg_of_one_lt (hQ : 1 < (q : ℂ) ^ 2) {z : ℂ}
    (hz₀ : 0 ≤ (q : ℂ) * z) (hz₁ : (q : ℂ) * z ≤ (q : ℂ) ^ 2 - 1)
    (x : InfiniteTypeAHeckeAlgebra ℂ q) :
    0 ≤ ocneanuTrace ℂ q z (star x * x) := by
  set Q := (q : ℂ) ^ 2
  set s := (q : ℂ) * z
  set c := Q - 1 - s
  set t := Q⁻¹
  have hQ₀ : 0 < Q := zero_lt_one.trans hQ
  have hQt : Q * t = 1 := mul_inv_cancel₀ hQ₀.ne'
  have ht₀ : 0 ≤ t := inv_nonneg.2 hQ₀.le
  have hnorm : 1 < ‖Q‖ := by
    rw [← Complex.re_eq_norm.2 hQ₀.le]
    exact (Complex.lt_def.1 hQ).1
  have hc : 0 ≤ c := sub_nonneg.2 (by simpa [c] using hz₁)
  refine ocneanuTrace_star_mul_self_nonneg_of_telescope q (s := s) (c := c) (t := t)
    (sub_ne_zero.2 hQ.ne') (by ring) rfl
    (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hnorm)
    (fun N (i : Fin N) ↦ s * t ^ ((i : ℕ) + 1)) (fun N (i : Fin N) ↦ c * t ^ ((i : ℕ) + 1))
    (fun N i ↦ mul_nonneg hz₀ (pow_nonneg ht₀ _)) (fun N i ↦ mul_nonneg hc (pow_nonneg ht₀ _))
    (fun N ↦ ?_) (fun N ↦ ?_) x
  · rw [Fin.prod_univ_eq_prod_range (fun i ↦ 1 - C (Q * (s * t ^ (i + 1))) * X),
      Fin.prod_univ_eq_prod_range (fun i ↦ 1 + C (c * t ^ (i + 1)) * X)]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show Q * (s * t ^ (i + 1)) = s * t ^ i by linear_combination s * t ^ i * hQt]
  · rw [Fin.prod_univ_eq_prod_range (fun i ↦ 1 - C (s * t ^ (i + 1)) * X),
      Fin.prod_univ_eq_prod_range (fun i ↦ 1 + C (Q * (c * t ^ (i + 1))) * X)]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show Q * (c * t ^ (i + 1)) = c * t ^ i by linear_combination c * t ^ i * hQt]

/-- **Positivity of the Ocneanu traces on Wenzl's interval, `Q < 1`.** Let `q` be real with
`Q = q ^ 2 < 1`. If `q * z` is a real number between `Q - 1` and `0`, that is, if the native
projection parameter `η = (1 + q * z) / (1 + Q)` lies between `Q / (1 + Q)` and `1 / (1 + Q)`, then
the Ocneanu trace `tr_z` is positive for the real-parameter involution. -/
theorem ocneanuTrace_star_mul_self_nonneg_of_lt_one (hQ : (q : ℂ) ^ 2 < 1) {z : ℂ}
    (hz₀ : (q : ℂ) ^ 2 - 1 ≤ (q : ℂ) * z) (hz₁ : (q : ℂ) * z ≤ 0)
    (x : InfiniteTypeAHeckeAlgebra ℂ q) :
    0 ≤ ocneanuTrace ℂ q z (star x * x) := by
  set Q := (q : ℂ) ^ 2
  set s := (q : ℂ) * z
  set c := Q - 1 - s
  have hQ₀ : 0 ≤ Q := hq.out.sq_nonneg
  have hnorm : ‖Q‖ < 1 := by
    rw [← Complex.re_eq_norm.2 hQ₀]
    exact (Complex.lt_def.1 hQ).1
  have hc : 0 ≤ -c := by
    rw [neg_nonneg]
    exact sub_nonpos.2 (by simpa [c] using hz₀)
  refine ocneanuTrace_star_mul_self_nonneg_of_telescope q (s := s) (c := c) (t := Q)
    (sub_ne_zero.2 hQ.ne) (by ring) rfl hnorm
    (fun N (i : Fin N) ↦ -c * Q ^ (i : ℕ)) (fun N (i : Fin N) ↦ -s * Q ^ (i : ℕ))
    (fun N i ↦ mul_nonneg hc (pow_nonneg hQ₀ _))
    (fun N i ↦ mul_nonneg (neg_nonneg.2 hz₁) (pow_nonneg hQ₀ _)) (fun N ↦ ?_) (fun N ↦ ?_) x
  · rw [Fin.prod_univ_eq_prod_range (fun i ↦ 1 - C (Q * (-c * Q ^ i)) * X),
      Fin.prod_univ_eq_prod_range (fun i ↦ 1 + C (-s * Q ^ i) * X), mul_comm]
    congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_
    · simp only [map_mul, map_neg]
      ring
    · simp only [map_mul, map_neg, map_pow]
      ring
  · rw [Fin.prod_univ_eq_prod_range (fun i ↦ 1 - C (-c * Q ^ i) * X),
      Fin.prod_univ_eq_prod_range (fun i ↦ 1 + C (Q * (-s * Q ^ i)) * X), mul_comm]
    congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_
    · simp only [map_mul, map_neg, map_pow]
      ring
    · simp only [map_mul, map_neg]
      ring

end InfiniteTypeAHeckeAlgebra

end TauCeti
