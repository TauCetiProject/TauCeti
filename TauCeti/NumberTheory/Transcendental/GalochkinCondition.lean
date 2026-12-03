/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Algebraic.Denominator
public import TauCeti.RingTheory.PowerSeries.DifferentialSystem.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.RingTheory.Localization.Rat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Galochkin's condition

Let `R` be a commutative `ℚ`-algebra, `T ∈ R[X]` and `M` a square matrix over `R[X]`, and let
`Pₘ` be the scaled divided iterates of the system `T F' = M F`
(`TauCeti.scaledDividedSystemIterates`), so that `Tᵐ F⁽ᵐ⁾ = m! Pₘ F` for every solution `F`.
**Galochkin's condition** (`TauCeti.GalochkinCondition T M`) asks that `T ≠ 0` and that the
denominators of the `Pₘ` grow at most geometrically: there is `C > 0` such that for every `s ≥ 1`
some positive integer `q ≤ Cˢ` makes every coefficient of `q Pₘ`, `m ≤ s`, integral over `ℤ`.
It is the arithmetic hypothesis of the Galochkin–Chudnovsky theorem on the linear independence of
values of G-functions, and by Chudnovsky's theorem it holds for every system satisfied by
G-functions that are independent over `ℂ(z)`.

For fixed `s`, the positive integers `q` with this property are the positive multiples of a least
one, `TauCeti.galochkinDenominator T M s`, the least common multiple of the denominators
(`Algebra.natDenominator`) of all these coefficients (`TauCeti.galochkinDenominator_dvd_iff`). It
is `0` when no such `q` exists, for instance when some coefficient is transcendental. Galochkin's
condition is therefore the geometric growth of these least denominators
(`TauCeti.galochkinCondition_iff`).

The system `y' = y / (1 - z)` (`T = 1 - z`, `M = 1`) has `Pₘ = 1` and satisfies the condition,
as does `y' = 0`. The system `y' = y` (`T = M = 1`) has `Pₘ = 1 / m!` and does not: its least
denominators `s!` grow faster than every geometric sequence.

## Main definitions

* `TauCeti.galochkinDenominator T M s`: the least positive integer making the coefficients of
  `P₀, …, Pₛ` integral over `ℤ`, or `0` if there is none.
* `TauCeti.GalochkinCondition T M`: Galochkin's condition on the system `T F' = M F`.

## Main results

* `TauCeti.galochkinDenominator_dvd_iff`: the multipliers are exactly the multiples of
  `galochkinDenominator T M s`.
* `TauCeti.galochkinCondition_iff`: Galochkin's condition in terms of the least denominators.
* `TauCeti.galochkinCondition_one_sub_X_one`, `TauCeti.galochkinCondition_one_zero` and
  `TauCeti.not_galochkinCondition_one_one`: the systems `y' = y / (1 - z)` and `y' = 0` satisfy
  the condition, and `y' = y` does not.

## References

* F. Beukers, *E-functions and G-functions*, lecture notes, Southwestern Center for Arithmetic
  Geometry, 2008, §4.4, Definition 4.4.1 and Theorem 4.4.2, and §5.2, Lemma 5.2.1.
* A. I. Galochkin, *Estimates from below of polynomials in the values of analytic functions of a
  certain class*, Math. USSR Sbornik **24** (1974), 385–407.
-/

public section

open Polynomial Filter
open scoped Nat Topology

namespace TauCeti

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : R[X]} {M : Matrix ι ι R[X]}

/-- The least positive integer `q` making every coefficient of `q Pₘ`, `m ≤ s`, integral over `ℤ`,
where `Pₘ` are the scaled divided iterates of `T F' = M F`; it is `0` if there is no such `q`.
It is the least common multiple of the denominators of these coefficients. -/
noncomputable def galochkinDenominator (T : R[X]) (M : Matrix ι ι R[X]) (s : ℕ) : ℕ :=
  (Finset.range (s + 1)).lcm fun m ↦ Finset.univ.lcm fun ij : ι × ι ↦
    (scaledDividedSystemIterates T M m ij.1 ij.2).support.lcm fun k ↦
      Algebra.natDenominator ((scaledDividedSystemIterates T M m ij.1 ij.2).coeff k)

/-- The integers `q` making every coefficient of `q Pₘ`, `m ≤ s`, integral over `ℤ` are exactly
the multiples of `galochkinDenominator T M s`. -/
theorem galochkinDenominator_dvd_iff {s q : ℕ} :
    galochkinDenominator T M s ∣ q ↔
      ∀ m ≤ s, ∀ i j k, IsIntegral ℤ (q • (scaledDividedSystemIterates T M m i j).coeff k) := by
  simp only [galochkinDenominator, Finset.lcm_dvd_iff, Finset.mem_range, Nat.lt_succ_iff,
    Finset.mem_univ, true_implies, Prod.forall, Polynomial.mem_support_iff,
    Algebra.natDenominator_dvd_iff]
  refine forall₂_congr fun m _ ↦ forall₂_congr fun i j ↦ forall_congr' fun k ↦ ?_
  refine ⟨fun h ↦ ?_, fun h _ ↦ h⟩
  by_cases hk : (scaledDividedSystemIterates T M m i j).coeff k = 0
  · simpa [hk] using isIntegral_zero
  · exact h hk

/-- The least denominator of `P₀, …, Pₛ` divides that of `P₀, …, Pₜ` for `s ≤ t`. -/
theorem galochkinDenominator_dvd_galochkinDenominator {s t : ℕ} (hst : s ≤ t) :
    galochkinDenominator T M s ∣ galochkinDenominator T M t :=
  galochkinDenominator_dvd_iff.2 fun m hm ↦
    galochkinDenominator_dvd_iff.1 dvd_rfl m (hm.trans hst)

variable (T M) in
/-- **Galochkin's condition** on the system `T F' = M F`: `T ≠ 0`, and the denominators of its
scaled divided iterates `Pₘ` grow at most geometrically, that is, there is `C > 0` such that for
every `s ≥ 1` some positive integer `q ≤ Cˢ` makes every coefficient of `q Pₘ`, `m ≤ s`, integral
over `ℤ`. -/
def GalochkinCondition : Prop :=
  T ≠ 0 ∧ ∃ C : ℝ, 0 < C ∧ ∀ s, 1 ≤ s → ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ C ^ s ∧
    ∀ m ≤ s, ∀ i j k, IsIntegral ℤ (q • (scaledDividedSystemIterates T M m i j).coeff k)

/-- Unfolding `GalochkinCondition`. -/
theorem galochkinCondition_def :
    GalochkinCondition T M ↔ T ≠ 0 ∧ ∃ C : ℝ, 0 < C ∧ ∀ s, 1 ≤ s → ∃ q : ℕ, 0 < q ∧
      (q : ℝ) ≤ C ^ s ∧
        ∀ m ≤ s, ∀ i j k, IsIntegral ℤ (q • (scaledDividedSystemIterates T M m i j).coeff k) :=
  Iff.rfl

/-- Galochkin's condition includes `T ≠ 0`, so that the system is a differential system
`F' = (M / T) F`. -/
theorem GalochkinCondition.ne_zero (h : GalochkinCondition T M) : T ≠ 0 :=
  h.1

/-- Galochkin's condition says that `T ≠ 0` and that the least denominators of the scaled divided
iterates are positive and grow at most geometrically. -/
theorem galochkinCondition_iff :
    GalochkinCondition T M ↔ T ≠ 0 ∧ ∃ C : ℝ, 0 < C ∧ ∀ s, 1 ≤ s →
      0 < galochkinDenominator T M s ∧ (galochkinDenominator T M s : ℝ) ≤ C ^ s := by
  refine and_congr_right fun _ ↦ exists_congr fun C ↦ and_congr_right fun _ ↦
    forall₂_congr fun s _ ↦ ⟨fun ⟨q, hq, hqC, hint⟩ ↦ ?_, fun ⟨hpos, hle⟩ ↦
      ⟨_, hpos, hle, galochkinDenominator_dvd_iff.1 dvd_rfl⟩⟩
  have hdvd := galochkinDenominator_dvd_iff.2 hint
  exact ⟨Nat.pos_of_dvd_of_pos hdvd hq,
    (Nat.cast_le.2 (Nat.le_of_dvd hq hdvd)).trans hqC⟩

/-- The system `T F' = 0 · F` with `T = 0` imposes no differential equation and fails Galochkin's
condition. -/
theorem not_galochkinCondition_zero : ¬GalochkinCondition (0 : R[X]) M :=
  fun h ↦ h.ne_zero rfl

/-- A system whose scaled divided iterates all have coefficients integral over `ℤ` satisfies
Galochkin's condition with `q = 1` as soon as `T ≠ 0`. -/
private theorem galochkinCondition_of_isIntegral (hT : T ≠ 0)
    (h : ∀ m i j k, IsIntegral ℤ ((scaledDividedSystemIterates T M m i j).coeff k)) :
    GalochkinCondition T M :=
  ⟨hT, 1, one_pos, fun s _ ↦ ⟨1, one_pos, by simp, fun m _ i j k ↦ by simpa using h m i j k⟩⟩

omit [Algebra ℚ R] [Fintype ι] in
/-- The coefficients of the entries of the identity matrix over `R[X]` are integral over `ℤ`. -/
private theorem isIntegral_coeff_one (i j : ι) (k : ℕ) :
    IsIntegral ℤ (((1 : Matrix ι ι R[X]) i j).coeff k) := by
  rw [Matrix.one_apply]
  split_ifs
  · rw [Polynomial.coeff_one]
    split_ifs
    exacts [isIntegral_one, isIntegral_zero]
  · simpa using isIntegral_zero

/-- The system `y' = y / (1 - z)` satisfies Galochkin's condition: all its scaled divided iterates
are the identity. -/
theorem galochkinCondition_one_sub_X_one [Nontrivial R] :
    GalochkinCondition (1 - Polynomial.X : R[X]) (1 : Matrix ι ι R[X]) := by
  refine galochkinCondition_of_isIntegral ?_ fun m i j k ↦ ?_
  · intro h
    simpa using congrArg (Polynomial.eval 0) h
  · rw [scaledDividedSystemIterates_one_sub_X_one]
    exact isIntegral_coeff_one i j k

/-- The system `y' = 0` satisfies Galochkin's condition: its scaled divided iterates are the
identity and then zero. -/
theorem galochkinCondition_one_zero [Nontrivial R] :
    GalochkinCondition (1 : R[X]) (0 : Matrix ι ι R[X]) := by
  refine galochkinCondition_of_isIntegral one_ne_zero fun m i j k ↦ ?_
  rcases m with _ | m
  · simpa using isIntegral_coeff_one i j k
  · simp [scaledDividedSystemIterates_one_zero_succ, isIntegral_zero]

/-- A positive integer `q` with `q / s!` integral over `ℤ` in a nontrivial `ℚ`-algebra is at least
`s!`. -/
private theorem factorial_le_of_isIntegral [Nontrivial R] {s q : ℕ} (hq : 0 < q)
    (h : IsIntegral ℤ (algebraMap ℚ R ((q : ℚ) / s !))) : s ! ≤ q := by
  have : FaithfulSMul ℚ R :=
    (faithfulSMul_iff_algebraMap_injective ℚ R).2 (algebraMap ℚ R).injective
  rw [isIntegral_algebraMap_iff, IsIntegrallyClosed.isIntegral_iff] at h
  obtain ⟨n, hn⟩ := h
  have hs : (0 : ℚ) < s ! := by positivity
  rw [algebraMap_int_eq, eq_intCast, eq_div_iff hs.ne'] at hn
  have hn0 : 0 < n := by
    have : (0 : ℚ) < n * s ! := by rw [hn]; exact_mod_cast hq
    exact_mod_cast pos_of_mul_pos_left this hs.le
  have : (s ! : ℚ) ≤ q := by
    rw [← hn]
    exact le_mul_of_one_le_left hs.le (by exact_mod_cast hn0)
  exact_mod_cast this

/-- The system `y' = y` fails Galochkin's condition: its scaled divided iterates are `1 / m!`, so
the least denominators `s!` grow faster than every geometric sequence. -/
theorem not_galochkinCondition_one_one [Nontrivial R] [Nonempty ι] :
    ¬GalochkinCondition (1 : R[X]) (1 : Matrix ι ι R[X]) := by
  rintro ⟨-, C, -, hC⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((FloorSemiring.tendsto_pow_div_factorial_atTop C).eventually (gt_mem_nhds one_pos))
  obtain ⟨q, hq, hqC, hint⟩ := hC (N + 1) (Nat.le_add_left 1 N)
  have hcoeff :
      q • (scaledDividedSystemIterates (1 : R[X]) (1 : Matrix ι ι R[X]) (N + 1) i i).coeff 0 =
        algebraMap ℚ R ((q : ℚ) / (N + 1) !) := by
    rw [scaledDividedSystemIterates_one_one, Matrix.smul_apply, Matrix.one_apply_eq,
      AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_one_zero, div_eq_mul_inv,
      map_mul, map_natCast, nsmul_eq_mul, Algebra.algebraMap_eq_smul_one ((N + 1)! : ℚ)⁻¹]
  have hle := factorial_le_of_isIntegral hq (hcoeff ▸ hint (N + 1) le_rfl i i 0)
  have hlt := hN (N + 1) N.le_succ
  rw [div_lt_one (by positivity)] at hlt
  exact absurd ((Nat.cast_le.2 hle).trans hqC) (not_le.2 hlt)

end TauCeti
