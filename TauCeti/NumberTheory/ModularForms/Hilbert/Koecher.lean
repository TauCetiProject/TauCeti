/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.NumberTheory.NumberField.TotallyPositive
public import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace

/-!
# The Koecher support theorem for coefficient families at a Hilbert cusp

Let `F` be a totally real field of degree greater than `1`, with real embeddings `τ_w` indexed by
its infinite places, and let `U` be a subgroup of finite index in the units of `𝓞 F`. At a cusp of
a Hilbert modular variety, the Fourier coefficients `a(ξ)` of a modular form are indexed by `ξ ∈ F`
and are covariant under squares of units in the cusp stabilizer:
`a(u² ξ) = c(u, ξ) a(ξ)` with unit multipliers `c(u, ξ)`. Koecher's principle says that such a
family is supported on `0` and the totally positive elements as soon as its support satisfies a
lower bound `B ≤ ∑_w τ_w(ξ) y_w` for one vector `y` with positive entries.

The argument is arithmetic. A nonzero `ξ` that is not totally positive is negative at some real
place `w₀`. A unit `v ∈ U` that is large at `w₀` and small elsewhere exists by Dirichlet's unit
theorem; along the orbit `v^{2n} ξ` the `w₀`-term of the pairing tends to `-∞` and the other terms
tend to `0`, so the pairing is unbounded below on the orbit. Unit multipliers never kill a
nonzero coefficient, so the whole orbit lies in the support, contradicting the lower bound.

The statements hold over any coefficient ring, which may have torsion or nilpotents; only the
unit multipliers are used. Koecher's principle does not give cuspidality: the family that is `1`
at `0` and `0` elsewhere, with trivial multipliers, satisfies every hypothesis.

Two further facts describe what remains at the boundary. First, a totally positive `ξ` in the
character lattice `A ⊆ F` of the cusp pairs to a positive integer with every nonzero element `v`
of the cocharacter lattice, the trace dual of `A`, that is nonnegative at every real place: the
pairing `Tr_{F/ℚ}(ξ v) = ∑_w τ_w(ξ) τ_w(v)` is positive and integral, so it is at least `1`.
Second, the covariance at `ξ = 0` reads `a(0) = c(u, 0) a(0)`, since `u² · 0 = 0`; this gives
`(c(u, 0) - 1) a(0) = 0`, and `a(0) = 0` once multiplication by some `c(u, 0) - 1` is injective.
Over a ring with zero divisors a multiplier `c(u, 0) ≠ 1` is not enough.

## Main results

* `TauCeti.HilbertCusp.exists_mem_sum_lt_of_not_isTotallyPositive`: for nonzero `ξ` that is not
  totally positive, the pairing `∑_w τ_w(u² ξ) y_w` is unbounded below for `u ∈ U`.
* `TauCeti.HilbertCusp.eq_zero_or_isTotallyPositive_of_bddBelow`: a set stable under
  multiplication by squares of units in `U`, on which the pairing with `y` is bounded below,
  consists of `0` and totally positive elements.
* `TauCeti.HilbertCusp.bounded_cusp_support_is_positive`: the Koecher support theorem for
  unit-covariant coefficient families.
* `TauCeti.HilbertCusp.one_le_trace_mul_of_mem_traceDual`: a totally positive element of a
  lattice pairs to at least `1` with every nonzero, totally nonnegative element of its trace dual.
* `TauCeti.HilbertCusp.sub_one_mul_apply_zero_eq_zero`: the constant coefficient satisfies
  `(c(u, 0) - 1) a(0) = 0`.
* `TauCeti.HilbertCusp.apply_zero_eq_zero_of_isLeftRegular` and
  `TauCeti.HilbertCusp.apply_zero_eq_zero_of_ne_one`: the constant coefficient vanishes when some
  `c(u, 0) - 1` is a left regular element, for instance when `c(u, 0) ≠ 1` and the coefficient ring
  has no zero divisors.

## References

* M. Dimitrov, *Compactifications arithmétiques des variétés de Hilbert et formes modulaires de
  Hilbert pour Γ₁(c, n)*, in *Geometric Aspects of Dwork Theory*, de Gruyter, 2004, §2 on
  pp. 529–530, equation (5) on p. 546, the proof of Théorème 8.3 on p. 547 and
  Proposition 8.5(iii) on p. 548.
-/

public section

open Filter NumberField NumberField.InfinitePlace
open scoped NumberField

namespace TauCeti.HilbertCusp

variable {F : Type*} [Field F] {U : Subgroup (𝓞 F)ˣ}

section Support

variable [NumberField F] [IsTotallyReal F]

/-- When `F` has degree greater than `1`, along the orbit of squares of a finite-index group of
units, the pairing of a nonzero, not totally positive element with a vector of positive weights is
unbounded below. -/
theorem exists_mem_sum_lt_of_not_isTotallyPositive (hU : U.index ≠ 0)
    (hF : 1 < Fintype.card (InfinitePlace F)) {ξ : F} (hξ : ξ ≠ 0)
    (hξ' : ¬IsTotallyPositive ξ) {y : InfinitePlace F → ℝ} (hy : ∀ w, 0 < y w) (B : ℝ) :
    ∃ u ∈ U, ∑ w, embedding_of_isReal (IsTotallyReal.isReal w)
      (((u : 𝓞 F) : F) ^ 2 * ξ) * y w < B := by
  classical
  obtain ⟨w₀, _, hneg⟩ := (not_isTotallyPositive_iff_exists_lt_zero hξ).mp hξ'
  obtain ⟨v, hvU, hv₀, hv⟩ :=
    NumberField.Units.exists_mem_one_lt_and_forall_ne_lt_one hU hF w₀
  -- At each place, the pairing along the powers of `v` is a geometric sequence of ratio `w v ^ 2`.
  have hpow (n : ℕ) (w : InfinitePlace F) :
      embedding_of_isReal (IsTotallyReal.isReal w) ((((v ^ n : (𝓞 F)ˣ) : 𝓞 F) : F) ^ 2 * ξ) *
        y w = (w v ^ 2) ^ n * (embedding_of_isReal (IsTotallyReal.isReal w) ξ * y w) := by
    rw [← norm_embedding_of_isReal (IsTotallyReal.isReal w), Real.norm_eq_abs, sq_abs]
    simp only [Units.val_pow_eq_pow_val, map_pow, map_mul]
    ring
  -- The `w₀`-term tends to `-∞` and the other terms tend to `0`.
  have htend : Tendsto (fun n : ℕ ↦ ∑ w, embedding_of_isReal (IsTotallyReal.isReal w)
      ((((v ^ n : (𝓞 F)ˣ) : 𝓞 F) : F) ^ 2 * ξ) * y w) atTop atBot := by
    simp_rw [hpow, Fintype.sum_eq_add_sum_compl w₀]
    refine Tendsto.atBot_add ?_ (tendsto_finsetSum (a := fun w ↦
      0 * (embedding_of_isReal (IsTotallyReal.isReal w) ξ * y w)) _ fun w hw ↦ ?_)
    · exact (tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ hv₀ two_ne_zero)).atTop_mul_const_of_neg
        (mul_neg_of_neg_of_pos hneg (hy w₀))
    · have hw : w ≠ w₀ := by simpa using hw
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _)
        (pow_lt_one₀ (apply_nonneg w _) (hv w hw) two_ne_zero)).mul_const _
  obtain ⟨n, hn⟩ := (htend.eventually_lt_atBot B).exists
  exact ⟨v ^ n, U.pow_mem hvU n, hn⟩

/-- **Koecher support, for sets.** Let `S ⊆ F` be stable under multiplication by squares of units
in a finite-index subgroup `U`, and let the pairing `ξ ↦ ∑_w τ_w(ξ) y_w` with a vector `y` of
positive weights be bounded below on `S`. If `F` has degree greater than `1`, every element of `S`
is `0` or totally positive. -/
theorem eq_zero_or_isTotallyPositive_of_bddBelow (hU : U.index ≠ 0)
    (hF : 1 < Fintype.card (InfinitePlace F)) {S : Set F}
    (hS : ∀ u ∈ U, ∀ ξ ∈ S, ((u : 𝓞 F) : F) ^ 2 * ξ ∈ S) {y : InfinitePlace F → ℝ}
    (hy : ∀ w, 0 < y w)
    (hbdd : BddBelow ((fun ξ ↦ ∑ w, embedding_of_isReal (IsTotallyReal.isReal w) ξ * y w) '' S))
    {ξ : F} (hξ : ξ ∈ S) : ξ = 0 ∨ IsTotallyPositive ξ := by
  by_contra! h
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨u, hu, hlt⟩ := exists_mem_sum_lt_of_not_isTotallyPositive hU hF h.1 h.2 hy B
  exact (hB ⟨_, hS u hu ξ hξ, rfl⟩).not_gt hlt

/-- **Koecher support for unit-covariant coefficient families.** Let `a : F → R` satisfy
`a(u² ξ) = c(u, ξ) a(ξ)` for `u` in a finite-index subgroup `U` of units and unit multipliers
`c(u, ξ)`, and suppose that `B ≤ ∑_w τ_w(ξ) y_w` whenever `a(ξ) ≠ 0`, for a vector `y` of positive
weights. If `F` has degree greater than `1`, every `ξ` with `a(ξ) ≠ 0` is `0` or totally
positive. No hypothesis is placed on the coefficients beyond the multipliers being units. -/
theorem bounded_cusp_support_is_positive {R : Type*} [MonoidWithZero R] (hU : U.index ≠ 0)
    (hF : 1 < Fintype.card (InfinitePlace F)) (a : F → R) (c : U → F → Rˣ)
    (ha : ∀ (u : U) (ξ : F), a ((((u : (𝓞 F)ˣ) : 𝓞 F) : F) ^ 2 * ξ) = (c u ξ : R) * a ξ)
    (y : InfinitePlace F → ℝ) (hy : ∀ w, 0 < y w)
    (hbound : ∃ B : ℝ, ∀ ξ : F, a ξ ≠ 0 →
      B ≤ ∑ w : InfinitePlace F, embedding_of_isReal (IsTotallyReal.isReal w) ξ * y w) :
    ∀ ξ : F, a ξ ≠ 0 → ξ = 0 ∨ IsTotallyPositive ξ := by
  obtain ⟨B, hB⟩ := hbound
  refine fun ξ hξ ↦ eq_zero_or_isTotallyPositive_of_bddBelow hU hF (S := Function.support a)
    (fun u hu ξ hξ ↦ ?_) hy ⟨B, ?_⟩ hξ
  · rw [Function.mem_support, ha ⟨u, hu⟩ ξ, Ne, Units.mul_right_eq_zero]
    exact hξ
  · rintro _ ⟨ξ, hξ, rfl⟩
    exact hB ξ hξ

/-! ### Positivity on boundary rays -/

/-- **Totally positive characters are positive on integral boundary rays.** Let `A ⊆ F` be an
additive subgroup, such as the character lattice of a cusp, and let `v ≠ 0` lie in its trace dual
`{x | Tr_{F/ℚ}(x a) ∈ ℤ for all a ∈ A}`, such as the cocharacter lattice, with `v` nonnegative at
every real place, as is the generator of a ray of a cusp fan. For every totally positive `ξ ∈ A`
the trace pairing `Tr_{F/ℚ}(ξ v)` is a positive integer, so it is at least `1`. -/
theorem one_le_trace_mul_of_mem_traceDual {A : Submodule ℤ F} {ξ v : F} (hξA : ξ ∈ A)
    (hξ : IsTotallyPositive ξ) (hvA : v ∈ Submodule.traceDual ℤ ℚ A) (hv₀ : v ≠ 0)
    (hv : ∀ w : InfinitePlace F, 0 ≤ embedding_of_isReal (IsTotallyReal.isReal w) v) :
    1 ≤ Algebra.trace ℚ F (ξ * v) := by
  obtain ⟨k, hk⟩ := Submodule.mem_traceDual.mp hvA ξ hξA
  rw [algebraMap_int_eq, eq_intCast, Algebra.traceForm_apply, mul_comm] at hk
  -- Over the real places the trace is the pairing of `ξ` with the weights `τ_w(v)`.
  have hv' : (fun w : InfinitePlace F ↦ embedding_of_isReal (IsTotallyReal.isReal w) v) ≠ 0 := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    exact Function.ne_iff.mpr ⟨w, (map_ne_zero _).mpr hv₀⟩
  have hpos := hξ.sum_mul_pos hv hv'
  simp_rw [← map_mul, TauCeti.NumberField.InfinitePlace.sum_embedding_of_isReal_eq_trace,
    ← hk] at hpos
  have hk₀ : 0 < k := by exact_mod_cast hpos
  rw [← hk]
  exact_mod_cast (show 1 ≤ k by omega)

end Support

/-! ### The constant coefficient -/

/-- **The constant coefficient of a unit-covariant family.** If `a(u² ξ) = c(u, ξ) a(ξ)` for all
`u ∈ U` and all `ξ`, then `(c(u, 0) - 1) a(0) = 0` for every `u ∈ U`, since `u² · 0 = 0`. Over a
ring with zero divisors this does not force `a(0) = 0`; see
`TauCeti.HilbertCusp.apply_zero_eq_zero_of_isLeftRegular`. -/
theorem sub_one_mul_apply_zero_eq_zero {R : Type*} [Ring R] (a : F → R) (c : U → F → R)
    (ha : ∀ (u : U) (ξ : F), a ((((u : (𝓞 F)ˣ) : 𝓞 F) : F) ^ 2 * ξ) = c u ξ * a ξ) (u : U) :
    (c u 0 - 1) * a 0 = 0 := by
  have h := ha u 0
  rw [mul_zero] at h
  rw [sub_one_mul, ← h, sub_self]

/-- **Vanishing of the constant term.** If `a(u² ξ) = c(u, ξ) a(ξ)` for all `u ∈ U` and all `ξ`,
and multiplication by `c(u, 0) - 1` is injective on `R` for some `u ∈ U`, then `a(0) = 0`.
Injectivity cannot be replaced by `c(u, 0) ≠ 1` over a general ring: in `ℤ/4` the unit `3 ≠ 1`
fixes `2`. Over a ring without zero divisors it can (`apply_zero_eq_zero_of_ne_one`). -/
theorem apply_zero_eq_zero_of_isLeftRegular {R : Type*} [Ring R] (a : F → R) (c : U → F → R)
    (ha : ∀ (u : U) (ξ : F), a ((((u : (𝓞 F)ˣ) : 𝓞 F) : F) ^ 2 * ξ) = c u ξ * a ξ) {u : U}
    (hu : IsLeftRegular (c u 0 - 1)) : a 0 = 0 :=
  hu.mul_left_eq_zero_iff.mp (sub_one_mul_apply_zero_eq_zero a c ha u)

/-- **Vanishing of the constant term without zero divisors.** If `a(u² ξ) = c(u, ξ) a(ξ)` for all
`u ∈ U` and all `ξ`, with coefficients in a ring without zero divisors, and `c(u, 0) ≠ 1` for some
`u ∈ U`, then `a(0) = 0`. -/
theorem apply_zero_eq_zero_of_ne_one {R : Type*} [Ring R] [NoZeroDivisors R] (a : F → R)
    (c : U → F → R)
    (ha : ∀ (u : U) (ξ : F), a ((((u : (𝓞 F)ˣ) : 𝓞 F) : F) ^ 2 * ξ) = c u ξ * a ξ) {u : U}
    (hu : c u 0 ≠ 1) : a 0 = 0 :=
  (mul_eq_zero.mp (sub_one_mul_apply_zero_eq_zero a c ha u)).resolve_left (sub_ne_zero.mpr hu)

end TauCeti.HilbertCusp
