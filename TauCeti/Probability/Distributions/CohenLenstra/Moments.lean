/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import TauCeti.Algebra.Group.Hom.SurjectionCount
public import TauCeti.Probability.Distributions.CohenLenstra.Basic

import TauCeti.GroupTheory.FiniteAbelian.ExtensionMass

/-!
# Surjection moments and the moments of the Cohen–Lenstra distribution

For a nonnegative measure `ν` on the isomorphism classes of finite abelian `p`-groups and a class
`A`, the **`A`-moment** of `ν` is the expected number of surjections onto `A`,
`⟨Sur(-, A)⟩_ν = ∑_X ν(X) |Sur(X, A)|`, a sum of nonnegative terms in `ℝ≥0∞`. These moments play
the role for random groups that the moments `E[Xᵏ]` play for random variables: by the moment
theorems of Ellenberg–Venkatesh–Westerland and of Wood (not proved here), moments that do not grow
too fast determine a law, and are the usual way to identify a limiting law.

The **Cohen–Lenstra distribution** `μ_{p,u}` has the moments `⟨Sur(-, A)⟩_{μ_{p,u}} = |A| ^ (-u)`
for every `A`; in particular every moment of `μ_{p,0}` is one. Writing the moment as
`c_{p,u} ∑_n p ^ (-u n) ∑_{|X| = p ^ n} |Sur(X, A)| / |Aut X|`, the inner sums vanish for
`p ^ n < |A|`, and for `|X| = p ^ (m + g)`, with `|A| = p ^ g`, the surjection-weighted class
count (`TauCeti.FinAbPGroupClass.sum_surjCard_div_natCard_addEquiv`) turns them into the sums
`∑_{|K| = p ^ m} 1 / |Aut K|` over the possible kernels. What remains is
`c_{p,u} |A| ^ (-u) ∑_K 1 / (|K| ^ u |Aut K|) = |A| ^ (-u)`, by the weighted inverse automorphism
sum behind the mass formula.

## Main definitions

* `TauCeti.Probability.surjectionMoment p ν A`: the `A`-moment `∑_X ν(X) |Sur(X, A)|` of `ν`.

## Main results

* `TauCeti.Probability.surjectionMoment_zero_right`: the moment at the trivial class is the total
  mass of `ν`, and `TauCeti.Probability.surjectionMoment_pmf_zero_right` it is one for a
  probability mass function.
* `TauCeti.Probability.surjectionMoment_add`, `TauCeti.Probability.surjectionMoment_smul`,
  `TauCeti.Probability.surjectionMoment_mono`: the moments are additive, homogeneous and monotone
  in `ν`.
* `TauCeti.Probability.surjectionMoment_pure`: the moments of the Dirac mass at `X` are the
  surjection counts `|Sur(X, A)|`.
* `TauCeti.Probability.surjectionMoment_cohenLenstraWeight`: **the moments of the Cohen–Lenstra
  distribution**, `⟨Sur(-, A)⟩_{μ_{p,u}} = |A| ^ (-u)`.

## References

* M. M. Wood, *Random integral matrices and the Cohen–Lenstra heuristics*, Amer. J. Math. 141
  (2019); arXiv:1504.04391, Lemma 3.2.
* J. S. Ellenberg, A. Venkatesh, C. Westerland, *Homological stability for Hurwitz spaces and the
  Cohen–Lenstra conjecture over function fields*, Ann. of Math. 183 (2016), §8.1–8.2.
-/

public section

noncomputable section

open scoped ENNReal

open TauCeti.FinAbPGroupClass

namespace TauCeti.Probability

variable {p : ℕ}

/-! ### Surjection moments -/

/-- The `A`-moment `∑_X ν(X) |Sur(X, A)|` of a nonnegative measure `ν` on the isomorphism classes
of finite abelian `p`-groups: the expected number of surjections onto `A`, the groups computed on
the representatives `TauCeti.FinAbPGroupClass.toGroup p X`. -/
def surjectionMoment (p : ℕ) (ν : FinAbPGroupClass → ℝ≥0∞) (A : FinAbPGroupClass) : ℝ≥0∞ :=
  ∑' X, ν X * surjCard (toGroup p X) (toGroup p A)

theorem surjectionMoment_def (ν : FinAbPGroupClass → ℝ≥0∞) (A : FinAbPGroupClass) :
    surjectionMoment p ν A = ∑' X, ν X * surjCard (toGroup p X) (toGroup p A) :=
  (rfl)

/-- The moment at the trivial class is the total mass. -/
@[simp]
theorem surjectionMoment_zero_right (ν : FinAbPGroupClass → ℝ≥0∞) :
    surjectionMoment p ν 0 = ∑' X, ν X := by
  simp [surjectionMoment_def]

/-- A probability mass function has trivial-target moment one. -/
theorem surjectionMoment_pmf_zero_right (μ : PMF FinAbPGroupClass) :
    surjectionMoment p μ 0 = 1 := by
  rw [surjectionMoment_zero_right, PMF.tsum_coe]

/-- The zero measure has all moments zero. -/
@[simp]
theorem surjectionMoment_zero_left (A : FinAbPGroupClass) :
    surjectionMoment p 0 A = 0 := by
  simp [surjectionMoment_def]

/-- The surjection moment is additive in the measure. -/
@[simp]
theorem surjectionMoment_add (ν ν' : FinAbPGroupClass → ℝ≥0∞) (A : FinAbPGroupClass) :
    surjectionMoment p (ν + ν') A = surjectionMoment p ν A + surjectionMoment p ν' A := by
  simp only [surjectionMoment_def, Pi.add_apply, add_mul, tsum_add]

/-- The surjection moment is homogeneous in the measure. -/
@[simp]
theorem surjectionMoment_smul (c : ℝ≥0∞) (ν : FinAbPGroupClass → ℝ≥0∞)
    (A : FinAbPGroupClass) : surjectionMoment p (c • ν) A = c * surjectionMoment p ν A := by
  simp only [surjectionMoment_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ENNReal.tsum_mul_left]

/-- The surjection moment is monotone in the measure. -/
theorem surjectionMoment_mono {ν ν' : FinAbPGroupClass → ℝ≥0∞} (h : ν ≤ ν')
    (A : FinAbPGroupClass) : surjectionMoment p ν A ≤ surjectionMoment p ν' A := by
  rw [surjectionMoment_def, surjectionMoment_def]
  exact tsum_le_tsum fun X ↦ mul_le_mul_left (h X) _

/-- The moments of the Dirac mass at `X` are the surjection counts from `X`. -/
@[simp]
theorem surjectionMoment_pure (X A : FinAbPGroupClass) :
    surjectionMoment p (PMF.pure X) A = surjCard (toGroup p X) (toGroup p A) := by
  rw [surjectionMoment_def, tsum_eq_single X fun Y hY ↦ by simp [PMF.pure_apply, hY]]
  simp

/-! ### The moments of the Cohen–Lenstra distribution -/

/-- The classes `X` of order `p ^ (m + g)`, for `|A| = p ^ g`, contribute
`|A| ^ (-u) ∑_{|K| = p ^ m} 1 / (|K| ^ u |Aut K|)` to `∑_X |Sur(X, A)| / (|X| ^ u |Aut X|)`. -/
private theorem sum_surjCard_div_natCard_pow_mul (hp : p.Prime) (u : ℕ) (A : FinAbPGroupClass)
    (m : ℕ) :
    ∑ μ : (m + A.1).Partition, (surjCard (toGroup p ⟨m + A.1, μ⟩) (toGroup p A) : ℝ) /
        ((Nat.card (toGroup p ⟨m + A.1, μ⟩) : ℝ) ^ u *
          Nat.card (toGroup p ⟨m + A.1, μ⟩ ≃+ toGroup p ⟨m + A.1, μ⟩)) =
      (((p : ℝ) ^ A.1) ^ u)⁻¹ * ∑ ν : m.Partition,
        ((Nat.card (toGroup p ⟨m, ν⟩) : ℝ) ^ u *
          Nat.card (toGroup p ⟨m, ν⟩ ≃+ toGroup p ⟨m, ν⟩))⁻¹ := by
  have h := congrArg (Rat.cast : ℚ → ℝ)
    (FinAbPGroupClass.sum_surjCard_div_natCard_addEquiv hp (toGroup p A) (card_toGroup p A) m)
  push_cast at h
  rw [Nat.add_comm m A.1]
  have hterm (x y : ℝ) : x / (((p : ℝ) ^ (A.1 + m)) ^ u * y) =
      (((p : ℝ) ^ A.1) ^ u)⁻¹ * ((((p : ℝ) ^ m) ^ u)⁻¹ * (x / y)) := by
    rw [pow_add, mul_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
    ring
  simp_rw [card_toGroup, Nat.cast_pow, hterm, ← Finset.mul_sum, h, mul_inv, ← Finset.mul_sum]

/-- **The moments of the Cohen–Lenstra distribution.** For a prime `p`, `u ≥ 0` and every finite
abelian `p`-group `A`, the expected number of surjections onto `A` under `μ_{p,u}` is
`|A| ^ (-u)`: `∑_X μ_{p,u}(X) |Sur(X, A)| = |A| ^ (-u)`. In particular every moment of `μ_{p,0}`
is one. -/
theorem surjectionMoment_cohenLenstraWeight (hp : p.Prime) (u : ℕ) (A : FinAbPGroupClass) :
    surjectionMoment p (cohenLenstraWeight p u) A = (Nat.card (toGroup p A) : ℝ≥0∞)⁻¹ ^ u := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set c := cohenLenstraConstant p u with hc_def
  have hc : 0 < c := cohenLenstraConstant_pos hp.one_lt.ne' u
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.pos
  -- The real terms `c |Sur(X, A)| / (|X| ^ u |Aut X|)` of the moment.
  set r : FinAbPGroupClass → ℝ := fun X ↦ c * (surjCard (toGroup p X) (toGroup p A) /
    ((Nat.card (toGroup p X) : ℝ) ^ u * Nat.card (toGroup p X ≃+ toGroup p X)))
  have hr (X : FinAbPGroupClass) : 0 ≤ r X := by positivity
  -- Grouped by the order `p ^ n` of `X`, the terms vanish for `n < g = log_p |A|`, and are
  -- `c |A| ^ (-u)` times those of the mass formula at `n - g` for `n ≥ g`.
  set a : ℕ → ℝ := fun n ↦ ∑ μ : n.Partition, r ⟨n, μ⟩
  have ha_lt (n : ℕ) (hn : n < A.1) : a n = 0 := Finset.sum_eq_zero fun μ _ ↦ by
    simp only [r]
    rw [surjCard_eq_zero_of_card_lt
        (by rw [card_toGroup, card_toGroup]; exact Nat.pow_lt_pow_right hp.one_lt hn),
      Nat.cast_zero, zero_div, mul_zero]
  have ha : HasSum a (((p : ℝ) ^ A.1) ^ u)⁻¹ := by
    refine (hasSum_nat_add_iff' A.1).1 ?_
    rw [Finset.sum_eq_zero fun n hn ↦ ha_lt n (Finset.mem_range.1 hn), sub_zero]
    simp only [a, r, ← Finset.mul_sum, sum_surjCard_div_natCard_pow_mul hp]
    convert ((hasSum_inv_natCard_pow_mul_natCard_addEquiv_toGroup hp u).sigma
      fun m ↦ hasSum_fintype _).mul_left (c * (((p : ℝ) ^ A.1) ^ u)⁻¹) using 1
    · ext m
      ring
    · rw [← hc_def, mul_right_comm, mul_inv_cancel₀ hc.ne', one_mul]
  have hrs : Summable r := by
    refine (summable_sigma_of_nonneg hr).2 ⟨fun _ ↦ .of_finite, ?_⟩
    simpa only [tsum_fintype] using ha.summable
  have hsum : HasSum r (((p : ℝ) ^ A.1) ^ u)⁻¹ :=
    HasSum.sigma_of_hasSum ha (fun n ↦ hasSum_fintype _) hrs
  have e : (fun X ↦ cohenLenstraWeight p u X * surjCard (toGroup p X) (toGroup p A)) =
      fun X ↦ ENNReal.ofReal (r X) := funext fun X ↦ by
    rw [cohenLenstraWeight_def, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [surjectionMoment_def, e, ← ENNReal.ofReal_tsum_of_nonneg hr hrs, hsum.tsum_eq, card_toGroup,
    ← inv_pow, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
  simp

end TauCeti.Probability
