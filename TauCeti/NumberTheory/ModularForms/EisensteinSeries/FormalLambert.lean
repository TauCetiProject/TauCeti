/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-!
# Formal Lambert and Eisenstein coefficients

This file isolates the coefficient bookkeeping behind the Eisenstein tail in Zhu's recursion.
There is no convergence hypothesis and no modular transformation law in the formal definitions:
the coefficient of the Lambert series is the finite sum over
`Nat.divisorsAntidiagonal`.  The final theorem compares the formal family with Mathlib's analytic
normalised Eisenstein series under Mathlib's hypotheses.

The normalisation here is `E_k`, with constant term `1`.  Zhu's recursion uses a separately pinned
normalisation later in the vertex-operator-algebra development.  Mathlib's analytic identity
`tsum_pow_div_one_sub_eq_tsum_sigma` is complementary: it evaluates convergent series when the
norm of the parameter is less than one, whereas the results below are coefficientwise.

These definitions are adapted from Fedor K. Popov's Lean VOA formalisation.  The informal
mathematics is due to Leonardo Rastelli.  Work on the companion book used Claude; this adaptation
was aided by Muse Spark, Codex, and Claude.

## Main definitions

* `TauCeti.lambertCoeff`: the formal Lambert-series coefficient.
* `TauCeti.lambertCollectionCoeff`: the coefficient after weighting the first factor.
* `TauCeti.eisensteinCoeff`: the formal coefficients of the normalised Eisenstein series.
* `TauCeti.zhuEisenstein`: the even-weight reindexing used in Zhu theory.

## References

* Y. Zhu, _Modular invariance of characters of vertex operator algebras_, Journal of the American
  Mathematical Society 9 (1996), Section 4.
-/

public section

noncomputable section

open scoped BigOperators
open ModularFormClass

namespace TauCeti

/-- The coefficient of degree `n` in the formal Lambert series
`sum m >= 1, m ^ s * q ^ m / (1 - q ^ m)`. -/
def lambertCoeff (s n : ℕ) : ℂ :=
  ∑ p ∈ n.divisorsAntidiagonal, (p.1 : ℂ) ^ s

/-- The formal Lambert coefficient is Mathlib's divisor power sum. -/
theorem lambertCoeff_eq_sigma (s n : ℕ) :
    lambertCoeff s n = ((ArithmeticFunction.sigma s n : ℕ) : ℂ) := by
  rw [lambertCoeff, Nat.sum_divisorsAntidiagonal (fun m _ ↦ (m : ℂ) ^ s),
    ArithmeticFunction.sigma_apply]
  push_cast
  rfl

/-- The formal Lambert series has zero constant coefficient. -/
@[simp]
theorem lambertCoeff_zero (s : ℕ) : lambertCoeff s 0 = 0 := by
  rw [lambertCoeff, Nat.divisorsAntidiagonal_zero, Finset.sum_empty]

/-- The coefficient of degree one in every formal Lambert series is one. -/
@[simp]
theorem lambertCoeff_one (s : ℕ) : lambertCoeff s 1 = 1 := by
  rw [lambertCoeff_eq_sigma, ArithmeticFunction.sigma_apply, Nat.divisors_one]
  norm_num

/-- A finitely supported pair sum can be regrouped by the product of its two indices. -/
theorem finsum_prod_eq_finsum_divisorsAntidiagonal (g : ℕ → ℕ → ℂ)
    (hfin : (Function.support fun p : ℕ × ℕ ↦ g p.1 p.2).Finite)
    (haxes : ∀ d j : ℕ, d * j = 0 → g d j = 0) :
    ∑ᶠ p : ℕ × ℕ, g p.1 p.2 = ∑ᶠ n : ℕ, ∑ p ∈ n.divisorsAntidiagonal, g p.1 p.2 := by
  classical
  let S : Finset (ℕ × ℕ) := hfin.toFinset
  have hsub : (Function.support fun p : ℕ × ℕ ↦ g p.1 p.2) ⊆ ↑S := by
    rw [show S = hfin.toFinset from rfl, Set.Finite.coe_toFinset]
  let T : Finset ℕ := S.image fun p ↦ p.1 * p.2
  have hleft : (∑ᶠ p : ℕ × ℕ, g p.1 p.2) = ∑ p ∈ S, g p.1 p.2 :=
    finsum_eq_sum_of_support_subset _ hsub
  have hrightSub :
      (Function.support fun n : ℕ ↦ ∑ p ∈ n.divisorsAntidiagonal, g p.1 p.2) ⊆ ↑T := by
    intro n hn
    simp only [Function.mem_support, ne_eq] at hn
    obtain ⟨p, hp, hgp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    have hpS : p ∈ S := hsub (by simpa only [Function.mem_support, ne_eq] using hgp)
    have hpn : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
    exact Finset.mem_coe.mpr (hpn ▸ Finset.mem_image_of_mem (fun q : ℕ × ℕ ↦ q.1 * q.2) hpS)
  have hright : (∑ᶠ n : ℕ, ∑ p ∈ n.divisorsAntidiagonal, g p.1 p.2) =
      ∑ n ∈ T, ∑ p ∈ n.divisorsAntidiagonal, g p.1 p.2 :=
    finsum_eq_sum_of_support_subset _ hrightSub
  rw [hleft, hright, ← Finset.sum_fiberwise_of_maps_to
    (fun p hp ↦ Finset.mem_image_of_mem (fun q : ℕ × ℕ ↦ q.1 * q.2) hp)
    (fun p : ℕ × ℕ ↦ g p.1 p.2)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : n = 0
  · subst n
    rw [Nat.divisorsAntidiagonal_zero, Finset.sum_empty]
    exact Finset.sum_eq_zero fun p hp ↦ haxes p.1 p.2 (Finset.mem_filter.mp hp).2
  · refine Finset.sum_subset (fun p hp ↦ ?_) (fun p hp hpn ↦ ?_)
    · rw [Finset.mem_filter] at hp
      exact Nat.mem_divisorsAntidiagonal.mpr ⟨hp.2, hn⟩
    · by_contra hg
      exact hpn (Finset.mem_filter.mpr
        ⟨hsub (by simpa only [Function.mem_support, ne_eq] using hg),
          (Nat.mem_divisorsAntidiagonal.mp hp).1⟩)

/-- A finitely supported coefficient family collects the pair expansion of a formal geometric
series into multiplication by the formal Lambert coefficients. -/
theorem finsum_pow_mul_eq_lambert (s : ℕ) (F : ℕ → ℂ) (hF0 : F 0 = 0)
    (hF : (Function.support F).Finite) :
    ∑ᶠ p : ℕ × ℕ, (p.1 : ℂ) ^ s * F (p.1 * p.2) =
      ∑ᶠ n : ℕ, lambertCoeff s n * F n := by
  classical
  let S : Finset (ℕ × ℕ) := hF.toFinset.biUnion Nat.divisorsAntidiagonal
  have hsupport :
      (Function.support fun p : ℕ × ℕ ↦ (p.1 : ℂ) ^ s * F (p.1 * p.2)) ⊆ ↑S := by
    intro p hp
    simp only [Function.mem_support, ne_eq] at hp
    have hvalue : F (p.1 * p.2) ≠ 0 := by
      intro hzero
      exact hp (by rw [hzero, mul_zero])
    have hproduct : p.1 * p.2 ≠ 0 := by
      intro hzero
      exact hvalue (hzero ▸ hF0)
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨p.1 * p.2, ?_, ?_⟩)
    · change p.1 * p.2 ∈ (hF.toFinset : Set ℕ)
      rw [Set.Finite.coe_toFinset]
      exact hvalue
    · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hproduct⟩
  have hpair :
      (Function.support fun p : ℕ × ℕ ↦ (p.1 : ℂ) ^ s * F (p.1 * p.2)).Finite :=
    S.finite_toSet.subset hsupport
  have hregroup := finsum_prod_eq_finsum_divisorsAntidiagonal
    (fun d j ↦ (d : ℂ) ^ s * F (d * j)) hpair
    (fun d j h ↦ by simp [h, hF0])
  refine hregroup.trans (finsum_congr fun n ↦ ?_)
  rw [lambertCoeff, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p hp ↦ by
    rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]

/-- The coefficient obtained by weighting the first factor in a formal Lambert series. -/
def lambertCollectionCoeff (s : ℕ) (F : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ n.divisorsAntidiagonal, (p.1 : ℂ) ^ s * F p.1

/-- Collecting a finitely supported coefficient family after expanding the geometric series
regroups the pair sum over `Nat.divisorsAntidiagonal`. -/
theorem finsum_pow_mul_eq_lambertCollection (s : ℕ) (F Q : ℕ → ℂ) (hQ0 : Q 0 = 0)
    (hfin : (Function.support fun p : ℕ × ℕ ↦
      (p.1 : ℂ) ^ s * F p.1 * Q (p.1 * p.2)).Finite) :
    ∑ᶠ p : ℕ × ℕ, (p.1 : ℂ) ^ s * F p.1 * Q (p.1 * p.2) =
      ∑ᶠ n : ℕ, lambertCollectionCoeff s F n * Q n := by
  have hregroup := finsum_prod_eq_finsum_divisorsAntidiagonal
    (fun d j ↦ (d : ℂ) ^ s * F d * Q (d * j)) hfin
    (fun d j h ↦ by simp [h, hQ0])
  refine hregroup.trans (finsum_congr fun n ↦ ?_)
  rw [lambertCollectionCoeff, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p hp ↦ by
    rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]

/-- When every positive first factor has weight one, collection recovers `lambertCoeff`. -/
theorem lambertCollectionCoeff_eq_lambertCoeff (s n : ℕ) (F : ℕ → ℂ)
    (hF : ∀ m : ℕ, m ≠ 0 → F m = 1) :
    lambertCollectionCoeff s F n = lambertCoeff s n := by
  rw [lambertCollectionCoeff, lambertCoeff]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [hF p.1 (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp), mul_one]

/-- The formal coefficients of the normalised Eisenstein series `E_k`. -/
def eisensteinCoeff (k m : ℕ) : ℂ :=
  if m = 0 then 1
  else -(2 * (k : ℂ) / ((bernoulli k : ℚ) : ℂ)) *
    ((ArithmeticFunction.sigma (k - 1) m : ℕ) : ℂ)

/-- The constant coefficient of the formal normalised Eisenstein series is one. -/
@[simp]
theorem eisensteinCoeff_zero (k : ℕ) : eisensteinCoeff k 0 = 1 := by
  simp [eisensteinCoeff]

/-- The nonconstant formal Eisenstein coefficients are scaled divisor sums. -/
theorem eisensteinCoeff_of_ne_zero (k : ℕ) {m : ℕ} (hm : m ≠ 0) :
    eisensteinCoeff k m =
      -(2 * (k : ℂ) / ((bernoulli k : ℚ) : ℂ)) *
        ((ArithmeticFunction.sigma (k - 1) m : ℕ) : ℂ) := by
  rw [eisensteinCoeff, ite_eq_right hm]

/-- A nonconstant formal Eisenstein coefficient is a scaled formal Lambert coefficient. -/
theorem eisensteinCoeff_eq_lambert (k : ℕ) {m : ℕ} (hm : m ≠ 0) :
    eisensteinCoeff k m =
      -(2 * (k : ℂ) / ((bernoulli k : ℚ) : ℂ)) * lambertCoeff (k - 1) m := by
  rw [eisensteinCoeff_of_ne_zero k hm, lambertCoeff_eq_sigma]

/-- The Eisenstein family with Zhu's even-weight indexing. -/
def zhuEisenstein (j : ℕ) : ℕ → ℂ :=
  eisensteinCoeff (2 * j)

/-- Every Zhu-indexed formal Eisenstein series has constant coefficient one. -/
@[simp]
theorem zhuEisenstein_zero (j : ℕ) : zhuEisenstein j 0 = 1 := by
  rw [zhuEisenstein, eisensteinCoeff_zero]

/-- The formal coefficients agree with Mathlib's analytic normalised Eisenstein series. -/
theorem eisensteinCoeff_eq_E_qExpansion_coeff {k : ℕ} (hk : 3 ≤ k) (hkEven : Even k)
    (m : ℕ) :
    eisensteinCoeff k m =
      (UpperHalfPlane.qExpansion 1 (ModularForm.E hk)).coeff m := by
  rw [EisensteinSeries.E_qExpansion_coeff hk hkEven, eisensteinCoeff]

end TauCeti
