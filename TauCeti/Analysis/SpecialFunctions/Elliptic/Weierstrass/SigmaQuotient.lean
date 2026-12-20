/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.AbelTheorem
import TauCeti.Analysis.SpecialFunctions.Elliptic.Liouville

/-!
# Elliptic functions as quotients of sigma products

Let `σ` be the Weierstrass sigma function of a period pair `L` with lattice `Λ`. If `a₁, …, aₙ` and
`b₁, …, bₙ` are complex numbers, with repetitions allowed, and `a₁ + ⋯ + aₙ = b₁ + ⋯ + bₙ`, then

  `σ(z - a₁) ⋯ σ(z - aₙ) / (σ(z - b₁) ⋯ σ(z - bₙ))`

is an elliptic function. Conversely, every elliptic function that does not vanish off a discrete
set is a nonzero constant times such a quotient, off a discrete set. The `aᵢ` can be chosen to be
zeros and the `bᵢ` poles of the function. They represent all zeros and poles modulo `Λ`, but need
not lie in one period parallelogram: there the sums agree only modulo `Λ`.

The two families are given as multisets.

## Main results

* `PeriodPair.isEllipticFunction_prod_weierstrassSigma_div_prod`: the quotient is elliptic when the
  two multisets have the same cardinality and the same sum.
* `PeriodPair.IsEllipticFunction.exists_eventuallyEq_const_mul_exp_mul_sigmaProduct`: an elliptic
  function in terms of its divisor on one period parallelogram, with an exponential factor.
* `PeriodPair.IsEllipticFunction.exists_eventuallyEq_const_mul_prod_div_prod`: the representation
  of an elliptic function by its zeros and poles.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §20.53, pp. 450–451.
* S. Lang, *Elliptic Functions*, Chapter 18, §1, p. 242.
* D. F. Lawden, *Elliptic Functions and Applications*, (8.9.6), p. 227.
-/

public section

open Complex Filter MeromorphicOn Set

namespace PeriodPair

variable (L : PeriodPair)

/-! ### The quotient is elliptic -/

/-- Translation of a product of sigma functions by a lattice vector `l`, for a constant `ε` in the
quasi-periodicity of `σ` along `l`. -/
private theorem prod_map_weierstrassSigma_add {l ε η : ℂ}
    (h : ∀ z, L.weierstrassSigma (z + l) = ε * cexp (η * (z + l / 2)) * L.weierstrassSigma z)
    (s : Multiset ℂ) (z : ℂ) :
    (s.map fun a ↦ L.weierstrassSigma (z + l - a)).prod =
      ε ^ s.card * cexp (η * (s.card * (z + l / 2) - s.sum)) *
        (s.map fun a ↦ L.weierstrassSigma (z - a)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, add_sub_right_comm, h, Multiset.map_cons,
      Multiset.prod_cons, Multiset.card_cons, Multiset.sum_cons, Nat.cast_add_one,
      show η * ((s.card + 1) * (z + l / 2) - (a + s.sum)) =
        η * (z - a + l / 2) + η * (s.card * (z + l / 2) - s.sum) by ring, exp_add]
    ring

/-- **A quotient of sigma products is elliptic** when the numerator and the denominator have the
same number of factors and the same sum of centres. -/
theorem isEllipticFunction_prod_weierstrassSigma_div_prod {s t : Multiset ℂ}
    (hcard : s.card = t.card) (hsum : s.sum = t.sum) :
    L.IsEllipticFunction fun z ↦ (s.map fun a ↦ L.weierstrassSigma (z - a)).prod /
      (t.map fun b ↦ L.weierstrassSigma (z - b)).prod := by
  have hmer (u : Multiset ℂ) :
      Meromorphic fun z ↦ (u.map fun a ↦ L.weierstrassSigma (z - a)).prod := fun z ↦ by
    induction u using Multiset.induction_on with
    | empty => simp
    | cons a u ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact (L.analyticAt_weierstrassSigma_sub a z).meromorphicAt.mul ih
  refine ⟨fun z ↦ (hmer s z).div (hmer t z), fun l hl z ↦ ?_⟩
  obtain ⟨ε, hε, h⟩ := L.exists_weierstrassSigma_add_coe ⟨l, hl⟩
  have hε0 : ε ≠ 0 := by
    rintro rfl
    simp at hε
  simp only [L.prod_map_weierstrassSigma_add h, hcard, hsum]
  exact mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ hε0) (exp_ne_zero _))

/-! ### The representation of an elliptic function -/

/-- The multiset of the points where `D` is positive, with multiplicity `D`. -/
private noncomputable def positivePart (D : ℂ →₀ ℤ) : Multiset ℂ :=
  (D.mapRange Int.toNat Int.toNat_zero).toMultiset

private theorem mem_positivePart {D : ℂ →₀ ℤ} {w : ℂ} : w ∈ positivePart D ↔ 0 < D w := by
  simp [positivePart, Finsupp.mem_toMultiset]

/-- A product over the points where `D` is positive, written over the support of `D`. -/
@[to_additive /-- A sum over the points where `D` is positive, written over the support of `D`. -/]
private theorem prod_map_positivePart {M : Type*} [CommMonoid M] (D : ℂ →₀ ℤ) (g : ℂ → M) :
    ((positivePart D).map g).prod = ∏ w ∈ D.support, g w ^ (D w).toNat := by
  rw [positivePart, Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (by simp) (by simp [pow_add]),
    Finsupp.prod_mapRange_index (by simp), Finsupp.prod]

/-- The degree of `D` is the number of its positive points minus the number of its negative
points. -/
private theorem card_positivePart_sub (D : ℂ →₀ ℤ) :
    ((positivePart D).card : ℤ) - (positivePart (-D)).card = D.sum fun _ n ↦ n := by
  have h (D : ℂ →₀ ℤ) : (positivePart D).card = ∑ w ∈ D.support, (D w).toNat := by
    simpa using sum_map_positivePart D fun _ ↦ (1 : ℕ)
  rw [h, h, Finsupp.support_neg, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ ↦ by simp

/-- The weighted sum of `D` is the sum of its positive points minus the sum of its negative
points. -/
private theorem sum_positivePart_sub (D : ℂ →₀ ℤ) :
    (positivePart D).sum - (positivePart (-D)).sum = D.sum fun w n ↦ (n : ℂ) * w := by
  have h (D : ℂ →₀ ℤ) : (positivePart D).sum = ∑ w ∈ D.support, ((D w).toNat : ℂ) * w := by
    simpa using sum_map_positivePart D id
  rw [h, h, Finsupp.support_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← sub_mul, neg_apply]
  congr 1
  exact_mod_cast Int.toNat_sub_toNat_neg (D w)

/-- The sigma product of `D` is the quotient of the products over its positive and over its
negative points. -/
private theorem sigmaProduct_eq_prod_div_prod (D : ℂ →₀ ℤ) (z : ℂ) :
    L.sigmaProduct D z = ((positivePart D).map fun a ↦ L.weierstrassSigma (z - a)).prod /
      ((positivePart (-D)).map fun b ↦ L.weierstrassSigma (z - b)).prod := by
  rw [sigmaProduct_def, prod_map_positivePart, prod_map_positivePart, Finsupp.support_neg,
    ← Finset.prod_div_distrib, Finsupp.prod]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  obtain ⟨n, hn | hn⟩ := (D w).eq_nat_or_neg <;> simp [hn]

/-- Moving a pole `b` by a lattice vector `S` absorbs the exponential factor of `S`. -/
private theorem exists_exp_mul_inv_weierstrassSigma_eq (b : ℂ) (S : L.lattice) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z, cexp (L.quasiPeriod S * z) * (L.weierstrassSigma (z - b))⁻¹ =
      c * (L.weierstrassSigma (z - (b + S)))⁻¹ := by
  obtain ⟨ε, hε, h⟩ := L.exists_weierstrassSigma_add_coe (-S)
  have hε0 : ε ≠ 0 := by
    rintro rfl
    simp at hε
  refine ⟨ε * cexp (L.quasiPeriod S * (b + S / 2)), mul_ne_zero hε0 (exp_ne_zero _), fun z ↦ ?_⟩
  have hb : L.weierstrassSigma (z - (b + S)) =
      ε * cexp (-(L.quasiPeriod S * (z - b - S / 2))) * L.weierstrassSigma (z - b) := by
    have := h (z - b)
    rw [map_neg, NegMemClass.coe_neg] at this
    rw [← sub_sub, sub_eq_add_neg, this]
    ring_nf
  have hexp : cexp (L.quasiPeriod S * z) = cexp (L.quasiPeriod S * (b + S / 2)) *
      (cexp (-(L.quasiPeriod S * (z - b - S / 2))))⁻¹ := by
    rw [← exp_neg, ← exp_add]
    ring_nf
  rw [hb, hexp, mul_inv, mul_inv]
  field_simp

namespace IsEllipticFunction

variable {L} {f : ℂ → ℂ}

/-- **An elliptic function in terms of its divisor on a period parallelogram.** If `f` is elliptic
and does not vanish off a discrete set, and `D` is its divisor on the period parallelogram `P(a)`,
then `D` has degree `0`, its weighted sum `∑ D(w) w` is a lattice vector `S`, and `f` agrees with
`c exp(η(S) z) σ_D(z)` off a discrete set, for a constant `c ≠ 0`. -/
theorem exists_eventuallyEq_const_mul_exp_mul_sigmaProduct (hf : L.IsEllipticFunction f)
    (hf0 : ¬ f =ᶠ[codiscrete ℂ] 0) (a : ℂ) :
    ∃ D : ℂ →₀ ℤ, (D.support : Set ℂ) ⊆ L.periodParallelogram a ∧
      (∀ z ∈ L.periodParallelogram a, divisor f univ z = D z) ∧ (D.sum fun _ n ↦ n) = 0 ∧
      ∃ S : L.lattice, (D.sum fun w n ↦ (n : ℂ) * w) = S ∧ ∃ c : ℂ, c ≠ 0 ∧
        f =ᶠ[codiscrete ℂ] fun z ↦ c * (cexp (L.quasiPeriod S * z) * L.sigmaProduct D z) := by
  classical
  let D : ℂ →₀ ℤ := Finsupp.onFinset
    (L.finite_support_divisor_inter_periodParallelogram f a).toFinset
    (fun z ↦ if z ∈ L.periodParallelogram a then divisor f univ z else 0) fun z hz ↦ by
      simpa [and_comm] using hz
  have hD (z : ℂ) (hz : z ∈ L.periodParallelogram a) : divisor f univ z = D z := by simp [D, hz]
  have hDsupp : (D.support : Set ℂ) ⊆ L.periodParallelogram a := fun z hz ↦ by
    by_contra h
    simp [D, h] at hz
  obtain ⟨hdeg, hS⟩ := (L.exists_isEllipticFunction_divisor_eq_iff a D hDsupp).1 ⟨f, hf, hf0, hD⟩
  have hg := L.isEllipticFunction_exp_mul_sigmaProduct hdeg (s := ⟨_, hS⟩) rfl
  refine ⟨D, hDsupp, hD, hdeg, ⟨_, hS⟩, rfl, hf.exists_eventuallyEq_const_mul_of_divisor_eq hg hf0
    (L.not_exp_mul_sigmaProduct_eventuallyEq_zero _ D) ?_⟩
  -- The divisors agree on `P(a)` and are periodic.
  ext z
  obtain ⟨l, hl, -⟩ := L.existsUnique_add_mem_periodParallelogram a z
  rw [← hf.divisor_add l.property, ← hg.divisor_add l.property,
    L.divisor_exp_mul_sigmaProduct_apply _ hDsupp hl, hD _ hl]

/-- **Every elliptic function is a quotient of sigma products**, up to a nonzero constant. If `f`
is elliptic and does not vanish off a discrete set, there are multisets `s` of zeros and `t` of
poles of `f`, with the same cardinality and the same sum, such that `f` agrees with
`c ∏ σ(z - a) / ∏ σ(z - b)`, `a` running over `s` and `b` over `t`, off a discrete set, for a
constant `c ≠ 0`. -/
theorem exists_eventuallyEq_const_mul_prod_div_prod (hf : L.IsEllipticFunction f)
    (hf0 : ¬ f =ᶠ[codiscrete ℂ] 0) :
    ∃ s t : Multiset ℂ, s.card = t.card ∧ s.sum = t.sum ∧ (∀ a ∈ s, 0 < divisor f univ a) ∧
      (∀ b ∈ t, divisor f univ b < 0) ∧ ∃ c : ℂ, c ≠ 0 ∧ f =ᶠ[codiscrete ℂ] fun z ↦
        c * ((s.map fun a ↦ L.weierstrassSigma (z - a)).prod /
          (t.map fun b ↦ L.weierstrassSigma (z - b)).prod) := by
  obtain ⟨D, hDsupp, hD, hdeg, S, hS, c, hc, hfc⟩ :=
    hf.exists_eventuallyEq_const_mul_exp_mul_sigmaProduct hf0 0
  have hDne {w : ℂ} (hw : D w ≠ 0) : divisor f univ w = D w :=
    hD w (hDsupp (Finsupp.mem_support_iff.2 hw))
  have hpos (a : ℂ) (ha : a ∈ positivePart D) : 0 < divisor f univ a := by
    have h := mem_positivePart.1 ha
    rwa [hDne h.ne']
  have hneg (b : ℂ) (hb : b ∈ positivePart (-D)) : divisor f univ b < 0 := by
    have h : D b < 0 := by simpa using mem_positivePart.1 hb
    rwa [hDne h.ne]
  have hcard : (positivePart D).card = (positivePart (-D)).card := by
    have := card_positivePart_sub D
    omega
  have hsum := (sum_positivePart_sub D).trans hS
  simp only [L.sigmaProduct_eq_prod_div_prod D] at hfc
  rcases (positivePart (-D)).empty_or_exists_mem with ht | ⟨b, hb⟩
  · -- Without poles there are no zeros either, and `f` is constant.
    have hs : positivePart D = 0 := by simpa [ht] using hcard
    have hS0 : S = 0 := Subtype.ext (by simpa [hs, ht] using hsum.symm)
    exact ⟨0, 0, rfl, rfl, by simp, by simp, c, hc, by simpa [hS0, hs, ht] using hfc⟩
  · -- Moving one pole `b` by `S` makes the two sums equal and absorbs the exponential factor.
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hb
    obtain ⟨c', hc', h⟩ := L.exists_exp_mul_inv_weierstrassSigma_eq b S
    refine ⟨positivePart D, (b + S) ::ₘ t, by simpa [ht] using hcard, ?_, hpos, fun w hw ↦ ?_,
      c * c', mul_ne_zero hc hc', ?_⟩
    · rw [ht, Multiset.sum_cons] at hsum
      rw [Multiset.sum_cons]
      linear_combination hsum
    · rcases Multiset.mem_cons.1 hw with rfl | hw
      · rw [hf.divisor_add S.property]
        exact hneg b hb
      · exact hneg w (ht ▸ Multiset.mem_cons_of_mem hw)
    · filter_upwards [hfc] with z hz
      rw [hz, ht, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
        div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
      linear_combination c * ((positivePart D).map fun a ↦ L.weierstrassSigma (z - a)).prod *
        ((t.map fun b ↦ L.weierstrassSigma (z - b)).prod)⁻¹ * h z

end IsEllipticFunction

end PeriodPair
