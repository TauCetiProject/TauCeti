/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Function
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Sigma.Basic
public import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Meromorphic.RCLike
import TauCeti.Analysis.SpecialFunctions.Elliptic.Abel

/-!
# Elliptic functions as quotients of products of `σ`

Let `Λ` be the lattice of a period pair `L`, with Weierstrass sigma function `σ`. For points
`a₁, …, aₙ` and `b₁, …, bₙ`, listed with repetitions as multisets `A` and `B` of the same
cardinality, consider the quotient

  `Q(z) = ∏ᵢ σ(z - aᵢ) / ∏ᵢ σ(z - bᵢ)`.

By the quasi-periodicity `σ(z + l) = ± exp(η(l) (z + l / 2)) σ(z)` of `σ`, translating `z` by
`l ∈ Λ` multiplies the numerator and the denominator by factors which differ by
`exp(η(l) (∑ bᵢ - ∑ aᵢ))`. So `Q` is elliptic as soon as `∑ aᵢ = ∑ bᵢ`
(`PeriodPair.isEllipticFunction_prod_weierstrassSigma_sub_div_prod`), at every point, its junk
values at the zeros of the denominator included.

Conversely, **every elliptic function not vanishing off a discrete set is a nonzero constant times
such a quotient**
(`PeriodPair.IsEllipticFunction.exists_eventuallyEq_const_mul_prod_weierstrassSigma_sub_div_prod`),
off a discrete set: take for `A` the zeros and for `B` the poles of `f` in a period parallelogram,
counted with multiplicity. They are equally many by Liouville's third theorem, and by Abel's
condition `∑ aᵢ - ∑ bᵢ` is a lattice vector `s`, so replacing one zero `a` by its translate `a - s`
makes the two sums equal. The quotient then has the divisor of `f`, and by Liouville's first
theorem it differs from `f` by a nonzero constant factor. Every element of `A` is a zero of `f`
and every element of `B` is a pole, so `A` and `B` represent the zeros and the poles of `f`
modulo `Λ` with their multiplicities.

The quotient is written with multisets rather than with the sigma product
`PeriodPair.sigmaProduct` of a divisor because it is the classical product formula: the zeros and
the poles of `f` are listed separately, and their two sums are equal, not merely congruent
modulo `Λ`.

## Main results

* `PeriodPair.isEllipticFunction_prod_weierstrassSigma_sub_div_prod`: for multisets `A`, `B` of
  the same cardinality and the same sum, `z ↦ ∏_{a ∈ A} σ(z - a) / ∏_{b ∈ B} σ(z - b)` is elliptic.
* `PeriodPair.IsEllipticFunction.exists_eventuallyEq_const_mul_prod_weierstrassSigma_sub_div_prod`:
  an elliptic function not vanishing off a discrete set is, off a discrete set, a nonzero constant
  times such a quotient, over representatives of its zeros and of its poles.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §20.53, pp. 450–451.
* S. Lang, *Elliptic Functions*, 2nd ed., Graduate Texts in Mathematics 112, Springer, 1987,
  Ch. 18 §1, p. 242.
* D. F. Lawden, *Elliptic Functions and Applications*, Applied Mathematical Sciences 80, Springer,
  1989, (8.9.6), p. 227.
-/

public section

open Filter Set Complex MeromorphicOn

namespace PeriodPair

variable (L : PeriodPair)

/-! ### Products of translates of `σ` -/

/-- A product of translates of `σ` is entire. -/
private theorem analyticAt_prod_map_weierstrassSigma_sub (A : Multiset ℂ) (z : ℂ) :
    AnalyticAt ℂ (fun w ↦ (A.map fun u ↦ L.weierstrassSigma (w - u)).prod) z := by
  induction A using Multiset.induction_on with
  | empty => simpa using analyticAt_const
  | cons u A ih =>
    simpa only [Multiset.map_cons, Multiset.prod_cons] using
      (L.analyticAt_weierstrassSigma_sub u z).fun_mul ih

open scoped Classical in
/-- The order of `∏_{u ∈ A} σ(w - u)` at `z` is the number of elements of `A` congruent to `z`
modulo `Λ`. -/
private theorem analyticOrderAt_prod_map_weierstrassSigma_sub (A : Multiset ℂ) (z : ℂ) :
    analyticOrderAt (fun w ↦ (A.map fun u ↦ L.weierstrassSigma (w - u)).prod) z =
      Multiset.card (A.filter fun u ↦ z - u ∈ L.lattice) := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons u A ih =>
    have hu : analyticOrderAt (fun w ↦ L.weierstrassSigma (w - u)) z =
        if z - u ∈ L.lattice then 1 else 0 := by
      simpa [sub_eq_add_neg] using L.analyticOrderAt_weierstrassSigma_mul_add one_ne_zero (-u) z
    have hmul : (fun w ↦ ((u ::ₘ A).map fun u ↦ L.weierstrassSigma (w - u)).prod) =
        (fun w ↦ L.weierstrassSigma (w - u)) *
          fun w ↦ (A.map fun u ↦ L.weierstrassSigma (w - u)).prod := by
      ext w
      simp
    rw [hmul, analyticOrderAt_mul (L.analyticAt_weierstrassSigma_sub u z)
      (L.analyticAt_prod_map_weierstrassSigma_sub A z), hu, ih, Multiset.filter_cons,
      Multiset.card_add]
    split_ifs <;> simp

/-- Translating `z` by a vector `l` with `σ(w + l) = ε exp(η (w + l / 2)) σ(w)` multiplies
`∏_{u ∈ A} σ(z - u)` by a factor depending on `A` only through its cardinality and its sum. -/
private theorem prod_map_weierstrassSigma_sub_add {l ε η : ℂ}
    (hσ : ∀ w, L.weierstrassSigma (w + l) = ε * cexp (η * (w + l / 2)) * L.weierstrassSigma w)
    (A : Multiset ℂ) (z : ℂ) :
    (A.map fun u ↦ L.weierstrassSigma (z + l - u)).prod =
      ε ^ Multiset.card A * cexp (η * (Multiset.card A * (z + l / 2) - A.sum)) *
        (A.map fun u ↦ L.weierstrassSigma (z - u)).prod := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons u A ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.sum_cons, ih,
      show z + l - u = z - u + l by ring, hσ]
    rw [show η * (((Multiset.card A + 1 : ℕ) : ℂ) * (z + l / 2) - (u + A.sum)) =
      η * (z - u + l / 2) + η * (Multiset.card A * (z + l / 2) - A.sum) by push_cast; ring,
      exp_add]
    ring

/-! ### The quotient is elliptic -/

/-- **Products of `σ` with balanced zeros and poles are elliptic.** If the multisets `A` and `B`
have the same cardinality and the same sum, then `z ↦ ∏_{a ∈ A} σ(z - a) / ∏_{b ∈ B} σ(z - b)` is
an elliptic function. -/
theorem isEllipticFunction_prod_weierstrassSigma_sub_div_prod {A B : Multiset ℂ}
    (hcard : Multiset.card A = Multiset.card B) (hsum : A.sum = B.sum) :
    L.IsEllipticFunction fun z ↦ (A.map fun a ↦ L.weierstrassSigma (z - a)).prod /
      (B.map fun b ↦ L.weierstrassSigma (z - b)).prod := by
  refine ⟨fun z ↦ (L.analyticAt_prod_map_weierstrassSigma_sub A z).meromorphicAt.div
    (L.analyticAt_prod_map_weierstrassSigma_sub B z).meromorphicAt, fun l hl z ↦ ?_⟩
  obtain ⟨m, n, hmn⟩ := mem_lattice.mp hl
  have hσ (w : ℂ) := L.weierstrassSigma_add_coe w ⟨l, hl⟩ hmn
  have hK : ((-1 : ℂ) ^ (m + n + m * n)) ^ Multiset.card B *
      cexp (L.quasiPeriod ⟨l, hl⟩ * (Multiset.card B * (z + l / 2) - B.sum)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (zpow_ne_zero _ (by norm_num))) (exp_ne_zero _)
  simp only [L.prod_map_weierstrassSigma_sub_add hσ, hcard, hsum, mul_div_mul_left _ _ hK]

/-! ### Every elliptic function is such a quotient -/

variable {L}

open scoped Classical in
/-- An elliptic function not vanishing off a discrete set is a nonzero constant times the
quotient of `σ`-products over multisets `A`, `B` of equal cardinalities and sums, as soon as the
quotient has its divisor: the number of elements of `A` congruent to `z` modulo `Λ`, minus that of
`B`, is the order of `f` at `z`. -/
private theorem
    IsEllipticFunction.exists_eventuallyEq_const_mul_prod_weierstrassSigma_sub_div_prod_of_divisor
    {f : ℂ → ℂ} (hf : L.IsEllipticFunction f) (hf0 : ¬ f =ᶠ[codiscrete ℂ] 0) {A B : Multiset ℂ}
    (hcard : Multiset.card A = Multiset.card B) (hsum : A.sum = B.sum)
    (hD : ∀ z, divisor f univ z = (Multiset.card (A.filter fun u ↦ z - u ∈ L.lattice) : ℤ) -
      Multiset.card (B.filter fun u ↦ z - u ∈ L.lattice)) :
    ∃ c : ℂ, c ≠ 0 ∧ f =ᶠ[codiscrete ℂ] fun z ↦ c *
      ((A.map fun a ↦ L.weierstrassSigma (z - a)).prod /
        (B.map fun b ↦ L.weierstrassSigma (z - b)).prod) := by
  have hQ := L.isEllipticFunction_prod_weierstrassSigma_sub_div_prod hcard hsum
  have hord (z : ℂ) : meromorphicOrderAt (fun z ↦ (A.map fun a ↦ L.weierstrassSigma (z - a)).prod /
      (B.map fun b ↦ L.weierstrassSigma (z - b)).prod) z =
      (((Multiset.card (A.filter fun u ↦ z - u ∈ L.lattice) : ℤ) -
        Multiset.card (B.filter fun u ↦ z - u ∈ L.lattice) : ℤ) : WithTop ℤ) := by
    have hA := L.analyticAt_prod_map_weierstrassSigma_sub A z
    have hB := L.analyticAt_prod_map_weierstrassSigma_sub B z
    rw [fun_meromorphicOrderAt_div hA.meromorphicAt hB.meromorphicAt, hA.meromorphicOrderAt_eq,
      hB.meromorphicOrderAt_eq, L.analyticOrderAt_prod_map_weierstrassSigma_sub,
      L.analyticOrderAt_prod_map_weierstrassSigma_sub]
    simp
  have hQ0 : ¬ (fun z ↦ (A.map fun a ↦ L.weierstrassSigma (z - a)).prod /
      (B.map fun b ↦ L.weierstrassSigma (z - b)).prod) =ᶠ[codiscrete ℂ] 0 := fun h0 ↦ by
    obtain ⟨z, hz⟩ := hQ.meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.2 h0
    simp [hord z] at hz
  refine hf.exists_eventuallyEq_const_mul_of_divisor_eq hQ hf0 hQ0 ?_
  ext z
  rw [hD z, divisor_apply (meromorphicOn_univ.2 hQ.meromorphic) (mem_univ z), hord,
    WithTop.untop₀_coe]

open scoped Classical in
/-- In a multiset of points of a period parallelogram `P(a)` made of `g(u)` copies of each point
`u` of a finite set `S ⊆ P(a)`, the points congruent modulo `Λ` to a point `z` of `P(a)` are the
`g(z)` copies of `z`. -/
private theorem card_filter_sub_mem_lattice_sum_replicate {a : ℂ} {S : Finset ℂ}
    (hS : (S : Set ℂ) ⊆ L.periodParallelogram a) (g : ℂ → ℕ) {z : ℂ}
    (hz : z ∈ L.periodParallelogram a) :
    Multiset.card ((∑ u ∈ S, Multiset.replicate (g u) u).filter fun u ↦ z - u ∈ L.lattice) =
      if z ∈ S then g z else 0 := by
  have hmem {x : ℂ} (hx : x ∈ ∑ u ∈ S, Multiset.replicate (g u) u) : x ∈ S := by
    obtain ⟨u, hu, hxu⟩ := Multiset.mem_sum.1 hx
    exact (Multiset.eq_of_mem_replicate hxu) ▸ hu
  rw [Multiset.filter_congr (q := (· = z)) fun x hx ↦
    ⟨fun h ↦ (L.eq_of_mem_periodParallelogram_of_sub_mem_lattice hz (hS (hmem hx)) h).symm,
      fun h ↦ by simp [h]⟩, Multiset.filter_eq', Multiset.card_replicate, Multiset.count_sum']
  simp [Multiset.count_replicate]

open scoped Classical in
/-- The zeros `A` and the poles `B` of an elliptic function in a period parallelogram, listed with
multiplicity: they are equally many, the difference of their sums is a lattice vector, and the
order of `f` at any `z` is the number of zeros congruent to `z` modulo `Λ` minus the number of
such poles. -/
private theorem IsEllipticFunction.exists_multiset_divisor_eq {f : ℂ → ℂ}
    (hf : L.IsEllipticFunction f) :
    ∃ A B : Multiset ℂ, Multiset.card A = Multiset.card B ∧ A.sum - B.sum ∈ L.lattice ∧
      (∀ a ∈ A, 0 < divisor f univ a) ∧ (∀ b ∈ B, divisor f univ b < 0) ∧
      ∀ z, divisor f univ z = (Multiset.card (A.filter fun u ↦ z - u ∈ L.lattice) : ℤ) -
        Multiset.card (B.filter fun u ↦ z - u ∈ L.lattice) := by
  set S := (L.finite_support_divisor_inter_periodParallelogram f 0).toFinset
  have hS (u : ℂ) : u ∈ S ↔ divisor f univ u ≠ 0 ∧ u ∈ L.periodParallelogram 0 := by
    simp [S]
  have hSP : (S : Set ℂ) ⊆ L.periodParallelogram 0 := fun u hu ↦ ((hS u).1 hu).2
  have hmem {g : ℂ → ℕ} {x : ℂ} (hx : x ∈ ∑ u ∈ S, Multiset.replicate (g u) u) : g x ≠ 0 := by
    obtain ⟨u, -, hxu⟩ := Multiset.mem_sum.1 hx
    obtain ⟨hgu, rfl⟩ := Multiset.mem_replicate.1 hxu
    exact hgu
  -- The sums over `P(0)` in Liouville's third theorem and Abel's condition are sums over `S`.
  have hsumS {M : Type} [AddCommMonoid M] (g : ℂ → M) (hg : ∀ u, divisor f univ u = 0 → g u = 0) :
      ∑ᶠ u ∈ L.periodParallelogram 0, g u = ∑ u ∈ S, g u :=
    finsum_mem_eq_sum_of_subset _ (fun u ⟨hu, hgu⟩ ↦ (hS u).2 ⟨fun h ↦ hgu (hg u h), hu⟩) hSP
  refine ⟨∑ u ∈ S, Multiset.replicate (divisor f univ u).toNat u,
    ∑ u ∈ S, Multiset.replicate (-divisor f univ u).toNat u, ?_, ?_,
    fun a ha ↦ by have := hmem ha; omega, fun b hb ↦ by have := hmem hb; omega, fun z ↦ ?_⟩
  · have h := hf.finsum_divisor_eq_zero 0
    rw [hsumS _ fun _ h ↦ h, ← Finset.sum_congr rfl fun u _ ↦ Int.toNat_sub_toNat_neg _,
      Finset.sum_sub_distrib, sub_eq_zero] at h
    simp only [Multiset.card_sum, Multiset.card_replicate]
    exact_mod_cast h
  · have h := hf.finsum_divisor_mul_mem_lattice 0
    rw [hsumS _ fun _ h ↦ by simp [h]] at h
    convert h using 1
    simp only [Multiset.sum_sum, Multiset.sum_replicate, nsmul_eq_mul,
      ← Finset.sum_sub_distrib, ← sub_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    exact_mod_cast congrArg (fun n : ℤ ↦ (n : ℂ) * u) (Int.toNat_sub_toNat_neg _)
  -- The divisor is periodic, so it suffices to look at the representative `z + l` in `P(0)`.
  obtain ⟨⟨l, hl⟩, hzl, -⟩ := L.existsUnique_add_mem_periodParallelogram 0 z
  have hp (u : ℂ) : z + l - u ∈ L.lattice ↔ z - u ∈ L.lattice := by
    rw [show z + l - u = z - u + l by ring]
    exact L.lattice.add_mem_iff_left hl
  simp only [← hp, L.card_filter_sub_mem_lattice_sum_replicate hSP _ hzl,
    ← (hf.periodic l hl).divisor z]
  split_ifs with h
  · exact (Int.toNat_sub_toNat_neg _).symm
  · have : divisor f univ (z + l) = 0 := by_contra fun h' ↦ h ((hS _).2 ⟨h', hzl⟩)
    simp [this]

/-- **Elliptic functions as quotients of `σ`-products** (Whittaker–Watson §20.53). An elliptic
function `f` not vanishing off a discrete set is, off a discrete set, a nonzero constant times
`∏_{a ∈ A} σ(z - a) / ∏_{b ∈ B} σ(z - b)` for multisets `A` and `B` with the same cardinality and
the same sum, where every element of `A` is a zero of `f` and every element of `B` is a pole. -/
theorem IsEllipticFunction.exists_eventuallyEq_const_mul_prod_weierstrassSigma_sub_div_prod
    {f : ℂ → ℂ} (hf : L.IsEllipticFunction f) (hf0 : ¬ f =ᶠ[codiscrete ℂ] 0) :
    ∃ A B : Multiset ℂ, Multiset.card A = Multiset.card B ∧ A.sum = B.sum ∧
      (∀ a ∈ A, 0 < divisor f univ a) ∧ (∀ b ∈ B, divisor f univ b < 0) ∧
      ∃ c : ℂ, c ≠ 0 ∧ f =ᶠ[codiscrete ℂ] fun z ↦ c *
        ((A.map fun a ↦ L.weierstrassSigma (z - a)).prod /
          (B.map fun b ↦ L.weierstrassSigma (z - b)).prod) := by
  classical
  obtain ⟨A₀, B, hcard, hs, hzero, hpole, hD⟩ := hf.exists_multiset_divisor_eq
  -- Replace one zero `u₀` by `u₀ - s`, where `s = ∑ A₀ - ∑ B`, to make the two sums equal.
  suffices ∃ A : Multiset ℂ, Multiset.card A = Multiset.card A₀ ∧ A.sum = B.sum ∧
      (∀ a ∈ A, 0 < divisor f univ a) ∧ ∀ z, Multiset.card (A.filter fun u ↦ z - u ∈ L.lattice) =
        Multiset.card (A₀.filter fun u ↦ z - u ∈ L.lattice) by
    obtain ⟨A, hcardA, hsumA, hzeroA, hfilterA⟩ := this
    exact ⟨A, B, hcardA.trans hcard, hsumA, hzeroA, hpole,
      hf.exists_eventuallyEq_const_mul_prod_weierstrassSigma_sub_div_prod_of_divisor hf0
        (hcardA.trans hcard) hsumA fun z ↦ by rw [hD z, hfilterA]⟩
  rcases Multiset.empty_or_exists_mem A₀ with hA₀ | ⟨u₀, hu₀⟩
  · have hB : B = 0 := Multiset.card_eq_zero.1 (hcard ▸ hA₀ ▸ Multiset.card_zero)
    exact ⟨A₀, rfl, by rw [hA₀, hB], hzero, fun _ ↦ rfl⟩
  set s := A₀.sum - B.sum
  refine ⟨(u₀ - s) ::ₘ A₀.erase u₀, ?_, ?_, fun a ha ↦ ?_, fun z ↦ ?_⟩
  · rw [Multiset.card_cons, Multiset.card_erase_add_one hu₀]
  · rw [Multiset.sum_cons, sub_add_eq_add_sub, Multiset.sum_erase hu₀]
    ring
  · rcases Multiset.mem_cons.1 ha with rfl | ha
    · rw [sub_eq_add_neg, (hf.periodic _ (neg_mem hs)).divisor u₀]
      exact hzero u₀ hu₀
    · exact hzero a (Multiset.mem_of_mem_erase ha)
  · have hp : z - (u₀ - s) ∈ L.lattice ↔ z - u₀ ∈ L.lattice := by
      rw [show z - (u₀ - s) = z - u₀ + s by ring]
      exact L.lattice.add_mem_iff_left hs
    conv_rhs => rw [← Multiset.cons_erase hu₀]
    simp only [Multiset.filter_cons, Multiset.card_add, hp]
    split_ifs <;> simp

end PeriodPair
