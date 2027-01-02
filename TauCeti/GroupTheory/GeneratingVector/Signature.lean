/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TriangleGroup.Signatures
import TauCeti.Algebra.Order.Field.OrbifoldDeficit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Signatures of finite group actions on surfaces and the Riemann–Hurwitz quantity

A finite group `G` acting on a compact Riemann surface `X` with quotient `X/G` of genus `h` and
`r` branch points of orders `m₁ ≤ ⋯ ≤ m_r` is recorded by its **signature** `(h; m₁, …, m_r)`.
The same datum is the signature of the Fuchsian group
`Γ(h; m₁, …, m_r) = ⟨a₁, b₁, …, a_h, b_h, c₁, …, c_r | c_j ^ m_j, ∏ ⁅a_i, b_i⁆ ∏ c_j⟩`
uniformizing the quotient orbifold. The periods are at least `2` (a point with trivial stabilizer
is not a branch point) and are listed in nondecreasing order; `r = 0` is allowed.

The **Riemann–Hurwitz quantity** of a signature is the rational number

`μ(σ) = 2h - 2 + ∑_j (1 - 1/m_j)`,

so that an action of a group of order `n` with signature `σ` on a surface of genus `g` satisfies
`2g - 2 = n μ(σ)`, that is `g = 1 + n μ(σ) / 2`. This file defines the signature, `μ`, the genus
`1 + n μ(σ)/2` as a rational function of the group order, and the hyperbolicity condition
`0 < μ(σ)`, which is the condition that the genus exceed `1` (hence be at least `2` when it is
the genus of an actual action). It decides hyperbolicity in each range of `(h, r)`; for three
periods and quotient genus zero, `μ` is minus the orbifold Euler
characteristic `TauCeti.orbifoldEulerChar` of the triangle group, so the spherical, Euclidean and
hyperbolic trichotomy of triangle signatures is the sign trichotomy of `μ`. The Euclidean
signatures, with `μ(σ) = 0`, are `(1; ∅)` and four signatures of quotient genus `0`.

## Main definitions

* `TauCeti.Signature`: a signature `(h; m₁, …, m_r)`, with periods `m j ≥ 2` sorted nondecreasing.
* `TauCeti.Signature.periods`: the periods as a list, for comparing signatures of different
  lengths.
* `TauCeti.Signature.ofList`: the signature with quotient genus `h` whose periods are a list of
  orders, sorted.
* `TauCeti.Signature.mu`: the Riemann–Hurwitz quantity `μ(σ) = 2h - 2 + ∑_j (1 - 1/m_j)`.
* `TauCeti.Signature.IsHyperbolic`: the signatures with `0 < μ(σ)`.
* `TauCeti.Signature.genusOfOrder`: the rational genus `1 + n μ(σ) / 2` of an action of a group of
  order `n` with signature `σ`.

## Main results

* `TauCeti.Signature.ext`: a signature is determined by its quotient genus and its periods.
* `TauCeti.Signature.eq_ofList_iff`: `σ = ofList h l` exactly when `σ` has quotient genus `h` and
  its periods are a permutation of `l`.
* `TauCeti.Signature.le_mu`, `TauCeti.Signature.mu_le`, `TauCeti.Signature.neg_two_le_mu`: the
  bounds `2h - 2 + r/2 ≤ μ(σ) ≤ 2h - 2 + r`, and `-2 ≤ μ(σ)`.
* `TauCeti.Signature.isHyperbolic_of_two_le_h`, `TauCeti.Signature.isHyperbolic_iff_r_pos`,
  `TauCeti.Signature.isHyperbolic_of_five_le_r`, `TauCeti.Signature.not_isHyperbolic_of_r_le_two`,
  `TauCeti.Signature.isHyperbolic_iff_three_le`: hyperbolicity in each range of `(h, r)`
  other than the triangle case, including `(0; 2, 2, 2, 2)` as the only non-hyperbolic signature
  with `h = 0` and `r = 4`.
* `TauCeti.Signature.mu_eq_neg_orbifoldEulerChar` and its consequences
  `TauCeti.Signature.isHyperbolic_iff_orbifoldEulerChar_neg`,
  `TauCeti.Signature.mu_eq_zero_iff_isEuclideanSignature`,
  `TauCeti.Signature.mu_neg_iff_isSphericalParameterSignature`: the triangle case.
* `TauCeti.Signature.mu_eq_zero_iff`: the Euclidean signatures, those with `μ(σ) = 0`, are
  `(1; ∅)`, `(0; 2, 2, 2, 2)`, `(0; 3, 3, 3)`, `(0; 2, 4, 4)` and `(0; 2, 3, 6)`.
* `TauCeti.sum_inv_eq_card_sub_two_iff`: its genus-zero case as a statement about a multiset of
  integers `nᵢ ≥ 2`, the angle-sum condition `∑ 1/nᵢ = k - 2` of a Euclidean `k`-gon with angles
  `π/nᵢ`, which holds only for the rectangles and the three Euclidean triangles.
* `TauCeti.Signature.two_le_genusOfOrder_iff`, `TauCeti.Signature.one_lt_genusOfOrder_iff`: the
  genus is at least `2` exactly when `2 ≤ n μ(σ)`, and for a positive order it exceeds `1`
  exactly when the signature is hyperbolic.
* `TauCeti.Signature.h_le_genusOfOrder`, `TauCeti.Signature.h_lt_genusOfOrder`: the quotient
  genus is at most the genus, and strictly smaller for a hyperbolic signature and a group order
  of at least `2`.
* `TauCeti.Signature.r_le_four_mul_genusOfOrder_sub_one_div_sub_add`,
  `TauCeti.Signature.r_le_two_mul_genusOfOrder_add_two_sub_four_mul_h`: the bounds on the number
  of branch points.
* `TauCeti.Signature.one_div_forty_two_le_mu`, `TauCeti.Signature.mu_eq_one_div_forty_two_iff`:
  a hyperbolic signature has `μ(σ) ≥ 1/42`, with equality only for `(0; 2, 3, 7)`. These are read
  off the orbifold deficit estimates `TauCeti.one_div_forty_two_le_hyperbolic_deficit` and
  `TauCeti.orbifold_deficit_eq_one_div_forty_two_iff`, through
  `TauCeti.Signature.mu_eq_sum_periods`.

## References

* T. Breuer, *Characters and Automorphism Groups of Compact Riemann Surfaces*, LMS Lecture Note
  Series 280, Cambridge University Press, 2000, Theorem 3.2 and §3.3.
* S. A. Broughton, *Classifying finite group actions on surfaces of low genus*, J. Pure Appl.
  Algebra 69 (1991), §§1–2.
-/

public section

namespace TauCeti

/-- A **signature** `(h; m₁, …, m_r)` of a finite group action on a compact surface, or of the
Fuchsian group uniformizing its quotient orbifold: the genus `h` of the quotient and the periods
`m₁ ≤ ⋯ ≤ m_r`, the orders of the stabilizers over the `r` branch points. Every period is at least
`2`, and `r = 0` (an unramified action) is allowed. -/
structure Signature where
  /-- The genus of the quotient surface. -/
  h : ℕ
  /-- The number of branch points. -/
  r : ℕ
  /-- The periods, the orders of the stabilizers over the branch points. -/
  m : Fin r → ℕ
  /-- Every period is at least `2`. -/
  two_le : ∀ j, 2 ≤ m j
  /-- The periods are listed in nondecreasing order. -/
  mono : Monotone m

namespace Signature

variable (σ : Signature)

/-! ### The list of periods -/

/-- The periods `[m₁, …, m_r]` of a signature as a list, for statements comparing signatures with
different numbers of branch points. -/
def periods : List ℕ := List.ofFn σ.m

theorem periods_def : σ.periods = List.ofFn σ.m := (rfl)

@[simp]
theorem length_periods : σ.periods.length = σ.r := by
  simp [periods_def]

@[simp]
theorem mem_periods {x : ℕ} : x ∈ σ.periods ↔ ∃ j, σ.m j = x := by
  simp [periods_def]

theorem two_le_of_mem_periods {x : ℕ} (hx : x ∈ σ.periods) : 2 ≤ x := by
  obtain ⟨j, rfl⟩ := σ.mem_periods.1 hx
  exact σ.two_le j

theorem sortedLE_periods : σ.periods.SortedLE := by
  simpa [periods_def] using σ.mono

/-- The periods, preceded by `2`, form a nondecreasing chain: every period is at least `2` and the
periods are sorted. For an explicit list of periods this unfolds to a chain of inequalities. -/
theorem isChain_two_cons_periods : (2 :: σ.periods).IsChain (· ≤ ·) :=
  List.sortedLE_iff_isChain.1
    (List.sortedLE_cons.2 ⟨fun _ => σ.two_le_of_mem_periods, σ.sortedLE_periods⟩)

/-- A signature is determined by its quotient genus and its list of periods. -/
@[ext]
theorem ext {σ τ : Signature} (hh : σ.h = τ.h) (hp : σ.periods = τ.periods) : σ = τ := by
  obtain ⟨h, r, m, _, _⟩ := σ
  obtain ⟨h', r', m', _, _⟩ := τ
  simp only [periods_def, List.ofFn_inj', Sigma.mk.injEq] at hh hp
  obtain ⟨rfl, hm⟩ := hp
  subst hh
  cases eq_of_heq hm
  rfl

/-! ### Signatures from a list of orders -/

/-- The signature with quotient genus `h` whose periods are the list `l` of orders, sorted into
nondecreasing order. Every entry must be at least `2`; this is a hypothesis rather than a filter,
so no entry is silently discarded or replaced. -/
def ofList (h : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, 2 ≤ x) : Signature where
  h := h
  r := (l.mergeSort (· ≤ ·)).length
  m := (l.mergeSort (· ≤ ·)).get
  two_le j := hl _ (List.mem_mergeSort.1 (List.get_mem _ j))
  mono := List.sortedLE_iff_monotone_get.1 List.sortedLE_mergeSort

variable {h : ℕ} {l : List ℕ} {hl : ∀ x ∈ l, 2 ≤ x}

@[simp]
theorem h_ofList : (ofList h l hl).h = h := (rfl)

@[simp]
theorem periods_ofList : (ofList h l hl).periods = l.mergeSort (· ≤ ·) := by
  rw [periods_def]
  exact List.ofFn_get _

/-- The periods of `ofList h l` are `l` itself when `l` is already sorted. -/
theorem periods_ofList_of_sortedLE (hs : l.SortedLE) : (ofList h l hl).periods = l := by
  rw [periods_ofList]
  exact List.Perm.eq_of_sortedLE List.sortedLE_mergeSort hs (List.mergeSort_perm l _)

/-- The periods of `ofList h l` are a sorted list `s` exactly when `l` is a permutation of `s`. -/
theorem periods_ofList_eq_iff {s : List ℕ} (hs : s.SortedLE) :
    (ofList h l hl).periods = s ↔ l.Perm s := by
  rw [periods_ofList]
  exact ⟨fun h => h ▸ (List.mergeSort_perm l _).symm, fun h =>
    List.Perm.eq_of_sortedLE List.sortedLE_mergeSort hs ((List.mergeSort_perm l _).trans h)⟩

@[simp]
theorem r_ofList : (ofList h l hl).r = l.length := by
  rw [← length_periods, periods_ofList, List.length_mergeSort]

/-- A signature is `ofList h l` exactly when its quotient genus is `h` and its periods are a
permutation of `l`. -/
theorem eq_ofList_iff : σ = ofList h l hl ↔ σ.h = h ∧ σ.periods.Perm l := by
  constructor
  · rintro rfl
    simpa using List.mergeSort_perm l _
  · rintro ⟨hh, hp⟩
    refine ext (by simpa using hh) ?_
    rw [periods_ofList]
    exact List.Perm.eq_of_sortedLE σ.sortedLE_periods List.sortedLE_mergeSort
      (hp.trans (List.mergeSort_perm l _).symm)

/-- Two signatures built by `ofList` are equal exactly when their quotient genera agree and their
lists of orders are permutations of each other. -/
theorem ofList_eq_ofList_iff {h' : ℕ} {l' : List ℕ} {hl' : ∀ x ∈ l', 2 ≤ x} :
    ofList h l hl = ofList h' l' hl' ↔ h = h' ∧ l.Perm l' := by
  rw [eq_ofList_iff, h_ofList, periods_ofList]
  exact and_congr_right fun _ => (List.mergeSort_perm l _).congr_left l'

@[simp]
theorem ofList_periods : ofList σ.h σ.periods (fun _ => σ.two_le_of_mem_periods) = σ :=
  ((eq_ofList_iff σ).2 ⟨rfl, List.Perm.refl _⟩).symm

/-! ### The Riemann–Hurwitz quantity -/

/-- The **Riemann–Hurwitz quantity** `μ(σ) = 2h - 2 + ∑_j (1 - 1/m_j)` of a signature. An action
of a group of order `n` with signature `σ` on a surface of genus `g` satisfies `2g - 2 = n μ(σ)`;
for a hyperbolic signature, `2π μ(σ)` is the hyperbolic area of the quotient orbifold. -/
def mu : ℚ := 2 * (σ.h : ℚ) - 2 + ∑ j, (1 - (σ.m j : ℚ)⁻¹)

theorem mu_def : σ.mu = 2 * (σ.h : ℚ) - 2 + ∑ j, (1 - (σ.m j : ℚ)⁻¹) := (rfl)

/-- The Riemann–Hurwitz quantity is the cuspless orbifold deficit `2h - 2 + ∑ (1 - 1/n)` of the
multiset of periods, the form in which `TauCeti.one_div_forty_two_le_hyperbolic_deficit` and the
other deficit estimates of `TauCeti.Algebra.Order.Field.OrbifoldDeficit` are stated. -/
theorem mu_eq_sum_periods :
    σ.mu = 2 * (σ.h : ℚ) - 2 + ((σ.periods : Multiset ℕ).map fun n : ℕ => 1 - 1 / (n : ℚ)).sum := by
  rw [mu_def, Multiset.map_coe, Multiset.sum_coe, periods_def, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_def, one_div]

/-- The Riemann–Hurwitz quantity of `ofList h l` does not depend on the order of `l`. -/
@[simp]
theorem mu_ofList :
    (ofList h l hl).mu = 2 * (h : ℚ) - 2 + (l.map fun x : ℕ => 1 - (x : ℚ)⁻¹).sum := by
  rw [mu_eq_sum_periods, h_ofList, periods_ofList,
    Multiset.coe_eq_coe.2 (List.mergeSort_perm l _)]
  simp

variable {σ} in
/-- The Riemann–Hurwitz quantity of a signature whose periods are the list `l`. -/
theorem mu_eq_of_periods_eq (hp : σ.periods = l) :
    σ.mu = 2 * (σ.h : ℚ) - 2 + (l.map fun x : ℕ => 1 - (x : ℚ)⁻¹).sum := by
  rw [mu_eq_sum_periods, hp, Multiset.map_coe, Multiset.sum_coe]
  simp only [one_div]

/-- No period is `1`. This is the hypothesis of the deficit lower bound
`TauCeti.card_div_two_le_sum_one_sub_one_div` and of the equality case
`TauCeti.orbifold_deficit_eq_one_div_forty_two_iff` of the `1/42` bound. -/
theorem one_notMem_periods : 1 ∉ (σ.periods : Multiset ℕ) := fun h1 => by
  have := σ.two_le_of_mem_periods (Multiset.mem_coe.1 h1)
  omega

/-- Each period contributes at least `1/2` to the Riemann–Hurwitz quantity. -/
theorem le_mu : 2 * (σ.h : ℚ) - 2 + σ.r / 2 ≤ σ.mu := by
  have := card_div_two_le_sum_one_sub_one_div (K := ℚ) σ.one_notMem_periods
  rw [Multiset.coe_card, length_periods] at this
  rw [mu_eq_sum_periods]
  linarith

/-- Each period contributes at most `1` to the Riemann–Hurwitz quantity. -/
theorem mu_le : σ.mu ≤ 2 * (σ.h : ℚ) - 2 + σ.r := by
  have := Multiset.sum_one_sub_one_div_le_card (K := ℚ) (σ.periods : Multiset ℕ)
  rw [Multiset.coe_card, length_periods] at this
  rw [mu_eq_sum_periods]
  linarith

/-- The Riemann–Hurwitz quantity is at least `-2`, the value attained by the signature `(0; ∅)`
of the sphere. -/
theorem neg_two_le_mu : -2 ≤ σ.mu := by
  have := σ.le_mu
  have : (0 : ℚ) ≤ σ.h := by positivity
  have : (0 : ℚ) ≤ σ.r := by positivity
  linarith

/-! ### Hyperbolic signatures -/

/-- A signature is **hyperbolic** when its Riemann–Hurwitz quantity is positive. These are the
signatures of actions on surfaces of genus at least `2`, and of cocompact Fuchsian groups; the
spherical and Euclidean signatures, with `μ(σ) ≤ 0`, are excluded rather than assigned genus `0`
or `1`. -/
def IsHyperbolic : Prop := 0 < σ.mu

theorem isHyperbolic_iff : σ.IsHyperbolic ↔ 0 < σ.mu := Iff.rfl

instance : DecidablePred IsHyperbolic := fun σ =>
  decidable_of_iff _ σ.isHyperbolic_iff.symm

variable {σ}

/-- A signature with quotient genus at least `2` is hyperbolic. -/
theorem isHyperbolic_of_two_le_h (hh : 2 ≤ σ.h) : σ.IsHyperbolic := by
  have := σ.le_mu
  have : (2 : ℚ) ≤ σ.h := by exact_mod_cast hh
  have : (0 : ℚ) ≤ σ.r := by positivity
  rw [isHyperbolic_iff]
  linarith

/-- A signature with quotient genus `1` is hyperbolic exactly when it has a branch point. -/
theorem isHyperbolic_iff_r_pos (hh : σ.h = 1) : σ.IsHyperbolic ↔ 0 < σ.r := by
  have hle := σ.le_mu
  have hge := σ.mu_le
  rw [hh, Nat.cast_one] at hle hge
  rw [isHyperbolic_iff]
  constructor
  · intro hμ
    by_contra hr
    have : (σ.r : ℚ) = 0 := by exact_mod_cast Nat.eq_zero_of_not_pos hr
    linarith
  · intro hr
    have : (1 : ℚ) ≤ σ.r := by exact_mod_cast hr
    linarith

/-- A signature with at least five branch points is hyperbolic, whatever its quotient genus. -/
theorem isHyperbolic_of_five_le_r (hr : 5 ≤ σ.r) : σ.IsHyperbolic := by
  have := σ.le_mu
  have : (5 : ℚ) ≤ σ.r := by exact_mod_cast hr
  have : (0 : ℚ) ≤ σ.h := by positivity
  rw [isHyperbolic_iff]
  linarith

/-- A signature with quotient genus `0` and at most two branch points is not hyperbolic. -/
theorem not_isHyperbolic_of_r_le_two (hh : σ.h = 0) (hr : σ.r ≤ 2) : ¬σ.IsHyperbolic := by
  have hge := σ.mu_le
  rw [hh, Nat.cast_zero] at hge
  have : (σ.r : ℚ) ≤ 2 := by exact_mod_cast hr
  rw [isHyperbolic_iff, not_lt]
  linarith

/-- A signature `(0; a, b, c, d)` with four branch points is hyperbolic exactly when its largest
period is at least `3`: the only non-hyperbolic one is the Euclidean signature `(0; 2, 2, 2, 2)`. -/
theorem isHyperbolic_iff_three_le {a b c d : ℕ} (hh : σ.h = 0)
    (hp : σ.periods = [a, b, c, d]) : σ.IsHyperbolic ↔ 3 ≤ d := by
  have hs := hp ▸ σ.isChain_two_cons_periods
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hs
  rw [isHyperbolic_iff, mu_eq_of_periods_eq hp, hh]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, CharP.cast_eq_zero]
  have inv_le : ∀ x : ℕ, 2 ≤ x → (x : ℚ)⁻¹ ≤ 2⁻¹ := fun x hx =>
    inv_anti₀ (by norm_num) (by exact_mod_cast hx)
  constructor
  · intro hμ
    by_contra hd
    obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 2 ∧ b = 2 ∧ c = 2 ∧ d = 2 := by omega
    norm_num at hμ
  · intro hd
    have : (d : ℚ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hd)
    have := inv_le a hs.1
    have := inv_le b (hs.1.trans hs.2.1)
    have := inv_le c (hs.1.trans (hs.2.1.trans hs.2.2.1))
    linarith

/-- The Riemann–Hurwitz quantity of a hyperbolic signature is at least `1/42`. Through
`2g - 2 = n μ(σ)`, this is the numerical input to Hurwitz's bound `n ≤ 84 (g - 1)` on the order of a
group acting on a surface of genus `g ≥ 2`. -/
theorem one_div_forty_two_le_mu (hσ : σ.IsHyperbolic) : 1 / 42 ≤ σ.mu := by
  rw [isHyperbolic_iff, mu_eq_sum_periods] at hσ
  rw [mu_eq_sum_periods]
  exact one_div_forty_two_le_hyperbolic_deficit hσ

/-- The bound `1/42` is attained only by the signature `(0; 2, 3, 7)`. -/
theorem mu_eq_one_div_forty_two_iff : σ.mu = 1 / 42 ↔ σ.h = 0 ∧ σ.periods = [2, 3, 7] := by
  have key := orbifold_deficit_eq_one_div_forty_two_iff (K := ℚ) (g := σ.h) (c := 0)
    σ.one_notMem_periods
  rw [Nat.cast_zero, add_zero] at key
  -- The multiset literal `{2, 3, 7}` is built by `insert`, which is `cons` on the quotient.
  have e : ({2, 3, 7} : Multiset ℕ) = ↑[2, 3, 7] := rfl
  rw [mu_eq_sum_periods, key, eq_self_iff_true, true_and, e, Multiset.coe_eq_coe]
  refine and_congr_right fun _ => ⟨fun hp => ?_, fun hp => by rw [hp]⟩
  exact hp.eq_of_sortedLE σ.sortedLE_periods (by simp [List.sortedLE_cons, List.sortedLE_nil])

/-! ### The triangle case -/

/-- A signature with periods `[a, b, c]` has three branch points. -/
theorem r_eq_three_of_periods_eq {a b c : ℕ} (hp : σ.periods = [a, b, c]) : σ.r = 3 := by
  rw [← length_periods, hp, List.length_cons, List.length_cons, List.length_singleton]

/-- The periods of a signature with periods `[a, b, c]`, read at its three branch points
`Fin.cast _ j` for `j : Fin 3`. -/
theorem m_cast_eq_of_periods_eq {a b c : ℕ} (hp : σ.periods = [a, b, c]) (j : Fin 3) :
    σ.m (Fin.cast (r_eq_three_of_periods_eq hp).symm j) = ![a, b, c] j := by
  have h := hp
  rw [periods_def, List.ofFn_congr (r_eq_three_of_periods_eq hp)] at h
  simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true] at h
  obtain ⟨h₀, h₁, h₂⟩ := h
  match j with
  | 0 => exact h₀
  | 1 => exact h₁
  | 2 => exact h₂

/-- For a signature `(0; a, b, c)` with three branch points, the Riemann–Hurwitz quantity is minus
the orbifold Euler characteristic `1/a + 1/b + 1/c - 1` of the triangle signature `(a, b, c)`. -/
theorem mu_eq_neg_orbifoldEulerChar {a b c : ℕ} (hh : σ.h = 0) (hp : σ.periods = [a, b, c]) :
    σ.mu = -orbifoldEulerChar a b c := by
  rw [mu_eq_of_periods_eq hp, hh, orbifoldEulerChar_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, CharP.cast_eq_zero]
  ring

/-- A signature `(0; a, b, c)` is hyperbolic exactly when the triangle signature `(a, b, c)` has
negative orbifold Euler characteristic. -/
theorem isHyperbolic_iff_orbifoldEulerChar_neg {a b c : ℕ} (hh : σ.h = 0)
    (hp : σ.periods = [a, b, c]) : σ.IsHyperbolic ↔ orbifoldEulerChar a b c < 0 := by
  rw [isHyperbolic_iff, mu_eq_neg_orbifoldEulerChar hh hp, neg_pos]

/-- The periods `a ≤ b ≤ c` of a signature `(0; a, b, c)` are a sorted positive triple. -/
private theorem one_le_le_le_of_periods_eq_three {a b c : ℕ} (hp : σ.periods = [a, b, c]) :
    1 ≤ a ∧ a ≤ b ∧ b ≤ c := by
  have hs := hp ▸ σ.isChain_two_cons_periods
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hs
  omega

/-- A signature `(0; a, b, c)` has `μ = 0` exactly when `(a, b, c)` is one of the Euclidean
triangle signatures `(3, 3, 3)`, `(2, 4, 4)` and `(2, 3, 6)`. -/
theorem mu_eq_zero_iff_isEuclideanSignature {a b c : ℕ} (hh : σ.h = 0)
    (hp : σ.periods = [a, b, c]) : σ.mu = 0 ↔ IsEuclideanSignature a b c := by
  obtain ⟨h₁, h₂, h₃⟩ := one_le_le_le_of_periods_eq_three hp
  rw [isEuclideanSignature_iff h₁ h₂ h₃, mu_eq_neg_orbifoldEulerChar hh hp, neg_eq_zero]

/-- A signature `(0; a, b, c)` has `μ < 0` exactly when `(a, b, c)` is a spherical triangle
signature, the parameters of a finite triangle group. -/
theorem mu_neg_iff_isSphericalParameterSignature {a b c : ℕ} (hh : σ.h = 0)
    (hp : σ.periods = [a, b, c]) : σ.mu < 0 ↔ IsSphericalParameterSignature a b c := by
  obtain ⟨h₁, h₂, h₃⟩ := one_le_le_le_of_periods_eq_three hp
  rw [isSphericalParameterSignature_iff h₁ h₂ h₃, mu_eq_neg_orbifoldEulerChar hh hp, neg_lt_zero]

/-! ### Euclidean signatures -/

/-- In quotient genus `0`, the Euclidean signatures are `(0; 2, 2, 2, 2)` and the three Euclidean
triangle signatures. Fewer than three periods give `μ < 0`, more than four give `μ > 0`, three
periods are the triangle case `TauCeti.Signature.mu_eq_zero_iff_isEuclideanSignature` and four are
the case `TauCeti.Signature.isHyperbolic_iff_three_le`. -/
private theorem mu_eq_zero_iff_of_h_eq_zero (hh : σ.h = 0) :
    σ.mu = 0 ↔ σ.periods = [2, 2, 2, 2] ∨ σ.periods = [3, 3, 3] ∨ σ.periods = [2, 4, 4] ∨
      σ.periods = [2, 3, 6] := by
  have hs := σ.isChain_two_cons_periods
  rcases hp : σ.periods with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩
  · refine iff_of_false ?_ (by simp)
    rw [mu_eq_of_periods_eq hp, hh]
    norm_num
  · refine iff_of_false ?_ (by simp)
    rw [mu_eq_of_periods_eq hp, hh]
    have : (0 : ℚ) ≤ (a : ℚ)⁻¹ := by positivity
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, CharP.cast_eq_zero]
    linarith
  · refine iff_of_false ?_ (by simp)
    rw [hp] at hs
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hs
    rw [mu_eq_of_periods_eq hp, hh]
    have : (0 : ℚ) < (a : ℚ)⁻¹ := inv_pos.2 (by exact_mod_cast (by omega : 0 < a))
    have : (0 : ℚ) < (b : ℚ)⁻¹ := inv_pos.2 (by exact_mod_cast (by omega : 0 < b))
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, CharP.cast_eq_zero]
    linarith
  · rw [mu_eq_zero_iff_isEuclideanSignature hh hp, isEuclideanSignature_rows_iff]
    simp
  · rw [hp] at hs
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hs
    have hhyp := isHyperbolic_iff_three_le hh hp
    rw [isHyperbolic_iff] at hhyp
    simp only [List.cons.injEq, reduceCtorEq, and_false, and_true, or_false]
    constructor
    · intro hμ
      have : ¬3 ≤ d := fun hd => (hhyp.2 hd).ne' hμ
      omega
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      rw [mu_eq_of_periods_eq hp, hh]
      norm_num
  · have hr : 5 ≤ σ.r := by
      rw [← length_periods, hp]
      simp
    exact iff_of_false (isHyperbolic_of_five_le_r hr).ne' (by simp)

/-- **The Euclidean signatures.** The Riemann–Hurwitz quantity `μ(σ)` vanishes exactly for the
signature `(1; ∅)` of an unramified quotient torus and the four signatures `(0; 2, 2, 2, 2)`,
`(0; 3, 3, 3)`, `(0; 2, 4, 4)` and `(0; 2, 3, 6)`. These four are the signatures of the
orientation-preserving halves of the groups generated by the reflections in the sides of a
rectangle and of the three Euclidean triangles with angles `π/a`, `π/b`, `π/c`. -/
theorem mu_eq_zero_iff :
    σ.mu = 0 ↔ σ.h = 1 ∧ σ.periods = [] ∨
      σ.h = 0 ∧ (σ.periods = [2, 2, 2, 2] ∨ σ.periods = [3, 3, 3] ∨ σ.periods = [2, 4, 4] ∨
        σ.periods = [2, 3, 6]) := by
  rcases (by omega : σ.h = 0 ∨ σ.h = 1 ∨ 2 ≤ σ.h) with hh | hh | hh
  · simp only [hh, zero_ne_one, false_and, true_and, false_or]
    exact mu_eq_zero_iff_of_h_eq_zero hh
  · simp only [hh, true_and, one_ne_zero, false_and, or_false]
    refine ⟨fun hμ => ?_, fun hp => by simp [mu_eq_of_periods_eq hp, hh]⟩
    have hr : ¬0 < σ.r := fun hr => ((isHyperbolic_iff_r_pos hh).2 hr).ne' hμ
    rw [← List.length_eq_zero_iff, length_periods]
    omega
  · exact iff_of_false (isHyperbolic_of_two_le_h hh).ne' (by rintro (⟨h1, -⟩ | ⟨h0, -⟩) <;> omega)

/-! ### The genus of an action -/

variable (σ)

/-- The **genus** `1 + n μ(σ) / 2` of a surface carrying an action of a group of order `n` with
signature `σ`, as a rational number: the solution `g` of the Riemann–Hurwitz equation
`2g - 2 = n μ(σ)`. That it is a natural number when the action exists, and at least `2` when
`σ.IsHyperbolic`, is a theorem about the action, not part of this definition. -/
def genusOfOrder (n : ℕ) : ℚ := 1 + n * σ.mu / 2

theorem genusOfOrder_def (n : ℕ) : σ.genusOfOrder n = 1 + n * σ.mu / 2 := (rfl)

/-- The Riemann–Hurwitz equation `2g - 2 = n μ(σ)` for the genus `g = genusOfOrder σ n`. -/
theorem two_mul_genusOfOrder_sub_two (n : ℕ) : 2 * σ.genusOfOrder n - 2 = n * σ.mu := by
  rw [genusOfOrder_def]
  ring

@[simp]
theorem genusOfOrder_zero : σ.genusOfOrder 0 = 1 := by
  simp [genusOfOrder_def]

/-- The rational genus `genusOfOrder σ n` is at least `2` exactly when `2 ≤ n μ(σ)`. -/
theorem two_le_genusOfOrder_iff (n : ℕ) : 2 ≤ σ.genusOfOrder n ↔ 2 ≤ n * σ.mu := by
  rw [genusOfOrder_def]
  constructor <;> intro h <;> linarith

/-- For a positive group order `n`, the genus exceeds `1` exactly when the signature is
hyperbolic. -/
theorem one_lt_genusOfOrder_iff {n : ℕ} (hn : 0 < n) :
    1 < σ.genusOfOrder n ↔ σ.IsHyperbolic := by
  have hn : (0 : ℚ) < n := by exact_mod_cast hn
  rw [genusOfOrder_def, isHyperbolic_iff, lt_add_iff_pos_right, div_pos_iff_of_pos_right two_pos,
    mul_pos_iff_of_pos_left hn]

variable {σ}

/-- The quotient genus is at most the genus: for a positive group order `n` and `μ(σ) ≥ 0`,
`h ≤ 1 + n μ(σ)/2`, since `μ(σ) ≥ 2h - 2`. -/
theorem h_le_genusOfOrder {n : ℕ} (hμ : 0 ≤ σ.mu) (hn : 0 < n) :
    (σ.h : ℚ) ≤ σ.genusOfOrder n := by
  have hn : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have := mul_nonneg (sub_nonneg.2 hn) hμ
  have := σ.le_mu
  have : (0 : ℚ) ≤ σ.r := Nat.cast_nonneg _
  rw [genusOfOrder_def]
  linarith

/-- For a hyperbolic signature and a group order `n ≥ 2`, the quotient genus is strictly smaller
than the genus: `h < 1 + n μ(σ)/2`. -/
theorem h_lt_genusOfOrder {n : ℕ} (hσ : σ.IsHyperbolic) (hn : 1 < n) :
    (σ.h : ℚ) < σ.genusOfOrder n := by
  have hn0 : 0 < n := by omega
  have hgt : (1 : ℚ) < σ.genusOfOrder n := (σ.one_lt_genusOfOrder_iff hn0).2 hσ
  have hrh := σ.two_mul_genusOfOrder_sub_two n
  have hle := σ.le_mu
  have hr : (0 : ℚ) ≤ (σ.r : ℚ) / 2 := by positivity
  have hle' : 2 * (σ.h : ℚ) - 2 ≤ σ.mu := by linarith
  have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
  -- `2g - 2 = n μ(σ)` and `2h - 2 ≤ μ(σ)`, with `g > 1` and `n ≥ 2`, give `h < g`.
  nlinarith [hrh, hle', hnq, hgt]

/-- The number of branch points of an action of a group of order `n > 0` in genus `g` satisfies
`r ≤ 4 (g - 1)/n - 4h + 4`: each period contributes at least `1/2` to `μ(σ) = 2 (g - 1)/n`. -/
theorem r_le_four_mul_genusOfOrder_sub_one_div_sub_add {n : ℕ} (hn : 0 < n) :
    (σ.r : ℚ) ≤ 4 * (σ.genusOfOrder n - 1) / n - 4 * σ.h + 4 := by
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have h : 4 * (σ.genusOfOrder n - 1) / n = 2 * σ.mu := by
    rw [div_eq_iff hn]
    linarith [σ.two_mul_genusOfOrder_sub_two n]
  have := σ.le_mu
  rw [h]
  linarith

/-- For a group of order `n ≥ 2` and `μ(σ) ≥ 0`, the number of branch points satisfies
`r ≤ 2g + 2 - 4h`. -/
theorem r_le_two_mul_genusOfOrder_add_two_sub_four_mul_h {n : ℕ} (hμ : 0 ≤ σ.mu) (hn : 2 ≤ n) :
    (σ.r : ℚ) ≤ 2 * σ.genusOfOrder n + 2 - 4 * σ.h := by
  have hn : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have := mul_nonneg (sub_nonneg.2 hn) hμ
  have := σ.le_mu
  rw [genusOfOrder_def]
  linarith

/-! ### Examples -/

/-- `(2; ∅)`: an unramified signature of quotient genus `2`, with `μ = 2`; the empty sum of
periods contributes `0`. -/
example : (ofList 2 [] (by simp)).mu = 2 := by
  simp only [mu_ofList, List.map_nil, List.sum_nil]
  norm_num

/-- `(0; 2, 3, 6)` is Euclidean: `μ = 0`, so every rational genus is `1`. -/
example (n : ℕ) : (ofList 0 [2, 3, 6] (by simp)).genusOfOrder n = 1 := by
  simp only [genusOfOrder_def, mu_ofList]
  norm_num

/-- `(0; 2, 3, 7)` is hyperbolic with `μ = 1/42`, and an action of a group of order `168` with this
signature lives on a surface of genus `3`. -/
example : (ofList 0 [2, 3, 7] (by simp)).mu = 1 / 42 ∧
    (ofList 0 [2, 3, 7] (by simp)).genusOfOrder 168 = 3 := by
  simp only [genusOfOrder_def, mu_ofList]
  norm_num

/-- Sorting the orders `(7, 2, 3)` gives the signature `(0; 2, 3, 7)`. -/
example : ofList 0 [7, 2, 3] (by simp) = ofList 0 [2, 3, 7] (by simp) := by
  rw [ofList_eq_ofList_iff]
  decide

end Signature

/-- **The Euclidean polygons with angles `π/nᵢ`.** For a multiset `e` of integers `nᵢ ≥ 2`, the
reciprocals sum to `card e - 2` exactly when `e` is `{2, 2, 2, 2}`, `{3, 3, 3}`, `{2, 4, 4}` or
`{2, 3, 6}`. Since the angles of a Euclidean `k`-gon sum to `(k - 2)π`, the polygons whose angles
are all of the form `π/nᵢ` are the rectangles and the triangles with angles `(π/3, π/3, π/3)`,
`(π/2, π/4, π/4)` and `(π/2, π/3, π/6)`. The condition says that the signature `(0; e)` has
Riemann–Hurwitz quantity `0`, so this is `TauCeti.Signature.mu_eq_zero_iff` in quotient
genus `0`. -/
theorem sum_inv_eq_card_sub_two_iff {K : Type*} [DivisionRing K] [CharZero K] {e : Multiset ℕ}
    (he : ∀ n ∈ e, 2 ≤ n) :
    (e.map fun n : ℕ => (n : K)⁻¹).sum = e.card - 2 ↔
      e = {2, 2, 2, 2} ∨ e = {3, 3, 3} ∨ e = {2, 4, 4} ∨ e = {2, 3, 6} := by
  obtain ⟨l, rfl⟩ : ∃ l : List ℕ, (l : Multiset ℕ) = e := Quotient.exists_rep e
  have hl : ∀ x ∈ l, 2 ≤ x := fun x hx => he x (Multiset.mem_coe.2 hx)
  have hsub : (l.map fun x : ℕ => 1 - (x : ℚ)⁻¹).sum =
      l.length - (l.map fun x : ℕ => (x : ℚ)⁻¹).sum := by
    simpa [Multiset.map_const', Multiset.sum_replicate] using
      Multiset.sum_map_sub (m := (l : Multiset ℕ)) (f := fun _ => (1 : ℚ))
        (g := fun x : ℕ => (x : ℚ)⁻¹)
  have hcast : (((l.map fun x : ℕ => (x : ℚ)⁻¹).sum : ℚ) : K) =
      (l.map fun x : ℕ => (x : K)⁻¹).sum := by
    rw [Rat.cast_list_sum, List.map_map]
    simp [Function.comp_def]
  have key := (Signature.ofList 0 l hl).mu_eq_zero_iff
  rw [Signature.mu_ofList, Signature.h_ofList, hsub] at key
  have hP (s : List ℕ) (hs : s.SortedLE) :=
    Signature.periods_ofList_eq_iff (h := 0) (hl := hl) hs
  simp only [zero_ne_one, false_and, true_and, false_or, hP [2, 2, 2, 2] (by decide),
    hP [3, 3, 3] (by decide), hP [2, 4, 4] (by decide), hP [2, 3, 6] (by decide)] at key
  rw [Multiset.map_coe, Multiset.sum_coe, Multiset.coe_card, ← hcast]
  simp only [Multiset.insert_eq_cons, ← Multiset.coe_singleton, Multiset.cons_coe,
    Multiset.coe_eq_coe]
  rw [← key]
  constructor
  · intro h
    have : (l.map fun x : ℕ => (x : ℚ)⁻¹).sum = l.length - 2 := by exact_mod_cast h
    push_cast
    linarith
  · intro h
    have : (l.map fun x : ℕ => (x : ℚ)⁻¹).sum = l.length - 2 := by push_cast at h; linarith
    exact_mod_cast this

end TauCeti
