/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Order.Filter.AtTopBot.Defs
public import TauCeti.Algebra.MonoidAlgebra.Grading
public import TauCeti.Algebra.MvPolynomial.Laurent.Basic
public import TauCeti.Data.Finsupp.Weight.Min
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import TauCeti.Data.Finsupp.Weight

/-!
# Initial forms of Laurent polynomials

An integer weight vector `ν : K → ℤ` gives each exponent `α : K →₀ ℤ` of the Laurent ring
`TauCeti.LaurentRing R K` the weight `⟨ν, α⟩ = ∑ᵢ νᵢ αᵢ`, which is `Finsupp.weight ν α`. The
**initial form** `TauCeti.LaurentRing.initialForm ν f` of a Laurent polynomial `f` keeps the terms
of `f` of least weight. It is the least homogeneous component of `f` for the grading of the Laurent
ring by `ν`-weight (`AddMonoidAlgebra.gradeBy R (Finsupp.weight ν)`), and is defined as such through
`TauCeti.GradedAlgebra.minHomogPart`; for `ν = 0` it is `f`, and it is `0` only for `f = 0`.
Replacing `ν` by `-ν` gives the terms of greatest weight instead.

Initial forms are the face systems of Bernstein's theorem: the zeros of a system of Laurent
polynomials that escape to infinity along a curve in the torus are detected by a common zero of
the initial forms for the weight of that curve, and Bernstein's non-degeneracy condition asks that
for no nonzero weight the initial forms have a common zero on the torus. Over a coefficient ring
without zero divisors the initial form of a product is the product of the initial forms
(`TauCeti.LaurentRing.initialForm_mul`), which is how non-degeneracy passes to products.

An initial form of an initial form is an initial form: for every large `N`, the terms of least
`μ`-weight among the terms of least `ν`-weight of `f` are the terms of least weight for
`N • ν + μ` (`TauCeti.LaurentRing.eventually_initialForm_nsmul_add_eq`). For finitely many Laurent
polynomials and `μ ≠ 0` one weight serves for all of them, and it can be taken nonzero
(`TauCeti.LaurentRing.exists_ne_zero_forall_initialForm_eq`). This is how conditions on all
initial systems of a system pass to its initial systems.

## Main definitions

* `TauCeti.LaurentRing.initialForm ν f`: the terms of `f` of least `ν`-weight.

## Main results

* `TauCeti.LaurentRing.mem_support_initialForm_iff`: the exponents of the initial form are the
  exponents of `f` of least weight, that is, of weight `TauCeti.minWeight ν f.coeff.support`
  (`TauCeti.LaurentRing.mem_support_initialForm_iff_weight_eq_minWeight`).
* `TauCeti.LaurentRing.coeff_initialForm`: the coefficients of the initial form.
* `TauCeti.LaurentRing.initialForm_eq_zero_iff`: the initial form vanishes only for `f = 0`.
* `TauCeti.LaurentRing.initialForm_eq_single_of_forall_lt`: if a single exponent of `f` has least
  weight, the initial form is the monomial of `f` at that exponent, so it vanishes at no point of
  the torus (`TauCeti.LaurentRing.aeval_initialForm_ne_zero_of_forall_lt`).
* `TauCeti.LaurentRing.initialForm_zsmul_left`: a positive multiple of a weight has the same initial
  forms.
* `TauCeti.LaurentRing.eventually_initialForm_nsmul_add_eq`: the initial form for `μ` of the
  initial form for `ν` is the initial form for `N • ν + μ`, for all large `N`.
* `TauCeti.LaurentRing.exists_ne_zero_forall_initialForm_eq`: for finitely many Laurent polynomials
  and `μ ≠ 0`, one nonzero weight gives the initial forms for `μ` of their initial forms for `ν`.
* `TauCeti.LaurentRing.initialForm_mul`: over a semiring without zero divisors, the initial form of
  a product is the product of the initial forms.

## References

* D. N. Bernstein, *The number of roots of a system of equations*, Funct. Anal. Appl. 9 (1975),
  §3, for the initial (face) systems of a system of Laurent polynomials.
* P. Mondal, *How many zeroes? Counting the number of solutions of systems of polynomials via
  geometry at infinity*, CMS/CAIMS Books in Mathematics 2, Springer, 2021 (arXiv:1806.05346),
  §2.4, for initial forms for weighted orders, and Claim 3.21.1 (arXiv version 5, Claim VII.27.1),
  for initial forms of initial forms.
-/

public section

open AddMonoidAlgebra TauCeti.GradedAlgebra

namespace TauCeti.LaurentRing

variable {R K : Type*} [CommSemiring R]

/-- The **initial form** of a Laurent polynomial `f` for the integer weight vector `ν : K → ℤ`:
the sum of the terms of `f` whose exponent `α` has least weight `⟨ν, α⟩ = Finsupp.weight ν α`. It
is the homogeneous component of least degree of `f` for the grading of the Laurent ring by
`ν`-weight. -/
noncomputable def initialForm (ν : K → ℤ) (f : LaurentRing R K) : LaurentRing R K :=
  minHomogPart (gradeBy R (Finsupp.weight ν)) f

theorem initialForm_def (ν : K → ℤ) (f : LaurentRing R K) :
    initialForm ν f = minHomogPart (gradeBy R (Finsupp.weight ν)) f :=
  (rfl)

variable {ν : K → ℤ} {f g : LaurentRing R K} {α : K →₀ ℤ}

/-- The coefficient of the initial form at an exponent `α` is the coefficient of `f` if no exponent
of `f` has smaller weight than `α`, and `0` otherwise. -/
theorem coeff_initialForm [Decidable (∀ β ∈ f.coeff.support,
      Finsupp.weight ν α ≤ Finsupp.weight ν β)] :
    (initialForm ν f).coeff α =
      if ∀ β ∈ f.coeff.support, Finsupp.weight ν α ≤ Finsupp.weight ν β then f.coeff α
      else 0 := by
  rw [initialForm, minHomogPart_def, coeff_decompose_gradeBy]
  by_cases hα : α ∈ f.coeff.support
  · exact if_congr (eq_minDeg_gradeBy_iff_forall_le _ hα) rfl rfl
  · rw [Finsupp.notMem_support_iff.1 hα]
    simp

/-- The coefficients of the initial form at the exponents of least weight are those of `f`. -/
@[simp]
theorem coeff_initialForm_of_forall_le
    (h : ∀ β ∈ f.coeff.support, Finsupp.weight ν α ≤ Finsupp.weight ν β) :
    (initialForm ν f).coeff α = f.coeff α := by
  classical
  rw [coeff_initialForm]
  split_ifs with h'
  · rfl
  · exact absurd h h'

/-- The coefficient of the initial form at an exponent of larger weight than some exponent of `f`
is `0`. -/
theorem coeff_initialForm_eq_zero_of_lt {β : K →₀ ℤ} (hβ : β ∈ f.coeff.support)
    (h : Finsupp.weight ν β < Finsupp.weight ν α) : (initialForm ν f).coeff α = 0 := by
  classical
  rw [coeff_initialForm]
  split_ifs with h'
  · exact absurd (h' β hβ) h.not_ge
  · rfl

/-- The exponents of the initial form are the exponents of `f` of least weight. -/
theorem mem_support_initialForm_iff :
    α ∈ (initialForm ν f).coeff.support ↔
      α ∈ f.coeff.support ∧ ∀ β ∈ f.coeff.support, Finsupp.weight ν α ≤ Finsupp.weight ν β := by
  by_cases h : ∀ β ∈ f.coeff.support, Finsupp.weight ν α ≤ Finsupp.weight ν β
  · rw [Finsupp.mem_support_iff, coeff_initialForm_of_forall_le h, ← Finsupp.mem_support_iff]
    exact (and_iff_left h).symm
  · refine iff_of_false ?_ fun h' ↦ h h'.2
    push Not at h
    obtain ⟨β, hβ, hlt⟩ := h
    rw [Finsupp.mem_support_iff, not_not]
    exact coeff_initialForm_eq_zero_of_lt hβ hlt

/-- The exponents of the initial form are the exponents whose weight is the least weight
`TauCeti.minWeight` of the support. -/
theorem mem_support_initialForm_iff_weight_eq_minWeight :
    α ∈ (initialForm ν f).coeff.support ↔
      α ∈ f.coeff.support ∧ Finsupp.weight ν α = minWeight ν f.coeff.support := by
  rw [mem_support_initialForm_iff]
  refine and_congr_right fun hα ↦ ?_
  rw [← Finset.Nonempty.le_minWeight_iff ⟨α, hα⟩]
  exact (minWeight_le hα).ge_iff_eq'

theorem support_initialForm_subset : (initialForm ν f).coeff.support ⊆ f.coeff.support :=
  fun _ h ↦ (mem_support_initialForm_iff.1 h).1

/-- All exponents of the initial form have the same weight. -/
theorem weight_eq_of_mem_support_initialForm {β : K →₀ ℤ}
    (hα : α ∈ (initialForm ν f).coeff.support) (hβ : β ∈ (initialForm ν f).coeff.support) :
    Finsupp.weight ν α = Finsupp.weight ν β := by
  rw [mem_support_initialForm_iff] at hα hβ
  exact le_antisymm (hα.2 β hβ.1) (hβ.2 α hα.1)

/-- If a single exponent `α` of `f` has strictly smaller weight than all the others, the initial
form of `f` is the monomial of `f` at `α`. -/
theorem initialForm_eq_single_of_forall_lt (hα : α ∈ f.coeff.support)
    (h : ∀ β ∈ f.coeff.support, β ≠ α → Finsupp.weight ν α < Finsupp.weight ν β) :
    initialForm ν f = single α (f.coeff α) := by
  ext β
  rw [coeff_single]
  by_cases hβα : β = α
  · subst hβα
    rw [Finsupp.single_eq_same, coeff_initialForm_of_forall_le fun γ hγ ↦ ?_]
    rcases eq_or_ne γ β with rfl | hγβ
    · exact le_rfl
    · exact (h γ hγ hγβ).le
  · rw [Finsupp.single_eq_of_ne hβα]
    by_cases hβ : β ∈ f.coeff.support
    · exact coeff_initialForm_eq_zero_of_lt hα (h β hβ hβα)
    · exact Finsupp.notMem_support_iff.1 fun h' ↦ hβ (support_initialForm_subset h')

/-- If a single exponent of `f` has strictly smaller weight than all the others, the initial form
of `f` is a monomial with nonzero coefficient, so it vanishes at no point of the torus. -/
theorem aeval_initialForm_ne_zero_of_forall_lt (hα : α ∈ f.coeff.support)
    (h : ∀ β ∈ f.coeff.support, β ≠ α → Finsupp.weight ν α < Finsupp.weight ν β) (x : K → Rˣ) :
    aeval x (initialForm ν f) ≠ 0 := by
  rw [initialForm_eq_single_of_forall_lt hα h, Ne, aeval_single_eq_zero_iff,
    Algebra.algebraMap_self, RingHom.id_apply]
  exact Finsupp.mem_support_iff.1 hα

@[simp]
theorem initialForm_zero : initialForm ν (0 : LaurentRing R K) = 0 :=
  minHomogPart_zero _

@[simp]
theorem initialForm_eq_zero_iff : initialForm ν f = 0 ↔ f = 0 :=
  minHomogPart_eq_zero _

theorem initialForm_ne_zero (hf : f ≠ 0) : initialForm ν f ≠ 0 :=
  minHomogPart_ne_zero _ hf

/-- For the zero weight every exponent has least weight, so the initial form is `f` itself. -/
@[simp]
theorem initialForm_zero_left (f : LaurentRing R K) : initialForm (0 : K → ℤ) f = f := by
  ext α
  rw [coeff_initialForm_of_forall_le fun β _ ↦ by simp [Finsupp.weight_apply]]

/-- The initial form of a Laurent polynomial all of whose exponents have the same weight is the
polynomial itself. -/
theorem initialForm_eq_self_of_forall_weight_eq {d : ℤ}
    (h : ∀ β ∈ f.coeff.support, Finsupp.weight ν β = d) : initialForm ν f = f :=
  minHomogPart_of_mem _ ((mem_gradeBy_iff ..).2 fun β hβ ↦ h β (Finset.mem_coe.1 hβ))

@[simp]
theorem initialForm_single (m : K →₀ ℤ) (r : R) :
    initialForm ν (single m r : LaurentRing R K) = single m r :=
  minHomogPart_of_mem _ (single_mem_gradeBy _ m r)

@[simp]
theorem initialForm_X (i : K) : initialForm ν (X i : LaurentRing R K) = X i := by
  simp [X_def]

@[simp]
theorem initialForm_initialForm (f : LaurentRing R K) :
    initialForm ν (initialForm ν f) = initialForm ν f :=
  minHomogPart_of_mem _ (minHomogPart_mem _ f)

/-- Multiplying the weight by a positive integer does not change the initial form. -/
theorem initialForm_zsmul_left {d : ℤ} (hd : 0 < d) (ν : K → ℤ) (f : LaurentRing R K) :
    initialForm (d • ν) f = initialForm ν f := by
  classical
  ext α
  simp only [coeff_initialForm, Finsupp.weight_smul_left, smul_eq_mul, mul_le_mul_iff_right₀ hd]

/-- **An initial form of an initial form is an initial form.** For every large `N`, the initial
form of `f` for the weight `N • ν + μ` is the initial form for `μ` of the initial form of `f` for
`ν`: the terms of least `μ`-weight among the terms of least `ν`-weight. -/
theorem eventually_initialForm_nsmul_add_eq (ν μ : K → ℤ) (f : LaurentRing R K) :
    ∀ᶠ N : ℕ in Filter.atTop, initialForm (N • ν + μ) f = initialForm μ (initialForm ν f) := by
  classical
  filter_upwards [eventually_weight_nsmul_add_le_iff ν μ f.coeff.support] with N hN
  ext α
  by_cases hα : α ∈ f.coeff.support
  swap
  · rw [Finsupp.notMem_support_iff.1 fun h ↦ hα (support_initialForm_subset h),
      Finsupp.notMem_support_iff.1 fun h ↦ hα (support_initialForm_subset
        (support_initialForm_subset h))]
  -- The exponents of least `(N • ν + μ)`-weight are those of least `ν`-weight and, among these,
  -- of least `μ`-weight.
  have key : (∀ β ∈ f.coeff.support,
      Finsupp.weight (N • ν + μ) α ≤ Finsupp.weight (N • ν + μ) β) ↔
      (∀ β ∈ (initialForm ν f).coeff.support, Finsupp.weight μ α ≤ Finsupp.weight μ β) ∧
        ∀ β ∈ f.coeff.support, Finsupp.weight ν α ≤ Finsupp.weight ν β := by
    rw [forall₂_congr fun β hβ ↦ hN α hα β hβ]
    simp only [mem_support_initialForm_iff, and_imp]
    have hν : (∀ β ∈ f.coeff.support, Finsupp.weight ν α < Finsupp.weight ν β ∨
        Finsupp.weight ν α = Finsupp.weight ν β ∧ Finsupp.weight μ α ≤ Finsupp.weight μ β) →
        ∀ β ∈ f.coeff.support, Finsupp.weight ν α ≤ Finsupp.weight ν β :=
      fun h β hβ ↦ (h β hβ).elim le_of_lt fun h' ↦ h'.1.le
    refine ⟨fun h ↦ ⟨fun β hβ hβmin ↦ ?_, hν h⟩, fun ⟨hμ, hν'⟩ β hβ ↦ ?_⟩
    · exact ((h β hβ).resolve_left (hβmin α hα).not_gt).2
    · rcases (hν' β hβ).lt_or_eq with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, hμ β hβ fun γ hγ ↦ heq ▸ hν' γ hγ⟩
  rw [coeff_initialForm, coeff_initialForm, coeff_initialForm]
  simp only [key, ite_and]

/-- Over a semiring without zero divisors, the initial form of a product is the product of the
initial forms. -/
@[simp]
theorem initialForm_mul [NoZeroDivisors R] (f g : LaurentRing R K) :
    initialForm ν (f * g) = initialForm ν f * initialForm ν g :=
  minHomogPart_mul _ f g

@[simp]
theorem initialForm_one : initialForm ν (1 : LaurentRing R K) = 1 :=
  minHomogPart_one _

/-- Over a semiring without zero divisors, the initial form of a power is the power of the initial
form. -/
@[simp]
theorem initialForm_pow [NoZeroDivisors R] (f : LaurentRing R K) (n : ℕ) :
    initialForm ν (f ^ n) = initialForm ν f ^ n :=
  minHomogPart_pow _ f n

@[simp]
theorem initialForm_neg {S : Type*} [CommRing S] (f : LaurentRing S K) :
    initialForm ν (-f) = -initialForm ν f :=
  minHomogPart_neg _ f

/-- **An initial system of an initial system is an initial system.** For finitely many Laurent
polynomials `f j`, `j ∈ s`, and a nonzero weight `μ`, there is a nonzero weight `ω` such that
the initial form of each `f j` for `ω` is the initial form for `μ` of its initial form for `ν`.
-/
theorem exists_ne_zero_forall_initialForm_eq {ι : Type*} (s : Finset ι) (f : ι → LaurentRing R K)
    (ν : K → ℤ) {μ : K → ℤ} (hμ : μ ≠ 0) :
    ∃ ω : K → ℤ, ω ≠ 0 ∧ ∀ j ∈ s, initialForm ω (f j) = initialForm μ (initialForm ν (f j)) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hμ
  -- For `N > |μ i|` the coordinate `i` of `N • ν + μ` does not vanish.
  have hne : ∀ᶠ N : ℕ in Filter.atTop, N • ν + μ ≠ 0 := by
    filter_upwards [Filter.eventually_gt_atTop (μ i).natAbs] with N hN h
    have h0 : (N : ℤ) * ν i + μ i = 0 := by simpa using congrFun h i
    rcases lt_trichotomy (ν i) 0 with h' | h' | h'
    · have : (N : ℤ) ≤ -(N * ν i) := by nlinarith
      omega
    · simp_all
    · have : (N : ℤ) ≤ N * ν i := by nlinarith
      omega
  obtain ⟨N, hN, hfN⟩ := (hne.and ((Filter.eventually_all_finset s).2
    fun j _ ↦ eventually_initialForm_nsmul_add_eq ν μ (f j))).exists
  exact ⟨N • ν + μ, hN, hfN⟩

end TauCeti.LaurentRing
