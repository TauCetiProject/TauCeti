/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Comaximal
import TauCeti.Examples.RingTheory.Polynomial.Cyclotomic.Completion.RestrictInjective

/-!
# Comaximal decomposition of integral cyclotomic completions

Over `ℤ` the cyclotomic polynomials `Φ₁` and `Φ₆` are coprime, as `Φ₆ - q Φ₁ = 1`, so the
restrictions give `ℤ[q]^{1, 6} ≃ ℤ[q]^{1} × ℤ[q]^{6}`, which keeps every polynomial, such as `q`,
`q ^ 2` and `1 - q`, in each factor. In particular `ℤ[q]^{1, 6}` has two nonzero orthogonal
idempotents summing to `1`, so it is not a domain. For the orders `1` and `2` the restrictions do
not give the product: no element of `ℤ[q]^{1, 2}` restricts to `1` at order one and to `0` at order
two. The roadmap's statement of the decomposition, for parts of
`⋃ i, C i`, follows without its disjointness hypothesis.
-/

public section

open Polynomial

namespace TauCeti.Examples

open CycloCompletion PolyFamilyLimit

/-- The orders `1` and `6` have coprime cyclotomic polynomials over `ℤ`. -/
theorem isCoprime_cyclotomic_of_mem_one_six :
    ∀ m ∈ ({1} : Set ℕ), ∀ n ∈ ({6} : Set ℕ), IsCoprime (cyclotomic m ℤ) (cyclotomic n ℤ) := by
  simpa using isCoprime_cyclotomic_one_six

/-- The decomposition `ℤ[q]^{1, 6} ≃ ℤ[q]^{1} × ℤ[q]^{6}` keeps every polynomial, for instance `q`,
`q ^ 2` and `1 - q`, in each factor. -/
example (p : ℤ[X]) :
    comaximalProdEquiv isCoprime_cyclotomic_of_mem_one_six (fromPoly ℤ _ p) =
      (fromPoly ℤ _ p, fromPoly ℤ _ p) := by
  rw [comaximalProdEquiv_apply, restrict_fromPoly, restrict_fromPoly]

/-- The parts `{1}` and `{6}` of `{1, 6}`, indexed by `Bool`, have coprime cyclotomic polynomials
across parts over `ℤ`. -/
theorem isCoprime_cyclotomic_cond_one_six :
    ∀ i j : Bool, i ≠ j → ∀ m ∈ cond i ({1} : Set ℕ) {6}, ∀ n ∈ cond j ({1} : Set ℕ) {6},
      IsCoprime (cyclotomic m ℤ) (cyclotomic n ℤ) := by
  rintro (_ | _) (_ | _) hij m hm n hn <;>
    simp only [Bool.cond_true, Bool.cond_false, Set.mem_singleton_iff] at hm hn <;> subst hm hn
  exacts [absurd rfl hij, isCoprime_cyclotomic_one_six.symm, isCoprime_cyclotomic_one_six,
    absurd rfl hij]

/-- `ℤ[q]^{1, 6}` has two nonzero orthogonal idempotents summing to `1`: the elements restricting to
`1` at one of the orders `1` and `6` and to `0` at the other. -/
example : ∃ e : Bool → CycloCompletion ℤ ({1} ∪ {6}),
    CompleteOrthogonalIdempotents e ∧ ∀ b, e b ≠ 0 :=
  ⟨_, completeOrthogonalIdempotents_comaximalEquiv_symm_single isCoprime_cyclotomic_cond_one_six
    (by rintro (_ | _) <;> simp) Set.union_eq_iUnion.subset, fun b ↦
    comaximalEquiv_symm_single_ne_zero isCoprime_cyclotomic_cond_one_six
      (by rintro (_ | _) <;> simp) Set.union_eq_iUnion.subset (m := cond b 1 6)
      (by cases b <;> simp) (by cases b <;> norm_num)⟩

/-- `ℤ[q]^{1, 6}` is not a domain: the orders `1` and `6` lie in different comaximal parts. -/
example : ¬IsDomain (CycloCompletion ℤ ({1} ∪ {6})) :=
  not_isDomain_of_comaximal isCoprime_cyclotomic_cond_one_six (by rintro (_ | _) <;> simp)
    Set.union_eq_iUnion.subset (i := true) (j := false) (by decide) (m := 1) (by simp) one_pos
    (n := 6) (by simp) (by norm_num)

/-- For the orders `1` and `2` over `ℤ`, no element restricts to `1` at order one and to `0` at
order two: a representative `p` would satisfy `p(1) = 1` and `p(-1) = 0`, yet `2` divides
`p(1) - p(-1)`. -/
example : ¬∃ x : CycloCompletion ℤ ({1} ∪ {2}),
    restrict ℤ Set.subset_union_left x = 1 ∧ restrict ℤ Set.subset_union_right x = 0 := by
  rintro ⟨x, h1, h2⟩
  have hf : cyclotomic 1 ℤ * cyclotomic 2 ℤ ∈ cycloIndex ℤ ({1} ∪ {2}) :=
    mul_mem (cyclotomic_mem_cycloIndex (by simp)) (cyclotomic_mem_cycloIndex (by simp))
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (proj ⟨_, hf⟩ x)
  have e1 := proj_eq_mk_of_dvd (f := Submonoid.inclusion (cycloIndex_mono Set.subset_union_left)
    ⟨cyclotomic 1 ℤ, cyclotomic_mem_cycloIndex (Set.mem_singleton 1)⟩) (dvd_mul_right _ _) hp.symm
  have e2 := proj_eq_mk_of_dvd (f := Submonoid.inclusion (cycloIndex_mono Set.subset_union_right)
    ⟨cyclotomic 2 ℤ, cyclotomic_mem_cycloIndex (Set.mem_singleton 2)⟩) (dvd_mul_left _ _) hp.symm
  rw [← proj_restrict Set.subset_union_left, h1, map_one] at e1
  rw [← proj_restrict Set.subset_union_right, h2, map_zero] at e2
  -- `q - 1` divides `p - 1` and `q + 1` divides `p`.
  have d1 := AdjoinRoot.mk_eq_mk.1 (e1.symm.trans (map_one (AdjoinRoot.mk _)).symm)
  have d2 := AdjoinRoot.mk_eq_zero.1 e2.symm
  simp only [Submonoid.coe_inclusion, cyclotomic_one, cyclotomic_two] at d1 d2
  rw [← C_1, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_eq_zero] at d1
  rw [show (X + 1 : ℤ[X]) = X - C (-1) by simp, dvd_iff_isRoot, IsRoot.def] at d2
  have h := sub_dvd_eval_sub 1 (-1) p
  rw [d1, d2] at h
  norm_num at h

/-- The roadmap's statement of the comaximal decomposition, for parts of `⋃ i, C i`, without its
disjointness hypothesis. -/
example (R : Type*) [CommRing R] {I : Type*} (C : I → Set ℕ)
    (hcoprime : ∀ i j, i ≠ j → ∀ m ∈ C i, ∀ n ∈ C j,
      IsCoprime (Polynomial.cyclotomic m R) (Polynomial.cyclotomic n R)) :
    ∃ e : CycloCompletion R (⋃ i, C i) ≃ₐ[R] (∀ i, CycloCompletion R (C i)),
      (∀ x i, e x i = restrict R (fun _ hn => Set.mem_iUnion.mpr ⟨i, hn⟩) x) ∧
        Continuous e ∧ Continuous e.symm :=
  ⟨comaximalEquiv hcoprime (Set.subset_iUnion C) subset_rfl,
    comaximalEquiv_apply hcoprime (Set.subset_iUnion C) subset_rfl,
    (comaximalEquiv hcoprime (Set.subset_iUnion C) subset_rfl).continuous,
    (comaximalEquiv hcoprime (Set.subset_iUnion C) subset_rfl).symm.continuous⟩

end TauCeti.Examples
