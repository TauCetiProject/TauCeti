/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.Examples.RingTheory.Polynomial.Cyclotomic.Comaximal
import TauCeti.Examples.RingTheory.Polynomial.Cyclotomic.Completion.FiniteSubset
import TauCeti.RingTheory.Idempotents.Product
import TauCeti.RingTheory.Polynomial.Cyclotomic.Comaximal
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Comaximal

/-!
# Comaximal decomposition of integral cyclotomic completions

Over `ℤ` the cyclotomic polynomials `Φ₁` and `Φ₆` are coprime, so the restrictions give
`ℤ[q]^{1, 6} ≃ ℤ[q]^{1} × ℤ[q]^{6}`, which keeps every polynomial, such as `q`, `q ^ 2` and
`1 - q`, in each factor, and whose inverse glues `q` at order one and `1 - q` at order six. The
element restricting to `1` at order one and to `0` at order six is an idempotent other than `0` and
`1`, and a zero divisor, so `ℤ[q]^{1, 6}` is not a domain. For the orders `1` and `2` the
restrictions do not give the product: no element of `ℤ[q]^{1, 2}` restricts to `1` at order one and
to `0` at order two. Finally, for an indexed union of parts with coprime cyclotomic polynomials
across parts, which may overlap, the restrictions to the parts decompose the completion.

Over `ℚ` every positive order is a unit, so `ℚ[q]^{1, 2} ≃ ℚ[q]^{1} × ℚ[q]^{2}` by the
restrictions to the single orders. This keeps every polynomial, such as `q` and `q ^ 2`, in each
factor, and its inverse glues `1 - q` at both orders into `1 - q`. A single order gives one
factor, and the empty set of orders the zero ring. The elements restricting to `1` at one order
and to `0` at the other are nonzero orthogonal idempotents, and `ℚ[q]^{1, 2}` is not a domain;
nor is `ℤ[1/2][q]^{1, 2}`, as `2` is a unit of `ℤ[1/2]`. The universal value of `q` at an order
`n` is the universal root of `Φ_n`. Every pair of residues modulo `Φ₁` and `Φ₂` is the pair of
universal values of an element of `ℚ[q]^{1, 2}`, but the universal values do not determine the
element: `(q - 1) e₁`, for the idempotent `e₁` at order one, is nonzero with universal values
`0`.
-/

open Polynomial

namespace TauCeti.Examples

open CycloCompletion PolyFamilyLimit

/-- The decomposition `ℤ[q]^{1, 6} ≃ ℤ[q]^{1} × ℤ[q]^{6}` keeps every polynomial, for instance `q`,
`q ^ 2` and `1 - q`, in each factor. -/
example (p : ℤ[X]) :
    comaximalProdEquiv (S := {1}) (T := {6}) (by simpa using isCoprime_cyclotomic_one_six)
      (fromPoly ℤ _ p) = (fromPoly ℤ _ p, fromPoly ℤ _ p) := by
  rw [comaximalProdEquiv_apply, restrict_fromPoly, restrict_fromPoly]

/-- The inverse of `ℤ[q]^{1, 6} ≃ ℤ[q]^{1} × ℤ[q]^{6}` glues `q` at order one and `1 - q` at order
six into an element of `ℤ[q]^{1, 6}` with these restrictions. -/
example : ∃ x : CycloCompletion ℤ ({1} ∪ {6}),
    restrict ℤ Set.subset_union_left x = fromPoly ℤ _ X ∧
      restrict ℤ Set.subset_union_right x = fromPoly ℤ _ (1 - X) :=
  ⟨(comaximalProdEquiv (by simpa using isCoprime_cyclotomic_one_six)).symm
      (fromPoly ℤ _ X, fromPoly ℤ _ (1 - X)),
    restrict_union_left_comaximalProdEquiv_symm _ _,
    restrict_union_right_comaximalProdEquiv_symm _ _⟩

/-- Along the parts `{1}` and `{6}`, indexed by `Bool`, the elements of `ℤ[q]^{1, 6}` restricting to
`1` at one of the two orders and to `0` at the other are nonzero orthogonal idempotents summing to
`1`. The one at order one is neither `0` nor `1` and is a zero divisor, and `ℤ[q]^{1, 6}` is not a
domain. -/
example :
    (∃ e : Bool → CycloCompletion ℤ ({1} ∪ {6}), CompleteOrthogonalIdempotents e ∧ ∀ b, e b ≠ 0) ∧
      (∃ e : CycloCompletion ℤ ({1} ∪ {6}), IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 ∧
        e ∉ nonZeroDivisors (CycloCompletion ℤ ({1} ∪ {6}))) ∧
      ¬IsDomain (CycloCompletion ℤ ({1} ∪ {6})) := by
  have hC : ∀ i j : Bool, i ≠ j → ∀ m ∈ cond i ({1} : Set ℕ) {6}, ∀ n ∈ cond j ({1} : Set ℕ) {6},
      IsCoprime (cyclotomic m ℤ) (cyclotomic n ℤ) := by
    rintro (_ | _) (_ | _) hij m hm n hn <;>
      simp only [Bool.cond_true, Bool.cond_false, Set.mem_singleton_iff] at hm hn <;> subst hm hn
    exacts [absurd rfl hij, isCoprime_cyclotomic_one_six.symm, isCoprime_cyclotomic_one_six,
      absurd rfl hij]
  have hCS : ∀ b, cond b ({1} : Set ℕ) {6} ⊆ {1} ∪ {6} := by simp [Bool.forall_bool]
  have hSC : ({1} ∪ {6} : Set ℕ) ⊆ ⋃ b, cond b ({1} : Set ℕ) {6} := Set.union_eq_iUnion.subset
  refine ⟨⟨_, completeOrthogonalIdempotents_comaximalEquiv_symm_single hC hCS hSC, fun b ↦ ?_⟩,
    ⟨_, (orthogonalIdempotents_comaximalEquiv_symm_single hC hCS hSC).idem true, ?_, ?_, ?_⟩,
    not_isDomain_of_comaximal hC hCS hSC (i := true) (j := false) (by decide) (m := 1) (by simp)
      one_pos (n := 6) (by simp) (by norm_num)⟩
  · exact comaximalEquiv_symm_single_ne_zero hC hCS hSC (m := cond b 1 6) (by cases b <;> simp)
      (by cases b <;> norm_num)
  · exact comaximalEquiv_symm_single_ne_zero hC hCS hSC (m := 1) (by simp) one_pos
  · exact comaximalEquiv_symm_single_ne_one hC hCS hSC (j := false) (by decide) (n := 6) (by simp)
      (by norm_num)
  · exact comaximalEquiv_symm_single_notMem_nonZeroDivisors hC hCS hSC (j := false) (by decide)
      (n := 6) (by simp) (by norm_num)

/-- For the orders `1` and `2` over `ℤ`, no element restricts to `1` at order one and to `0` at
order two: a polynomial `p` congruent to `1` modulo `q - 1` and to `0` modulo `q + 1` has
`p(1) = 1` and `p(-1) = 0`, yet `2` divides `p(1) - p(-1)`. -/
example : ¬∃ x : CycloCompletion ℤ {1, 2},
    restrict ℤ (by simp : ({1} : Set ℕ) ⊆ {1, 2}) x = 1 ∧
      restrict ℤ (by simp : ({2} : Set ℕ) ⊆ {1, 2}) x = 0 := by
  rintro ⟨x, h1, h2⟩
  obtain ⟨p, ⟨u, hu⟩, ⟨v, hv⟩⟩ := exists_poly_of_restrict_one_two x 1 0 1
    (h1.trans (map_one _).symm) (h2.trans (map_zero _).symm)
  have hp1 : p.eval 1 = 1 := by simpa [sub_eq_zero] using congrArg (eval 1) hu
  have hp2 : p.eval (-1) = 0 := by simpa using congrArg (eval (-1)) hv
  have h := sub_dvd_eval_sub 1 (-1) p
  rw [hp1, hp2] at h
  norm_num at h

/-- The decomposition for an indexed union of parts with coprime cyclotomic polynomials across
parts, which may overlap. -/
example (R : Type*) [CommRing R] {I : Type*} (C : I → Set ℕ)
    (hcoprime : ∀ i j, i ≠ j → ∀ m ∈ C i, ∀ n ∈ C j, IsCoprime (cyclotomic m R) (cyclotomic n R)) :
    ∃ e : CycloCompletion R (⋃ i, C i) ≃ₐ[R] (∀ i, CycloCompletion R (C i)),
      (∀ x i, e x i = restrict R (fun _ hn ↦ Set.mem_iUnion.mpr ⟨i, hn⟩) x) ∧
        Continuous e ∧ Continuous e.symm :=
  ⟨comaximalEquiv hcoprime (Set.subset_iUnion C) subset_rfl,
    comaximalEquiv_apply hcoprime (Set.subset_iUnion C) subset_rfl,
    (comaximalEquiv hcoprime (Set.subset_iUnion C) subset_rfl).continuous,
    (comaximalEquiv hcoprime (Set.subset_iUnion C) subset_rfl).symm.continuous⟩

/-! ### Unit orders -/

/-- The decomposition `ℚ[q]^{1, 2} ≃ ℚ[q]^{1} × ℚ[q]^{2}` into the single orders keeps every
polynomial in each factor: `q` is `q` at both orders, and `q ^ 2` keeps its whole jet at order
two. -/
example (p : ℚ[X]) (n : ({1, 2} : Set ℕ)) :
    piSingletonEquiv pairwise_isCoprime_cyclotomic_one_two_rat (fromPoly ℚ _ p) n =
      fromPoly ℚ _ p := by
  rw [piSingletonEquiv_apply, restrict_fromPoly]

/-- The inverse of the decomposition of `ℚ[q]^{1, 2}` glues `1 - q` at both orders into
`1 - q`. -/
example : (piSingletonEquiv pairwise_isCoprime_cyclotomic_one_two_rat).symm
    (fun _ ↦ fromPoly ℚ _ (1 - X)) = fromPoly ℚ {1, 2} (1 - X) := by
  rw [ContinuousAlgEquiv.symm_apply_eq]
  ext n : 1
  rw [piSingletonEquiv_apply, restrict_fromPoly]

/-- A single order gives one factor, on which the decomposition is the identity. -/
example (n : ℕ) (x : CycloCompletion ℚ {n}) :
    Nat.card ({n} : Set ℕ) = 1 ∧ piSingletonEquiv (Set.pairwise_singleton n _) x ⟨n, rfl⟩ = x := by
  simp

/-- The empty set of orders gives the empty product, the zero ring. -/
example : Subsingleton (∀ n : (∅ : Set ℕ), CycloCompletion ℚ {(n : ℕ)}) := inferInstance

/-- The elements of `ℚ[q]^{1, 2}` restricting to `1` at one order and to `0` at the other are
nonzero orthogonal idempotents, hence zero divisors. -/
example : OrthogonalIdempotents (fun n : ({1, 2} : Set ℕ) ↦
      (piSingletonEquiv pairwise_isCoprime_cyclotomic_one_two_rat).symm (Pi.single n 1)) ∧
    ∀ n : ({1, 2} : Set ℕ),
      (piSingletonEquiv pairwise_isCoprime_cyclotomic_one_two_rat).symm (Pi.single n 1) ≠ 0 := by
  refine ⟨(OrthogonalIdempotents.single fun n : ({1, 2} : Set ℕ) ↦
    CycloCompletion ℚ {(n : ℕ)}).map
      ((piSingletonEquiv pairwise_isCoprime_cyclotomic_one_two_rat).symm :
        (∀ n : ({1, 2} : Set ℕ), CycloCompletion ℚ {(n : ℕ)}) →+* CycloCompletion ℚ {1, 2}),
    fun n ↦ ?_⟩
  have := nontrivial_of_pos (R := ℚ) (Set.mem_singleton (n : ℕ)) (by
    have h := n.property
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    omega)
  simp

/-- Over `ℚ` the orders `1` and `2` are units, so `ℚ[q]^{1, 2}` is not a domain. -/
example : ¬IsDomain (CycloCompletion ℚ {1, 2}) :=
  not_isDomain_of_forall_isUnit
    (fun n hn ↦ isUnit_iff_ne_zero.2 (by rcases hn with rfl | rfl <;> norm_num))
    ⟨1, by simp, 2, by simp, by norm_num⟩

/-- Over `ℤ[1/2]` the orders `1` and `2` are units as well, so `ℤ[1/2][q]^{1, 2}` is not a
domain. -/
example : ¬IsDomain (CycloCompletion (Localization.Away (2 : ℤ)) {1, 2}) :=
  not_isDomain_of_forall_isUnit (fun n hn ↦ by
      rcases hn with rfl | rfl
      · simp
      · simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (2 : ℤ)) (2 : ℤ))
    ⟨1, by simp, 2, by simp, by norm_num⟩

/-- The universal value of `q` at an order `n` is the universal root of `Φ_n`. -/
example (S : Set ℕ) (n : S) :
    universalValues ℤ (Set.Subset.refl S) (fromPoly ℤ S X) n =
      AdjoinRoot.root (cyclotomic (n : ℕ) ℤ) := by
  rw [universalValues_apply, proj_fromPoly, AdjoinRoot.mk_X]

/-- Every pair of residues modulo `Φ₁` and `Φ₂` is the pair of universal values of an element of
`ℚ[q]^{1, 2}`. -/
example : Function.Surjective (universalValues ℚ (Set.Subset.refl ({1, 2} : Set ℕ))) :=
  universalValues_surjective pairwise_isCoprime_cyclotomic_one_two_rat

/-- The universal values do not determine the elements of `ℚ[q]^{1, 2}`. -/
example : ¬Function.Injective (universalValues ℚ (Set.Subset.refl ({1, 2} : Set ℕ))) :=
  universalValues_not_injective pairwise_isCoprime_cyclotomic_one_two_rat (n := 1) (by simp)
    one_pos

/-- The witness: for the idempotent `e₁` of `ℚ[q]^{1, 2}` restricting to `1` at order one and to
`0` at order two, `(q - 1) e₁` is nonzero, and its universal values are `0`. -/
example :
    fromPoly ℚ {1, 2} (X - 1) * (piSingletonEquiv pairwise_isCoprime_cyclotomic_one_two_rat).symm
        (Pi.single ⟨1, by simp⟩ 1) ≠ 0 ∧
      universalValues ℚ (Set.Subset.refl _) (fromPoly ℚ {1, 2} (X - 1) *
        (piSingletonEquiv pairwise_isCoprime_cyclotomic_one_two_rat).symm
          (Pi.single ⟨1, by simp⟩ 1)) = 0 := by
  rw [← cyclotomic_one]
  exact ⟨cyclotomic_mul_piSingletonEquiv_symm_single_ne_zero _ _ one_pos,
    universalValues_cyclotomic_mul_piSingletonEquiv_symm_single _ _⟩

end TauCeti.Examples
