/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Examples.RingTheory.Polynomial.Cyclotomic.Comaximal
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Comaximal

/-!
# Comaximal decomposition of integral cyclotomic completions

Over `ℤ` the cyclotomic polynomials `Φ₁` and `Φ₆` are coprime, so the restrictions give
`ℤ[q]^{1, 6} ≃ ℤ[q]^{1} × ℤ[q]^{6}`, which keeps every polynomial, such as `q`, `q ^ 2` and
`1 - q`, in each factor, and whose inverse glues `q` at order one and `1 - q` at order six. The
element restricting to `1` at order one and to `0` at order six is an idempotent other than `0` and
`1`, and a zero divisor, so `ℤ[q]^{1, 6}` is not a domain. For the orders `1` and `2` the
restrictions do not give the product: no element of `ℤ[q]^{1, 2}` restricts to `1` at order one and
to `0` at order two. The same holds over `ℤ × ℚ`, although the orders `1` and `2` are not adjacent
there. Finally, for an indexed union of parts with coprime cyclotomic polynomials
across parts, which may overlap, the restrictions to the parts decompose the completion.

The decomposition of `ℤ[q]^{1, 6}` along the comaximal classes `{1}` and `{6}` keeps every
polynomial, such as `q`, `q ^ 2` and `1 - q`, in every class, and both of its factors are nonzero.
Inside `{0, 1}`, over any ring, the completion along the class `{0}` of `0` is the zero ring.

Over `ℚ` every positive order is a unit, and the cyclotomic polynomials of distinct orders are
coprime. So `ℚ[q]^{1, 2} ≃ ℚ[q]^{1} × ℚ[q]^{2}` by the restrictions to the single orders. This
keeps every polynomial, such as `q` and `q ^ 2`, in each factor, and its inverse glues `1 - q` at
both orders into `1 - q`. Its adic form sends every polynomial to its image in the `(Φ₁)`- and
`(Φ₂)`-adic completions of `ℚ[q]`. A single order gives one factor, and the empty set of orders the
zero ring. The elements restricting to `1` at one order and to `0` at the other are nonzero
orthogonal idempotents, and `ℚ[q]^{1, 2}` is not a domain. Nor is `ℤ[1/2][q]^{1, 2}`, as `2` is a
unit of `ℤ[1/2]`, and nor is `ℤ[q]^{1, 6}`, whose orders are not units.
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
order two, as `Φ₁` and `Φ₂` are not coprime over `ℤ`. The same holds over `ℤ × ℚ`, although `1` and
`2` are not adjacent there: the restrictions to the adjacency components `{1}` and `{2}` do not
decompose `(ℤ × ℚ)[q]^{1, 2}`. -/
example :
    (¬∃ x : CycloCompletion ℤ {1, 2}, restrict ℤ (Set.singleton_subset_iff.2 (by simp)) x =
        (1 : CycloCompletion ℤ {1}) ∧
      restrict ℤ (Set.singleton_subset_iff.2 (by simp)) x = (0 : CycloCompletion ℤ {2})) ∧
    ¬∃ x : CycloCompletion (ℤ × ℚ) {1, 2},
      restrict (ℤ × ℚ) (Set.singleton_subset_iff.2 (by simp)) x =
        (1 : CycloCompletion (ℤ × ℚ) {1}) ∧
      restrict (ℤ × ℚ) (Set.singleton_subset_iff.2 (by simp)) x =
        (0 : CycloCompletion (ℤ × ℚ) {2}) :=
  ⟨fun ⟨_, h1, h2⟩ ↦ not_isCoprime_cyclotomic_one_two
      (isCoprime_cyclotomic_of_restrict_eq_one_of_restrict_eq_zero (by simp) (by simp)
        h1 h2),
    fun ⟨_, h1, h2⟩ ↦ not_isCoprime_cyclotomic_one_two_int_prod_rat
      (isCoprime_cyclotomic_of_restrict_eq_one_of_restrict_eq_zero (by simp) (by simp)
        h1 h2)⟩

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

/-- Inside `{0, 1}`, over any ring, the completion along the comaximal class of `0`, which is `{0}`,
is the zero ring. -/
example (R : Type*) [CommRing R] :
    Subsingleton
      (CycloCompletion R (cycloComaximalClass R {0, 1} (Quotient.mk _ ⟨0, by simp⟩))) :=
  subsingleton_of_subset_zero
    (cycloComaximalClass_eq_singleton_zero (mem_cycloComaximalClass_mk _)).subset

/-- The component decomposition of `ℤ[q]^{1, 6}` keeps every polynomial, for instance `q`, `q ^ 2`
and `1 - q`, in every class. -/
example (p : ℤ[X]) (c : Quotient (cycloComaximalSetoid ℤ {1, 6})) :
    comaximalComponentEquiv ℤ {1, 6} (fromPoly ℤ _ p) c = fromPoly ℤ _ p := by
  rw [comaximalComponentEquiv_apply, restrict_fromPoly]

/-- Both factors of the component decomposition of `ℤ[q]^{1, 6}` are nonzero, and `ℤ[q]^{1, 6}` is
not a domain. -/
example : (∀ c, Nontrivial (CycloCompletion ℤ (cycloComaximalClass ℤ {1, 6} c))) ∧
    ¬IsDomain (CycloCompletion ℤ {1, 6}) := by
  refine ⟨fun c ↦ c.inductionOn fun ⟨n, hn⟩ ↦ nontrivial_of_pos (mem_cycloComaximalClass_mk hn) ?_,
    not_isDomain_of_comaximal (pairwise_isCoprime_cyclotomic_cycloComaximalClass ℤ {1, 6})
      cycloComaximalClass_subset (iUnion_cycloComaximalClass ℤ {1, 6}).superset mk_one_ne_mk_six
      (mem_cycloComaximalClass_mk _) one_pos (mem_cycloComaximalClass_mk _) (by norm_num)⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl <;> norm_num

/-! ### Single orders -/

/-- The decomposition `ℚ[q]^{1, 2} ≃ ℚ[q]^{1} × ℚ[q]^{2}` into the single orders keeps every
polynomial in each factor: `q` is `q` at both orders, and `q ^ 2` keeps its whole jet at order
two. -/
example (p : ℚ[X]) (n : ({1, 2} : Set ℕ)) :
    piSingletonEquiv (Pairwise.set_pairwise (fun _ _ ↦ cyclotomic.isCoprime_rat) _)
      (fromPoly ℚ _ p) n = fromPoly ℚ _ p := by
  rw [piSingletonEquiv_apply, restrict_fromPoly]

/-- The inverse of the decomposition of `ℚ[q]^{1, 2}` glues `1 - q` at both orders into
`1 - q`. -/
example : (piSingletonEquiv (S := {1, 2})
      (Pairwise.set_pairwise (fun _ _ ↦ cyclotomic.isCoprime_rat) _)).symm
    (fun _ ↦ fromPoly ℚ _ (1 - X)) = fromPoly ℚ {1, 2} (1 - X) := by
  rw [ContinuousAlgEquiv.symm_apply_eq]
  ext n : 1
  rw [piSingletonEquiv_apply, restrict_fromPoly]

/-- The decomposition of `ℚ[q]^{1, 2}` into the `(Φ₁)`- and `(Φ₂)`-adic completions of `ℚ[q]` sends
every polynomial to its image in each factor. -/
example (p : ℚ[X]) (n : ({1, 2} : Set ℕ)) :
    piAdicCompletionEquiv (Pairwise.set_pairwise (fun _ _ ↦ cyclotomic.isCoprime_rat) _)
      (fromPoly ℚ _ p) n = AdicCompletion.of _ _ p := by
  rw [piAdicCompletionEquiv_apply, restrict_fromPoly, toAdicCompletion_fromPoly]

/-- A single order gives one factor, on which the decomposition is the identity. -/
example (n : ℕ) (x : CycloCompletion ℚ {n}) :
    Nat.card ({n} : Set ℕ) = 1 ∧ piSingletonEquiv (Set.pairwise_singleton n _) x ⟨n, rfl⟩ = x := by
  simp

/-- The empty set of orders gives the empty product, the zero ring. -/
example : Subsingleton (∀ n : (∅ : Set ℕ), CycloCompletion ℚ {(n : ℕ)}) := inferInstance

/-- The elements of `ℚ[q]^{1, 2}` restricting to `1` at one order and to `0` at the other are
nonzero orthogonal idempotents, hence zero divisors. -/
example : OrthogonalIdempotents (fun n : ({1, 2} : Set ℕ) ↦
      (piSingletonEquiv (Pairwise.set_pairwise (fun _ _ ↦ cyclotomic.isCoprime_rat) _)).symm
        (Pi.single n 1)) ∧
    ∀ n : ({1, 2} : Set ℕ),
      (piSingletonEquiv (Pairwise.set_pairwise (fun _ _ ↦ cyclotomic.isCoprime_rat) _)).symm
        (Pi.single n 1) ≠ 0 :=
  ⟨orthogonalIdempotents_piSingletonEquiv_symm_single _, fun n ↦
    piSingletonEquiv_symm_single_ne_zero _
      (Nat.pos_of_ne_zero fun h ↦ by simpa [h] using n.property)⟩

/-- `ℚ[q]^{1, 2}` is not a domain. -/
example : ¬IsDomain (CycloCompletion ℚ {1, 2}) :=
  not_isDomain_of_pairwise_isCoprime_of_nontrivial
    (Pairwise.set_pairwise (fun _ _ ↦ cyclotomic.isCoprime_rat) _) ⟨1, by simp, 2, by simp, by simp⟩

/-- Over `ℤ[1/2]` the orders `1` and `2` are units as well, so `ℤ[1/2][q]^{1, 2}` is not a
domain. -/
example : ¬IsDomain (CycloCompletion (Localization.Away (2 : ℤ)) {1, 2}) :=
  not_isDomain_of_forall_isUnit_of_nontrivial (fun n hn ↦ by
      obtain rfl | rfl : n = 1 ∨ n = 2 := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hn
      · simp
      · simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (2 : ℤ)) (2 : ℤ))
    ⟨1, by simp, 2, by simp, by simp⟩

/-- Over `ℤ` the orders `1` and `6` are not units, but `Φ₁` and `Φ₆` are coprime, so `ℤ[q]^{1, 6}`
is not a domain. -/
example : ¬IsDomain (CycloCompletion ℤ {1, 6}) :=
  not_isDomain_of_pairwise_isCoprime_of_nontrivial
    (Set.pairwise_pair.2 fun _ ↦ ⟨isCoprime_cyclotomic_one_six, isCoprime_cyclotomic_one_six.symm⟩)
    ⟨1, by simp, 6, by simp, by simp⟩

end TauCeti.Examples
