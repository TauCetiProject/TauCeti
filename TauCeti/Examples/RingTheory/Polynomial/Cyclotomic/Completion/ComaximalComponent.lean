/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.ComaximalComponent

import TauCeti.Examples.RingTheory.Polynomial.Cyclotomic.Comaximal

/-!
# Comaximal components of sets of orders

The comaximal component relation connects every order to itself, and over `ℤ` the orders `1` and
`2`, as `Φ_1` and `Φ_2` are not coprime. Inside `{1, 6}` it does not connect `1` and `6`, as `Φ_1`
and `Φ_6` are coprime over `ℤ`: the classes there are `{1}` and `{6}`. Inside `{0, 1}`, over any
ring, the class of `0` is `{0}` and the completion along it is the zero ring. The component
decomposition of `ℤ[q]^{1, 6}` keeps every polynomial, such as `q`, `q ^ 2` and `1 - q`, in every
class. Both of its factors are nonzero, and `ℤ[q]^{1, 6}` is not a domain.
-/

public section

open Polynomial

namespace TauCeti.Examples

open CycloCompletion

/-- The comaximal component relation connects every order, for instance `1`, to itself. -/
example (R : Type*) [CommRing R] (S : Set ℕ) (h1 : 1 ∈ S) :
    cycloComaximalSetoid R S ⟨1, h1⟩ ⟨1, h1⟩ :=
  (cycloComaximalSetoid R S).iseqv.refl _

/-- Over `ℤ` it connects the orders `1` and `2`, as `Φ_1` and `Φ_2` are not coprime. -/
example (S : Set ℕ) (h1 : 1 ∈ S) (h2 : 2 ∈ S) : cycloComaximalSetoid ℤ S ⟨1, h1⟩ ⟨2, h2⟩ :=
  cycloComaximalSetoid_apply.2 (.rel _ _ not_isCoprime_cyclotomic_one_two)

/-- Inside `{1, 6}` the class of `1` is `{1}` and that of `6` is `{6}`, as `Φ_1` and `Φ_6` are
coprime over `ℤ`. -/
theorem cycloComaximalClass_one_six :
    cycloComaximalClass ℤ {1, 6} (Quotient.mk _ ⟨1, by simp⟩) = {1} ∧
      cycloComaximalClass ℤ {1, 6} (Quotient.mk _ ⟨6, by simp⟩) = {6} := by
  refine ⟨(cycloComaximalClass_eq_singleton_iff (mem_cycloComaximalClass_mk _)).2
    fun m hm hm1 ↦ ?_, (cycloComaximalClass_eq_singleton_iff (mem_cycloComaximalClass_mk _)).2
    fun m hm hm6 ↦ ?_⟩
  · obtain rfl : m = 6 := by simpa [hm1] using hm
    exact isCoprime_cyclotomic_one_six.symm
  · obtain rfl : m = 1 := by simpa [hm6] using hm
    exact isCoprime_cyclotomic_one_six

/-- The orders `1` and `6` lie in different classes of `{1, 6}`. -/
theorem mk_one_ne_mk_six :
    Quotient.mk (cycloComaximalSetoid ℤ {1, 6}) ⟨1, by simp⟩ ≠ Quotient.mk _ ⟨6, by simp⟩ :=
  fun h ↦ by
    have h6 := mem_cycloComaximalClass_mk (R := ℤ) (S := {1, 6}) (n := 6) (by simp)
    rw [← h, cycloComaximalClass_one_six.1] at h6
    exact absurd h6 (by norm_num)

/-- So the relation does not connect the orders `1` and `6` when chains must stay in `{1, 6}`. -/
example : ¬cycloComaximalSetoid ℤ {1, 6} ⟨1, by simp⟩ ⟨6, by simp⟩ :=
  fun h ↦ mk_one_ne_mk_six (Quotient.sound h)

/-- Inside `{0, 1}` the class of `0` is `{0}`, over any ring, and the completion along it is the
zero ring. -/
example (R : Type*) [CommRing R] :
    cycloComaximalClass R {0, 1} (Quotient.mk _ ⟨0, by simp⟩) = {0} ∧
      Subsingleton
        (CycloCompletion R (cycloComaximalClass R {0, 1} (Quotient.mk _ ⟨0, by simp⟩))) :=
  ⟨cycloComaximalClass_eq_singleton_zero (mem_cycloComaximalClass_mk _),
    subsingleton_of_subset_zero
      (cycloComaximalClass_eq_singleton_zero (mem_cycloComaximalClass_mk _)).subset⟩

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
      cycloComaximalClass_subset (subset_iUnion_cycloComaximalClass ℤ {1, 6}) mk_one_ne_mk_six
      (mem_cycloComaximalClass_mk _) one_pos (mem_cycloComaximalClass_mk _) (by norm_num)⟩
  rcases hn with rfl | rfl <;> norm_num

end TauCeti.Examples
