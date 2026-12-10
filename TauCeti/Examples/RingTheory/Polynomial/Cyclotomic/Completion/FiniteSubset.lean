/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.FiniteSubset

/-!
# The finite-subset limit of integral cyclotomic completions

With no orders the finite-subset limit is the zero ring, and the comparison with the cyclotomic
completion keeps the polynomials `q`, `q ^ 2` and `1 - q` on every finite subset. An element of
`ℤ[q]^{1, 2}` restricting to the constants `a` at order one and `b` at order two gives, for every
`k`, a polynomial congruent to `a` modulo `(q - 1) ^ k` and to `b` modulo `(q + 1) ^ k`
(`TauCeti.Examples.exists_poly_of_restrict_one_two`). Hence the constants `0` at order one and `1`
at order two are not the coordinates of an element of the finite-subset limit, and neither are `0`
and `2`, although these agree modulo `(Φ₁, Φ₂) = (2, q - 1)`.
-/

public section

open Polynomial

namespace TauCeti.Examples

open CycloCompletion PolyFamilyLimit

/-- With no orders the finite-subset limit is the zero ring. -/
example : Subsingleton (FiniteSubsetLimit ℤ ∅) :=
  (EquivLike.injective (finiteSubsetEquiv ℤ ∅).symm).subsingleton

/-- The comparison sends `q`, `q ^ 2` and `1 - q` to their images on every finite subset. -/
example (S : Set ℕ) (U : {U : Set ℕ // U ⊆ S ∧ U.Finite}) :
    FiniteSubsetLimit.proj U (finiteSubsetEquiv ℤ S (fromPoly ℤ S X)) = fromPoly ℤ U.val X ∧
      FiniteSubsetLimit.proj U (finiteSubsetEquiv ℤ S (fromPoly ℤ S (X ^ 2))) =
        fromPoly ℤ U.val (X ^ 2) ∧
      FiniteSubsetLimit.proj U (finiteSubsetEquiv ℤ S (fromPoly ℤ S (1 - X))) =
        fromPoly ℤ U.val (1 - X) := by
  simp

/-- If an element of `ℤ[q]^{1,2}` restricts to the constant `a` on `{1}` and to `b` on `{2}`, then
some polynomial is congruent to `a` modulo `(q - 1) ^ k` and to `b` modulo `(q + 1) ^ k`. -/
theorem exists_poly_of_restrict_one_two (z : CycloCompletion ℤ {1, 2}) (a b : ℤ) (k : ℕ)
    (ha : restrict ℤ (by simp : ({1} : Set ℕ) ⊆ {1, 2}) z = algebraMap ℤ _ a)
    (hb : restrict ℤ (by simp : ({2} : Set ℕ) ⊆ {1, 2}) z = algebraMap ℤ _ b) :
    ∃ p : ℤ[X], (X - 1) ^ k ∣ p - C a ∧ (X + 1) ^ k ∣ p - C b := by
  have h1 : cyclotomic 1 ℤ ^ k ∈ cycloIndex ℤ {1} := cyclotomic_pow_mem_cycloIndex rfl k
  have h2 : cyclotomic 2 ℤ ^ k ∈ cycloIndex ℤ {2} := cyclotomic_pow_mem_cycloIndex rfl k
  have h12 : cyclotomic 1 ℤ ^ k * cyclotomic 2 ℤ ^ k ∈ cycloIndex ℤ {1, 2} :=
    mul_mem (cyclotomic_pow_mem_cycloIndex (by simp) k) (cyclotomic_pow_mem_cycloIndex (by simp) k)
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (proj ⟨_, h12⟩ z)
  have ha' := congrArg (proj ⟨_, h1⟩) ha
  have hb' := congrArg (proj ⟨_, h2⟩) hb
  rw [proj_restrict, proj_eq_mk_of_dvd (dvd_mul_right (cyclotomic 1 ℤ ^ k) (cyclotomic 2 ℤ ^ k))
    hp.symm, AlgHom.commutes, AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C] at ha'
  rw [proj_restrict, proj_eq_mk_of_dvd (dvd_mul_left (cyclotomic 2 ℤ ^ k) (cyclotomic 1 ℤ ^ k))
    hp.symm, AlgHom.commutes, AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C] at hb'
  exact ⟨p, by simpa [cyclotomic_one] using AdjoinRoot.mk_eq_mk.mp ha',
    by simpa [cyclotomic_two] using AdjoinRoot.mk_eq_mk.mp hb'⟩

/-- The constants `0` on `{1}` and `1` on `{2}` are not the coordinates of an element of the
finite-subset limit: their residues modulo `(Φ₁, Φ₂) = (2, q - 1)` disagree. -/
example : ¬∃ y : FiniteSubsetLimit ℤ {1, 2},
    FiniteSubsetLimit.proj ⟨{1}, by simp, Set.finite_singleton 1⟩ y = 0 ∧
      FiniteSubsetLimit.proj ⟨{2}, by simp, Set.finite_singleton 2⟩ y = 1 := by
  rintro ⟨y, h1, h2⟩
  let U : {U : Set ℕ // U ⊆ {1, 2} ∧ U.Finite} := ⟨{1, 2}, subset_rfl, Set.toFinite _⟩
  obtain ⟨p, ⟨u, hu⟩, ⟨v, hv⟩⟩ :=
    exists_poly_of_restrict_one_two (FiniteSubsetLimit.proj U y) 0 1 1
      ((FiniteSubsetLimit.restrict_proj (U := ⟨{1}, by simp, Set.finite_singleton 1⟩) (V := U)
        (by simp [U]) y).trans (h1.trans (map_zero _).symm))
      ((FiniteSubsetLimit.restrict_proj (U := ⟨{2}, by simp, Set.finite_singleton 2⟩) (V := U)
        (by simp [U]) y).trans (h2.trans (map_one _).symm))
  have hu1 := congrArg (eval 1) hu
  have hv1 := congrArg (eval 1) hv
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_add, eval_one] at hu1 hv1
  omega

/-- The constants `0` on `{1}` and `2` on `{2}` agree modulo `(Φ₁, Φ₂) = (2, q - 1)`, but they are
still not the coordinates of an element of the finite-subset limit: their first jets disagree. -/
example : ¬∃ y : FiniteSubsetLimit ℤ {1, 2},
    FiniteSubsetLimit.proj ⟨{1}, by simp, Set.finite_singleton 1⟩ y = 0 ∧
      FiniteSubsetLimit.proj ⟨{2}, by simp, Set.finite_singleton 2⟩ y = 2 := by
  rintro ⟨y, h1, h2⟩
  let U : {U : Set ℕ // U ⊆ {1, 2} ∧ U.Finite} := ⟨{1, 2}, subset_rfl, Set.toFinite _⟩
  obtain ⟨p, ⟨u, hu⟩, ⟨v, hv⟩⟩ :=
    exists_poly_of_restrict_one_two (FiniteSubsetLimit.proj U y) 0 2 2
      ((FiniteSubsetLimit.restrict_proj (U := ⟨{1}, by simp, Set.finite_singleton 1⟩) (V := U)
        (by simp [U]) y).trans (h1.trans (map_zero _).symm))
      ((FiniteSubsetLimit.restrict_proj (U := ⟨{2}, by simp, Set.finite_singleton 2⟩) (V := U)
        (by simp [U]) y).trans (h2.trans (map_ofNat _ 2).symm))
  have hu1 := congrArg (eval 1) hu
  have hv1 := congrArg (eval 1) hv
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_add, eval_one] at hu1 hv1
  omega

end TauCeti.Examples
