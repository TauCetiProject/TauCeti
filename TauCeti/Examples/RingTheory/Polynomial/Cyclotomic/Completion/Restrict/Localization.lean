/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Examples.RingTheory.Polynomial.Cyclotomic.Comaximal
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Restrict.Localization
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Naturality
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Units
import TauCeti.RingTheory.Polynomial.Cyclotomic.Factorial

/-!
# Checks for restriction to a comaximal part as a localization

* For `T = ∅` the restriction projector is `0` and the localization away from it is the zero
  ring.
* For `T = S` the restriction projector is `1` and the localization equivalence is the identity
  on the images of `R[q]^S`.
* Over `ℚ` the cyclotomic polynomials of the orders `1` and `2` are coprime, so the projector
  retaining the order `1` of `{1, 2}` is defined. It has value `1` at order one and `0` at order
  two.
* Over `ℚ`, the localization equivalence retaining the order `1` of `{1, 2}` sends `q` and `q ^ 2`
  to the retained `q` and `q ^ 2`.
* Retaining all orders, the localization equivalence sends `1 - q` to `1 - q`.
* Over `ℤ`, no ring map from the completion at `{1, 2}` localized away from `Φ₂` to the completion
  at `{1}` keeps `Φ₂`.
* Over `ℚ` the projector `e₁` retaining the order `1` of all positive orders is a nonzero
  idempotent, with restriction one at the order one and zero at every other order. Modulo `P_3` it
  is `(47 + 42q + 7q² - 23q³ - 18q⁴ + 17q⁵) / 72`.
* The element `(q - 1) e₁` is killed by every root evaluation, but its Taylor series at one is `X`,
  so it is nonzero: values cannot replace Taylor series. Modulo `P_3` it is
  `(-5 - 2q + 3q² + 5q³ + 2q⁴ - 3q⁵) / 12`.
-/

open Polynomial

namespace TauCeti.Examples

open CycloCompletion

/-- Over `ℚ` the cyclotomic polynomial of the order `1` is coprime to that of every order in
`{1, 2} \ {1}`, so the restriction projector retaining the order `1` of `{1, 2}` is defined. -/
example : ∀ m ∈ ({1} : Set ℕ), ∀ n ∈ ({1, 2} : Set ℕ) \ {1},
    IsCoprime (cyclotomic m ℚ) (cyclotomic n ℚ) := fun _ hm _ hn ↦
  cyclotomic.isCoprime_rat fun h ↦ hn.2 (h ▸ hm)

/-- For `T = ∅` the restriction projector is `0`, and the localization away from it is the zero
ring. -/
example {R : Type*} [CommRing R] (S : Set ℕ) :
    restrictProjector (R := R) (Set.empty_subset S) (by simp) = 0 ∧
      Subsingleton (Localization.Away
        (restrictProjector (R := R) (Set.empty_subset S) (by simp))) :=
  ⟨restrictProjector_empty _ _, (restrictLocalizationEquiv _ _).toEquiv.subsingleton⟩

/-- For `T = S` the restriction projector is `1`, and the localization equivalence is the identity
on the images of `R[q]^S`. -/
example {R : Type*} [CommRing R] (S : Set ℕ) (x : CycloCompletion R S) :
    restrictProjector (R := R) (subset_refl S) (by simp) = 1 ∧
      restrictLocalizationEquiv (R := R) (subset_refl S) (by simp) (algebraMap _ _ x) = x :=
  ⟨restrictProjector_self _ _, by rw [restrictLocalizationEquiv_algebraMap, restrict_rfl_apply]⟩

/-- Over `ℚ` on the orders `1` and `2`, the restriction projector retaining the order `1` has
value `1` at order one and `0` at order two. -/
example (hT : ∀ m ∈ ({1} : Set ℕ), ∀ n ∈ ({1, 2} : Set ℕ) \ {1},
      IsCoprime (cyclotomic m ℚ) (cyclotomic n ℚ)) :
    restrict ℚ (by simp : ({1} : Set ℕ) ⊆ {1, 2}) (restrictProjector (by simp) hT) = 1 ∧
      restrict ℚ (by simp : ({2} : Set ℕ) ⊆ {1, 2}) (restrictProjector (by simp) hT) = 0 := by
  refine ⟨restrict_restrictProjector _ _, ?_⟩
  have h := congrArg (restrict ℚ (by simp : ({2} : Set ℕ) ⊆ {1, 2} \ {1}))
    (restrict_sdiff_restrictProjector (by simp) hT)
  rwa [restrict_restrict, map_zero] at h

/-- Over `ℚ`, the localization equivalence retaining the order `1` of `{1, 2}` sends `q` and
`q ^ 2` to the retained `q` and `q ^ 2`. -/
example (hT : ∀ m ∈ ({1} : Set ℕ), ∀ n ∈ ({1, 2} : Set ℕ) \ {1},
      IsCoprime (cyclotomic m ℚ) (cyclotomic n ℚ)) :
    restrictLocalizationEquiv (by simp) hT (algebraMap _ _ (fromPoly ℚ {1, 2} X)) =
        fromPoly ℚ {1} X ∧
      restrictLocalizationEquiv (by simp) hT (algebraMap _ _ (fromPoly ℚ {1, 2} (X ^ 2))) =
        fromPoly ℚ {1} (X ^ 2) :=
  ⟨by rw [restrictLocalizationEquiv_algebraMap, restrict_fromPoly],
    by rw [restrictLocalizationEquiv_algebraMap, restrict_fromPoly]⟩

/-- Retaining all orders, the localization equivalence sends `1 - q` to `1 - q`. -/
example {R : Type*} [CommRing R] (S : Set ℕ) :
    restrictLocalizationEquiv (R := R) (subset_refl S) (by simp)
      (algebraMap _ _ (fromPoly R S (1 - X))) = fromPoly R S (1 - X) := by
  rw [restrictLocalizationEquiv_algebraMap, restrict_fromPoly]

/-- Over `ℤ`, no ring map from the completion at the orders `{1, 2}` localized away from `Φ₂` to
the completion at the order `1` keeps `Φ₂`. -/
example (f : Localization.Away (fromPoly ℤ {1, 2} (cyclotomic 2 ℤ)) →+* CycloCompletion ℤ {1}) :
    f (algebraMap _ _ (fromPoly ℤ {1, 2} (cyclotomic 2 ℤ))) ≠ fromPoly ℤ {1} (cyclotomic 2 ℤ) :=
  apply_algebraMap_fromPoly_ne (L := Localization.Away (fromPoly ℤ {1, 2} (cyclotomic 2 ℤ)))
    (Set.mem_singleton 1) not_isCoprime_cyclotomic_one_two f

section SingletonProjector

open PolyFamilyLimit

/-- Over `ℚ` the projector `e₁` retaining the order `1` of all positive orders is a nonzero
idempotent, with restriction one at the order one and zero at every other order. -/
example :
    let e₁ : CycloCompletion ℚ {n | 0 < n} := restrictProjector (T := {1}) (by simp)
      fun _ hm _ hk ↦ cyclotomic.isCoprime_rat fun h ↦ hk.2 (h ▸ hm)
    IsIdempotentElem e₁ ∧ e₁ ≠ 0 ∧ restrict ℚ (by simp : ({1} : Set ℕ) ⊆ {n | 0 < n}) e₁ = 1 ∧
      ∀ n (hn : 1 < n), restrict ℚ (Set.singleton_subset_iff.2 (by simp; omega) :
        ({n} : Set ℕ) ⊆ {m | 0 < m}) e₁ = 0 := by
  intro e₁
  have : Nontrivial (CycloCompletion ℚ {1}) := nontrivial_of_pos (Set.mem_singleton 1) Nat.one_pos
  refine ⟨isIdempotentElem_restrictProjector _ _,
    fun h ↦ (one_ne_zero : (1 : CycloCompletion ℚ {1}) ≠ 0) ?_,
    restrict_restrictProjector _ _, fun n hn ↦ ?_⟩
  · rw [← restrict_restrictProjector (R := ℚ) (S := {n | 0 < n}) (T := {1}) (by simp)
      fun _ hm _ hk ↦ cyclotomic.isCoprime_rat fun h ↦ hk.2 (h ▸ hm)]
    exact (congrArg _ h).trans (map_zero _)
  · have h := congrArg (restrict ℚ (Set.singleton_subset_iff.2 ⟨(by omega : 0 < n),
      by simp; omega⟩ : ({n} : Set ℕ) ⊆ {n | 0 < n} \ {1}))
      (restrict_sdiff_restrictProjector (R := ℚ) (S := {n | 0 < n}) (T := {1}) (by simp)
        fun _ hm _ hk ↦ cyclotomic.isCoprime_rat fun h ↦ hk.2 (h ▸ hm))
    rwa [restrict_restrict, map_zero] at h

/-- Modulo `P_3`, the projector `e₁` is `(47 + 42q + 7q² - 23q³ - 18q⁴ + 17q⁵) / 72`: one modulo
`Φ₁³` and zero modulo `Φ₂ Φ₃`. -/
example :
    proj (factorialIndex ℚ 3) (restrictProjector (T := {1}) (by simp)
        fun _ hm _ hk ↦ cyclotomic.isCoprime_rat fun h ↦ hk.2 (h ▸ hm)) =
      AdjoinRoot.mk _ (C (72⁻¹ : ℚ) * (47 + 42 * X + 7 * X ^ 2 - 23 * X ^ 3 - 18 * X ^ 4 +
        17 * X ^ 5)) := by
  have h72 : (72 : ℚ[X]) * C 72⁻¹ = 1 := by
    rw [← C_ofNat, ← C_mul, mul_inv_cancel₀ (by norm_num), C_1]
  have h2 : (2 : ℕ) ∈ ({n | 0 < n} : Set ℕ) \ {1} := by simp
  have h3 : (3 : ℕ) ∈ ({n | 0 < n} : Set ℕ) \ {1} := by simp
  refine (proj_eq_proj_of_isCoprime (f := ⟨cyclotomic 1 ℚ ^ 3,
    cyclotomic_pow_mem_cycloIndex (S := {n | 0 < n}) (by simp) 3⟩)
    (g := ⟨cyclotomic 2 ℚ * cyclotomic 3 ℚ, mul_mem (cyclotomic_mem_cycloIndex h2.1)
      (cyclotomic_mem_cycloIndex h3.1)⟩) (dvd_of_eq ?_) ?_ ?_ ?_).trans (proj_fromPoly _ _)
  · rw [coe_factorialIndex, neg_one_pow_mul_factorialPoly_eq_prod_cyclotomic,
      show Finset.Ioc 0 3 = {1, 2, 3} by decide,
      Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3)]
    norm_num
  · exact ((cyclotomic.isCoprime_rat (by norm_num)).pow_left).mul_right
      (cyclotomic.isCoprime_rat (by norm_num)).pow_left
  · rw [proj_fromPoly, ← proj_mk_restrict (T := {1}) (by simp)
      (cyclotomic_pow_mem_cycloIndex (Set.mem_singleton 1) 3), restrict_restrictProjector,
      map_one, eq_comm, ← map_one (AdjoinRoot.mk _), AdjoinRoot.mk_eq_mk]
    exact ⟨C 72⁻¹ * (17 * X ^ 2 + 33 * X + 25), by
      dsimp only; rw [cyclotomic_one]; linear_combination h72⟩
  · rw [proj_fromPoly, ← proj_mk_restrict Set.sdiff_subset (mul_mem (cyclotomic_mem_cycloIndex h2)
      (cyclotomic_mem_cycloIndex h3)), restrict_sdiff_restrictProjector, map_zero, eq_comm,
      AdjoinRoot.mk_eq_zero]
    exact ⟨C 72⁻¹ * (17 * X ^ 2 - 52 * X + 47), by
      dsimp only; rw [cyclotomic_two, cyclotomic_three]; ring⟩

/-- Every root evaluation kills `(q - 1) e₁`: at the order one because `q - 1` vanishes there, and
at every other order because `e₁` does. -/
example {B : Type*} [CommRing B] [Algebra ℚ B] {n : ℕ} (hn : 0 < n) (ζ : B)
    (hζ : aeval ζ (cyclotomic n ℚ) = 0) :
    evalRoot (S := {n | 0 < n}) hn ζ hζ (fromPoly ℚ _ (X - 1) *
      restrictProjector (T := {1}) (by simp)
        fun _ hm _ hk ↦ cyclotomic.isCoprime_rat fun h ↦ hk.2 (h ▸ hm)) = 0 := by
  rw [map_mul, evalRoot_fromPoly]
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [cyclotomic_one] at hζ
    rw [hζ, zero_mul]
  · rw [← evalRoot_restrict Set.sdiff_subset (⟨hn, hn1⟩ : n ∈ ({n | 0 < n} : Set ℕ) \ {1}),
      restrict_sdiff_restrictProjector, map_zero, mul_zero]

/-- Yet the Taylor series of `(q - 1) e₁` at one is `X`, so `(q - 1) e₁` is nonzero: root values
cannot replace Taylor series over `ℚ`. Modulo `P_3`, `(q - 1) e₁` is
`(-5 - 2q + 3q² + 5q³ + 2q⁴ - 3q⁵) / 12`: `q - 1` modulo `Φ₁³` and zero modulo `Φ₂ Φ₃`. -/
example :
    let e₁ : CycloCompletion ℚ {n | 0 < n} := restrictProjector (T := {1}) (by simp)
      fun _ hm _ hk ↦ cyclotomic.isCoprime_rat fun h ↦ hk.2 (h ▸ hm)
    taylorAt (S := {n | 0 < n}) (n := 1) (by simp) (1 : ℚ) (by simp)
        (fromPoly ℚ _ (X - 1) * e₁) = PowerSeries.X ∧
      fromPoly ℚ _ (X - 1) * e₁ ≠ 0 ∧
      proj (factorialIndex ℚ 3) (fromPoly ℚ _ (X - 1) * e₁) =
        AdjoinRoot.mk _ (C (12⁻¹ : ℚ) * (-5 - 2 * X + 3 * X ^ 2 + 5 * X ^ 3 + 2 * X ^ 4 -
          3 * X ^ 5)) := by
  intro e₁
  have h12 : (12 : ℚ[X]) * C 12⁻¹ = 1 := by
    rw [← C_ofNat, ← C_mul, mul_inv_cancel₀ (by norm_num), C_1]
  have h2 : (2 : ℕ) ∈ ({n | 0 < n} : Set ℕ) \ {1} := by simp
  have h3 : (3 : ℕ) ∈ ({n | 0 < n} : Set ℕ) \ {1} := by simp
  have hT : taylorAt (S := {n | 0 < n}) (n := 1) (by simp) (1 : ℚ) (by simp)
      (fromPoly ℚ _ (X - 1) * e₁) = PowerSeries.X := by
    rw [map_mul, taylorAt_fromPoly, ← taylorAt_restrict (Set.singleton_subset_iff.2
      (by simp : (1 : ℕ) ∈ {n | 0 < n})) (Set.mem_singleton 1), restrict_restrictProjector,
      map_one, mul_one]
    simp
  refine ⟨hT, fun h ↦ PowerSeries.X_ne_zero (by rw [← hT, h, map_zero]), ?_⟩
  refine (proj_eq_proj_of_isCoprime (f := ⟨cyclotomic 1 ℚ ^ 3,
    cyclotomic_pow_mem_cycloIndex (S := {n | 0 < n}) (by simp) 3⟩)
    (g := ⟨cyclotomic 2 ℚ * cyclotomic 3 ℚ, mul_mem (cyclotomic_mem_cycloIndex h2.1)
      (cyclotomic_mem_cycloIndex h3.1)⟩) (dvd_of_eq ?_) ?_ ?_ ?_).trans (proj_fromPoly _ _)
  · rw [coe_factorialIndex, neg_one_pow_mul_factorialPoly_eq_prod_cyclotomic,
      show Finset.Ioc 0 3 = {1, 2, 3} by decide,
      Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3)]
    norm_num
  · exact ((cyclotomic.isCoprime_rat (by norm_num)).pow_left).mul_right
      (cyclotomic.isCoprime_rat (by norm_num)).pow_left
  · rw [proj_fromPoly, map_mul, proj_fromPoly, ← proj_mk_restrict (T := {1}) (by simp)
      (cyclotomic_pow_mem_cycloIndex (Set.mem_singleton 1) 3), restrict_restrictProjector,
      map_one, mul_one, AdjoinRoot.mk_eq_mk]
    exact ⟨C 12⁻¹ * (3 * X ^ 2 + 7 * X + 7), by
      dsimp only; rw [cyclotomic_one]; linear_combination (-(X - 1)) * h12⟩
  · rw [proj_fromPoly, map_mul, proj_fromPoly, ← proj_mk_restrict Set.sdiff_subset
      (mul_mem (cyclotomic_mem_cycloIndex h2) (cyclotomic_mem_cycloIndex h3)),
      restrict_sdiff_restrictProjector, map_zero, mul_zero, eq_comm, AdjoinRoot.mk_eq_zero]
    exact ⟨C 12⁻¹ * (-(X - 1) * (3 * X - 5)), by
      dsimp only; rw [cyclotomic_two, cyclotomic_three]; ring⟩

end SingletonProjector

end TauCeti.Examples
