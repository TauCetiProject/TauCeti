/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Forms
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Parahoric
import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Root.Lemma
import TauCeti.RingTheory.MvPolynomial.FilteredLinearSubstitution

/-!
# Detecting low-defect coefficients in Levi translates

A least-height term among all Levi translates has nonpositive defect along every simple root
inside the Levi. It suffices to sample translates by representatives modulo the lower Iwahori:
a lower Iwahori element acts on the least-height coefficients by invertible diagonal scaling.
Consequently, if the possible least-height exponents lie in a prescribed finite set, their
coefficient tests bound the dimension of a space of forms.

The argument follows the least-height step of
`New.FrobeniusCycle.exists_finrank_defectConditions_le_volume` in
[`DefectCount.lean` of grh-lean][short-proof], using the root lemma
`FrobeniusCycle.defect_nonpos_of_least`.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/DefectCount.lean
-/

public section

open Finsupp IsLocalRing Matrix MvPolynomial

namespace TauCeti.FrobeniusCycle

variable {W K : Type*} [CommRing W] [IsLocalRing W] {N k : ℕ}

section Height

variable [CommRing K] (T : FrobeniusCycle W K N)

/-- Height on the variables of a Frobenius cycle: the row index at an even letter, and its
negative at an odd letter. -/
def heightWeight (x : Fin k × ZMod N) : ℝ :=
  if T.isEven x.2 then (x.1.val : ℝ) else -(x.1.val : ℝ)

/-- The height of a variable at an even letter. -/
@[simp] theorem heightWeight_of_isEven {s : ZMod N} (hs : T.isEven s = true) (i : Fin k) :
    T.heightWeight (i, s) = (i.val : ℝ) := by simp [heightWeight, hs]

/-- The height of a variable at an odd letter. -/
@[simp] theorem heightWeight_of_not_isEven {s : ZMod N} (hs : T.isEven s = false) (i : Fin k) :
    T.heightWeight (i, s) = -(i.val : ℝ) := by simp [heightWeight, hs]

end Height

variable [Field K] (T : FrobeniusCycle W K N) [CharP K T.p]

private theorem letterMatrix_forbidden_eq_zero {g : GL (Fin k) W}
    (hg : g ∈ parahoricSubgroup id (maximalIdeal W)) {s : ZMod N} {i j : Fin k}
    (h : T.isEven s = true ∧ i < j ∨ T.isEven s = false ∧ j < i) :
    T.letterMatrix s g i j = 0 := by
  simpa only [CharP.cast_eq_zero, zero_dvd_iff] using
    T.p_dvd_letterMatrix_of_mem_parahoricSubgroup hg h

private theorem letterMatrix_diag_ne_zero {g : GL (Fin k) W}
    (hg : g ∈ parahoricSubgroup id (maximalIdeal W)) (s : ZMod N) (i : Fin k) :
    T.letterMatrix s g i i ≠ 0 := by
  have hu : IsUnit (T.letterMatrix (k := k) s g) := (Group.isUnit g).map (T.letterMatrix s)
  have hd : (T.letterMatrix s g).det ≠ 0 := (hu.map Matrix.detMonoidHom).ne_zero
  have hprod : (∏ j, T.letterMatrix s g j j) ≠ 0 := by
    cases hs : T.isEven s
    · rw [← Matrix.det_of_isUpperTriangular]
      · exact hd
      · intro a b hab
        exact T.letterMatrix_forbidden_eq_zero hg (.inr ⟨hs, hab⟩)
    · rw [← Matrix.det_of_isLowerTriangular]
      · exact hd
      · intro a b hab
        exact T.letterMatrix_forbidden_eq_zero hg (.inl ⟨hs, hab⟩)
  exact fun hi ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ i) hi)

/-- A lower Iwahori translate does not kill an occurring coefficient of least height. -/
theorem coeff_twistedAction_ne_zero_of_mem_lowerIwahori {g : GL (Fin k) W}
    (hg : g ∈ parahoricSubgroup id (maximalIdeal W))
    {f : MvPolynomial (Fin k × ZMod N) K} {α : Fin k × ZMod N →₀ ℕ}
    (hα : f.coeff α ≠ 0)
    (hmin : ∀ β ∈ f.support, weight T.heightWeight α ≤ weight T.heightWeight β) :
    (T.twistedAction g f).coeff α ≠ 0 := by
  have := T.neZero
  let M := (blockDiagonal fun s ↦ T.letterMatrix s g)ᵀ
  have hM (i j : Fin k × ZMod N) (hne : i ≠ j) (hij : M i j ≠ 0) :
      T.heightWeight i + 1 ≤ T.heightWeight j := by
    obtain ⟨i, s⟩ := i
    obtain ⟨j, u⟩ := j
    have hsu : u = s := by
      by_contra h
      exact hij (by simp [M, blockDiagonal_apply, Ne.symm h])
    subst u
    have hne' : i ≠ j := fun h ↦ hne (by simp [h])
    have hij' : T.letterMatrix s g j i ≠ 0 := by simpa [M] using hij
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · have hs : T.isEven s = true := by
        cases hs : T.isEven s
        · exact (hij' (T.letterMatrix_forbidden_eq_zero hg (.inr ⟨hs, hlt⟩))).elim
        · rfl
      have h : i.val + 1 ≤ j.val := hlt
      simpa [hs] using (Nat.cast_le (α := ℝ)).mpr h
    · have hs : T.isEven s = false := by
        cases hs : T.isEven s
        · rfl
        · exact (hij' (T.letterMatrix_forbidden_eq_zero hg (.inl ⟨hs, hlt⟩))).elim
      have h : j.val + 1 ≤ i.val := hlt
      simp only [T.heightWeight_of_not_isEven hs]
      have hreal : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast h
      linarith
  rw [T.twistedAction_apply, polynomialAction_eq_linearSubst_transpose,
    f.coeff_linearSubst_eq_coeff_rescale_of_least_weight M T.heightWeight one_pos hM α hmin,
    coeff_rescale]
  exact mul_ne_zero (Finsupp.prod_ne_zero_iff.mpr fun x _ ↦
    pow_ne_zero _ (by simpa [M, blockDiagonal_apply] using
      T.letterMatrix_diag_ne_zero hg x.2 x.1)) hα

/-- A nonzero polynomial has a least-height coefficient among its Levi translates, visible
already at some representative modulo the lower Iwahori. Along any adjacent pair of rows of the
same Levi block, that exponent has nonpositive defect at every letter. The representatives
multiply the lower Iwahori factor on the right (`g = b * rep j`). -/
theorem exists_coeff_ne_zero_and_defect_nonpos {A J : Type*} (τ : Fin k → A)
    (rep : J → leviSubgroup τ W)
    (hrep : ∀ g : leviSubgroup τ W, ∃ j b, b ∈ parahoricSubgroup id (maximalIdeal W) ∧
      (g : GL (Fin k) W) = b * (rep j : GL (Fin k) W))
    {f : MvPolynomial (Fin k × ZMod N) K} (hf : f ≠ 0) :
    ∃ j α, (T.twistedAction (rep j) f).coeff α ≠ 0 ∧
      (∀ (g : leviSubgroup τ W) β, (T.twistedAction g f).coeff β ≠ 0 →
        weight T.heightWeight α ≤ weight T.heightWeight β) ∧
      ∀ (a b : Fin k), b.val = a.val + 1 → τ a = τ b → ∀ s, T.defect a b s α ≤ 0 := by
  classical
  have := T.neZero
  let S := {β | ∃ g : leviSubgroup τ W, (T.twistedAction g f).coeff β ≠ 0}
  have hS : S.Finite := (finite_of_degree_le f.totalDegree).subset fun β ⟨g, hg⟩ ↦
    (le_totalDegree (MvPolynomial.mem_support_iff.mpr hg)).trans
      (T.totalDegree_twistedAction_le g f)
  have hSne : S.Nonempty := by
    obtain ⟨β, hβ⟩ := support_nonempty.mpr hf
    exact ⟨β, 1, by simpa using MvPolynomial.mem_support_iff.mp hβ⟩
  obtain ⟨α, ⟨g, hg⟩, hmin⟩ := Set.exists_min_image S (weight T.heightWeight) hS hSne
  obtain ⟨j, b, hb, hgb⟩ := hrep g
  have hleast (g : leviSubgroup τ W) (β : Fin k × ZMod N →₀ ℕ)
      (hβ : (T.twistedAction g f).coeff β ≠ 0) :
      weight T.heightWeight α ≤ weight T.heightWeight β := hmin β ⟨g, hβ⟩
  have hα : (T.twistedAction (rep j) f).coeff α ≠ 0 := by
    -- Apply the inverse Iwahori factor to the translate with the known least term.
    have hne := T.coeff_twistedAction_ne_zero_of_mem_lowerIwahori (inv_mem hb) hg
      (fun β hβ ↦ hleast g β (MvPolynomial.mem_support_iff.mp hβ))
    have heq : b⁻¹ * (g : GL (Fin k) W) = (rep j : GL (Fin k) W) := by simp [hgb]
    rwa [← AlgHom.mul_apply, ← map_mul, heq] at hne
  refine ⟨j, α, hα, hleast, fun a b hab hlabel s ↦ ?_⟩
  apply T.defect_nonpos_of_least s (δ := T.heightWeight) _ _ hα
  · intro u
    have hab' : (b.val : ℝ) = (a.val : ℝ) + 1 := by exact_mod_cast hab
    cases hu : T.isEven u <;> simp [hu, hab']
  · intro h hh β hβ
    have hmem : h ∈ leviSubgroup τ W := by
      apply (mem_leviSubgroup τ).mpr
      intro i j hij
      have hoff : (i ≠ a ∧ i ≠ b) ∨ (j ≠ a ∧ j ≠ b) := by
        by_contra hn
        simp only [not_or, not_and_or, not_ne_iff] at hn
        rcases hn with ⟨hi | hi, hj | hj⟩ <;> simp_all
      rw [(mem_rootSL_iff.mp hh).1 i j hoff, Matrix.one_apply_ne (ne_of_apply_ne τ hij)]
    let h' : leviSubgroup τ W := ⟨h, hmem⟩
    apply hleast (h' * rep j) β
    simpa only [Subgroup.coe_mul, map_mul, AlgHom.mul_apply] using hβ

/-- Bound the dimension of a space of polynomials by counting only the exponents of its Levi
translates that have nonpositive defect along every adjacent pair inside a block. If all these
exponents lie in `E`, testing the coefficients at `E` once per lower Iwahori coset suffices.
The map `F` can be an injective packing of several forms into one polynomial. -/
theorem finrank_le_card_mul_card_of_defect_support {A J V : Type*} [Fintype J]
    [AddCommGroup V] [Module K V] (τ : Fin k → A) (rep : J → leviSubgroup τ W)
    (hrep : ∀ g : leviSubgroup τ W, ∃ j b, b ∈ parahoricSubgroup id (maximalIdeal W) ∧
      (g : GL (Fin k) W) = b * (rep j : GL (Fin k) W))
    (F : V →ₗ[K] MvPolynomial (Fin k × ZMod N) K) (hF : Function.Injective F)
    (E : Finset (Fin k × ZMod N →₀ ℕ))
    (hE : ∀ v j α, (T.twistedAction (rep j) (F v)).coeff α ≠ 0 →
      (∀ (a b : Fin k), b.val = a.val + 1 → τ a = τ b → ∀ s, T.defect a b s α ≤ 0) → α ∈ E) :
    Module.finrank K V ≤ Fintype.card J * E.card := by
  classical
  let tests : V →ₗ[K] (J × E → K) := LinearMap.pi fun x ↦
    (lcoeff (R := K) x.2.val).comp ((T.twistedAction (rep x.1)).toLinearMap.comp F)
  have hinj : Function.Injective tests := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hne
    have hv' : F v ≠ 0 := fun h ↦ hne (hF (h.trans F.map_zero.symm))
    obtain ⟨j, α, hα, _, hdefect⟩ := T.exists_coeff_ne_zero_and_defect_nonpos τ rep hrep hv'
    have hx := congrFun (LinearMap.mem_ker.mp hv) (j, ⟨α, hE v j α hα hdefect⟩)
    exact hα (by simpa only [tests, LinearMap.pi_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, lcoeff_apply, Pi.zero_apply] using hx)
  simpa only [Module.finrank_pi, Fintype.card_prod, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective hinj

end TauCeti.FrobeniusCycle
