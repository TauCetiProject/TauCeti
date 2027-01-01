/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.TraceSq
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Squared-trace classification of elements of `PSL(2, ℂ)`

The squared trace `traceSq : PSL(2, ℂ) → ℂ` descends from `SL(2, ℂ)` and classifies the
nonidentity elements of `PSL(2, ℂ)`:

* `traceSq = 4`: the identity or a parabolic element;
* `traceSq` is a real number in `[0, 4)`: a noncentral elliptic element;
* `traceSq` is a real number greater than `4`: a hyperbolic element;
* `traceSq` is not a nonnegative real number: a loxodromic element.

This file records the definitions, the parabolic criterion `IsParabolic g ↔ traceSq g = 4 ∧ g ≠ 1`,
the five-way classification of elements, and the disjointness of the parabolic branch from the
elliptic, hyperbolic and loxodromic branches.

## Main results

* `Matrix.ProjectiveSpecialLinearGroup.IsElliptic`, `IsHyperbolic`, `IsLoxodromic`: the
  noncentral elliptic, hyperbolic and loxodromic branches, defined through `traceSq`.
* `Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_traceSq_eq_four`,
  `...eq_one_or_isParabolic_of_traceSq_eq_four`,
  `...traceSq_eq_four_iff`: the parabolic trace criterion.
* `eq_one_or_isParabolic_or_isElliptic_or_isHyperbolic_or_isLoxodromic`:
  every element is the identity, parabolic, elliptic, hyperbolic or loxodromic.
* `...IsParabolic.not_isElliptic`, `...IsParabolic.not_isHyperbolic`,
  `...IsParabolic.not_isLoxodromic`: the parabolic branch is disjoint from the other three.
-/

public section

noncomputable section

open scoped MatrixGroups

namespace Matrix.ProjectiveSpecialLinearGroup

variable {g : PSL(2, ℂ)}

/-- A noncentral elliptic element of `PSL(2, ℂ)`: its squared trace is a real number in `[0, 4)`.
The identity (squared trace `4`) is not elliptic in this sense. -/
def IsElliptic (g : PSL(2, ℂ)) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ r < 4 ∧ traceSq g = (r : ℂ)

/-- A hyperbolic element of `PSL(2, ℂ)`: its squared trace is a real number greater than `4`. -/
def IsHyperbolic (g : PSL(2, ℂ)) : Prop :=
  ∃ r : ℝ, 4 < r ∧ traceSq g = (r : ℂ)

/-- A loxodromic element of `PSL(2, ℂ)`: its squared trace is not a nonnegative real number. -/
def IsLoxodromic (g : PSL(2, ℂ)) : Prop :=
  ¬ ∃ r : ℝ, 0 ≤ r ∧ traceSq g = (r : ℂ)

/-- The squared trace of a transvection `upperRightHom x` is `4`. -/
private lemma traceSq_upperRightHom (x : ℂ) : traceSq (upperRightHom x) = 4 := by
  rw [upperRightHom_apply, traceSq_mk, SpecialLinearGroup.transvection_coe]
  simp
  norm_num

/-- An element of `PSL(2, ℂ)` with squared trace `4` is the identity or parabolic. -/
theorem eq_one_or_isParabolic_of_traceSq_eq_four (h : traceSq g = 4) :
    g = 1 ∨ IsParabolic g := by
  induction g using QuotientGroup.induction_on with | H A =>
    rw [traceSq_mk] at h
    exact eq_one_or_isParabolic_of_trace_sq_eq_four h

/-- **Parabolic trace criterion**: an element of `PSL(2, ℂ)` is parabolic exactly when its
squared trace is `4` and it is not the identity. -/
theorem isParabolic_iff_traceSq_eq_four :
    IsParabolic g ↔ traceSq g = 4 ∧ g ≠ 1 := by
  constructor
  · intro hg
    refine ⟨?_, ?_⟩
    · obtain ⟨σ, x, _hx, rfl⟩ := isParabolic_iff_exists_conj_upperRightHom.mp hg
      rw [traceSq_conj]
      exact traceSq_upperRightHom x
    · intro h
      have hone : IsOfFinOrder (1 : PSL(2, ℂ)) :=
        isOfFinOrder_iff_pow_eq_one.mpr ⟨1, by norm_num, by simp⟩
      rw [h] at hg
      exact hg.not_isOfFinOrder hone
  · rintro ⟨htr, hne⟩
    exact (eq_one_or_isParabolic_of_traceSq_eq_four htr).resolve_left hne

/-- The squared trace is `4` exactly for the identity and the parabolic elements. -/
theorem traceSq_eq_four_iff : traceSq g = 4 ↔ g = 1 ∨ IsParabolic g := by
  constructor
  · exact eq_one_or_isParabolic_of_traceSq_eq_four
  · rintro (rfl | hg)
    · exact traceSq_one
    · exact (isParabolic_iff_traceSq_eq_four.mp hg).1

/-- Every element of `PSL(2, ℂ)` is the identity, parabolic, elliptic, hyperbolic or
loxodromic. -/
theorem eq_one_or_isParabolic_or_isElliptic_or_isHyperbolic_or_isLoxodromic (g : PSL(2, ℂ)) :
    g = 1 ∨ IsParabolic g ∨ IsElliptic g ∨ IsHyperbolic g ∨ IsLoxodromic g := by
  by_cases hreal : ∃ r : ℝ, traceSq g = (r : ℂ)
  · obtain ⟨r, hr⟩ := hreal
    by_cases hr0 : 0 ≤ r
    · by_cases hr4 : r < 4
      · exact Or.inr (Or.inr (Or.inl ⟨r, hr0, hr4, hr⟩))
      · have hr4' : 4 ≤ r := le_of_not_gt hr4
        by_cases heq : r = 4
        · subst heq
          exact (traceSq_eq_four_iff.mp hr).elim Or.inl (fun h => Or.inr (Or.inl h))
        · have hgt : 4 < r := lt_of_le_of_ne hr4' (Ne.symm heq)
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hgt, hr⟩)))
    · have hneg : r < 0 := lt_of_not_ge hr0
      refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      rintro ⟨s, hs0, hsr⟩
      have hEq : s = r := Complex.ofReal_injective (by rw [← hsr, hr])
      linarith [hneg, hs0, hEq]
  · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    rintro ⟨r, -, hr⟩
    exact hreal ⟨r, hr⟩

/-- A parabolic element is not elliptic. -/
theorem IsParabolic.not_isElliptic (hg : IsParabolic g) : ¬ IsElliptic g := by
  rintro ⟨r, _hr0, hr4, hr⟩
  have h4 := (isParabolic_iff_traceSq_eq_four.mp hg).1
  have h4' : traceSq g = ((4 : ℝ) : ℂ) := by simpa using h4
  have hEq : (4 : ℝ) = r := Complex.ofReal_injective (by rw [← h4', hr])
  linarith

/-- A parabolic element is not hyperbolic. -/
theorem IsParabolic.not_isHyperbolic (hg : IsParabolic g) : ¬ IsHyperbolic g := by
  rintro ⟨r, h4r, hr⟩
  have h4 := (isParabolic_iff_traceSq_eq_four.mp hg).1
  have h4' : traceSq g = ((4 : ℝ) : ℂ) := by simpa using h4
  have hEq : (4 : ℝ) = r := Complex.ofReal_injective (by rw [← h4', hr])
  linarith

/-- A parabolic element is not loxodromic. -/
theorem IsParabolic.not_isLoxodromic (hg : IsParabolic g) : ¬ IsLoxodromic g := by
  intro hlox
  apply hlox
  refine ⟨4, by norm_num, ?_⟩
  exact (isParabolic_iff_traceSq_eq_four.mp hg).1

end Matrix.ProjectiveSpecialLinearGroup

end

end
