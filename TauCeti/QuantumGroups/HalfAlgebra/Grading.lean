/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import TauCeti.Algebra.FreeAlgebra.Grading
public import TauCeti.QuantumGroups.HalfAlgebra.Basic
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.QuantumGroups.HalfAlgebra.WordPairing

/-!
# The multidegree grading of Lusztig's half algebra

The form on the free algebra pairs words of distinct multidegrees to zero. Its radical is
therefore homogeneous, so the word grading descends to the half algebra. The descended form is
perfect on each component over a field. In particular this gives the degreewise duality used to
construct canonical tensors from the half pairing.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser,
  1993, §1.2.
-/

public section

noncomputable section

open FreeAlgebra

namespace TauCeti

open TauCeti.GradedAlgebra (mem_wordSpan_self wordSpan wordSpan_single_eq_span_range
  wordSpan_single_zero)

variable {I R : Type*}

local notation "deg" => fun i : I => Finsupp.single i (1 : ℕ)
local notation "𝒯" => wordSpan R (ι R : I → FreeAlgebra R I) deg

section FreePairing

variable [CommSemiring R] [DecidableEq I] (χ : I → I → R)

/-- Distinct multidegree components of the free algebra are orthogonal for the free half pairing. -/
theorem freePairing_eq_zero_of_mem_wordSpan_of_ne {μ ν : I →₀ ℕ} (h : μ ≠ ν)
    {x y : FreeAlgebra R I} (hx : x ∈ 𝒯 μ) (hy : y ∈ 𝒯 ν) :
    freePairing χ x y = 0 := by
  rw [wordSpan_single_eq_span_range] at hx hy
  refine LinearMap.BilinForm.apply_eq_zero_of_mem_span ?_ hx hy
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  exact freePairing_list_prod_map_ι_eq_zero_of_multidegree_ne χ
    (fun he => h (u.property.symm.trans (he.trans v.property)))

variable (hχ : ∀ i j, χ i j = χ j i)

/-- Every multidegree component of an element of Lusztig's radical ideal belongs to the ideal. -/
theorem isHomogeneous_halfIdeal : (halfIdeal χ hχ).IsHomogeneous 𝒯 := by
  intro ν x hx
  rw [mem_halfIdeal, mem_halfRadical] at hx ⊢
  intro y
  exact ((freePairing χ).apply_decompose_left_eq_apply_decompose_right 𝒯
    (fun _ _ h _ ha _ hb ↦ freePairing_eq_zero_of_mem_wordSpan_of_ne χ h ha hb) ν x y).trans (hx _)

end FreePairing

variable [CommRing R] [DecidableEq I] (χ : I → I → R) (hχ : ∀ i j, χ i j = χ j i)

/-- The multidegree component of Lusztig's half algebra, obtained by descending the free grading. -/
abbrev halfGradedPiece : (I →₀ ℕ) → Submodule R (Half χ hχ) :=
  GradedAlgebra.quotientPiece 𝒯 (halfIdeal χ hχ)

/-- The half algebra is the internal direct sum of its multidegree components. -/
theorem isInternal_halfGradedPiece : DirectSum.IsInternal (halfGradedPiece χ hχ) :=
  GradedAlgebra.isInternal_quotientPiece 𝒯 _ (isHomogeneous_halfIdeal χ hχ)

instance : GradedAlgebra (halfGradedPiece χ hχ) :=
  (isInternal_halfGradedPiece χ hχ).gradedAlgebra

/-- An element of the half algebra lies in a multidegree component exactly when it has a
representative of that multidegree. -/
theorem mem_halfGradedPiece_iff {ν : I →₀ ℕ} {x : Half χ hχ} :
    x ∈ halfGradedPiece χ hχ ν ↔ ∃ a ∈ 𝒯 ν, halfMk χ hχ a = x := by
  simpa only [halfMk_def, Ideal.Quotient.mkₐ_eq_mk] using
    (GradedAlgebra.mem_quotientPiece_iff 𝒯 (halfIdeal χ hχ) (i := ν) (x := x))

/-- A homogeneous representative has a homogeneous image of the same degree. -/
theorem halfMk_mem_halfGradedPiece {ν : I →₀ ℕ} {x : FreeAlgebra R I} (hx : x ∈ 𝒯 ν) :
    halfMk χ hχ x ∈ halfGradedPiece χ hχ ν :=
  (mem_halfGradedPiece_iff χ hχ).2 ⟨x, hx, rfl⟩

/-- A simple generator has its simple multidegree. -/
theorem halfGenerator_mem_halfGradedPiece (i : I) :
    halfGenerator χ hχ i ∈ halfGradedPiece χ hχ (Finsupp.single i 1) := by
  rw [← halfMk_ι]
  exact halfMk_mem_halfGradedPiece χ hχ (mem_wordSpan_self (ι R) deg i)

/-- The projection to the half algebra preserves the multidegree. -/
def halfMkGraded : 𝒯 →ₐᵍ[R] halfGradedPiece χ hχ where
  toAlgHom := halfMk χ hχ
  map_mem := halfMk_mem_halfGradedPiece χ hχ

/-- The graded projection sends a free element to its class in the half algebra. -/
@[simp]
theorem halfMkGraded_apply (x : FreeAlgebra R I) :
    halfMkGraded χ hχ x = halfMk χ hχ x := (rfl)

/-- The multidegree component is the span of the images of words of that degree. -/
theorem halfGradedPiece_eq_wordSpan (ν : I →₀ ℕ) :
    halfGradedPiece χ hχ ν = wordSpan R (halfGenerator χ hχ) deg ν := by
  rw [GradedAlgebra.grade_eq_wordSpan (halfGradedPiece χ hχ) (halfGenerator χ hχ) deg
    (adjoin_range_halfGenerator χ hχ) (halfGenerator_mem_halfGradedPiece χ hχ)]

/-- Degree zero in the half algebra is the scalar line. -/
@[simp]
theorem halfGradedPiece_zero : halfGradedPiece χ hχ 0 = R ∙ 1 :=
  (halfGradedPiece_eq_wordSpan χ hχ 0).trans (wordSpan_single_zero R (halfGenerator χ hχ))

/-- The descended pairing is zero on elements of distinct multidegrees. -/
theorem halfPairing_eq_zero_of_mem_halfGradedPiece_of_ne {μ ν : I →₀ ℕ} (h : μ ≠ ν)
    {x y : Half χ hχ} (hx : x ∈ halfGradedPiece χ hχ μ) (hy : y ∈ halfGradedPiece χ hχ ν) :
    halfPairing χ hχ x y = 0 := by
  obtain ⟨a, ha, rfl⟩ := (mem_halfGradedPiece_iff χ hχ).mp hx
  obtain ⟨b, hb, rfl⟩ := (mem_halfGradedPiece_iff χ hχ).mp hy
  exact (halfPairing_halfMk χ hχ a b).trans (freePairing_eq_zero_of_mem_wordSpan_of_ne χ h ha hb)

/-- The augmentation vanishes on each nonzero multidegree component. -/
theorem halfAugmentation_eq_zero_of_mem {ν : I →₀ ℕ} (hν : ν ≠ 0) {x : Half χ hχ}
    (hx : x ∈ halfGradedPiece χ hχ ν) : halfAugmentation χ hχ x = 0 := by
  rw [← halfPairing_one_right]
  exact halfPairing_eq_zero_of_mem_halfGradedPiece_of_ne χ hχ hν hx (SetLike.one_mem_graded _)

/-- The pairing restricted to one multidegree component is nondegenerate. -/
theorem halfPairing_restrict_nondegenerate (ν : I →₀ ℕ) :
    ((halfPairing χ hχ).restrict (halfGradedPiece χ hχ ν)).Nondegenerate := by
  exact (halfPairing_nondegenerate χ hχ).restrict_of_orthogonal (halfGradedPiece χ hχ)
    (fun _ _ h _ hx _ hy ↦ halfPairing_eq_zero_of_mem_halfGradedPiece_of_ne χ hχ h hx hy) ν

/-- Over a field, Lusztig's form identifies each multidegree component with its linear dual. -/
instance {K : Type*} [Field K] (χ : I → I → K) (hχ : ∀ i j, χ i j = χ j i) (ν : I →₀ ℕ) :
    ((halfPairing χ hχ).restrict (halfGradedPiece χ hχ ν)).IsPerfPair := by
  have h := halfPairing_restrict_nondegenerate χ hχ ν
  exact LinearMap.IsPerfPair.of_injective
    (LinearMap.ker_eq_bot.mp h.ker_eq_bot) (LinearMap.ker_eq_bot.mp h.flip.ker_eq_bot)

end TauCeti
