/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Spherical codes and kissing configurations

A *spherical code* in `ℝⁿ` with inner-product bound `s` is a finite set `C` of unit vectors of
`EuclideanSpace ℝ (Fin n)` such that `⟪x, y⟫ ≤ s` for any two distinct points `x, y ∈ C`. The
bound is asked of distinct points only. The parameter `s` is any real number: the empty set is a
code for every `s`, and for `s < -1` a code has at most one point, since two unit vectors have
inner product at least `-1`. For `0 ≤ θ ≤ π`, a code with bound `cos θ` is a code whose distinct
points are at angular distance at least `θ`.

A *kissing configuration* in `ℝⁿ` is a finite set `C` of points of norm `2` whose distinct points
are at distance at least `2`: the unit balls about the points of `C` touch the unit ball about the
origin and have pairwise disjoint interiors. Touching balls are allowed: the bound on the distance
is not strict. A finite set `C` is a kissing configuration exactly when the halved points
`x / 2`, `x ∈ C`, form a spherical code with bound `1 / 2`, since
`⟪x / 2, y / 2⟫ = (8 - ‖x - y‖ ^ 2) / 8` when `‖x‖ = ‖y‖ = 2`.

## Main definitions

* `TauCeti.IsSphericalCode C s`: `C` is a spherical code with inner-product bound `s`.
* `TauCeti.IsKissingConfiguration C`: `C` is a kissing configuration.

## Main statements

* `TauCeti.IsSphericalCode.card_le_one_of_lt_neg_one`: for `s < -1` a spherical code has at most
  one point.
* `TauCeti.isKissingConfiguration_iff_isSphericalCode_image`: `C` is a kissing configuration
  exactly when the halved points `x / 2`, `x ∈ C`, form a spherical code with bound `1 / 2`.

## References

* Henry Cohn, *Packing, coding, and ground states*, lecture notes (PCMI 2014), arXiv:1603.05202.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

/-- A spherical code in `ℝⁿ` with inner-product bound `s`: a finite set of unit vectors any two
distinct members of which have inner product at most `s`. For `-1 ≤ s ≤ 1` its distinct members
are at angular distance at least `arccos s`. -/
def IsSphericalCode {n : ℕ} (C : Finset (EuclideanSpace ℝ (Fin n))) (s : ℝ) : Prop :=
  (∀ x ∈ C, ‖x‖ = 1) ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ⟪x, y⟫_ℝ ≤ s

/-- A kissing configuration in `ℝⁿ`: the centres of unit balls that touch the unit ball about
the origin (centre at distance `2`) and whose interiors are pairwise disjoint (distinct centres at
distance at least `2`). -/
def IsKissingConfiguration {n : ℕ} (C : Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ x ∈ C, ‖x‖ = 2) ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ ‖x - y‖

variable {n : ℕ} {C : Finset (EuclideanSpace ℝ (Fin n))} {s : ℝ}
  {x y : EuclideanSpace ℝ (Fin n)}

/-! ### Spherical codes -/

/-- Unfolding lemma for `IsSphericalCode`. -/
theorem isSphericalCode_iff :
    IsSphericalCode C s ↔ (∀ x ∈ C, ‖x‖ = 1) ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ⟪x, y⟫_ℝ ≤ s :=
  Iff.rfl

/-- The points of a spherical code are unit vectors. -/
theorem IsSphericalCode.norm_eq_one (hC : IsSphericalCode C s) (hx : x ∈ C) : ‖x‖ = 1 :=
  (isSphericalCode_iff.mp hC).1 x hx

/-- Two distinct points of a spherical code with bound `s` have inner product at most `s`. -/
theorem IsSphericalCode.inner_le (hC : IsSphericalCode C s) (hx : x ∈ C) (hy : y ∈ C)
    (hxy : x ≠ y) : ⟪x, y⟫_ℝ ≤ s :=
  (isSphericalCode_iff.mp hC).2 x hx y hy hxy

/-- The empty set is a spherical code for every bound. -/
@[simp]
theorem isSphericalCode_empty (s : ℝ) :
    IsSphericalCode (∅ : Finset (EuclideanSpace ℝ (Fin n))) s :=
  isSphericalCode_iff.mpr ⟨by simp, by simp⟩

/-- A spherical code with bound `s < -1` has at most one point, since two unit vectors have inner
product at least `-1`. -/
theorem IsSphericalCode.card_le_one_of_lt_neg_one (hC : IsSphericalCode C s) (hs : s < -1) :
    C.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
  by_contra hxy
  have := neg_one_le_real_inner_of_norm_eq_one (hC.norm_eq_one hx) (hC.norm_eq_one hy)
  linarith [hC.inner_le hx hy hxy]

/-! ### Kissing configurations -/

/-- Unfolding lemma for `IsKissingConfiguration`. -/
theorem isKissingConfiguration_iff :
    IsKissingConfiguration C ↔ (∀ x ∈ C, ‖x‖ = 2) ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ ‖x - y‖ :=
  Iff.rfl

/-- The points of a kissing configuration have norm `2`. -/
theorem IsKissingConfiguration.norm_eq_two (hC : IsKissingConfiguration C) (hx : x ∈ C) :
    ‖x‖ = 2 :=
  (isKissingConfiguration_iff.mp hC).1 x hx

/-- Two distinct points of a kissing configuration are at distance at least `2`. -/
theorem IsKissingConfiguration.two_le_norm_sub (hC : IsKissingConfiguration C) (hx : x ∈ C)
    (hy : y ∈ C) (hxy : x ≠ y) : 2 ≤ ‖x - y‖ :=
  (isKissingConfiguration_iff.mp hC).2 x hx y hy hxy

/-- The empty set is a kissing configuration. -/
@[simp]
theorem isKissingConfiguration_empty :
    IsKissingConfiguration (∅ : Finset (EuclideanSpace ℝ (Fin n))) :=
  isKissingConfiguration_iff.mpr ⟨by simp, by simp⟩

/-- For two points of norm `2`, the halved points have inner product at most `1 / 2` exactly when
the points are at distance at least `2`: `⟪x / 2, y / 2⟫ = (8 - ‖x - y‖ ^ 2) / 8`. -/
private theorem inner_inv_two_smul_le_iff (hx : ‖x‖ = 2) (hy : ‖y‖ = 2) :
    ⟪(2 : ℝ)⁻¹ • x, (2 : ℝ)⁻¹ • y⟫_ℝ ≤ 1 / 2 ↔ 2 ≤ ‖x - y‖ := by
  have hsub := norm_sub_sq_real x y
  rw [hx, hy] at hsub
  rw [real_inner_smul_left, real_inner_smul_right, ← sq_le_sq₀ zero_le_two (norm_nonneg _), hsub]
  constructor <;> intro h <;> linarith

/-- **Kissing configurations are halved spherical codes.** A finite set `C` is a kissing
configuration exactly when the halved points `x / 2`, `x ∈ C`, form a spherical code with
inner-product bound `1 / 2`. -/
theorem isKissingConfiguration_iff_isSphericalCode_image :
    IsKissingConfiguration C ↔ IsSphericalCode (C.image ((2 : ℝ)⁻¹ • ·)) (1 / 2) := by
  have hinj : Function.Injective ((2 : ℝ)⁻¹ • · : EuclideanSpace ℝ (Fin n) → _) :=
    smul_right_injective _ (by norm_num)
  have hnorm (x : EuclideanSpace ℝ (Fin n)) : ‖(2 : ℝ)⁻¹ • x‖ = 1 ↔ ‖x‖ = 2 := by
    rw [norm_smul, norm_inv, Real.norm_two]
    constructor <;> intro h <;> linarith
  simp only [isKissingConfiguration_iff, isSphericalCode_iff, Finset.forall_mem_image,
    hinj.ne_iff, hnorm]
  refine and_congr_right fun h ↦ ?_
  exact forall₂_congr fun x hx ↦ forall₂_congr fun y hy ↦
    imp_congr_right fun _ ↦ (inner_inv_two_smul_le_iff (h x hx) (h y hy)).symm

end TauCeti
