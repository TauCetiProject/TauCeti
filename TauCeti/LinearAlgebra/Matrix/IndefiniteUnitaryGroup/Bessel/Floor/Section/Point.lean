/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Weyl.Basic

/-!
# The sections of the isotropic cone of a floor and the points `c n⁻¹ e*_a`

Let `R` be a commutative ring with involution and `h = splitGram ϱ T` the split form. For `a < ϱ`
let `V_a` be the span of the basis vectors of floor at least `a`. The **section** at `c ∈ R`
(`TauCeti.floorSection`) is the set of the isotropic vectors `y ∈ V_a` with `h(e_a, y) = c`, that is
with coordinate `c` at `e*_a`.

For `c ∈ R` and an element `n` of the unitary group of `h`, the vector `c n⁻¹ e*_a`
(`TauCeti.floorSectionPoint`) is isotropic, because `e*_a` is. When `c` is a unit, it is the image
of `e_a` under the inverse of `w_a(c)⁻¹ n`, for the Weyl element `w_a(c)` of floor `a`. So these
points describe the orbit of `e_a` under the elements `w_a(c)⁻¹ n`.

## Main definitions

* `TauCeti.floorSection`: the section at `c`.
* `TauCeti.floorSectionPoint`: the point `c n⁻¹ e*_a`.

## Main results

* `TauCeti.star_floorSectionPoint_dotProduct_splitGram_mulVec`: the points `c n⁻¹ e*_a` are
  isotropic.
* `TauCeti.frameOrbitPoint_floorWeylElement_inv_mul`: `(w_a(c)⁻¹ n)⁻¹ e_a = c n⁻¹ e*_a`.
* `TauCeti.frameOrbitPoint_splitWeylElement_mul`: `(w_p σ)⁻¹ e_a = (star p_a) σ⁻¹ e*_a` for the
  Weyl element `w_p` of the first `l > a` pairs.
* `TauCeti.floorSectionPoint_apply_eq_zero_of_splitFloor_lt`: the points `c n⁻¹ e*_a` with
  `n ∈ H_a` vanish on the floors below `a`.

## Attribution

Adapted from https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6
(Apache 2.0), file `src/New/Spanning/Frames/QuadricVolumes.lean`, declaration
`New.Floors.sectionPoint`. That project descends from grh-lean
(https://github.com/lsernau/grh-lean, `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0,
Copyright 2026 Anthropic, PBC), whose file `grh/src/New/Spanning/Frames/QuadricVolumes.lean` has
`New.Floors.orbitPoint_floorWeyl_inv_mul`, here
`TauCeti.frameOrbitPoint_floorWeylElement_inv_mul`. The last two results follow
`New.Floors.orbitPoint_weylElem_mul` and `New.Floors.sectionPoint_apply_eq_zero_of_floorOf_lt` in
the first of these files.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {μ : Type*} [Fintype μ] [DecidableEq μ]
  {T : Matrix μ μ R}

/-- The **section** at `c` of the isotropic cone of floor `a`: the vectors `y` that are isotropic
for the split form, have coordinate `h(e_a, y) = c` at `e*_a`, and are supported on the floors at
least `a`. -/
def floorSection (T : Matrix μ μ R) (a : Fin ϱ) (c : R) : Set (SplitIndex ϱ μ → R) :=
  {y | star y ⬝ᵥ splitGram ϱ T *ᵥ y = 0 ∧ y (.inr (.inr a)) = c ∧
    ∀ i, splitFloor i < (a : ℕ) → y i = 0}

omit [DecidableEq μ] in
@[simp]
theorem mem_floorSection {a : Fin ϱ} {c : R} {y : SplitIndex ϱ μ → R} :
    y ∈ floorSection T a c ↔ star y ⬝ᵥ splitGram ϱ T *ᵥ y = 0 ∧ y (.inr (.inr a)) = c ∧
      ∀ i, splitFloor i < (a : ℕ) → y i = 0 := Iff.rfl

/-- The point `c n⁻¹ e*_a`. For `n` in the Heisenberg group of floor `a` it is an isotropic vector
`y` with `h(e_a, y) = c`. -/
def floorSectionPoint (a : Fin ϱ) (c : R) (n : unitaryGroupOf (splitGram ϱ T)) :
    SplitIndex ϱ μ → R :=
  c • ((n⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (SplitIndex ϱ μ) R).val *ᵥ
    Pi.single (.inr (.inr a)) 1

/-- `floorSectionPoint a c n` is `c n⁻¹ e*_a`. -/
theorem floorSectionPoint_def (a : Fin ϱ) (c : R) (n : unitaryGroupOf (splitGram ϱ T)) :
    floorSectionPoint a c n =
      c • ((n⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (SplitIndex ϱ μ) R).val *ᵥ
        Pi.single (.inr (.inr a)) 1 := (rfl)

@[simp]
theorem floorSectionPoint_one (a : Fin ϱ) (c : R) :
    floorSectionPoint a c (1 : unitaryGroupOf (splitGram ϱ T)) =
      c • Pi.single (.inr (.inr a)) 1 := by
  rw [floorSectionPoint_def, inv_one, Subgroup.coe_one, Units.val_one, one_mulVec]

/-- The points are linear in `c`. -/
theorem smul_floorSectionPoint (a : Fin ϱ) (b c : R) (n : unitaryGroupOf (splitGram ϱ T)) :
    b • floorSectionPoint a c n = floorSectionPoint a (b * c) n := by
  simp [floorSectionPoint_def, mul_smul]

/-- `c (σ τ)⁻¹ e*_a = τ⁻¹ (c σ⁻¹ e*_a)`. -/
@[simp]
theorem floorSectionPoint_mul (a : Fin ϱ) (c : R) (σ τ : unitaryGroupOf (splitGram ϱ T)) :
    floorSectionPoint a c (σ * τ) =
      ((τ⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (SplitIndex ϱ μ) R).val *ᵥ
        floorSectionPoint a c σ := by
  simp only [floorSectionPoint_def, _root_.mul_inv_rev, Subgroup.coe_mul, Units.val_mul,
    ← mulVec_mulVec, mulVec_smul]

/-- The points `c n⁻¹ e*_a` are isotropic for the split form. -/
@[simp]
theorem star_floorSectionPoint_dotProduct_splitGram_mulVec (a : Fin ϱ) (c : R)
    (n : unitaryGroupOf (splitGram ϱ T)) :
    star (floorSectionPoint a c n) ⬝ᵥ splitGram ϱ T *ᵥ floorSectionPoint a c n = 0 := by
  rw [floorSectionPoint_def, ← mulVec_smul,
    mem_unitaryGroupOf_iff_forall_dotProduct.mp n⁻¹.property]
  simp [mulVec_smul]

/-- For `n` in the unitary group and the Weyl element `w_a(c)`, the vector `(w_a(c)⁻¹ n)⁻¹ e_a` is
the point `c n⁻¹ e*_a`. -/
theorem frameOrbitPoint_floorWeylElement_inv_mul {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} (a : Fin ϱ) (c : Rˣ)
    (n : unitaryGroupOf (splitGram ϱ T)) :
    frameOrbitPoint a.castSucc ((floorWeylElement T a c)⁻¹ * n) =
      floorSectionPoint a (c : R) n := by
  rw [frameOrbitPoint_mul, frameOrbitPoint_def, inv_inv, besselFrame_castSucc,
    floorWeylElement_mulVec_single_inl, mulVec_smul, floorSectionPoint_def]

section Bessel

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- A point `c n⁻¹ e*_a` with `n ∈ H_a` vanishes on the floors below `a`. -/
theorem floorSectionPoint_apply_eq_zero_of_splitFloor_lt {a : Fin ϱ} (c : R)
    {n : unitaryGroupOf (splitGram ϱ T)} (hn : n ∈ floorFixingSubgroup ϱ T a)
    {i : BesselIndex ϱ κ} (hi : splitFloor i < a) : floorSectionPoint a c n i = 0 := by
  rw [floorSectionPoint_def, mulVec_single_one, Pi.smul_apply, col_apply,
    apply_eq_zero_of_mem_floorFixingSubgroup_of_not_le (inv_mem hn) hi.not_ge (by simp), smul_zero]

/-- For `a < l`, the vector `(w_p σ)⁻¹ e_a` is the point `(star p_a) σ⁻¹ e*_a`. -/
theorem frameOrbitPoint_splitWeylElement_mul {l : ℕ} (p : Fin ϱ → Rˣ) {a : Fin ϱ}
    (ha : (a : ℕ) < l) (σ : unitaryGroupOf (splitGram ϱ T)) :
    frameOrbitPoint a.castSucc (splitWeylElement l p T * σ) =
      floorSectionPoint a ((star (p a) : Rˣ) : R) σ := by
  have h : frameOrbitPoint a.castSucc (splitWeylElement l p T) =
      ((star (p a) : Rˣ) : R) • Pi.single (.inr (.inr a)) 1 := by
    rw [frameOrbitPoint_def, besselFrame_castSucc, splitWeylElement_inv, coe_splitWeylElement,
      mulVec_single_one]
    ext (b | b | b)
    · by_cases hb : b = a <;> simp [hb, ha]
    · simp
    · by_cases hb : b = a <;> simp [hb, ha]
  rw [frameOrbitPoint_mul, h, mulVec_smul, floorSectionPoint_def]

end Bessel

end TauCeti
