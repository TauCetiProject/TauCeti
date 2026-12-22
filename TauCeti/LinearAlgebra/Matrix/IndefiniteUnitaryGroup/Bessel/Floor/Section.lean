/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Heisenberg

/-!
# The sections of the isotropic cone of a floor

Let `R` be a commutative ring with involution, `h = splitGram ϱ T` the split form, for a hermitian
`T`, and `V_a` the span of the basis vectors of floor at least `a`, for `a < ϱ`. The **section** at
`c ∈ R` (`TauCeti.floorSection`) is the set of the isotropic vectors `y ∈ V_a` with `h(e_a, y) = c`,
that is with coordinate `c` at `e*_a`. For a unit `c` it is the orbit of `c e*_a` under the
Heisenberg group `𝒩_a` of floor `a`: the points `c n⁻¹ e*_a` (`TauCeti.floorSectionPoint`),
`n ∈ 𝒩_a`, are its points, each once.

## Main definitions

* `TauCeti.floorSection`: the section at `c`.
* `TauCeti.floorSectionPoint`: the point `c n⁻¹ e*_a`.

## Main results

* `TauCeti.star_floorSectionPoint_dotProduct_splitGram_mulVec`: the points `c n⁻¹ e*_a` are
  isotropic.
* `TauCeti.frameOrbitPoint_floorWeylElement_inv_mul`: `(w_a(c)⁻¹ n)⁻¹ e_a = c n⁻¹ e*_a`, for the
  Weyl element `w_a(c)` of floor `a`.
* `TauCeti.bijOn_floorSectionPoint_floorUnipotent`: for a unit `c`, `n ↦ c n⁻¹ e*_a` is a bijection
  from `𝒩_a` onto the section at `c`.

## Attribution

Adapted from https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6
(Apache 2.0), file `src/New/Spanning/Frames/QuadricVolumes.lean`, declaration
`New.Floors.sectionPoint`. That project descends from grh-lean
(https://github.com/lsernau/grh-lean, `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0,
Copyright 2026 Anthropic, PBC), whose file `grh/src/New/Spanning/Frames/QuadricVolumes.lean` has
`New.Floors.orbitPoint_floorWeyl_inv_mul`, here
`TauCeti.frameOrbitPoint_floorWeylElement_inv_mul`.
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

/-- **The section at a unit `c` is parametrised by the Heisenberg group.** For a hermitian `T` and
`a < ϱ`, the map `n ↦ c n⁻¹ e*_a` is a bijection from `𝒩_a` onto the section at `c`. -/
theorem bijOn_floorSectionPoint_floorUnipotent {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} (hT : T.IsHermitian) (a : Fin ϱ) (c : Rˣ) :
    Set.BijOn (floorSectionPoint (T := T) a (c : R)) (floorUnipotent ϱ T a)
      (floorSection T a (c : R)) := by
  -- inversion on `𝒩_a`, then the case `c = 1`, then multiplication by `c`
  have h_inv : Set.BijOn (·⁻¹) (floorUnipotent ϱ T a : Set (unitaryGroupOf (splitGram ϱ T)))
      (floorUnipotent ϱ T a) :=
    ⟨fun _ h ↦ inv_mem h, inv_injective.injOn, fun n hn ↦ ⟨n⁻¹, inv_mem hn, inv_inv n⟩⟩
  have h_one := bijOn_mulVec_eStar_floorUnipotent hT a
  simp only [star_single_inl_dotProduct_splitGram_mulVec,
    ← splitFloor_lt_iff_besselFloor_lt a.isLt.le] at h_one
  refine (Set.BijOn.comp (g := fun y : BesselIndex ϱ κ → R ↦ (c : R) • y) ?_
    (h_one.comp h_inv)).congr fun n _ ↦ (floorSectionPoint_def a (c : R) n).symm
  refine ⟨fun y ⟨h₀, h₂, h₁⟩ ↦ mem_floorSection.2 ⟨by simp [mulVec_smul, h₂], by simp [h₁],
    fun j hj ↦ by simp [h₀ j hj]⟩, fun x _ y _ hxy ↦ ?_, fun y hy ↦ ?_⟩
  · simpa [smul_smul] using congrArg ((↑c⁻¹ : R) • ·) hxy
  · obtain ⟨h₂, h₁, h₀⟩ := mem_floorSection.1 hy
    exact ⟨(↑c⁻¹ : R) • y, ⟨fun j hj ↦ by simp [h₀ j hj], by simp [mulVec_smul, h₂],
      by simp [h₁]⟩, by simp [smul_smul]⟩

end TauCeti
