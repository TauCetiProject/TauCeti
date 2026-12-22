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

## Main definition

* `TauCeti.floorSection`: the section at `c`.

## Main results

* `TauCeti.floorSectionPoint_apply_eStar`: for `n ∈ 𝒩_a`, the coordinate of `c n⁻¹ e*_a` at `e*_a`
  is `c`.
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

/-- For `n` in the Heisenberg group `𝒩_a`, the coordinate of `c n⁻¹ e*_a` at `e*_a` is `c`. -/
theorem floorSectionPoint_apply_eStar {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} (hT : T.IsHermitian) {a : Fin ϱ} (c : R)
    {n : unitaryGroupOf (splitGram ϱ T)} (hn : n ∈ floorUnipotent ϱ T a) :
    floorSectionPoint a c n (.inr (.inr a)) = c := by
  have h := ((bijOn_mulVec_eStar_floorUnipotent hT a).mapsTo (inv_mem hn)).2.2
  rw [star_single_inl_dotProduct_splitGram_mulVec] at h
  rw [floorSectionPoint_def, Pi.smul_apply, h, smul_eq_mul, mul_one]

/-- **The section at a unit `c` is parametrised by the Heisenberg group.** For a hermitian `T` and
`a < ϱ`, the map `n ↦ c n⁻¹ e*_a` is a bijection from `𝒩_a` onto the section at `c`. -/
theorem bijOn_floorSectionPoint_floorUnipotent {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} (hT : T.IsHermitian) (a : Fin ϱ) (c : Rˣ) :
    Set.BijOn (floorSectionPoint (T := T) a (c : R)) (floorUnipotent ϱ T a)
      (floorSection T a (c : R)) := by
  -- the bijection `(c, n) ↦ c n⁻¹ e*_a`, with the conditions on `y` in coordinates
  have h := bijOn_inv_floorWeylElement_mul_inv_mulVec_single_inl hT a
  simp only [star_single_inl_dotProduct_splitGram_mulVec,
    ← splitFloor_lt_iff_besselFloor_lt a.isLt.le] at h
  replace h := h.congr (f₂ := fun x ↦ floorSectionPoint a (x.1 : R) x.2) fun x _ ↦ by
    dsimp only
    rw [← frameOrbitPoint_floorWeylElement_inv_mul, frameOrbitPoint_def, besselFrame_castSucc]
  refine ⟨fun n hn ↦ ?_, fun n hn n' hn' hnn' ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨h₀, h₂, -⟩ := h.mapsTo (Set.mk_mem_prod (Set.mem_univ c) hn)
    exact mem_floorSection.2 ⟨h₂, floorSectionPoint_apply_eStar hT _ hn, h₀⟩
  · exact congrArg Prod.snd
      (h.injOn (Set.mk_mem_prod (Set.mem_univ c) hn) (Set.mk_mem_prod (Set.mem_univ c) hn') hnn')
  · -- the unit in the preimage of `y` is the coordinate of `y` at `e*_a`, which is `c`
    obtain ⟨h₂, h₁, h₀⟩ := mem_floorSection.1 hy
    obtain ⟨⟨c', n⟩, ⟨-, hn⟩, rfl⟩ := h.surjOn ⟨h₀, h₂, h₁ ▸ c.isUnit⟩
    have hc : c' = c := Units.ext ((floorSectionPoint_apply_eStar hT _ hn).symm.trans h₁)
    exact ⟨n, hn, by rw [hc]⟩

end TauCeti
