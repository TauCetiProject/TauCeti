/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.TropicalVertex.Basic
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.Basic
public import Mathlib.Algebra.Algebra.Rat

/-!
# Tropical vertex wall spaces

An integral normal annihilating the geometric direction of an allowed positive degree defines
its line of homogeneous logarithmic fields. Brackets of such lines contract the integral normals
and vanish when the contracted normal is zero. When `ρ n = 0`, every integral normal
satisfies tangency, and its wall space in the allowed positive degree `n` is the span of
the field given by that normal.

Adapted from [Mei](https://github.com/yuma-mizuno-lean/Mei),
`Mei/Geometry/ScatteringDiagram/WallSpace/Logarithmic/Basic.lean` at commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.
-/

public section

noncomputable section

namespace TauCeti.TropicalVertex

variable {R Γ Λ : Type*} [CommRing R] [AddCommMonoid Γ] [AddCommMonoid Λ]
variable (d : PositiveDegrees Γ) (ρ : Γ →+ Λ)

/-- The character of a tangent integral normal, with values in the coefficient ring. -/
def integralCharacter {n : Γ} (hn : n ∈ d.monoid) (hn₀ : n ≠ 0) (m : Λ →+ ℤ)
    (hm : m (ρ n) = 0) : characters d ρ R n :=
  ⟨(Int.castAddHom R).comp m, (mem_characters_of_mem d ρ hn hn₀).mpr (by simp [hm])⟩

/-- A tangent integral normal acts as its image under the integer cast. -/
@[simp]
theorem integralCharacter_apply {n : Γ} (hn : n ∈ d.monoid) (hn₀ : n ≠ 0) (m : Λ →+ ℤ)
    (hm : m (ρ n) = 0) (v : Λ) :
    (integralCharacter d ρ hn hn₀ m hm : characters d ρ R n).val v = (m v : R) := (rfl)

/-- The zero integral normal gives the zero character. -/
@[simp]
theorem integralCharacter_zero {n : Γ} (hn : n ∈ d.monoid) (hn₀ : n ≠ 0) :
    integralCharacter (R := R) d ρ hn hn₀ 0 (by simp) = 0 := by
  apply Subtype.ext
  ext v
  simp

private def wallLine (n : Γ) (m : Λ →+ ℤ) : Submodule R (tropicalVertexLieAlgebra R d ρ) := by
  classical
  exact if h : (n ∈ d.monoid ∧ n ≠ 0) ∧ m (ρ n) = 0 then
    R ∙ single d ρ n (integralCharacter d ρ h.1.1 h.1.2 m h.2) else ⊥

private theorem wallLine_of_tangent {n : Γ} (hn : n ∈ d.monoid) (hn₀ : n ≠ 0) (m : Λ →+ ℤ)
    (hm : m (ρ n) = 0) :
    wallLine (R := R) d ρ n m = R ∙ single d ρ n (integralCharacter d ρ hn hn₀ m hm) := by
  simp [wallLine, hn, hn₀, hm]

/-- The bracket of fields from tangent integral normals is the field of their contracted normal. -/
theorem lie_integralCharacter {n n' : Γ} (hn : n ∈ d.monoid) (hn₀ : n ≠ 0)
    (hn' : n' ∈ d.monoid) (hn₀' : n' ≠ 0) (m m' : Λ →+ ℤ)
    (hm : m (ρ n) = 0) (hm' : m' (ρ n') = 0) :
    ⁅single d ρ n (integralCharacter d ρ hn hn₀ m hm : characters d ρ R n),
      single d ρ n' (integralCharacter (R := R) d ρ hn' hn₀' m' hm')⁆ =
      single d ρ (n + n') (integralCharacter d ρ (d.monoid.add_mem hn hn')
        (d.add_ne_zero hn hn' hn₀) (bracketCharacter ρ n n' m m')
        (bracketCharacter_apply_add_eq_zero ρ hm hm')) := by
  rw [lie_single_single]
  congr 1
  apply Subtype.ext
  exact bracketCharacter_ringHom_comp (Int.castRingHom R) ρ n n' m m'

private theorem lie_mem_wallLine {n n' : Γ} {m m' : Λ →+ ℤ} {x y : tropicalVertexLieAlgebra R d ρ}
    (hx : x ∈ wallLine d ρ n m) (hy : y ∈ wallLine d ρ n' m') :
    ⁅x, y⁆ ∈ wallLine d ρ (n + n') (bracketCharacter ρ n n' m m') := by
  classical
  by_cases hn : (n ∈ d.monoid ∧ n ≠ 0) ∧ m (ρ n) = 0
  swap
  · have hx₀ : x = 0 := by simpa [wallLine, hn] using hx
    simp [hx₀]
  by_cases hn' : (n' ∈ d.monoid ∧ n' ≠ 0) ∧ m' (ρ n') = 0
  swap
  · have hy₀ : y = 0 := by simpa [wallLine, hn'] using hy
    simp [hy₀]
  obtain ⟨⟨hn, hn₀⟩, hm⟩ := hn
  obtain ⟨⟨hn', hn₀'⟩, hm'⟩ := hn'
  rw [wallLine_of_tangent d ρ hn hn₀ m hm, Submodule.mem_span_singleton] at hx
  rw [wallLine_of_tangent d ρ hn' hn₀' m' hm', Submodule.mem_span_singleton] at hy
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := hy
  have hμ := bracketCharacter_apply_add_eq_zero ρ hm hm'
  rw [wallLine_of_tangent d ρ (d.monoid.add_mem hn hn') (d.add_ne_zero hn hn' hn₀) _ hμ,
    smul_lie, lie_smul, lie_integralCharacter d ρ hn hn₀ hn' hn₀' m m' hm hm']
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

variable [Algebra ℚ R]

private theorem wallLine_rescale (n : Γ) (m : Λ →+ ℤ) (c : ℤ) (hc : c ≠ 0) :
    wallLine (R := R) d ρ n (c • m) = wallLine d ρ n m := by
  classical
  have ht : (c • m) (ρ n) = 0 ↔ m (ρ n) = 0 := by simp [hc]
  by_cases hn : (n ∈ d.monoid ∧ n ≠ 0) ∧ m (ρ n) = 0
  · obtain ⟨⟨hn, hn₀⟩, hm⟩ := hn
    rw [wallLine_of_tangent d ρ hn hn₀ _ (ht.mpr hm), wallLine_of_tangent d ρ hn hn₀ m hm]
    have he : integralCharacter (R := R) d ρ hn hn₀ (c • m) (ht.mpr hm) =
        (c : R) • integralCharacter d ρ hn hn₀ m hm := by
      apply Subtype.ext
      ext v
      simp
    rw [he, map_smul]
    apply Submodule.span_singleton_smul_eq
    have hu : IsUnit (c : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hc)
    simpa using hu.map (algebraMap ℚ R)
  · simp [wallLine, hc, hn]

/-- Directed wall spaces given by integral-normal lines of the tropical vertex Lie algebra. -/
def wallSpaces : DirectedWallSpaces ρ (grading (R := R) d ρ) where
  wall := wallLine d ρ
  wall_le_piece n m := by
    classical
    by_cases h : (n ∈ d.monoid ∧ n ≠ 0) ∧ m (ρ n) = 0
    · rw [wallLine_of_tangent d ρ h.1.1 h.1.2 m h.2, Submodule.span_singleton_le_iff_mem]
      exact single_mem_grading _ _
    · simp [wallLine, h]
  zero_normal n := by
    classical
    by_cases h : n ∈ d.monoid ∧ n ≠ 0
    · rw [wallLine_of_tangent d ρ h.1 h.2 0 (by simp)]
      simp
    · simp [wallLine, h]
  nontangent n m hm := by simp [wallLine, hm]
  rescale := wallLine_rescale d ρ
  bracket_mem := lie_mem_wallLine d ρ

/-- A tangent normal in a nonzero allowed degree gives exactly the line of its logarithmic field. -/
theorem wallSpaces_wall_eq_span {n : Γ} (hn : n ∈ d.monoid) (hn₀ : n ≠ 0) (m : Λ →+ ℤ)
    (hm : m (ρ n) = 0) :
    (wallSpaces (R := R) d ρ).wall n m =
      R ∙ single d ρ n (integralCharacter d ρ hn hn₀ m hm) := wallLine_of_tangent d ρ hn hn₀ m hm

end TauCeti.TropicalVertex
