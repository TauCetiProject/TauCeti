/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Topology.Algebra.Group.SmoothCharacter

/-!
# Smooth complex characters with values in the unit circle

Let `G` be a topological group in which every element lies in a compact subgroup. The main example is
the additive group of a nonarchimedean local field, the union of its closed balls around `0`. A
smooth character of `G`, that is, one with open kernel, has values of finite order. So a smooth
character with values in `ℂˣ` is a continuous character with values in the unit circle.

## Main results

* `TauCeti.IsSmoothCharacter.exists_continuous_toUnits_comp_eq`: a smooth character `G → ℂˣ` comes
  from a continuous character with values in the unit circle.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer (2006), §1.6.
-/

public section

namespace TauCeti

/-- **A smooth character with values in `ℂˣ` is unitary and continuous**, if every element of the
group lies in a compact subgroup: it comes from a continuous character with values in the unit
circle. -/
theorem IsSmoothCharacter.exists_continuous_toUnits_comp_eq {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] {χ : G →* ℂˣ} (hχ : IsSmoothCharacter χ)
    (hG : ∀ x : G, ∃ K : Subgroup G, IsCompact (K : Set G) ∧ x ∈ K) :
    ∃ φ : G →* Circle, Continuous φ ∧ Circle.toUnits.comp φ = χ := by
  have hnorm (x : G) : (χ x : ℂ) ∈ Submonoid.unitSphere ℂ := by
    obtain ⟨K, hK, hx⟩ := hG x
    exact mem_sphere_zero_iff_norm.2
      ((Units.coeHom ℂ).isOfFinOrder (hχ.isOfFinOrder_of_mem_of_isCompact hK hx)).norm_eq_one
  -- `Circle` is by definition the submonoid `Submonoid.unitSphere ℂ`.
  let φ : G →* Circle := ((Units.coeHom ℂ).comp χ).codRestrict (Submonoid.unitSphere ℂ) hnorm
  have hφ (x : G) : (φ x : ℂ) = χ x := rfl
  refine ⟨φ, ?_, by ext; simp [hφ]⟩
  exact continuous_induced_rng.2
    ((isSmoothCharacter_iff_isLocallyConstant.1 hχ).comp Units.val).continuous

end TauCeti
