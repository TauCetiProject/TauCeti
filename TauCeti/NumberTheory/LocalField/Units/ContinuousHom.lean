/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Character

import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Valuations of continuous homomorphisms into the units of a local field

Let `L` be a nonarchimedean local field. The normalized valuation `v_L : Lˣ → ℤ` is continuous for
the discrete topology on `ℤ`, and `ℤ` has no nontrivial finite subgroups, so a continuous
homomorphism from a compact monoid into `Lˣ` takes values in `𝒪[L]ˣ`. For a continuous character
`χ : Kˣ → Lˣ` of a second nonarchimedean local field `K` this applies to the compact group
`U(K,0) = 𝒪[K]ˣ`, so that the valuation of `χ` is determined by its value at one uniformizer `π`
of `K`: `v_L(χ(x)) = v_K(x) · v_L(χ(π))`. In particular `χ` takes values in `𝒪[L]ˣ` as soon as
`χ(π)` does, for one uniformizer `π`; this is why conditions on characters stated at a chosen
uniformizer, such as `p`-adic integrality of the value of a character at a uniformizer, do not
depend on the choice.

## Main results

* `ContinuousMonoidHom.normalizedValuation_apply_eq_one_of_compactSpace`: a continuous
  homomorphism from a compact monoid into `Lˣ` takes values of normalized valuation `0`.
* `TauCeti.valuation_apply_eq_one_of_mem_unitFiltration_zero`: a continuous character
  `Kˣ → Lˣ` sends `𝒪[K]ˣ` into `𝒪[L]ˣ`.
* `TauCeti.normalizedValuation_apply_eq_zpow_of_isUniformizer`:
  `v_L(χ(x)) = v_K(x) · v_L(χ(π))`.
* `TauCeti.valuation_apply_eq_one_iff_forall_of_isUniformizer`: `χ(π)` is a unit of `𝒪[L]`
  exactly when every value of `χ` is.

The first result is the nonarchimedean counterpart of
`ContinuousMonoidHom.norm_apply_eq_one_of_compactSpace`.
-/

public section

noncomputable section

open ValuativeRel

namespace TauCeti

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

/-- **A continuous homomorphism from a compact monoid into `Lˣ` takes values of valuation `1`.**
The normalized valuation of its image is a compact, hence finite, submonoid of the torsion-free
group `ℤ`, so it is trivial. -/
theorem _root_.ContinuousMonoidHom.normalizedValuation_apply_eq_one_of_compactSpace {M : Type*}
    [Monoid M] [TopologicalSpace M] [CompactSpace M] (f : M →ₜ* Lˣ) (g : M) :
    normalizedValuation L (f g) = 1 := by
  let φ : M →* Multiplicative ℤ := (normalizedValuation L).comp f
  have hfin : (MonoidHom.mrange φ : Set (Multiplicative ℤ)).Finite := by
    rw [MonoidHom.coe_mrange]
    exact (isCompact_range
      ((continuous_normalizedValuation L).comp f.continuous)).finite_of_discrete
  exact (finite_powers.1 (hfin.subset (Submonoid.powers_le.2 ⟨g, rfl⟩))).eq_one'

/-- **A continuous character of `Kˣ` is integral on the units.** A continuous homomorphism
`χ : Kˣ → Lˣ` sends `𝒪[K]ˣ = U(K,0)` into `𝒪[L]ˣ`, since `U(K,0)` is compact. -/
theorem valuation_apply_eq_one_of_mem_unitFiltration_zero (χ : Kˣ →ₜ* Lˣ) {u : Kˣ}
    (hu : u ∈ unitFiltration K 0) : valuation L (χ u : L) = 1 := by
  rw [← normalizedValuation_eq_one_iff]
  exact (χ.comp (ContinuousMonoidHom.subgroupSubtype (unitFiltration K 0))
    ).normalizedValuation_apply_eq_one_of_compactSpace ⟨u, hu⟩

/-- **Valuations of the values of a continuous character.** If `χ : Kˣ → Lˣ` is continuous and
`π` is a uniformizer of `K`, then `v_L(χ(x)) = v_K(x) · v_L(χ(π))`. -/
theorem normalizedValuation_apply_eq_zpow_of_isUniformizer (χ : Kˣ →ₜ* Lˣ) {π : Kˣ}
    (hπ : IsUniformizer K π) (x : Kˣ) :
    normalizedValuation L (χ x) =
      normalizedValuation L (χ π) ^ (normalizedValuation K x).toAdd := by
  -- `v_L ∘ χ : Kˣ → ℤ` is trivial on `U(K,0)`, so it is the unramified character of `v_L(χ(π))`.
  let δ : Kˣ →* Multiplicative ℤ := (normalizedValuation L).comp χ.toMonoidHom
  have hδ (u : Kˣ) (hu : valuation K (u : K) = 1) : δ u = 1 :=
    (normalizedValuation_eq_one_iff _).2 <|
      valuation_apply_eq_one_of_mem_unitFiltration_zero χ ((mem_unitFiltration_zero u).2 hu)
  simpa [δ, unramifiedCharacter_apply] using apply_eq_unramifiedCharacter_of_isUniformizer hδ hπ x

/-- A continuous character `χ : Kˣ → Lˣ` sends one uniformizer to an element of valuation `1`
exactly when it sends every element of `Kˣ` to one. -/
theorem valuation_apply_eq_one_iff_forall_of_isUniformizer (χ : Kˣ →ₜ* Lˣ) {π : Kˣ}
    (hπ : IsUniformizer K π) :
    valuation L (χ π : L) = 1 ↔ ∀ x : Kˣ, valuation L (χ x : L) = 1 := by
  refine ⟨fun h x ↦ ?_, fun h ↦ h π⟩
  rw [← normalizedValuation_eq_one_iff] at h ⊢
  rw [normalizedValuation_apply_eq_zpow_of_isUniformizer χ hπ, h, one_zpow]

end TauCeti
