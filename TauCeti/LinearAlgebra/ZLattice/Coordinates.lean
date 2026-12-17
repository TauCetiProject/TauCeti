/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Integral coordinates for discrete subgroups

A discrete subgroup of a finite-dimensional real vector space can have smaller rank
than the ambient dimension. Choose a lattice basis in its real span and extend
the inverse coordinate map to the ambient space.
-/

public section

open Set Module Submodule

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

/-- A discrete integer submodule is exactly the image of integer vectors under a
real linear map with a real linear left inverse. This includes the zero submodule. -/
theorem exists_integral_coordinates :
    ∃ (k : ℕ) (B : (Fin k → ℝ) →ₗ[ℝ] E) (D : E →ₗ[ℝ] (Fin k → ℝ)),
      D ∘ₗ B = LinearMap.id ∧ ∀ x, x ∈ L ↔ ∃ v : Fin k → ℤ, B (fun i ↦ v i) = x := by
  let W := span ℝ (L : Set E)
  let M := L.comap (W.subtype.restrictScalars ℤ)
  have : DiscreteTopology M := DiscreteTopology.preimage_of_continuous_injective
    (L : Set E) W.subtype.continuous_of_finiteDimensional W.subtype_injective
  have : IsZLattice ℝ M := by
    constructor
    change span ℝ (W.subtype ⁻¹' (L : Set E)) = ⊤
    rw [span_preimage_eq L.nonempty]
    · exact top_unique fun x _ ↦ x.property
    rw [range_subtype]
    exact subset_span
  let b := Module.finBasis ℤ M
  let e := (b.ofZLatticeBasis ℝ M).equivFun
  let B := W.subtype ∘ₗ e.symm.toLinearMap
  have hinj : Function.Injective B := W.subtype_injective.comp e.symm.injective
  obtain ⟨D, he⟩ := B.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have hb (y : M) : B (fun i ↦ (b.equivFun y i : ℝ)) = (y : W) := by
    have hc : (fun i ↦ (b.equivFun y i : ℝ)) = e y := by
      ext i
      simp only [e, Module.Basis.equivFun_apply, Module.Basis.ofZLatticeBasis_repr_apply]
    rw [hc, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e.symm_apply_apply,
      Submodule.subtype_apply]
  refine ⟨_, B, D, he, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · let y : M := ⟨⟨x, subset_span hx⟩, hx⟩
    exact ⟨b.equivFun y, hb y⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨y, rfl⟩ := b.equivFun.surjective v
    rw [hb]
    exact y.property

end Submodule
