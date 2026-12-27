/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GeneralLinearGroup.StableComponent.Countable
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Basic

/-!
# Point-norm limits of star homomorphisms on `K₁`

`K₁` is continuous for the point-norm topology on star homomorphisms of C⋆-algebras: if
`φₛ → ψ` pointwise along a filter, then for each class `x` of `K₁(A)`, eventually `(φₛ)_* x = ψ_* x`
(`TauCeti.UnitizationKOne.eventually_map_apply_eq_of_tendsto`), since the class map from the
general linear group over `B⁺` is locally constant.

## Main statements

* `TauCeti.UnitizationKOne.eventually_map_apply_eq_of_tendsto`: point-norm limits of star
  homomorphisms eventually induce the same map on each class of `K₁`.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Mathematical Sciences Research
  Institute Publications 5, Cambridge University Press (1998), 8.1.5.
-/

public section

noncomputable section

open Filter Topology Matrix

namespace TauCeti

namespace UnitizationKOne

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- **Point-norm continuity of `K₁`.** If star homomorphisms `φ s` converge pointwise to `ψ`
along a filter, then for every class `x` of `K₁(A)`, eventually `(φ s)_* x = ψ_* x`. -/
theorem eventually_map_apply_eq_of_tendsto {ι : Type*} {l : Filter ι} {φ : ι → A →⋆ₙₐ[ℂ] B}
    {ψ : A →⋆ₙₐ[ℂ] B} (h : ∀ a, Tendsto (fun s ↦ φ s a) l (𝓝 (ψ a)))
    (x : UnitizationKOne ℂ A) : ∀ᶠ s in l, map (φ s) x = map ψ x := by
  -- Topologize star homomorphisms by pointwise convergence.
  let _ : TopologicalSpace (A →⋆ₙₐ[ℂ] B) := .induced (fun θ a ↦ θ a) Pi.topologicalSpace
  have hφ : Tendsto φ l (𝓝 ψ) := by
    rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
    exact h
  obtain ⟨n, u, hu⟩ := StableComponentGroup.exists_mk (x : StableComponentGroup (Unitization ℂ A))
  let g : (A →⋆ₙₐ[ℂ] B) → GL (Fin n) (Unitization ℂ B) := fun θ ↦
    Units.map ((Unitization.starMap θ : Unitization ℂ A →+* Unitization ℂ B).mapMatrix
      (m := Fin n)).toMonoidHom u
  have hg : Continuous g := Unitization.continuous_units_map_starMap (φ := id)
    (fun a ↦ (continuous_apply a).comp continuous_induced_dom) u
  filter_upwards [((hg.tendsto ψ).comp hφ).eventually ((IsLocallyConstant.iff_eventually_eq _).1
    (StableComponentGroup.isLocallyConstant_mk n) (g ψ))] with s hs
  refine Subtype.ext ?_
  rw [coe_map, coe_map, ← hu, StableComponentGroup.map_mk, StableComponentGroup.map_mk]
  exact hs

end UnitizationKOne

end TauCeti
