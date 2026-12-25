/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Covering.Quotient
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import TauCeti.AlgebraicTopology.UniversalCover.Torus.Cover
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# Holomorphic lifts of a lattice quotient of the plane through a finite covering

Let `q : ℂ → B` be a holomorphic quotient covering map for the translations by a subgroup `L` of
`ℂ`, such as the projection onto a complex torus `ℂ ⧸ L`, and let `p : X → B` be a holomorphic
covering by a connected Riemann surface with one finite fibre. Then `q` lifts through `p` to a
holomorphic map `ℓ : ℂ → X` onto `X`, whose periods form a subgroup `Λ ≤ L` of finite index
(`IsCoveringMap.exists_mdifferentiable_lift_of_finite`).

The lift and its periods come from the classification of the coverings of a lattice quotient
(`IsCoveringMap.exists_continuousMap_comp_eq_and_apply_eq_apply_iff`,
`IsAddQuotientCoveringMap.relIndex_ne_zero_of_finite`). The lift is holomorphic because `p ∘ ℓ = q`
is holomorphic and `p` is injective near every point (`TauCeti.mdifferentiableAt_of_comp_of_injOn`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Proposition 1.33 (the
  lifting criterion).
-/

public section

open scoped Manifold ContDiff

namespace IsCoveringMap

variable {B X : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) 1 B]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [PreconnectedSpace X]
  {L : AddSubgroup ℂ} {q : ℂ → B} {p : X → B}

/-- **Holomorphic lift of a lattice quotient through a finite covering.** Let `q : ℂ → B` be a
holomorphic quotient covering map for the translations by `L`, and `p : X → B` a holomorphic
covering by a connected Riemann surface, one of whose fibres is finite. For any `v : ℂ` and any
point `x₀` of `X` over `q v`, there are a subgroup `Λ ≤ L` of finite index and a map `ℓ : ℂ → X`
onto `X` lifting `q` through `p`, with `ℓ v = x₀`, such that `ℓ z = ℓ w` exactly when `w - z ∈ Λ`.
The lift is holomorphic, hence also real `C¹`. -/
theorem exists_mdifferentiable_lift_of_finite (hp : IsCoveringMap p)
    (hpd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p) (hq : IsAddQuotientCoveringMap q L)
    (hqd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q) {v : ℂ} {x₀ : X} (hx₀ : p x₀ = q v) {y : B}
    (hfin : (p ⁻¹' {y}).Finite) :
    ∃ (Λ : AddSubgroup ℂ) (ℓ : ℂ → X), Λ ≤ L ∧ Λ.relIndex L ≠ 0 ∧ p ∘ ℓ = q ∧ ℓ v = x₀ ∧
      Function.Surjective ℓ ∧ (∀ z w, ℓ z = ℓ w ↔ w - z ∈ Λ) ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ℓ ∧ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ℓ := by
  obtain ⟨Λ, ℓ, hΛL, hℓ, hℓv, -, hℓs, hΛ⟩ :=
    hp.exists_continuousMap_comp_eq_and_apply_eq_apply_iff hq hx₀
  obtain ⟨w, rfl⟩ := hq.toIsQuotientMap.surjective y
  have hidx : Λ.relIndex L ≠ 0 := hq.relIndex_ne_zero_of_finite hℓ hΛ hfin
  -- The lift is holomorphic: `p ∘ ℓ = q` is holomorphic and `p` is locally injective.
  have hℓd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ℓ := fun z ↦ by
    obtain ⟨U, hUo, hzU, hUi⟩ := hp.isLocalHomeomorph.isLocallyInjective (ℓ z)
    refine TauCeti.mdifferentiableAt_of_comp_of_injOn ℓ.continuous.continuousAt (.of_forall hpd)
      ⟨U, hUo.mem_nhds hzU, hUi⟩ (.of_forall fun z' ↦ ?_)
    rw [hℓ]
    exact hqd z'
  refine ⟨Λ, ℓ, hΛL, hidx, hℓ, hℓv, hℓs, hΛ, hℓd, ?_⟩
  simpa only [modelWithCornersSelf_restrictScalars] using (hℓd.contMDiff (n := 1)).restrictScalars ℝ

end IsCoveringMap
