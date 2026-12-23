/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Galois
public import TauCeti.NumberTheory.Padics.Complex.PreTilt.Basic
import TauCeti.Data.Nat.GCD
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Inertia
import TauCeti.NumberTheory.Padics.Complex.PreTilt.TransitiveAction

/-!
# Inertia on towers of roots of a uniformizer in the tilt of `𝓞_ℂ_[p]`

Let `K` be a finite extension of `ℚ_[p]` inside `PadicAlgCl p` with uniformizer `π`, and let `u` and
`v` be elements of the tilt of `𝓞_ℂ_[p]` whose untilts `u♯`, `v♯` satisfy `u♯ ^ e = π` and
`v♯ ^ e = u♯ ^ e`. Some element of the inertia group of `K`, even of
`Gal(PadicAlgCl p / K^{ur})`, maps `u` to `v`: at every level of the towers this is the
transitivity of `Gal(PadicAlgCl p / K^{ur})` on the roots of `X ^ (p ^ n * e) - π`, and the
compactness of the Galois group passes it to the limit.

## Main results

* `exists_algEquiv_maximalUnramifiedExtension_preTiltMap_eq_of_pow_eq_uniformizer` and
  `exists_mem_inertiaGroup_preTiltMap_eq_of_pow_eq_uniformizer`, in the namespace
  `TauCeti.PadicComplexInt`: transitivity on towers.

## Provenance

Adapted from `New.Lift.exists_tameChart` (`src/New/Congruences/Lifting/TameCharts.lean`) of
leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, which descends from grh-lean
(https://github.com/lsernau/grh-lean), Apache 2.0, Copyright 2026 Anthropic, PBC. There the
transitivity is proved by counting orbits of inertia; here it follows from the irreducibility of
`X ^ m - π` over `K^{ur}`
(`TauCeti.exists_algEquiv_maximalUnramifiedExtension_apply_eq_of_pow_eq_uniformizer`).
-/

public section

open Topology _root_.WittVector PadicAlgCl

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [hp : Fact p.Prime]

section LocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [Algebra K (PadicAlgCl p)]
  [IsScalarTower ℚ_[p] K (PadicAlgCl p)] {π : Kˣ} {e : ℕ} {u v : PreTilt 𝓞_ℂ_[p] p}

/-- Let `π` be a uniformizer of a finite extension `K` of `ℚ_[p]` inside `PadicAlgCl p`, and let `u`
and `v` be elements of the tilt of `𝓞_ℂ_[p]` whose untilts have the same `e`-th power `π`. Then
some automorphism of `PadicAlgCl p` over the maximal unramified extension of `K` maps `u` to
`v`. -/
theorem exists_algEquiv_maximalUnramifiedExtension_preTiltMap_eq_of_pow_eq_uniformizer
    (hπ : IsUniformizer K π)
    (hu : ((u.untilt ^ e : 𝓞_ℂ_[p]) : ℂ_[p]) = (algebraMap K (PadicAlgCl p) π : ℂ_[p]))
    (hv : v.untilt ^ e = u.untilt ^ e) :
    ∃ g : PadicAlgCl p ≃ₐ[maximalUnramifiedExtension K (PadicAlgCl p)] PadicAlgCl p,
      PreTilt.map p (galoisEquiv (g.restrictScalars K) : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]) u = v := by
  have : IsAlgClosure K (PadicAlgCl p) := ⟨inferInstance, .tower_top (K := ℚ_[p]) K⟩
  have : IsScalarTower ℚ_[p] (maximalUnramifiedExtension K (PadicAlgCl p)) (PadicAlgCl p) :=
    .to₁₃₄ ℚ_[p] K _ _
  obtain ⟨g, hg⟩ := exists_algEquiv_preTiltMap_eq_of_transitive hu hv fun _ _ _ ↦
    exists_algEquiv_maximalUnramifiedExtension_apply_eq_of_pow_eq_uniformizer hπ
  refine ⟨g, ?_⟩
  -- `galoisEquiv` only depends on the automorphism over `ℚ_[p]`.
  rw [← AlgEquiv.galoisEquiv_restrictScalars] at hg ⊢
  exact hg

/-- **Inertia is transitive on towers of roots of a uniformizer.** Let `π` be a uniformizer of a
finite extension `K` of `ℚ_[p]` inside `PadicAlgCl p`. If `u` and `v` in the tilt of `𝓞_ℂ_[p]`
satisfy `u♯ ^ e = π` and `v♯ ^ e = u♯ ^ e`, some element of the inertia group of `K` maps `u` to
`v`. -/
theorem exists_mem_inertiaGroup_preTiltMap_eq_of_pow_eq_uniformizer
    [ValuativeExtension ℚ_[p] K]
    (hπ : IsUniformizer K π)
    (hu : ((u.untilt ^ e : 𝓞_ℂ_[p]) : ℂ_[p]) = (algebraMap K (PadicAlgCl p) π : ℂ_[p]))
    (hv : v.untilt ^ e = u.untilt ^ e) :
    ∃ σ ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
      (PadicAlgCl p ≃ₐ[K] PadicAlgCl p),
      PreTilt.map p (galoisEquiv σ : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]) u = v := by
  obtain ⟨g, hg⟩ :=
    exists_algEquiv_maximalUnramifiedExtension_preTiltMap_eq_of_pow_eq_uniformizer hπ hu hv
  exact ⟨g.restrictScalars K, g.restrictScalars_mem_inertiaGroup, hg⟩

end LocalField

end TauCeti.PadicComplexInt
