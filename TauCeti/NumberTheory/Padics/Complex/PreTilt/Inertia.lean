/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Galois
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.TameSubgroup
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
compactness of the Galois group passes it to the limit. For `K = ℚ_[p]` and `π = p` this gives
elements of `PadicAlgCl.tameSubgroup f ϖ`.

## Main results

* `TauCeti.PadicComplexInt.exists_algEquiv_maximalUnramifiedExtension_preTiltMap_eq`,
  `TauCeti.PadicComplexInt.exists_mem_inertiaGroup_preTiltMap_eq`: transitivity on towers.
* `TauCeti.PadicComplexInt.mem_tameSubgroup_of_preTiltMap_eq`,
  `TauCeti.PadicComplexInt.exists_mem_tameSubgroup_map_teichmuller_eq`: for `u♯ = ϖ` and
  `ε♯ = 1`, every `[ε] ^ l [u]` is the image of `[u]` under an element of
  `PadicAlgCl.tameSubgroup f ϖ`.

## Provenance

Adapted from `New.Lift.exists_tameChart` (`src/New/Congruences/Lifting/TameCharts.lean`) of
leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, which descends from grh-lean
(https://github.com/lsernau/grh-lean), Apache 2.0, Copyright 2026 Anthropic, PBC. There the
transitivity is proved by counting orbits of inertia; here it follows from the irreducibility of
`X ^ m - π` over `K^{ur}` (`TauCeti.exists_algEquiv_maximalUnramifiedExtension_apply_eq`).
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
theorem exists_algEquiv_maximalUnramifiedExtension_preTiltMap_eq (hπ : IsUniformizer K π)
    (hu : ((u.untilt ^ e : 𝓞_ℂ_[p]) : ℂ_[p]) = (algebraMap K (PadicAlgCl p) π : ℂ_[p]))
    (hv : v.untilt ^ e = u.untilt ^ e) :
    ∃ g : PadicAlgCl p ≃ₐ[maximalUnramifiedExtension K (PadicAlgCl p)] PadicAlgCl p,
      PreTilt.map p (galoisEquiv (g.restrictScalars K) : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]) u = v := by
  have : IsAlgClosure K (PadicAlgCl p) := ⟨inferInstance, .tower_top (K := ℚ_[p]) K⟩
  have : IsScalarTower ℚ_[p] (maximalUnramifiedExtension K (PadicAlgCl p)) (PadicAlgCl p) :=
    .to₁₃₄ ℚ_[p] K _ _
  obtain ⟨g, hg⟩ := exists_algEquiv_preTiltMap_eq_of_transitive hu hv fun _ _ _ ↦
    exists_algEquiv_maximalUnramifiedExtension_apply_eq hπ
  refine ⟨g, ?_⟩
  -- `galoisEquiv` only depends on the automorphism over `ℚ_[p]`.
  rw [← AlgEquiv.galoisEquiv_restrictScalars] at hg ⊢
  exact hg

/-- **Inertia is transitive on towers of roots of a uniformizer.** Let `π` be a uniformizer of a
finite extension `K` of `ℚ_[p]` inside `PadicAlgCl p`. If `u` and `v` in the tilt of `𝓞_ℂ_[p]`
satisfy `u♯ ^ e = π` and `v♯ ^ e = u♯ ^ e`, some element of the inertia group of `K` maps `u` to
`v`. -/
theorem exists_mem_inertiaGroup_preTiltMap_eq [ValuativeExtension ℚ_[p] K]
    (hπ : IsUniformizer K π)
    (hu : ((u.untilt ^ e : 𝓞_ℂ_[p]) : ℂ_[p]) = (algebraMap K (PadicAlgCl p) π : ℂ_[p]))
    (hv : v.untilt ^ e = u.untilt ^ e) :
    ∃ σ ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
      (PadicAlgCl p ≃ₐ[K] PadicAlgCl p),
      PreTilt.map p (galoisEquiv σ : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]) u = v := by
  obtain ⟨g, hg⟩ := exists_algEquiv_maximalUnramifiedExtension_preTiltMap_eq hπ hu hv
  exact ⟨g.restrictScalars K, g.restrictScalars_mem_inertiaGroup, hg⟩

end LocalField

/-- An element `σ` of inertia that maps `u` to `v` with `v♯ = u♯` lies in `tameSubgroup f ϖ`,
`f ≠ 0`, if `u♯ = ϖ` in `ℂ_[p]`. -/
theorem mem_tameSubgroup_of_preTiltMap_eq {f : ℕ} (hf : f ≠ 0) {ϖ : PadicAlgCl p}
    {u v : PreTilt 𝓞_ℂ_[p] p} (hϖ : ((u.untilt : 𝓞_ℂ_[p]) : ℂ_[p]) = (ϖ : ℂ_[p]))
    (hv : v.untilt = u.untilt) {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hσ : σ ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
      (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
    (hσu : PreTilt.map p (galoisEquiv σ : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]) u = v) :
    σ ∈ PadicAlgCl.tameSubgroup f ϖ := by
  refine PadicAlgCl.mem_tameSubgroup.mpr ⟨fun _ hζ ↦
    PadicAlgCl.apply_eq_self_of_mem_inertiaGroup hσ
      (hp.out.coprime_iff_not_dvd.mp (Nat.coprime_pow_sub_one hp.out.ne_zero hf)) hζ,
    (galoisEquiv_eq_self_iff_apply_eq_of_coe_eq hϖ σ).mp ?_⟩
  have h1 := congrArg PreTilt.untilt hσu
  rw [PreTilt.untilt_natural, hv] at h1
  simpa using h1

/-- Let `u` in the tilt of `𝓞_ℂ_[p]` satisfy `u♯ ^ e = p` and `u♯ = ϖ` in `ℂ_[p]`, and
let `ε♯ = 1`. Then every `[ε] ^ l [u]` is the image of `[u]` under an element of
`tameSubgroup f ϖ`, `f ≠ 0`. -/
theorem exists_mem_tameSubgroup_map_teichmuller_eq {f e : ℕ} (hf : f ≠ 0)
    {u : PreTilt 𝓞_ℂ_[p] p} (hu : u.untilt ^ e = (p : 𝓞_ℂ_[p])) {ϖ : PadicAlgCl p}
    (hϖ : ((u.untilt : 𝓞_ℂ_[p]) : ℂ_[p]) = (ϖ : ℂ_[p])) {ε : PreTilt 𝓞_ℂ_[p] p}
    (hε : ε.untilt = 1) (l : ℕ) :
    ∃ σ ∈ PadicAlgCl.tameSubgroup f ϖ,
      WittVector.map (PreTilt.map p (galoisEquiv σ : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]))
        (WittVector.teichmuller p u) =
      WittVector.teichmuller p ε ^ l * WittVector.teichmuller p u := by
  have hv : (ε ^ l * u).untilt = u.untilt := by rw [map_mul, map_pow, hε, one_pow, one_mul]
  obtain ⟨σ, hσ, hσu⟩ := exists_mem_inertiaGroup_preTiltMap_eq (isUniformizer_padicPrimeUnit p)
    (by rw [hu]; simp) (by rw [hv])
  refine ⟨σ, mem_tameSubgroup_of_preTiltMap_eq hf hϖ hv hσ hσu, ?_⟩
  rw [WittVector.map_teichmuller, hσu, map_mul, map_pow]

end TauCeti.PadicComplexInt
