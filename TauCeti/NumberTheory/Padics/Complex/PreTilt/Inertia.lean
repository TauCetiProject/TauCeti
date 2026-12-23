/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AlgebraicClosure.TameSubgroup
public import TauCeti.NumberTheory.Padics.Complex.PreTilt
import Mathlib.FieldTheory.Galois.Profinite
import TauCeti.Data.Nat.GCD
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Inertia
import TauCeti.NumberTheory.Padics.Complex.FixedPoints
import TauCeti.RingTheory.Perfectoid.PreTilt.TransitiveAction

/-!
# Inertia on towers of roots of `p` in the tilt of `𝓞_ℂ_[p]`

Let `u` and `v` be elements of the tilt of `𝓞_ℂ_[p]` whose untilts `u♯`, `v♯` satisfy
`u♯ ^ e = p` and `v♯ ^ e = u♯ ^ e`. Some element of the inertia group of `ℚ_[p]`, even of
`Gal(PadicAlgCl p / ℚ_p^{ur})`, maps `u` to `v`: at every level of the towers this is the
transitivity of `Gal(PadicAlgCl p / ℚ_p^{ur})` on the roots of `X ^ (p ^ n * e) - p`, and the
compactness of the Galois group passes it to the limit.

## Main results

* `TauCeti.PadicComplexInt.map_galoisEquiv_eq_smul`: the map induced on `W(𝓞_ℂ_[p]♭)` by
  `σ ∈ Gal(PadicAlgCl p / K)` is the action of `σ`.
* `TauCeti.PadicComplexInt.exists_algEquiv_maximalUnramifiedExtension_preTiltMap_eq`,
  `TauCeti.PadicComplexInt.exists_mem_inertiaGroup_preTiltMap_eq`: transitivity on towers.
* `TauCeti.PadicComplexInt.mem_tameSubgroup_of_preTiltMap_eq`,
  `TauCeti.PadicComplexInt.exists_mem_tameSubgroup_map_teichmuller_eq`: for `u♯ = ϖ` and
  `ε♯ = 1`, every `[ε] ^ l [u]` is the image of `[u]` under an element of
  `TauCeti.PadicAlgCl.tameSubgroup f ϖ`.

## Provenance

Adapted from `New.Lift.exists_tameChart` (`src/New/Congruences/Lifting/TameCharts.lean`) of
leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, which descends from grh-lean
(https://github.com/lsernau/grh-lean), Apache 2.0, Copyright 2026 Anthropic, PBC. There the
transitivity is proved by counting orbits of inertia; here it follows from the irreducibility of
`X ^ m - p` over `ℚ_p^{ur}` (`TauCeti.exists_algEquiv_maximalUnramifiedExtension_apply_eq`).
-/

public section

open Topology _root_.WittVector PadicAlgCl

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [hp : Fact p.Prime]

/-- The map induced on `W(𝓞_ℂ_[p]♭)` by `σ ∈ Gal(PadicAlgCl p / K)` is the action of `σ`. -/
theorem map_galoisEquiv_eq_smul {K : Type*} [Field K] [Algebra ℚ_[p] K]
    [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (x : WittVector p (PreTilt 𝓞_ℂ_[p] p)) :
    WittVector.map (PreTilt.map p (galoisEquiv σ : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p])) x = σ • x := by
  rw [← RingEquiv.toRingHom_eq_coe, ← toRingHom_wittVector_eq_map,
    MulSemiringAction.toRingHom_apply]

/-- If `x ^ e = p` in `𝓞_ℂ_[p]`, then `e ≠ 0`. -/
theorem exponent_ne_zero_of_pow_eq_prime {x : 𝓞_ℂ_[p]} {e : ℕ} (hx : x ^ e = (p : 𝓞_ℂ_[p])) :
    e ≠ 0 := by
  rintro rfl
  rw [pow_zero] at hx
  exact (Fact.out : ¬IsUnit (p : 𝓞_ℂ_[p])) (by rw [← hx]; exact isUnit_one)

/-- Let `u` and `v` be elements of the tilt of `𝓞_ℂ_[p]` whose untilts have the same `e`-th
power `p`. Then some automorphism of `PadicAlgCl p` over the maximal unramified
extension of `ℚ_[p]` maps `u` to `v`. -/
theorem exists_algEquiv_maximalUnramifiedExtension_preTiltMap_eq {e : ℕ}
    {u v : PreTilt 𝓞_ℂ_[p] p} (hu : u.untilt ^ e = (p : 𝓞_ℂ_[p]))
    (hv : v.untilt ^ e = u.untilt ^ e) :
    ∃ g : PadicAlgCl p ≃ₐ[maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)] PadicAlgCl p,
      PreTilt.map p (galoisEquiv g : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]) u = v := by
  have he := exponent_ne_zero_of_pow_eq_prime hu
  set E := maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)
  have : IsGalois E (PadicAlgCl p) := IsGalois.mk
  have : CompactSpace (PadicAlgCl p ≃ₐ[E] PadicAlgCl p) :=
    (InfiniteGalois.continuousMulEquivToLimit E (PadicAlgCl p)).toHomeomorph.symm.compactSpace
  obtain ⟨g, -, hg⟩ :=
    isCompact_univ.exists_mem_preTilt_map_eq_of_transitive
      (π := (p : PadicAlgCl p)) (e := e)
      (Function.Embedding.subtype (· ∈ 𝓞_ℂ_[p])) (fun a : PadicAlgCl p ↦ (a : ℂ_[p]))
      (fun g : PadicAlgCl p ≃ₐ[E] PadicAlgCl p ↦ (galoisEquiv g : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]))
      (fun g ↦ g)
      (fun g _ a b hab ↦ by
        simp only [Function.Embedding.subtype_apply] at hab ⊢
        rw [← UniformSpace.Completion.algEquiv_smul_coe, hab, RingHom.coe_coe,
          galoisEquiv_apply_coe])
      (fun n y hy ↦ by
        rw [Function.Embedding.subtype_apply]
        apply PadicComplex.exists_coe_eq_of_pow_eq_coe
          (mul_ne_zero (pow_ne_zero n hp.out.ne_zero) he)
        rw [← SubmonoidClass.coe_pow, hy, hu]
        simp)
      (fun n {a b} ha hb ↦ by
        obtain ⟨g, hg⟩ := exists_algEquiv_maximalUnramifiedExtension_apply_eq
          (isUniformizer_padicPrimeUnit p) (by rw [ha]; simp) (by rw [hb]; simp)
        refine ⟨?_, ⟨g, Set.mem_univ g⟩, congrArg (fun x : PadicAlgCl p ↦ (x : ℂ_[p])) hg⟩
        simp only [← UniformSpace.Completion.algEquiv_smul_coe]
        exact isClosed_eq (continuous_smul.comp (continuous_subtypeVal.prodMk continuous_const))
          continuous_const)
      hv
  exact ⟨g, hg⟩

/-- **Inertia is transitive on towers of roots of `p`.** If `u` and `v` in the tilt of `𝓞_ℂ_[p]`
satisfy `u♯ ^ e = p` and `v♯ ^ e = u♯ ^ e`, some element of the inertia group of `ℚ_[p]`
maps `u` to `v`. -/
theorem exists_mem_inertiaGroup_preTiltMap_eq {e : ℕ} {u v : PreTilt 𝓞_ℂ_[p] p}
    (hu : u.untilt ^ e = (p : 𝓞_ℂ_[p])) (hv : v.untilt ^ e = u.untilt ^ e) :
    ∃ σ ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
      (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
      PreTilt.map p (galoisEquiv σ : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]) u = v := by
  obtain ⟨g, hg⟩ := exists_algEquiv_maximalUnramifiedExtension_preTiltMap_eq hu hv
  refine ⟨g.restrictScalars ℚ_[p], g.restrictScalars_mem_inertiaGroup, ?_⟩
  rw [AlgEquiv.galoisEquiv_restrictScalars]
  exact hg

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
  obtain ⟨σ, hσ, hσu⟩ := exists_mem_inertiaGroup_preTiltMap_eq hu (by rw [hv])
  refine ⟨σ, mem_tameSubgroup_of_preTiltMap_eq hf hϖ hv hσ hσu, ?_⟩
  rw [WittVector.map_teichmuller, hσu, map_mul, map_pow]

end TauCeti.PadicComplexInt
