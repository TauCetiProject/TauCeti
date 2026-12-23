/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Galois
import TauCeti.Algebra.Algebra.Hom
import TauCeti.FieldTheory.GaloisGroups.Stabilizer
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic

/-!
# Inertia on the roots of a uniformizer and on roots of unity

Let `K` be a nonarchimedean local field with uniformizer `π`, and let `E = K^{ur}` be its maximal
unramified extension inside an algebraic closure `Ω`. For `m > 0` the polynomial `X ^ m - π` is
irreducible over `E`, so `Gal(Ω / E)` acts transitively on the `m`-th roots of `π`. For a finite
extension `K` of `ℚ_[p]` inside `PadicAlgCl p`, the automorphisms over `E` lie in the inertia group
of `K`, so inertia acts transitively on the `m`-th roots of `π`, also when `p` divides `m`.
Inertia fixes every root of unity of order prime to `p`.

## Main results

* `TauCeti.ne_zero_of_pow_eq_uniformizer`: if `x ^ m = π`, then `m ≠ 0`.
* `TauCeti.exists_algEquiv_maximalUnramifiedExtension_apply_eq`: two `m`-th roots of a
  uniformizer `π` of `K` in an algebraic closure `Ω` are conjugate over `K^{ur}`.
* `AlgEquiv.restrictScalars_mem_inertiaGroup`: an automorphism of `PadicAlgCl p` over `K^{ur}`
  lies in the inertia group of `K`.
* `TauCeti.PadicAlgCl.exists_mem_inertiaGroup_apply_eq`: inertia is transitive on the `m`-th roots
  of `π` in `PadicAlgCl p`.
* `TauCeti.PadicAlgCl.apply_eq_self_of_mem_inertiaGroup`: inertia fixes the roots of unity of
  order prime to `p`.

## Provenance

The transitivity on the roots of `p` replaces `New.IsLocalGalois.exists_inertia_smul_eq_of_pow_eq`
(`src/Lib/ClassField/Places/TameInertia.lean`) of leanprover-community/riemann-hypothesis at commit
`bc0e48a9c6`, which descends from grh-lean (https://github.com/lsernau/grh-lean), Apache 2.0,
Copyright 2026 Anthropic, PBC. There it is proved by counting the orbit of a root under inertia;
here it follows from the irreducibility of `X ^ m - π` over `K^{ur}`.
-/

public section

open Polynomial

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- If `x ^ m` is the image of a uniformizer `π` of `K` in a nontrivial `K`-algebra, then
`m ≠ 0`. -/
theorem ne_zero_of_pow_eq_uniformizer {L : Type*} [Ring L] [Nontrivial L] [Algebra K L]
    {π : Kˣ} (hπ : IsUniformizer K π) {m : ℕ} {x : L} (hx : x ^ m = algebraMap K L π) :
    m ≠ 0 := by
  refine Algebra.ne_zero_of_pow_eq_algebraMap_of_injective (algebraMap K L).injective ?_ hx
  -- a uniformizer is irreducible in the ring of integers, so it is not `1`
  obtain ⟨ϖ, hϖ, hϖπ⟩ := (isUniformizer_iff_exists_irreducible K π).1 hπ
  intro h1
  refine not_irreducible_one (ϖ.ext ?_ ▸ hϖ)
  simp [hϖπ, h1]

/-- Let `π` be a uniformizer of `K`, and let `Ω` be an algebraic closure of `K`. Two `m`-th roots of
`π` in `Ω` are conjugate under `Gal(Ω / K^{ur})`. -/
theorem exists_algEquiv_maximalUnramifiedExtension_apply_eq {Ω : Type*} [Field Ω] [Algebra K Ω]
    [IsAlgClosure K Ω] {π : Kˣ} (hπ : IsUniformizer K π) {m : ℕ} {x y : Ω}
    (hx : x ^ m = algebraMap K Ω π) (hy : y ^ m = algebraMap K Ω π) :
    ∃ g : Ω ≃ₐ[maximalUnramifiedExtension K Ω] Ω, g x = y := by
  have hm := ne_zero_of_pow_eq_uniformizer hπ hx
  set E := maximalUnramifiedExtension K Ω
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : Normal K Ω := IsAlgClosure.normal K Ω
  have : Normal E Ω := Normal.tower_top_of_normal K E Ω
  have hirr := X_pow_sub_C_irreducible_maximalUnramifiedExtension (Ω := Ω) hπ hm
  have hroot {z : Ω} (hz : z ^ m = algebraMap K Ω π) :
      z ∈ (X ^ m - C (algebraMap K E π)).rootSet Ω := by
    rw [mem_rootSet_of_ne hirr.ne_zero, map_sub, map_pow, aeval_X, aeval_C,
      ← IsScalarTower.algebraMap_apply, hz, sub_self]
  have hyx : (y : Ω) ∈ MulAction.orbit (Ω ≃ₐ[E] Ω) x := by
    rw [← coe_rootSet_eq_orbit_of_irreducible hirr (hroot hx)]
    exact hroot hy
  obtain ⟨g, hg⟩ := hyx
  exact ⟨g, hg⟩

end TauCeti

namespace AlgEquiv

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- An automorphism of `PadicAlgCl p` over the maximal unramified extension of `K` lies in the
inertia group of `K`. -/
theorem restrictScalars_mem_inertiaGroup
    (g : PadicAlgCl p ≃ₐ[TauCeti.maximalUnramifiedExtension K (PadicAlgCl p)] PadicAlgCl p) :
    g.restrictScalars K ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
      (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) := by
  refine TauCeti.PadicAlgCl.mem_inertiaGroup_of_restrictNormalHom_maximalUnramifiedExtension_eq_one
    ?_
  ext x
  rw [AlgEquiv.restrictNormalHom_apply]
  simpa using g.commutes x

end AlgEquiv

namespace TauCeti.PadicAlgCl

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K]

/-- **Inertia is transitive on the roots of a uniformizer.** For a uniformizer `π` of a finite
extension `K` of `ℚ_[p]` inside `PadicAlgCl p`, two `m`-th roots of `π` in `PadicAlgCl p` are
conjugate under the inertia group of `K`. -/
theorem exists_mem_inertiaGroup_apply_eq [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
    [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)] {π : Kˣ}
    (hπ : IsUniformizer K π) {m : ℕ} {x y : PadicAlgCl p}
    (hx : x ^ m = algebraMap K (PadicAlgCl p) π) (hy : y ^ m = algebraMap K (PadicAlgCl p) π) :
    ∃ σ ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
      (PadicAlgCl p ≃ₐ[K] PadicAlgCl p), σ x = y := by
  have : IsAlgClosure K (PadicAlgCl p) := ⟨inferInstance, .tower_top (K := ℚ_[p]) K⟩
  obtain ⟨g, hg⟩ := exists_algEquiv_maximalUnramifiedExtension_apply_eq hπ hx hy
  exact ⟨g.restrictScalars K, g.restrictScalars_mem_inertiaGroup, hg⟩

/-- An element of the inertia group of `K` fixes every root of unity in `PadicAlgCl p` of order
prime to `p`. -/
theorem apply_eq_self_of_mem_inertiaGroup [Algebra K (PadicAlgCl p)]
    {σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p}
    (hσ : σ ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
      (PadicAlgCl p ≃ₐ[K] PadicAlgCl p))
    {n : ℕ} (hn : ¬p ∣ n) {ζ : PadicAlgCl p} (hζ : ζ ^ n = 1) : σ ζ = ζ := by
  -- `n` has norm `1`, so it is a unit of the ring of integers
  have hnorm : ‖(n : PadicAlgCl p)‖ = 1 := norm_natCast_eq_one_of_not_dvd hn
  have hN : (PadicAlgCl.integerValuationSubring p).valuation n = 1 := by
    refine le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).mpr ?_) (not_lt.mp fun h ↦ ?_)
    · rw [PadicAlgCl.mem_integerValuationSubring, hnorm]
    · rw [← ValuationSubring.mem_nonunits_iff, PadicAlgCl.mem_nonunits_integerValuationSubring,
        hnorm] at h
      exact lt_irrefl _ h
  exact ValuationSubring.smul_eq_of_mem_inertiaGroup_of_pow_eq_one
    (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (PadicAlgCl.integerValuationSubring p) hσ hN hζ

end TauCeti.PadicAlgCl
