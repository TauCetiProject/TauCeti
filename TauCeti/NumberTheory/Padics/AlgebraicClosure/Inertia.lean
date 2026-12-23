/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Galois
import TauCeti.NumberTheory.Padics.AlgebraicClosure.ResidueField
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
import TauCeti.RingTheory.Valuation.ResidueCharacteristic

/-!
# Inertia on the roots of a uniformizer and on roots of unity

Let `K` be a finite extension of `ℚ_[p]` inside `PadicAlgCl p`, with uniformizer `π` and maximal
unramified extension `K^{ur}`. The automorphisms of `PadicAlgCl p` over `K^{ur}` act transitively on
the `m`-th roots of `π`
(`TauCeti.exists_algEquiv_maximalUnramifiedExtension_apply_eq_of_pow_eq_uniformizer`) and lie in
the inertia group of `K`, so inertia acts transitively on these roots, also when `p` divides `m`.
Inertia fixes every root of unity of order prime to `p`.

## Main results

* `AlgEquiv.restrictScalars_mem_inertiaGroup`: an automorphism of `PadicAlgCl p` over `K^{ur}`
  lies in the inertia group of `K`.
* `TauCeti.PadicAlgCl.exists_mem_inertiaGroup_apply_eq_of_pow_eq_uniformizer`: inertia is
  transitive on the `m`-th roots of `π` in `PadicAlgCl p`.
* `TauCeti.PadicAlgCl.apply_eq_self_of_mem_inertiaGroup_of_pow_eq_one`: inertia fixes the roots
  of unity of order prime to `p`.

## Provenance

The transitivity on the roots of `p` replaces `New.IsLocalGalois.exists_inertia_smul_eq_of_pow_eq`
(`src/Lib/ClassField/Places/TameInertia.lean`) of leanprover-community/riemann-hypothesis at commit
`bc0e48a9c6`, which descends from grh-lean (https://github.com/lsernau/grh-lean), Apache 2.0,
Copyright 2026 Anthropic, PBC. There it is proved by counting the orbit of a root under inertia;
here it follows from the irreducibility of `X ^ m - π` over `K^{ur}`.
-/

public section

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
theorem exists_mem_inertiaGroup_apply_eq_of_pow_eq_uniformizer [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
    [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)] {π : Kˣ}
    (hπ : IsUniformizer K π) {m : ℕ} {x y : PadicAlgCl p}
    (hx : x ^ m = algebraMap K (PadicAlgCl p) π) (hy : y ^ m = algebraMap K (PadicAlgCl p) π) :
    ∃ σ ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
      (PadicAlgCl p ≃ₐ[K] PadicAlgCl p), σ x = y := by
  have : IsAlgClosure K (PadicAlgCl p) := ⟨inferInstance, .tower_top (K := ℚ_[p]) K⟩
  obtain ⟨g, hg⟩ :=
    exists_algEquiv_maximalUnramifiedExtension_apply_eq_of_pow_eq_uniformizer hπ hx hy
  exact ⟨g.restrictScalars K, g.restrictScalars_mem_inertiaGroup, hg⟩

/-- An element of the inertia group of `K` fixes every root of unity in `PadicAlgCl p` of order
prime to `p`. -/
theorem apply_eq_self_of_mem_inertiaGroup_of_pow_eq_one [Algebra K (PadicAlgCl p)]
    {σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p}
    (hσ : σ ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
      (PadicAlgCl p ≃ₐ[K] PadicAlgCl p))
    {n : ℕ} (hn : ¬p ∣ n) {ζ : PadicAlgCl p} (hζ : ζ ^ n = 1) : σ ζ = ζ := by
  -- the residue field has characteristic `p`, so `n` has valuation `1`
  have : CharP (IsLocalRing.ResidueField (PadicAlgCl.integerValuationSubring p)) p := by
    rw [_root_.PadicAlgCl.integerValuationSubring_eq_normedField_valuationSubring]
    exact _root_.PadicAlgCl.instCharPResidueField (p := p)
  have hN : (PadicAlgCl.integerValuationSubring p).valuation n = 1 := by
    rw [ValuationSubring.valuation_natCast_eq_one_iff, ringChar.eq _ p]
    exact hn
  exact ValuationSubring.smul_eq_of_mem_inertiaGroup_of_pow_eq_one
    (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (PadicAlgCl.integerValuationSubring p) hσ hN hζ

end TauCeti.PadicAlgCl
