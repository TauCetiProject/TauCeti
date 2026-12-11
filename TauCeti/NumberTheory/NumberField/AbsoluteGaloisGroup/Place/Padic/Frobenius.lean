/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Decomposition

import Mathlib.Topology.MetricSpace.Ultra.Basic
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Topology

/-!
# Frobenius and inertia compatibility for `p`-adic decomposition groups

Let `K` be a field, `Ω` an algebraically closed normal extension of `K`, `e : Ω →+* PadicAlgCl p`
an embedding, and `A = e⁻¹(𝒪_{ℚ_pᵃˡᵍ})` the place of `Ω` it induces. The topological group
isomorphism `TauCeti.PadicAlgCl.decompositionSubgroupEquiv K e` identifies the decomposition group
of `A` in `Gal(Ω/K)` with the subgroup of `Gal(ℚ_pᵃˡᵍ/ℚ_p)` fixing `e(K)`, via `j(g)(e x) = e(g x)`.

Every `ℚ_p`-automorphism of `ℚ_pᵃˡᵍ` preserves the norm and stabilizes `𝒪_{ℚ_pᵃˡᵍ}`
(`TauCeti.PadicAlgCl.mem_decompositionSubgroup_integerValuationSubring`). In the ultrametric
topology on `ℚ_pᵃˡᵍ`, `{x | ‖x‖ ≤ 1 → ‖f x - x ^ q‖ < 1}` is closed
(`TauCeti.PadicAlgCl.isClosed_frobeniusCongruence`). Since `e(Ω)` is dense in `ℚ_pᵃˡᵍ`, `j(g)` acts
as `x ↦ x ^ q` on the residue field of `𝒪_{ℚ_pᵃˡᵍ}` iff `g` does on that of `A`
(`TauCeti.PadicAlgCl.forall_norm_sub_pow_lt_one_iff`,
`TauCeti.PadicAlgCl.residue_decompositionSubgroupEquiv_eq_pow_iff`). Taking `q = 1` gives inertia
compatibility (`TauCeti.PadicAlgCl.decompositionSubgroupEquiv_mem_inertiaSubgroup_iff`), and
intertwining matches powers (`TauCeti.PadicAlgCl.decompositionSubgroupEquiv_apply_eq_pow_iff`).

## Main results

* `TauCeti.PadicAlgCl.mem_decompositionSubgroup_integerValuationSubring`: every
  `ℚ_p`-automorphism of `PadicAlgCl p` stabilizes `integerValuationSubring p`.
* `TauCeti.PadicAlgCl.isClosed_frobeniusCongruence`: `{x | ‖x‖ ≤ 1 → ‖f x - x ^ q‖ < 1}` is closed
  for any continuous `f : PadicAlgCl p → PadicAlgCl p`.
* `TauCeti.PadicAlgCl.forall_norm_sub_pow_lt_one_iff` and
  `TauCeti.PadicAlgCl.residue_decompositionSubgroupEquiv_eq_pow_iff`: `j(g)` satisfies the
  `q`-Frobenius congruence on `𝒪_{ℚ_pᵃˡᵍ}` if and only if `g` does on `A`.
* `TauCeti.PadicAlgCl.decompositionSubgroupEquiv_mem_inertiaSubgroup_iff`: `j(g)` lies in the
  inertia group of `𝒪_{ℚ_pᵃˡᵍ}` if and only if `g` lies in the inertia group of `A`.
* `TauCeti.PadicAlgCl.decompositionSubgroupEquiv_apply_eq_pow_iff`: `j(g)` raises `e x` to the
  `a`-th power if and only if `g` raises `x` to the `a`-th power.

## Provenance

Adapted and generalized from `New.GaloisRep.PadicPlaceEmbedding.isFrob_iff`,
`New.GaloisRep.PadicPlaceEmbedding.isWeilPair_zero_iff`, and the equivariance step of
`New.GaloisRep.PadicPlaceEmbedding.cyclotomicGp_eq_cyclotomicChar` in
`src/Lib/GaloisRep/Main/LocalConditions.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), stated for an arbitrary field `K` and algebraically
closed normal extension `Ω` via `TauCeti.PadicAlgCl.decompositionSubgroupEquiv` and
`ValuationSubring.inertiaSubgroup`.
-/

public section

open PadicAlgCl ValuationSubring

namespace TauCeti.PadicAlgCl

variable {p : ℕ} [Fact p.Prime]

/-- Every `ℚ_p`-automorphism of `PadicAlgCl p` preserves the norm and therefore lies in the
decomposition group of `PadicAlgCl.integerValuationSubring p`. -/
theorem mem_decompositionSubgroup_integerValuationSubring
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    σ ∈ (integerValuationSubring p).decompositionSubgroup ℚ_[p] := by
  rw [mem_decompositionSubgroup_iff]
  intro x
  simp [mem_integerValuationSubring]

/-- For a continuous map `f : PadicAlgCl p → PadicAlgCl p` and `q : ℕ`, the set of elements `x`
satisfying `‖x‖ ≤ 1 → ‖f x - x ^ q‖ < 1` is closed in the ultrametric topology. -/
theorem isClosed_frobeniusCongruence {f : PadicAlgCl p → PadicAlgCl p} (hf : Continuous f)
    (q : ℕ) : IsClosed {x : PadicAlgCl p | ‖x‖ ≤ 1 → ‖f x - x ^ q‖ < 1} := by
  have h1 : IsClosed (Metric.closedBall (0 : PadicAlgCl p) 1)ᶜ :=
    (IsUltrametricDist.isOpen_closedBall (x := (0 : PadicAlgCl p)) (r := 1)
      one_ne_zero).isClosed_compl
  have h2 : IsClosed ((fun x ↦ f x - x ^ q) ⁻¹' Metric.ball (0 : PadicAlgCl p) 1) :=
    (IsUltrametricDist.isClosed_ball (x := (0 : PadicAlgCl p)) (r := 1)).preimage
      (hf.sub (continuous_pow q))
  have heq : {x : PadicAlgCl p | ‖x‖ ≤ 1 → ‖f x - x ^ q‖ < 1} =
      (Metric.closedBall (0 : PadicAlgCl p) 1)ᶜ ∪
        ((fun x ↦ f x - x ^ q) ⁻¹' Metric.ball (0 : PadicAlgCl p) 1) := by
    ext x
    simp [Metric.closedBall, Metric.ball, dist_zero_right, imp_iff_not_or]
  rw [heq]
  exact h1.union h2

section Compatibility

variable (K : Type*) {Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [Normal K Ω]
  [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl p)

/-- `decompositionSubgroupEquiv K e g` satisfies the `q`-Frobenius congruence on the unit ball of
`PadicAlgCl p` if and only if `g` acts as the `q`-th power map on the residue field of
`e⁻¹(𝒪_{ℚ_pᵃˡᵍ})`. -/
theorem forall_norm_sub_pow_lt_one_iff
    (g : ((integerValuationSubring p).comap e).decompositionSubgroup K) (q : ℕ) :
    (∀ x : PadicAlgCl p, ‖x‖ ≤ 1 →
        ‖(decompositionSubgroupEquiv K e g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) x -
          x ^ q‖ < 1) ↔
      ∀ x : (integerValuationSubring p).comap e,
        IsLocalRing.residue _ (g • x) = IsLocalRing.residue _ x ^ q := by
  let σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p := decompositionSubgroupEquiv K e g
  have hclosed : IsClosed {x : PadicAlgCl p | ‖x‖ ≤ 1 → ‖σ x - x ^ q‖ < 1} :=
    isClosed_frobeniusCongruence (AlgEquiv.continuous_padicAlgCl σ) q
  have hnu_iff (y : Ω) :
      y ∈ ((integerValuationSubring p).comap e).nonunits ↔ ‖e y‖ < 1 := by
    rw [← mem_nonunits_integerValuationSubring, ValuationSubring.mem_nonunits_iff,
      ValuationSubring.mem_nonunits_iff]
    by_cases hy : y = 0
    · simp [hy]
    · have hey : e y ≠ 0 := (map_ne_zero e).mpr hy
      have h1 : 1 ≤ ((integerValuationSubring p).comap e).valuation y ↔ y⁻¹ ∈
          (integerValuationSubring p).comap e := by
        rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, inv_le_one_iff₀]; simp [hy]
      have h2 : 1 ≤ (integerValuationSubring p).valuation (e y) ↔ (e y)⁻¹ ∈
          integerValuationSubring p := by
        rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, inv_le_one_iff₀]; simp [hey]
      rw [← not_le, ← not_le, h1, h2, ValuationSubring.mem_comap, map_inv₀]
  calc
    (∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖σ x - x ^ q‖ < 1)
      ↔ ∀ x : Ω, ‖e x‖ ≤ 1 → ‖σ (e x) - e x ^ q‖ < 1 :=
        ⟨fun h x ↦ h (e x), fun h ↦ isClosed_property (RingHom.denseRange_padicAlgCl e) hclosed h⟩
    _ ↔ ∀ x : (integerValuationSubring p).comap e,
          IsLocalRing.residue _ (g • x) = IsLocalRing.residue _ x ^ q := by
        constructor
        · intro h x
          rw [residue_smul_eq_pow_iff, AlgEquiv.smul_def, hnu_iff, map_sub, map_pow,
            ← decompositionSubgroupEquiv_apply_apply K e g x.val]
          exact h x.val (mem_integerValuationSubring.mp x.property)
        · intro h x hx
          have hnu := (residue_smul_eq_pow_iff _ g ⟨x, mem_integerValuationSubring.mpr hx⟩ q).mp
            (h ⟨x, mem_integerValuationSubring.mpr hx⟩)
          rw [AlgEquiv.smul_def, hnu_iff] at hnu
          simpa [σ, map_sub, map_pow, decompositionSubgroupEquiv_apply_apply] using hnu

/-- `decompositionSubgroupEquiv K e g` acts as the `q`-th power map on the residue field of
`PadicAlgCl.integerValuationSubring p` if and only if `g` does so on the residue field of
`e⁻¹(𝒪_{ℚ_pᵃˡᵍ})`. -/
theorem residue_decompositionSubgroupEquiv_eq_pow_iff
    (g : ((integerValuationSubring p).comap e).decompositionSubgroup K) (q : ℕ) :
    (∀ x : integerValuationSubring p,
        IsLocalRing.residue _
            ((⟨(decompositionSubgroupEquiv K e g).val,
              mem_decompositionSubgroup_integerValuationSubring _⟩ :
              (integerValuationSubring p).decompositionSubgroup ℚ_[p]) • x) =
          IsLocalRing.residue _ x ^ q) ↔
      ∀ x : (integerValuationSubring p).comap e,
        IsLocalRing.residue _ (g • x) = IsLocalRing.residue _ x ^ q := by
  rw [← forall_norm_sub_pow_lt_one_iff K e g q]
  constructor
  · intro h x hx
    have hnu := (residue_smul_eq_pow_iff (integerValuationSubring p)
      ⟨(decompositionSubgroupEquiv K e g).val,
        mem_decompositionSubgroup_integerValuationSubring _⟩
      ⟨x, mem_integerValuationSubring.mpr hx⟩ q).mp
      (h ⟨x, mem_integerValuationSubring.mpr hx⟩)
    exact mem_nonunits_integerValuationSubring.mp hnu
  · intro h x
    rw [residue_smul_eq_pow_iff, AlgEquiv.smul_def]
    exact mem_nonunits_integerValuationSubring.mpr
      (h x.val (mem_integerValuationSubring.mp x.property))

/-- `decompositionSubgroupEquiv K e` preserves and reflects membership in the inertia group. -/
theorem decompositionSubgroupEquiv_mem_inertiaSubgroup_iff
    (g : ((integerValuationSubring p).comap e).decompositionSubgroup K) :
    (⟨(decompositionSubgroupEquiv K e g).val,
        mem_decompositionSubgroup_integerValuationSubring _⟩ :
        (integerValuationSubring p).decompositionSubgroup ℚ_[p]) ∈
      (integerValuationSubring p).inertiaSubgroup ℚ_[p] ↔
      g ∈ ((integerValuationSubring p).comap e).inertiaSubgroup K := by
  simpa [mem_inertiaSubgroup_iff] using
    residue_decompositionSubgroupEquiv_eq_pow_iff K e g 1

/-- `decompositionSubgroupEquiv K e g` raises `e x` to the `a`-th power if and only if `g` raises
`x` to the `a`-th power (in particular on roots of unity, matching the cyclotomic character). -/
theorem decompositionSubgroupEquiv_apply_eq_pow_iff
    (g : ((integerValuationSubring p).comap e).decompositionSubgroup K) (x : Ω) (a : ℕ) :
    (decompositionSubgroupEquiv K e g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (e x) = e x ^ a ↔
      g.val x = x ^ a := by
  rw [decompositionSubgroupEquiv_apply_apply, ← map_pow, e.injective.eq_iff]

end Compatibility

end TauCeti.PadicAlgCl
