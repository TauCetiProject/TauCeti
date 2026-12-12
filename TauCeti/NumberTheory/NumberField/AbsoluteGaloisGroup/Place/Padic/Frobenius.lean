/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Decomposition
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Galois

import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Topology

/-!
# Frobenius and inertia compatibility for `p`-adic decomposition groups

Let `K` be a field, `Ω` an algebraically closed normal extension of `K`, `e : Ω →+* PadicAlgCl p`
an embedding, and `A = e⁻¹(𝒪_{ℚ_pᵃˡᵍ})` the place of `Ω` it induces. The topological group
isomorphism `TauCeti.PadicAlgCl.decompositionSubgroupEquiv K e` identifies the decomposition group
of `A` in `Gal(Ω/K)` with the subgroup of `Gal(ℚ_pᵃˡᵍ/ℚ_p)` fixing `e(K)`, via `j(g)(e x) = e(g x)`.

Using the closedness of `{x | ‖x‖ ≤ 1 → ‖σ x - x ^ q‖ < 1}` in ultrametric normed groups
(`IsUltrametricDist.isClosed_setOf_norm_le_imp_norm_lt`) and density of `e(Ω)` in
`ℚ_pᵃˡᵍ`, `j(g)` is a `q`-Frobenius element (`ValuationSubring.IsFrob`) for `𝒪_{ℚ_pᵃˡᵍ}` iff `g`
acts as `x ↦ x ^ q` on the residue field of `A`
(`TauCeti.PadicAlgCl.isFrob_decompositionSubgroupEquiv_iff`). Taking `q = 1` gives inertia
compatibility (`TauCeti.PadicAlgCl.decompositionSubgroupEquiv_mem_inertiaGroup_iff`).

## Main results

* `AlgEquiv.isFrob_integerValuationSubring_iff`: `σ` is a `q`-Frobenius element for
  `PadicAlgCl.integerValuationSubring p` iff `‖σ x - x ^ q‖ < 1` for all `‖x‖ ≤ 1`.
* `TauCeti.PadicAlgCl.residue_smul_eq_pow_iff_norm_lt_one`: the `q`-Frobenius residue congruence
  for `g` on `e⁻¹(𝒪_{ℚ_pᵃˡᵍ})` equals `‖j(g)(e x) - (e x) ^ q‖ < 1`.
* `TauCeti.PadicAlgCl.isFrob_decompositionSubgroupEquiv_iff`: `j(g)` satisfies
  `(integerValuationSubring p).IsFrob _ q` iff `g` acts as `x ↦ x ^ q` on the residue field of `A`.
* `TauCeti.PadicAlgCl.decompositionSubgroupEquiv_mem_inertiaGroup_iff`: `j(g)` lies in the
  inertia group of `𝒪_{ℚ_pᵃˡᵍ}` iff `g` lies in the inertia group of `A`.

## Provenance

Adapted and generalized from `New.GaloisRep.PadicPlaceEmbedding.isFrob_iff` and
`New.GaloisRep.PadicPlaceEmbedding.isWeilPair_zero_iff` in
`src/Lib/GaloisRep/Main/LocalConditions.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), stated for an arbitrary field `K` and algebraically
closed normal extension `Ω` via `TauCeti.PadicAlgCl.decompositionSubgroupEquiv`,
`ValuationSubring.IsFrob`, and `ValuationSubring.inertiaGroup`.
-/

public section

open PadicAlgCl ValuationSubring
open scoped Pointwise

section

variable {p : ℕ} [Fact p.Prime]

/-- An automorphism `σ` of `PadicAlgCl p` over `ℚ_[p]` is a `q`-Frobenius element for
`integerValuationSubring p` if and only if `‖σ x - x ^ q‖ < 1` whenever `‖x‖ ≤ 1`. -/
theorem AlgEquiv.isFrob_integerValuationSubring_iff
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (q : ℕ) :
    (integerValuationSubring p).IsFrob (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) q σ ↔
      ∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖σ x - x ^ q‖ < 1 := by
  simp only [ValuationSubring.isFrob_iff, TauCeti.PadicAlgCl.mem_decompositionGroup, true_and,
    mem_integerValuationSubring, mem_nonunits_integerValuationSubring, AlgEquiv.smul_def]

end

namespace TauCeti.PadicAlgCl

variable {p : ℕ} [Fact p.Prime]
variable (K : Type*) {Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [Normal K Ω]
  [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl p)

/-- On an integral element `x ∈ e⁻¹(𝒪_{ℚ_pᵃˡᵍ})`, the residue congruence `g • x ≡ x ^ q` is
equivalent to `‖j(g)(e x) - (e x) ^ q‖ < 1`. -/
theorem residue_smul_eq_pow_iff_norm_lt_one
    (g : ((integerValuationSubring p).comap e).decompositionSubgroup K)
    (x : (integerValuationSubring p).comap e) (q : ℕ) :
    IsLocalRing.residue _ (g • x) = IsLocalRing.residue _ x ^ q ↔
      ‖(decompositionSubgroupEquiv K e g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (e x.val) -
        e x.val ^ q‖ < 1 := by
  rw [residue_smul_eq_pow_iff, AlgEquiv.smul_def, ValuationSubring.mem_nonunits_comap,
    mem_nonunits_integerValuationSubring, map_sub, map_pow,
    ← decompositionSubgroupEquiv_apply_apply K e g x.val]

/-- `decompositionSubgroupEquiv K e g` is a `q`-Frobenius element (`ValuationSubring.IsFrob`) for
`PadicAlgCl.integerValuationSubring p` if and only if `g` acts as the `q`-th power map on the
residue field of `e⁻¹(𝒪_{ℚ_pᵃˡᵍ})`. -/
theorem isFrob_decompositionSubgroupEquiv_iff
    (g : ((integerValuationSubring p).comap e).decompositionSubgroup K) (q : ℕ) :
    (integerValuationSubring p).IsFrob (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) q
        (decompositionSubgroupEquiv K e g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ↔
      ∀ x : (integerValuationSubring p).comap e,
        IsLocalRing.residue _ (g • x) = IsLocalRing.residue _ x ^ q := by
  let σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p := decompositionSubgroupEquiv K e g
  have hclosed : IsClosed {x : PadicAlgCl p | ‖x‖ ≤ 1 → ‖σ x - x ^ q‖ < 1} :=
    IsUltrametricDist.isClosed_setOf_norm_le_imp_norm_lt
      ((AlgEquiv.continuous_padicAlgCl σ).sub (continuous_pow q)) one_ne_zero 1
  rw [AlgEquiv.isFrob_integerValuationSubring_iff]
  calc
    (∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖σ x - x ^ q‖ < 1)
      ↔ ∀ x : Ω, ‖e x‖ ≤ 1 → ‖σ (e x) - e x ^ q‖ < 1 :=
        ⟨fun h x ↦ h (e x), fun h ↦ isClosed_property (RingHom.denseRange_padicAlgCl e) hclosed h⟩
    _ ↔ ∀ x : (integerValuationSubring p).comap e,
          IsLocalRing.residue _ (g • x) = IsLocalRing.residue _ x ^ q :=
        ⟨fun h x ↦ (residue_smul_eq_pow_iff_norm_lt_one K e g x q).mpr
            (h x.val (mem_integerValuationSubring.mp x.property)),
          fun h x hx ↦ (residue_smul_eq_pow_iff_norm_lt_one K e g
            ⟨x, mem_integerValuationSubring.mpr hx⟩ q).mp
            (h ⟨x, mem_integerValuationSubring.mpr hx⟩)⟩

/-- `decompositionSubgroupEquiv K e` preserves and reflects membership in the inertia group. -/
theorem decompositionSubgroupEquiv_mem_inertiaGroup_iff
    (g : ((integerValuationSubring p).comap e).decompositionSubgroup K) :
    (decompositionSubgroupEquiv K e g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ∈
      (integerValuationSubring p).inertiaGroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ↔
      g ∈ ((integerValuationSubring p).comap e).inertiaSubgroup K := by
  simpa [ValuationSubring.mem_inertiaGroup_iff, mem_inertiaSubgroup_iff] using
    isFrob_decompositionSubgroupEquiv_iff K e g 1

end TauCeti.PadicAlgCl
