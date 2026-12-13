/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Factoring algebra homomorphisms through algebraically closed subfields

Canonical bijections for factoring algebra homomorphisms from algebraic algebras into larger
domains containing an algebraically closed subfield:

* `TauCeti.IsAlgClosed.isIntegral_iff_mem_range`: an element of a domain `L` over an algebraically
  closed field `K` is integral over `K` iff it lies in the range of `algebraMap K L`.
* `TauCeti.IsAlgClosed.algHom_apply_mem_range`: any `R₀`-algebra homomorphism from an algebraic
  `R₀`-algebra `R` into `L` lands in `(algebraMap K L).range`.
* `TauCeti.IsAlgClosed.algHomEquiv`, `TauCeti.IsAlgClosed.existsUnique_algHom_comp_eq`, and
  `TauCeti.IsAlgClosed.natCard_algHom_eq`: every `R₀`-algebra homomorphism `R →ₐ[R₀] L` from an
  algebraic `R₀`-algebra `R` into a domain `L` containing an algebraically closed subfield `K`
  (faithful over `R₀`) factors uniquely through `K`, giving `(R →ₐ[R₀] K) ≃ (R →ₐ[R₀] L)`.

## References

* Adapted from `src/Lib/PadicHodge/Crystalline/HodgeTateForms.lean`
  (`New.Period.exists_algHom_lift`) of [grh-lean](https://github.com/lsernau/grh-lean) (commit
  `cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti

section Integral

variable {K L : Type*} [Field K] [IsAlgClosed K] [Ring L] [IsDomain L] [Algebra K L]

/-- An element of a domain `L` over an algebraically closed field `K` is integral over `K` if and
only if it lies in the range of `algebraMap K L`. -/
theorem IsAlgClosed.isIntegral_iff_mem_range {x : L} :
    IsIntegral K x ↔ x ∈ (algebraMap K L).range :=
  ⟨fun hx ↦ minpoly.mem_range_of_degree_eq_one K x
      (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hx)),
    fun ⟨_, ha⟩ ↦ ha ▸ isIntegral_algebraMap⟩

end Integral

section Factor

variable (R₀ R K L : Type*) [CommRing R₀] [Ring R] [Algebra R₀ R]
  [Field K] [IsAlgClosed K] [Algebra R₀ K] [FaithfulSMul R₀ K]
  [Ring L] [IsDomain L] [Algebra R₀ L] [Algebra K L] [IsScalarTower R₀ K L]
  [Algebra.IsAlgebraic R₀ R]

/-- Every element in the image of an `R₀`-algebra homomorphism from an algebraic `R₀`-algebra into
a domain `L` containing an algebraically closed subfield `K` (faithful over `R₀`) lies in the range
of `algebraMap K L`. -/
theorem IsAlgClosed.algHom_apply_mem_range (γ : R →ₐ[R₀] L) (r : R) :
    γ r ∈ (algebraMap K L).range :=
  IsAlgClosed.isIntegral_iff_mem_range.mp
    (((Algebra.IsAlgebraic.isAlgebraic r).algHom γ).extendScalars
      (FaithfulSMul.algebraMap_injective R₀ K)).isIntegral

/-- Postcomposition with `algebraMap K L` is a bijection `(R →ₐ[R₀] K) ≃ (R →ₐ[R₀] L)` whenever
`R` is algebraic over `R₀`, `K` is an algebraically closed field faithful over `R₀`, and `L` is an
integral domain containing `K`. -/
noncomputable def IsAlgClosed.algHomEquiv : (R →ₐ[R₀] K) ≃ (R →ₐ[R₀] L) :=
  let e : K ≃ₐ[R₀] (IsScalarTower.toAlgHom R₀ K L).range :=
    AlgEquiv.ofInjective (IsScalarTower.toAlgHom R₀ K L) (algebraMap K L).injective
  have he : ∀ y, (e y : L) = algebraMap K L y := fun y ↦ by
    simpa using
      AlgEquiv.ofInjective_apply (IsScalarTower.toAlgHom R₀ K L) (algebraMap K L).injective y
  { toFun δ := (IsScalarTower.toAlgHom R₀ K L).comp δ
    invFun γ := e.symm.toAlgHom.comp <|
      γ.codRestrict (IsScalarTower.toAlgHom R₀ K L).range
        (IsAlgClosed.algHom_apply_mem_range R₀ R K L γ)
    left_inv δ := by
      ext r
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_eq]
      exact Subtype.ext <| by
        simpa [he] using AlgHom.coe_codRestrict ((IsScalarTower.toAlgHom R₀ K L).comp δ) _ _ r
    right_inv γ := by
      ext r
      simpa [← he] using AlgHom.coe_codRestrict γ _ _ r }

@[simp]
theorem IsAlgClosed.algHomEquiv_apply (δ : R →ₐ[R₀] K) (r : R) :
    IsAlgClosed.algHomEquiv R₀ R K L δ r = algebraMap K L (δ r) := by rfl

@[simp]
theorem IsAlgClosed.algebraMap_algHomEquiv_symm_apply (γ : R →ₐ[R₀] L) (r : R) :
    algebraMap K L ((IsAlgClosed.algHomEquiv R₀ R K L).symm γ r) = γ r :=
  DFunLike.congr_fun ((IsAlgClosed.algHomEquiv R₀ R K L).apply_symm_apply γ) r

/-- Every `R₀`-algebra homomorphism `γ : R →ₐ[R₀] L` from an algebraic `R₀`-algebra `R` into a
domain `L` containing an algebraically closed subfield `K` (faithful over `R₀`) factors uniquely
through `K`. -/
theorem IsAlgClosed.existsUnique_algHom_comp_eq (γ : R →ₐ[R₀] L) :
    ∃! δ : R →ₐ[R₀] K, (IsScalarTower.toAlgHom R₀ K L).comp δ = γ :=
  (IsAlgClosed.algHomEquiv R₀ R K L).bijective.existsUnique γ

/-- An algebraic `R₀`-algebra `R` has the same number of `R₀`-algebra homomorphisms into a domain
`L` as into any algebraically closed subfield `K ⊆ L` faithful over `R₀`. -/
theorem IsAlgClosed.natCard_algHom_eq : Nat.card (R →ₐ[R₀] L) = Nat.card (R →ₐ[R₀] K) :=
  Nat.card_congr (IsAlgClosed.algHomEquiv R₀ R K L).symm

end Factor

end TauCeti
