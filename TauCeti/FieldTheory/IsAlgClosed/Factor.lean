/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Factoring algebra homomorphisms through algebraically closed and normal subfields

Canonical bijections for factoring algebra homomorphisms from algebraic algebras and normal
extensions into larger domains or fields, together with an injectivity criterion for integral
domain algebras:

* `TauCeti.IsAlgClosed.isIntegral_iff_mem_range`: an element of a domain `L` over an algebraically
  closed field `K` is integral over `K` iff it lies in the range of `algebraMap K L`.
* `TauCeti.IsAlgClosed.algHomEquiv`, `TauCeti.IsAlgClosed.existsUnique_algHom_comp_eq`, and
  `TauCeti.IsAlgClosed.natCard_algHom_eq`: every `R₀`-algebra homomorphism `R →ₐ[R₀] L` from an
  algebraic `R₀`-algebra `R` into a domain `L` containing an algebraically closed subfield `K`
  (faithful over `R₀`) factors uniquely through `K`, giving `(R →ₐ[R₀] K) ≃ (R →ₐ[R₀] L)`.
* `TauCeti.Normal.algEquivEquivAlgHom` and `TauCeti.Normal.existsUnique_algEquiv_apply_eq`: every
  `R₀`-algebra homomorphism `K →ₐ[R₀] L` from a normal extension `K` of `Frac(R₀)` into a field
  `L` containing `K` is given uniquely by an automorphism in `K ≃ₐ[F] K` followed by
  `algebraMap K L`.
* `TauCeti.AlgHom.injective_of_isIntegral`: any `R₀`-algebra homomorphism from an integral domain
  integral over `R₀` into a faithful `R₀`-algebra is injective.

## References

* Adapted and generalized from `src/Lib/PadicHodge/Crystalline/HodgeTateForms.lean`
  (`New.Period.exists_algHom_lift`), `src/Lib/PadicHodge/Crystalline/Basic.lean`
  (`New.Period.exists_gp_eq_algHom`), and `src/Lib/PadicHodge/Kisin/KummerChartExistence.lean`
  (`New.Lift.wittToQpBar_injective`) of
  [grh-lean](https://github.com/lsernau/grh-lean) (commit
  `cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti

section Integral

variable {K L : Type*} [Field K] [IsAlgClosed K] [Ring L] [IsDomain L] [Algebra K L]

/-- An element of a domain `L` over an algebraically closed field `K` is integral over `K` if and
only if it lies in the range of `algebraMap K L`. -/
theorem IsAlgClosed.isIntegral_iff_mem_range {x : L} :
    IsIntegral K x ↔ x ∈ (algebraMap K L).range := by
  refine ⟨fun hx ↦ ⟨-(minpoly K x).coeff 0, ?_⟩, fun ⟨a, ha⟩ ↦ ha ▸ isIntegral_algebraMap⟩
  have hq : (minpoly K x).leadingCoeff = 1 := minpoly.monic hx
  have hdeg : (minpoly K x).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hx)
  have haeval : Polynomial.aeval x (minpoly K x) = 0 := minpoly.aeval K x
  rw [Polynomial.eq_X_add_C_of_degree_eq_one hdeg, hq, Polynomial.C_1, one_mul, map_add,
    Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at haeval
  exact (map_neg (algebraMap K L) ((minpoly K x).coeff 0)).symm ▸ haeval.symm

end Integral

section Factor

variable (R₀ R K L : Type*) [CommRing R₀] [CommRing R] [Algebra R₀ R]
  [Field K] [IsAlgClosed K] [Algebra R₀ K] [FaithfulSMul R₀ K]
  [CommRing L] [IsDomain L] [Algebra R₀ L] [Algebra K L] [IsScalarTower R₀ K L]
  [Algebra.IsAlgebraic R₀ R]

/-- Postcomposition with `algebraMap K L` is a bijection `(R →ₐ[R₀] K) ≃ (R →ₐ[R₀] L)` whenever
`R` is algebraic over `R₀`, `K` is an algebraically closed field faithful over `R₀`, and `L` is an
integral domain containing `K`. -/
noncomputable def IsAlgClosed.algHomEquiv : (R →ₐ[R₀] K) ≃ (R →ₐ[R₀] L) where
  toFun δ := (IsScalarTower.toAlgHom R₀ K L).comp δ
  invFun γ :=
    let e : K ≃ₐ[R₀] (IsScalarTower.toAlgHom R₀ K L).range :=
      AlgEquiv.ofInjective (IsScalarTower.toAlgHom R₀ K L) (algebraMap K L).injective
    e.symm.toAlgHom.comp <| γ.codRestrict (IsScalarTower.toAlgHom R₀ K L).range fun r ↦ by
      have halg : IsAlgebraic K (γ r) :=
        ((Algebra.IsAlgebraic.isAlgebraic r).algHom γ).extendScalars
          (FaithfulSMul.algebraMap_injective R₀ K)
      exact IsAlgClosed.isIntegral_iff_mem_range.mp halg.isIntegral
  left_inv δ := by
    ext r
    exact (algebraMap K L).injective <| congrArg Subtype.val <|
      (AlgEquiv.ofInjective (IsScalarTower.toAlgHom R₀ K L)
        (algebraMap K L).injective).apply_symm_apply ⟨algebraMap K L (δ r), δ r, rfl⟩
  right_inv γ := by
    ext r
    exact congrArg Subtype.val <| (AlgEquiv.ofInjective (IsScalarTower.toAlgHom R₀ K L)
      (algebraMap K L).injective).apply_symm_apply ⟨γ r, _⟩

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

section NormalFractionRing

variable (R₀ F K L : Type*) [CommRing R₀] [Field F] [Algebra R₀ F] [IsFractionRing R₀ F]
  [Field K] [Algebra R₀ K] [Algebra F K] [IsScalarTower R₀ F K] [Normal F K]
  [Field L] [Algebra R₀ L] [Algebra F L] [Algebra K L]
  [IsScalarTower R₀ F L] [IsScalarTower R₀ K L] [IsScalarTower F K L]

/-- For a normal extension `K` of the fraction field `F` of `R₀` inside a field `L`, every
`R₀`-algebra homomorphism `K →ₐ[R₀] L` comes from a unique `F`-automorphism of `K`. -/
noncomputable def Normal.algEquivEquivAlgHom : (K ≃ₐ[F] K) ≃ (K →ₐ[R₀] L) where
  toFun s := (IsScalarTower.toAlgHom R₀ K L).comp (s.restrictScalars R₀).toAlgHom
  invFun γ := (γ.extendScalarsOfIsLocalization F (nonZeroDivisors R₀)).restrictNormal' K
  left_inv s := by
    ext x
    let f : K →ₐ[R₀] L := (IsScalarTower.toAlgHom R₀ K L).comp (s.restrictScalars R₀).toAlgHom
    exact (algebraMap K L).injective <| AlgHom.restrictNormal_commutes
      (f.extendScalarsOfIsLocalization F (nonZeroDivisors R₀)) K x
  right_inv γ := by
    ext x
    exact AlgHom.restrictNormal_commutes
      (γ.extendScalarsOfIsLocalization F (nonZeroDivisors R₀)) K x

@[simp]
theorem Normal.algEquivEquivAlgHom_apply (s : K ≃ₐ[F] K) (x : K) :
    Normal.algEquivEquivAlgHom R₀ F K L s x = algebraMap K L (s x) := by rfl

@[simp]
theorem Normal.algebraMap_algEquivEquivAlgHom_symm_apply (γ : K →ₐ[R₀] L) (x : K) :
    algebraMap K L ((Normal.algEquivEquivAlgHom R₀ F K L).symm γ x) = γ x :=
  DFunLike.congr_fun ((Normal.algEquivEquivAlgHom R₀ F K L).apply_symm_apply γ) x

/-- Every `R₀`-algebra homomorphism `γ : K →ₐ[R₀] L` from a normal extension `K` of `Frac(R₀)`
into a field `L` containing `K` agrees with `algebraMap K L ∘ s` for a unique `s : K ≃ₐ[F] K`. -/
theorem Normal.existsUnique_algEquiv_apply_eq (γ : K →ₐ[R₀] L) :
    ∃! s : K ≃ₐ[F] K, ∀ x : K, γ x = algebraMap K L (s x) := by
  obtain ⟨s, hs, huniq⟩ := (Normal.algEquivEquivAlgHom R₀ F K L).bijective.existsUnique γ
  exact ⟨s, fun x ↦ (DFunLike.congr_fun hs x).symm,
    fun s' hs' ↦ huniq s' (AlgHom.ext fun x ↦ (hs' x).symm)⟩

end NormalFractionRing

section IntegralInjective

variable {R₀ R S : Type*} [CommRing R₀] [CommRing R] [IsDomain R] [Algebra R₀ R]
  [Algebra.IsIntegral R₀ R] [CommRing S] [Algebra R₀ S] [FaithfulSMul R₀ S]

/-- Every `R₀`-algebra homomorphism from an integral domain `R` integral over `R₀` into a faithful
`R₀`-algebra `S` is injective. -/
theorem AlgHom.injective_of_isIntegral (φ : R →ₐ[R₀] S) : Function.Injective φ := by
  have : Nontrivial R₀ := RingHom.domain_nontrivial (algebraMap R₀ R)
  have hker : (RingHom.ker φ.toRingHom).LiesOver (⊥ : Ideal R₀) := by
    refine ⟨le_antisymm bot_le fun r hr ↦ ?_⟩
    exact FaithfulSMul.algebraMap_injective R₀ S (by simpa [φ.commutes] using hr)
  exact (injective_iff_map_eq_zero φ).mpr fun x hx ↦
    (Ideal.eq_bot_of_liesOver_bot R₀ (RingHom.ker φ.toRingHom)).le hx

end IntegralInjective

end TauCeti
