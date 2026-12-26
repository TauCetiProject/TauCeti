/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Lambda
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.LocallyConstantRank
public import TauCeti.RingTheory.LambdaRing.Gamma.ZerothQuotient

/-!
# The γ-filtration of projective `K₀`

Let `R` be a commutative ring, `K₀(R)` the split Grothendieck ring of finitely generated
projective `R`-modules with its exterior pre-λ structure, and `H(R)` the ring of locally constant
integer functions on `Spec R` with the pointwise binomial structure. The rank `K₀(R) → H(R)` is a
morphism of pre-λ structures (`TauCeti.FiniteProjectiveModules.rankLambdaHom`), the rank
augmentation, and the rank section is a λ-section of it
(`TauCeti.FiniteProjectiveModules.rankSectionLambdaHom`). Its kernel is reduced `K₀`, which is
therefore a λ-ideal. This file is about the γ-filtration `Fⁿ` of reduced `K₀`:

* `F¹` is reduced `K₀`, so the zeroth γ-graded quotient `gr⁰ = K₀(R) / F¹` is `H(R)`, by the
  isomorphism induced by the rank, whose inverse is induced by the rank section;
* `ψᵏ`, `k ≥ 1`, acts on `gr⁰` as the identity, because it is the identity of the pointwise
  binomial structure;
* if `R` is semilocal, for instance a field or a local ring, then reduced `K₀` vanishes, and with
  it every `Fⁿ` with `n ≥ 1`.

## Main definitions

* `TauCeti.FiniteProjectiveModules.quotientGammaFiltrationOneEquiv`: the ring isomorphism
  `gr⁰ = K₀(R) / F¹ ≃+* H(R)` induced by the rank.

## Main results

* `TauCeti.FiniteProjectiveModules.isLambdaIdeal_reducedK0`: reduced `K₀` is a λ-ideal.
* `TauCeti.FiniteProjectiveModules.gammaFiltration_reducedK0_one`: `F¹` is reduced `K₀`.
* `TauCeti.FiniteProjectiveModules.extend_mem_gammaFiltration_reducedK0`: extension of scalars
  preserves the γ-filtration.
* `TauCeti.FiniteProjectiveModules.adams_sub_mem_reducedK0`: `ψᵏ x - x` has rank zero for
  `k ≥ 1`.
* `TauCeti.FiniteProjectiveModules.gammaFiltration_reducedK0_eq_bot`: for a semilocal ring,
  `Fⁿ = 0` for every `n ≥ 1`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, §2 (the rank
  and reduced `K₀`) and §4 (the γ-filtration of an augmented λ-ring).
-/

public section

universe u

namespace TauCeti.FiniteProjectiveModules

variable (R : Type u) [CommRing R]

/-- Reduced `K₀` is the kernel of the rank augmentation. -/
@[simp]
theorem ker_rankLambdaHom :
    RingHom.ker (rankLambdaHom R : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory →+*
      LocallyConstant (PrimeSpectrum R) ℤ) = reducedK0 R :=
  Ideal.ext fun _ ↦ by
    rw [RingHom.mem_ker, RingHom.coe_coe, coe_rankLambdaHom, mem_reducedK0_iff]

/-- Reduced `K₀` is a λ-ideal of the exterior structure. -/
theorem isLambdaIdeal_reducedK0 : (exteriorLambda R).IsLambdaIdeal (reducedK0 R) :=
  ker_rankLambdaHom R ▸ (rankLambdaHom R).isLambdaIdeal_ker

/-- **The first step of the γ-filtration of projective `K₀` is reduced `K₀`.** -/
@[simp]
theorem gammaFiltration_reducedK0_one :
    (exteriorLambda R).gammaFiltration (reducedK0 R) 1 = reducedK0 R :=
  (exteriorLambda R).gammaFiltration_one (isLambdaIdeal_reducedK0 R)

variable {R} in
/-- Extension of scalars preserves the γ-filtration of projective `K₀`. -/
theorem extend_mem_gammaFiltration_reducedK0 {S : Type u} [CommRing S] (f : R →+* S) {n : ℕ}
    {x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory}
    (hx : x ∈ (exteriorLambda R).gammaFiltration (reducedK0 R) n) :
    f.finiteProjectiveModulesSplitK0Extend x ∈
      (exteriorLambda S).gammaFiltration (reducedK0 S) n := by
  have h : (reducedK0 R).map (f.finiteProjectiveModulesExteriorLambdaHom :
      SplitK0.{u} (finiteProjectiveModules R).FullSubcategory →+* _) ≤ reducedK0 S :=
    Ideal.map_le_iff_le_comap.2 fun y hy ↦ by
      rw [mem_reducedK0_iff] at hy
      rw [Ideal.mem_comap, RingHom.coe_coe, RingHom.coe_finiteProjectiveModulesExteriorLambdaHom,
        mem_reducedK0_iff]
      ext q
      simp [hy]
  simpa using PreLambdaStructure.map_gammaFiltration_le f.finiteProjectiveModulesExteriorLambdaHom h
    n (Ideal.mem_map_of_mem _ hx)

/-- **`gr⁰ = H(R)`.** The rank induces a ring isomorphism from the zeroth γ-graded quotient
`K₀(R) / F¹` of projective `K₀` to the locally constant integer functions on `Spec R`. -/
noncomputable def quotientGammaFiltrationOneEquiv :
    SplitK0.{u} (finiteProjectiveModules R).FullSubcategory ⧸
        (exteriorLambda R).gammaFiltration (reducedK0 R) 1 ≃+*
      LocallyConstant (PrimeSpectrum R) ℤ :=
  (Ideal.quotEquivOfEq (by rw [ker_rankLambdaHom])).trans
    ((rankLambdaHom R).quotientGammaFiltrationOneEquiv (by simpa using rank_surjective R))

@[simp]
theorem quotientGammaFiltrationOneEquiv_mk
    (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
    quotientGammaFiltrationOneEquiv R (Ideal.Quotient.mk _ x) = rank R x := by
  simp [quotientGammaFiltrationOneEquiv]

/-- The inverse of `gr⁰ ≃ H(R)` is induced by the rank section. -/
@[simp]
theorem quotientGammaFiltrationOneEquiv_symm_apply (f : LocallyConstant (PrimeSpectrum R) ℤ) :
    (quotientGammaFiltrationOneEquiv R).symm f = Ideal.Quotient.mk _ (rankSection R f) :=
  (RingEquiv.symm_apply_eq _).2 (by simp)

/-- **`ψᵏ` acts on `gr⁰` as the identity.** For `k ≥ 1`, `ψᵏ x - x` has rank zero, because `ψᵏ`
is the identity of the pointwise binomial structure. -/
theorem adams_sub_mem_reducedK0 {k : ℕ} (hk : k ≠ 0)
    (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
    (exteriorLambda R).adams k x - x ∈ reducedK0 R := by
  simpa using (rankLambdaHom R).adams_sub_mem_gammaFiltration_one
    (PreLambdaStructure.binomial_locallyConstant_adams_apply hk) x

/-- **The positive γ-filtration of a semilocal ring vanishes.** If `R` has finitely many maximal
ideals, then reduced `K₀` vanishes, and with it every `Fⁿ ⊆ F¹` with `n ≥ 1`. -/
theorem gammaFiltration_reducedK0_eq_bot [Finite (MaximalSpectrum R)] {n : ℕ} (hn : n ≠ 0) :
    (exteriorLambda R).gammaFiltration (reducedK0 R) n = ⊥ :=
  eq_bot_iff.2 (((exteriorLambda R).gammaFiltration_le_self (isLambdaIdeal_reducedK0 R) hn).trans
    (reducedK0_eq_bot_of_finite_maximalSpectrum R).le)

end TauCeti.FiniteProjectiveModules
