/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.LocalPolynomial.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.PotentialGoodReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Frobenius
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.GoodPrimes
public import TauCeti.RingTheory.DedekindDomain.Localization.AtPrime
public import Mathlib.NumberTheory.NumberField.Basic
-- Proof-only: the dual isogeny, with `φ̂ ∘ φ = [deg φ]` on points.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
-- Proof-only: a nonzero morphism is onto on points over an algebraically closed field.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
-- Proof-only: an isogeny compares quadratic relations of a field endomorphism at `P` and `φ P`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.QuadraticRelation
-- Proof-only: the source of an isogeny into an elliptic curve is elliptic.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IsElliptic
-- Proof-only: isogenous curves have isogenous minimal equations.
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Isogeny
-- Proof-only: torsion over unramified extensions and the uniform component-index bound.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.UnramifiedTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Unramified
-- Proof-only: a prime different from the residue characteristic.
import TauCeti.Algebra.CharP.Lemmas
-- Proof-only: a `p`-primary image of a torsion point has a `p`-primary preimage.
import TauCeti.Algebra.Group.Primary.Basic
-- Proof-only: a prime different from the residue characteristic is nonzero in `K^{alg}`.
import TauCeti.NumberTheory.LocalField.NatCastValuation
-- Proof-only: the order of the residue field is prime to the integers nonzero in it.
import TauCeti.FieldTheory.Finite.Card
-- Proof-only: `E[ℓ]` is free of rank two over `ℤ/ℓ`, so it has a point of order `ℓ`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
-- Proof-only: the `j`-invariant criterion for potential good reduction.
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.PotentialGoodReduction
-- Proof-only: integrality in a completion of a number field is integrality in the localization.
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Localization
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Isogenous curves have the same local polynomial

Let `φ : E₁ → E₂` be an isogeny of elliptic curves over a field `F`, and let `K` be an
algebraically closed extension of `F`. An `F`-automorphism `σ` of `K` that fixes every point of
`E₁(K)` of `ℓ`-power order also fixes every point of `E₂(K)` of `ℓ`-power order. Indeed `φ` is
onto `E₂(K)`; a point `Q` of order dividing `ℓ ^ k` is `φ P`, and `P` is killed by `deg φ · ℓ ^ k`,
because `φ̂ ∘ φ = [deg φ]`. Writing `deg φ = ℓ ^ a · m` with `ℓ ∤ m` and `u m ≡ 1 mod ℓ ^ k`, the
point `P₀ = u m P` has `ℓ`-power order and `φ P₀ = Q`
(`TauCeti.exists_mem_primaryComponent_apply_eq`). Since `φ` is defined over `F`, it commutes
with `σ`, so `σ Q = φ (σ P₀) = φ P₀ = Q`. Applied to `φ` and to its dual, this says that `σ` acts
trivially on the Tate module `T_ℓ E₁` exactly when it does on `T_ℓ E₂`.

Over a nonarchimedean local field `K`, the criteria of Néron, Ogg and Shafarevich read good
reduction and potential good reduction off the action of the inertia subgroup of
`Gal(K^{alg}/K)` on `T_ℓ E`, for a prime `ℓ` different from the residue characteristic. So
**isogenous curves have good reduction together** (Silverman AEC VII.7.2) and **potential good
reduction together**. Good reduction is a property of a minimal equation, so the first statement
is made for minimal equations and, for arbitrary equations, for the chosen minimal equations
`W.minimal 𝒪[K]`, whose reduction type decides the local factor of the `L`-function
(`WeierstrassCurve.localPolynomial`).

At good reduction **isogenous curves have reductions with the same Frobenius trace** `a_q`. An
arithmetic Frobenius lift `σ` satisfies `σ (σ P) = a_q • σ P - q • P` on the prime-to-`p` torsion
of each curve (`WeierstrassCurve.Affine.Point.map_map_eq_of_isArithFrobeniusLift`). If `P` is a
point of `E₁` of prime order `ℓ ≠ p`, applying `φ` to the relation for `E₁` and comparing with the
relation for `E₂` at `φ P` gives `(a₁ - a₂) • φ P = 0`, so `deg φ · (a₁ - a₂)` kills `P`. Taking
`ℓ` larger than this integer forces `a₁ = a₂`, so the reductions have the same number
`q + 1 - a_q` of points. The local polynomial is `1 - a_q T + q T²` at good reduction, so isogenous
curves have the same local polynomial there. At bad reduction that is
potentially good the local polynomial is `1`
(`WeierstrassCurve.localPolynomial_eq_one_of_hasPotentialGoodReduction_of_not_hasGoodReduction`),
so **isogenous curves have the same local polynomial wherever they have potential good
reduction**.

At multiplicative reduction the local polynomial is `1 - a_q T`, with `a_q = ±1` recording
whether the node splits. Over a finite unramified extension, lift a point of prime order `ℓ`
from a split residue node. Choose `ℓ` larger than the degree of the isogeny and the uniform
component-index bound for the target. Its image is nonzero and has nonsingular reduction. Comparing
the Frobenius actions `a₁ q` and `a₂ q` on this image forces `a₁ = a₂`. Thus multiplicative
reduction is preserved, including its splitting behavior, and the local polynomials agree at
every place. Consequently, isogenous minimal equations have equally many nonsingular points
on their reductions at every reduction type. This common count enters the formal-filtration
indices used in local isogeny formulas. At bad reduction the count is `q - a_q`, since the
singular point contributes to the Frobenius trace but is omitted from the point group.

## Main results

* `TauCeti.Isogeny.point_map_eq_self_of_nsmul_eq_zero`: an automorphism fixing the `ℓ`-power
  torsion of `E₁` fixes the `ℓ`-power torsion of an isogenous `E₂`.
* `TauCeti.Isogeny.tateModuleGaloisRepresentation_eq_one_iff`: an automorphism acts trivially on
  `T_ℓ E₁` exactly when it acts trivially on `T_ℓ E₂`.
* `TauCeti.Isogeny.hasGoodReduction_iff`: isogenous minimal equations over a local field have good
  reduction together.
* `TauCeti.Isogeny.hasGoodReduction_minimal_iff`: the same for the chosen minimal equations of
  isogenous curves.
* `TauCeti.Isogeny.hasGoodReductionAt_iff`: isogenous elliptic curves over `ℚ` have good
  reduction at the same primes.
* `TauCeti.Isogeny.hasPotentialGoodReduction_iff`: isogenous curves over a local field have
  potential good reduction together.
* `TauCeti.Isogeny.isInteger_j_iff`: isogenous curves over a number field have `j`-invariants
  integral at the same finite places.
* `TauCeti.Isogeny.frobeniusTrace_reduction_eq`: isogenous minimal equations have reductions
  with the same Frobenius trace, at every reduction type.
* `TauCeti.Isogeny.natCard_point_reduction_eq`: their nonsingular reductions have the same number
  of points, including at bad reduction.
* `TauCeti.Isogeny.localPolynomial_eq_of_hasGoodReduction`: at good reduction, isogenous curves
  have the same local polynomial.
* `TauCeti.Isogeny.localPolynomial_eq_of_hasPotentialGoodReduction`: at potential good reduction,
  isogenous curves have the same local polynomial.
* `TauCeti.Isogeny.frobeniusTrace_reduction_eq_of_hasMultiplicativeReduction`: isogenous minimal
  equations have the same Frobenius trace at multiplicative reduction.
* `TauCeti.Isogeny.hasMultiplicativeReduction_iff`: isogenous minimal equations have
  multiplicative reduction together.
* `TauCeti.Isogeny.localPolynomial_eq_of_localField`: isogenous curves over a nonarchimedean
  local field have the same local polynomial, with no restriction on the reduction type.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.6.1, V.2.3.1, VII.5,
  VII.7.1–VII.7.3.
-/

public section

open ValuativeRel WeierstrassCurve

namespace TauCeti.Isogeny

section Torsion

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K] [IsAlgClosed K]

/-- **Isogenies carry fixed `ℓ`-power torsion to fixed `ℓ`-power torsion.** Let `φ : W₁ → W₂` be
an isogeny over `F`, let `K` be an algebraically closed extension of `F`, and let `ℓ` be a prime.
If an `F`-automorphism `σ` of `K` fixes every point of `W₁(K)` of order dividing a power of `ℓ`,
then it fixes every such point of `W₂(K)`. -/
theorem point_map_eq_self_of_nsmul_eq_zero {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic]
    [W₂.IsElliptic] (φ : Isogeny W₁ W₂) {ℓ : ℕ} (hℓ : ℓ.Prime) {σ : K ≃ₐ[F] K}
    (h : ∀ k, ∀ P : (W₁⁄K).toAffine.Point, ℓ ^ k • P = 0 → Affine.Point.map σ.toAlgHom P = P)
    {k : ℕ} {Q : (W₂⁄K).toAffine.Point} (hQ : ℓ ^ k • Q = 0) :
    Affine.Point.map σ.toAlgHom Q = Q := by
  set f := (Hom.ofIsogeny φ).map (algebraMap F K)
  have hf : f ≠ 0 := by
    rw [Ne, Hom.map_eq_zero_iff]
    exact Hom.ofIsogeny_ne_zero φ
  obtain ⟨P, rfl⟩ := Hom.pointMap_surjective hf Q
  -- restate `hQ` with the group law of the codomain of `f`, the same up to unfolding `W₂⁄K`
  replace hQ : ℓ ^ k • f.pointMap P = 0 := hQ
  -- `P` is killed by `deg φ · ℓ ^ k`, since `f̂ (f (ℓ ^ k • P)) = deg φ • ℓ ^ k • P`
  have hP : IsOfFinAddOrder P := by
    have hd := f.dual_pointMap_pointMap (ℓ ^ k • P)
    simp only [Hom.pointMap_nsmul, hQ, Hom.pointMap_zero, smul_smul] at hd
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, Nat.pos_of_ne_zero <| mul_ne_zero
      ((Hom.degree_eq_zero_iff f).not.2 hf) (pow_ne_zero k hℓ.ne_zero), hd.symm⟩
  -- so some point `P₀` of `ℓ`-power order has the same image as `P`
  obtain ⟨P₀, ⟨n, hP₀⟩, hfP₀⟩ :=
    exists_mem_primaryComponent_apply_eq f.pointMapHom hP ⟨k, by simpa using hQ⟩
  -- `f` commutes with `σ`, which fixes `P₀`
  have hσ := Hom.pointMap_map_algebraMap_map (Hom.ofIsogeny φ) σ.toAlgHom P₀
  simp only [Hom.pointMapHom_apply] at hfP₀
  rw [h _ _ hP₀, hfP₀] at hσ
  exact hσ.symm

variable {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]

/-- **Isogenous curves have the same automorphisms acting trivially on the Tate module.** Let
`φ : W₁ → W₂` be an isogeny over `F`, let `K` be an algebraically closed extension of `F`, and let
`ℓ` be a prime invertible in `K`. If an `F`-automorphism `σ` of `K` acts trivially on `T_ℓ W₁`,
then it acts trivially on `T_ℓ W₂`. -/
theorem tateModuleGaloisRepresentation_eq_one (φ : Isogeny W₁.toAffine W₂.toAffine) {ℓ : ℕ}
    [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) {σ : K ≃ₐ[F] K}
    (h : W₁.tateModuleGaloisRepresentation ℓ σ = 1) :
    W₂.tateModuleGaloisRepresentation ℓ σ = 1 := by
  rw [WeierstrassCurve.tateModuleGaloisRepresentation_eq_one_iff hℓ] at h ⊢
  exact fun _ _ ↦ φ.point_map_eq_self_of_nsmul_eq_zero Fact.out h

/-- **Isogenous curves have the same automorphisms acting trivially on the Tate module**: for an
isogeny `φ : W₁ → W₂` over `F`, an algebraically closed extension `K` of `F` and a prime `ℓ`
invertible in `K`, an `F`-automorphism of `K` acts trivially on `T_ℓ W₁` exactly when it acts
trivially on `T_ℓ W₂`. -/
theorem tateModuleGaloisRepresentation_eq_one_iff (φ : Isogeny W₁.toAffine W₂.toAffine) {ℓ : ℕ}
    [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) {σ : K ≃ₐ[F] K} :
    W₁.tateModuleGaloisRepresentation ℓ σ = 1 ↔ W₂.tateModuleGaloisRepresentation ℓ σ = 1 :=
  ⟨φ.tateModuleGaloisRepresentation_eq_one hℓ, φ.dual.tateModuleGaloisRepresentation_eq_one hℓ⟩

end Torsion

section LocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]

/-- **Isogenous curves have good reduction together** (Silverman AEC VII.7.2). Let `W₁` and `W₂`
be elliptic curves over a nonarchimedean local field `K`, given by minimal equations. If there is
an isogeny `W₁ → W₂`, then `W₁` has good reduction exactly when `W₂` does. -/
theorem hasGoodReduction_iff [IsMinimal 𝒪[K] W₁] [IsMinimal 𝒪[K] W₂]
    (φ : Isogeny W₁.toAffine W₂.toAffine) :
    W₁.HasGoodReduction 𝒪[K] ↔ W₂.HasGoodReduction 𝒪[K] := by
  classical
  obtain ⟨ℓ, hℓ, hℓ₀⟩ := exists_prime_natCast_ne_zero 𝓀[K]
  have := Fact.mk hℓ
  rw [W₁.hasGoodReduction_iff_forall_mem_inertiaSubgroup_tateModuleGaloisRepresentation_eq_one hℓ₀,
    W₂.hasGoodReduction_iff_forall_mem_inertiaSubgroup_tateModuleGaloisRepresentation_eq_one hℓ₀]
  exact forall₂_congr fun σ _ ↦
    φ.tateModuleGaloisRepresentation_eq_one_iff <|
      natCast_ne_zero_of_residueField_natCast_ne_zero hℓ₀

/-- **Isogenous curves have good reduction together**, read on the chosen minimal equations: if
there is an isogeny `W₁ → W₂` of elliptic curves over a nonarchimedean local field `K`, then the
minimal equation of `W₁` has good reduction exactly when that of `W₂` does. -/
theorem hasGoodReduction_minimal_iff (φ : Isogeny W₁.toAffine W₂.toAffine) :
    (W₁.minimal 𝒪[K]).HasGoodReduction 𝒪[K] ↔ (W₂.minimal 𝒪[K]).HasGoodReduction 𝒪[K] := by
  obtain ⟨ψ⟩ := φ.nonempty_isogeny_minimal 𝒪[K]
  exact ψ.hasGoodReduction_iff

/-- **Isogenous curves have potential good reduction together.** If there is an isogeny
`W₁ → W₂` of elliptic curves over a nonarchimedean local field `K`, then `W₁` has potential good
reduction exactly when `W₂` does. -/
theorem hasPotentialGoodReduction_iff (φ : Isogeny W₁.toAffine W₂.toAffine) :
    W₁.HasPotentialGoodReduction 𝒪[K] ↔ W₂.HasPotentialGoodReduction 𝒪[K] := by
  classical
  obtain ⟨ℓ, hℓ, hℓ₀⟩ := exists_prime_natCast_ne_zero 𝓀[K]
  have := Fact.mk hℓ
  -- the elements of inertia acting trivially on one Tate module act trivially on the other
  have key {V₁ V₂ : WeierstrassCurve K} [V₁.IsElliptic] [V₂.IsElliptic]
      (ψ : Isogeny V₁.toAffine V₂.toAffine) (h : V₁.HasPotentialGoodReduction 𝒪[K]) :
      V₂.HasPotentialGoodReduction 𝒪[K] := by
    obtain ⟨M, _, hM⟩ := h.exists_tateModuleGaloisRepresentation_eq_one
    exact V₂.hasPotentialGoodReduction_of_tateModuleGaloisRepresentation_eq_one M hℓ₀
      fun σ hσ hσM ↦ ψ.tateModuleGaloisRepresentation_eq_one
        (natCast_ne_zero_of_residueField_natCast_ne_zero hℓ₀) (hM ℓ hℓ₀ σ hσ hσM)
  exact ⟨key φ, key φ.dual⟩

/-- **Isogenous curves have reductions with the same Frobenius trace** at good reduction. Let
`W₁` and `W₂` be elliptic curves over a nonarchimedean local field `K`, given by minimal equations,
and let `W₁` have good reduction. If there is an isogeny `W₁ → W₂`, the reductions of `W₁` and `W₂`
have the same Frobenius trace `a_q = q + 1 - #E(k)` over the residue field `k`. -/
private theorem frobeniusTrace_reduction_eq_of_hasGoodReduction
    [IsMinimal 𝒪[K] W₁] [IsMinimal 𝒪[K] W₂]
    (φ : Isogeny W₁.toAffine W₂.toAffine) (h : W₁.HasGoodReduction 𝒪[K]) :
    (W₁.reduction 𝒪[K]).frobeniusTrace = (W₂.reduction 𝒪[K]).frobeniusTrace := by
  classical
  have h₂ : W₂.HasGoodReduction 𝒪[K] := φ.hasGoodReduction_iff.mp h
  set a₁ := (W₁.reduction 𝒪[K]).frobeniusTrace
  set a₂ := (W₂.reduction 𝒪[K]).frobeniusTrace
  by_contra hne
  -- `N = deg φ · (a₁ - a₂)` is nonzero; pick a prime `ℓ > |N|` away from the residue characteristic
  set N : ℤ := φ.degree * (a₁ - a₂)
  have hN : N ≠ 0 := mul_ne_zero (by exact_mod_cast φ.degree_pos.ne') (sub_ne_zero.mpr hne)
  obtain ⟨ℓ, hℓ, hNℓ, hℓ₀⟩ := exists_prime_lt_natCast_ne_zero 𝓀[K] N.natAbs
  have := Fact.mk hℓ
  -- a point `P` of order `ℓ` on `W₁` over `K^{alg}`
  obtain ⟨b⟩ := nonempty_basis_torsionBy (W₁⁄(AlgebraicClosure K)) ℓ
    (natCast_ne_zero_of_residueField_natCast_ne_zero hℓ₀)
  set P : (W₁⁄(AlgebraicClosure K)).toAffine.Point := (b 0).val
  have hP0 : P ≠ 0 := fun h0 ↦ b.ne_zero 0 (Subtype.ext h0)
  have hℓP : ℓ • P = 0 := AddSubgroup.torsionBy.nsmul_iff.mp (b 0).property
  -- an arithmetic Frobenius lift `σ` satisfies `σ² - a σ + q = 0` on the `ℓ`-torsion of both
  -- curves, at `P` and at `φ P`; comparing them, `N` kills `P`
  obtain ⟨σ, hσ⟩ := exists_isArithFrobeniusLift K
  set f := (Hom.ofIsogeny φ).map (algebraMap K (AlgebraicClosure K))
  set Q : (W₂⁄(AlgebraicClosure K)).toAffine.Point := f.pointMap P
  have hℓQ : ℓ • Q = 0 :=
    (f.pointMap_nsmul ℓ P).symm.trans ((congrArg f.pointMap hℓP).trans f.pointMap_zero)
  have hNP : N • P = 0 := φ.degree_mul_sub_zsmul_eq_zero rfl
    (Affine.Point.map_map_eq_of_isArithFrobeniusLift h hσ hℓ₀ hℓP)
    (Affine.Point.map_map_eq_of_isArithFrobeniusLift h₂ hσ hℓ₀ hℓQ)
  -- hence `ℓ ∣ N`, which is impossible
  have hdvd : (ℓ : ℤ) ∣ N := by
    rw [← addOrderOf_eq_prime hℓP hP0]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hNP
  exact hN (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by simpa using hNℓ))

/-- **Isogenous curves have the same local factor at good reduction.** If there is an isogeny
`W₁ → W₂` of elliptic curves over a nonarchimedean local field `K` and the minimal equation of `W₁`
has good reduction, then the local polynomials (`WeierstrassCurve.localPolynomial`) of `W₁` and
`W₂` agree, both being `1 - a_q T + q T²` with the same Frobenius trace `a_q`. -/
theorem localPolynomial_eq_of_hasGoodReduction (φ : Isogeny W₁.toAffine W₂.toAffine)
    (h : (W₁.minimal 𝒪[K]).HasGoodReduction 𝒪[K]) :
    W₁.localPolynomial 𝒪[K] = W₂.localPolynomial 𝒪[K] := by
  obtain ⟨ψ⟩ := φ.nonempty_isogeny_minimal 𝒪[K]
  rw [WeierstrassCurve.localPolynomial_eq_of_hasGoodReduction _ W₁ h,
    WeierstrassCurve.localPolynomial_eq_of_hasGoodReduction _ W₂ (ψ.hasGoodReduction_iff.mp h),
    ψ.frobeniusTrace_reduction_eq_of_hasGoodReduction h]

/-- **Isogenous curves have the same local factor at potential good reduction.** If there is an
isogeny `W₁ → W₂` of elliptic curves over a nonarchimedean local field `K` and `W₁` has potential
good reduction, then the local polynomials (`WeierstrassCurve.localPolynomial`) of `W₁` and `W₂`
agree: at good reduction they are `1 - a_q T + q T²` with the same `a_q`, and at bad reduction
both are `1`. -/
theorem localPolynomial_eq_of_hasPotentialGoodReduction (φ : Isogeny W₁.toAffine W₂.toAffine)
    (h : W₁.HasPotentialGoodReduction 𝒪[K]) :
    W₁.localPolynomial 𝒪[K] = W₂.localPolynomial 𝒪[K] := by
  by_cases hb : (W₁.minimal 𝒪[K]).HasGoodReduction 𝒪[K]
  · exact φ.localPolynomial_eq_of_hasGoodReduction hb
  rw [localPolynomial_eq_one_of_hasPotentialGoodReduction_of_not_hasGoodReduction _ h hb,
    localPolynomial_eq_one_of_hasPotentialGoodReduction_of_not_hasGoodReduction _
      (φ.hasPotentialGoodReduction_iff.1 h) (φ.hasGoodReduction_minimal_iff.not.1 hb)]

end LocalField

section Rational

variable {E₁ E₂ : WeierstrassCurve ℚ} [E₂.IsElliptic]

/-- **Isogenous elliptic curves over `ℚ` have good reduction at the same primes** (Silverman AEC
VII.7.2): `hasGoodReduction_minimal_iff` for the base change of the isogeny to `ℚ_[p]`. The source
of an isogeny into an elliptic curve is elliptic (`TauCeti.Isogeny.isElliptic`). -/
theorem hasGoodReductionAt_iff (φ : Isogeny E₁.toAffine E₂.toAffine) {p : Nat.Primes} :
    E₁.HasGoodReductionAt p ↔ E₂.HasGoodReductionAt p := by
  have : E₁.IsElliptic := φ.isElliptic
  rw [hasGoodReductionAt_iff_integerRing, hasGoodReductionAt_iff_integerRing]
  exact (φ.baseChange ℚ_[p]).hasGoodReduction_minimal_iff

end Rational

section NumberField

open IsDedekindDomain
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic]
  [W₂.IsElliptic]

/-- **Isogenous elliptic curves over a number field have `j`-invariants integral at the same
places.** At a finite place `v`, the `j`-invariant lies in the localization at `v` exactly when
the curve has potential good reduction over the completion `K_v`
(`WeierstrassCurve.hasPotentialGoodReduction_iff_isInteger_j`), and isogenous curves have
potential good reduction together (`TauCeti.Isogeny.hasPotentialGoodReduction_iff`). -/
theorem isInteger_j_iff (φ : Isogeny W₁.toAffine W₂.toAffine) (v : HeightOneSpectrum (𝓞 K)) :
    IsLocalization.IsInteger (Localization.AtPrime v.asIdeal) W₁.j ↔
      IsLocalization.IsInteger (Localization.AtPrime v.asIdeal) W₂.j := by
  have key (W : WeierstrassCurve K) [W.IsElliptic] :
      IsLocalization.IsInteger (Localization.AtPrime v.asIdeal) W.j ↔
        (W.baseChange (v.adicCompletion K)).HasPotentialGoodReduction
          𝒪[v.adicCompletion K] := by
    have hj : (W.baseChange (v.adicCompletion K)).j = algebraMap K _ W.j := by
      simp only [WeierstrassCurve.baseChange, map_j]
    rw [hasPotentialGoodReduction_iff_isInteger_j, hj,
      ← v.isInteger_adicCompletionIntegers_algebraMap_iff]
    -- both rings of integers are the same subring of `K_v`
    have h (x : v.adicCompletion K) :
        x ∈ 𝒪[v.adicCompletion K] ↔ x ∈ v.adicCompletionIntegers K := by
      rw [v.integer_eq_adicCompletionIntegers (K := K), ValuationSubring.mem_toSubring]
    simp only [IsLocalization.IsInteger, RingHom.mem_rangeS]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨⟨x, (h x).mpr x.property⟩, hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨⟨x, (h x).mp x.property⟩, hx⟩⟩
  rw [key, key]
  exact (φ.baseChange (v.adicCompletion K)).hasPotentialGoodReduction_iff

end NumberField

section FiniteExtension

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  [DecidableEq L] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  [IsMinimal 𝒪[K] W₁] [IsMinimal 𝒪[K] W₂]

omit [Module.Finite K L] in
/-- **A curve isogenous to one with multiplicative reduction has multiplicative reduction, given a
point of order prime to `p` with nonsingular reduction.** Let `W₁` and `W₂` be elliptic curves
over a nonarchimedean local field `K`, given by minimal equations, let `W₁` have multiplicative
reduction, and let `φ : W₁ → W₂` be an isogeny. If, over an extension `L/K` of local fields, some
nonzero point of `W₂(L)` with nonsingular reduction is killed by an integer `n` nonzero in the
residue field of `K`, then `W₂` has multiplicative reduction. -/
private theorem hasMultiplicativeReduction_of_nsmul_eq_zero
    (h₁ : W₁.HasMultiplicativeReduction 𝒪[K])
    (φ : Isogeny W₁.toAffine W₂.toAffine) {n : ℕ} (hn : (n : 𝓀[K]) ≠ 0)
    {Q : (W₂⁄L).toAffine.Point} (hQ : n • Q = 0)
    (hQ₀ : Q ∈ (W₂⁄L).toAffine.nonsingularReduction (valuation L)) (hQ0 : Q ≠ 0) :
    W₂.HasMultiplicativeReduction 𝒪[K] := by
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction 𝒪[K] (W := W₂)
    with h₂ | h₂ | h₂
  · exact absurd (φ.hasGoodReduction_iff.2 h₂) h₁.not_hasGoodReduction
  · exact h₂
  · exact absurd (Affine.Point.eq_zero_of_hasAdditiveReduction h₂ hn hQ₀ hQ) hQ0

/-- **Isogenous curves with multiplicative reduction have reductions with the same Frobenius
trace, given a point with nonsingular reduction on both.** Let `W₁` and `W₂` be elliptic curves
over a nonarchimedean local field `K` whose residue field has `q` elements, given by minimal
equations, let `W₁` have multiplicative reduction, and let `φ : W₁ → W₂` be an isogeny. Let `L/K` be
a finite extension with an automorphism `τ` acting on the residue field of `L` as `x ↦ x ^ q`, and
let `P` be a point of `W₁(L)` killed by an odd integer `n` nonzero in the residue field of `K`. If
`P` and `φ P ≠ 0` both have nonsingular reduction, then `W₂` has multiplicative reduction too
by the preceding lemma, and the reductions of `W₁` and
`W₂` have the same Frobenius trace, so the two reductions are both split or both nonsplit. -/
private theorem frobeniusTrace_reduction_eq_of_torsion_point
    (h₁ : W₁.HasMultiplicativeReduction 𝒪[K])
    (φ : Isogeny W₁.toAffine W₂.toAffine) {τ : Gal(L/K)}
    (hτ : ∀ x : 𝓀[L], τ • x = x ^ Nat.card 𝓀[K]) {n : ℕ} (hn : (n : 𝓀[K]) ≠ 0) (hodd : Odd n)
    {P : (W₁⁄L).toAffine.Point} (hP : n • P = 0)
    (hP₀ : P ∈ (W₁⁄L).toAffine.nonsingularReduction (valuation L))
    (hφP₀ : ((Hom.ofIsogeny φ).map (algebraMap K L)).pointMap P ∈
      (W₂⁄L).toAffine.nonsingularReduction (valuation L))
    (hφP : ((Hom.ofIsogeny φ).map (algebraMap K L)).pointMap P ≠ 0) :
    (W₁.reduction 𝒪[K]).frobeniusTrace = (W₂.reduction 𝒪[K]).frobeniusTrace := by
  set f := (Hom.ofIsogeny φ).map (algebraMap K L)
  set Q := f.pointMap P
  set a₁ := (W₁.reduction 𝒪[K]).frobeniusTrace
  set a₂ := (W₂.reduction 𝒪[K]).frobeniusTrace
  set q := Nat.card 𝓀[K]
  have hQ : n • Q = 0 :=
    (f.pointMap_nsmul n P).symm.trans ((congrArg f.pointMap hP).trans f.pointMap_zero)
  have h₂ := φ.hasMultiplicativeReduction_of_nsmul_eq_zero h₁ hn hQ hφP₀ hφP
  -- `τ` acts as `a₁ q` at `P` and as `a₂ q` at `Q`, and commutes with `φ`, so `(a₁ - a₂) q`
  -- kills `Q`
  have hQ₀ : ((a₁ - a₂) * q) • Q = 0 := by
    have e := Hom.pointMap_map_algebraMap_map (Hom.ofIsogeny φ) τ.toAlgHom P
    rw [Affine.Point.map_eq_zsmul_of_hasMultiplicativeReduction h₁ hτ hn hP₀ hP,
      Affine.Point.map_eq_zsmul_of_hasMultiplicativeReduction h₂ hτ hn hφP₀ hQ] at e
    rw [sub_mul, sub_zsmul]
    exact sub_eq_zero.2 ((f.pointMap_zsmul _ P).symm.trans e)
  -- the traces are `±1`, so if they differ then `2 q` kills `Q`, which is prime to its order `n`
  have htrace {W : WeierstrassCurve K} [IsMinimal 𝒪[K] W] (h : W.HasMultiplicativeReduction 𝒪[K]) :
      (W.reduction 𝒪[K]).frobeniusTrace = 1 ∨ (W.reduction 𝒪[K]).frobeniusTrace = -1 := by
    by_cases hs : W.HasSplitMultiplicativeReduction 𝒪[K]
    · exact .inl (hs.frobeniusTrace_reduction_eq_one 𝒪[K])
    · exact .inr (h.frobeniusTrace_reduction_eq_neg_one 𝒪[K] hs)
  by_contra hne
  have ha₁ : a₁ = 1 ∨ a₁ = -1 := htrace h₁
  have ha₂ : a₂ = 1 ∨ a₂ = -1 := htrace h₂
  have hnat : ((a₁ - a₂) * q).natAbs = 2 * q := by
    rcases ha₁ with ha₁ | ha₁ <;> rcases ha₂ with ha₂ | ha₂ <;>
      rw [ha₁, ha₂] at hne ⊢ <;> first | exact absurd rfl hne | norm_num [Int.natAbs_mul]
  have hcop : Nat.Coprime (2 * q) n :=
    Nat.Coprime.mul_left (Nat.coprime_two_left.2 hodd)
      (TauCeti.FiniteField.natCard_coprime_of_natCast_ne_zero hn)
  have hdvd : addOrderOf Q ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    refine Nat.dvd_gcd ?_ (addOrderOf_dvd_of_nsmul_eq_zero hQ)
    rw [← hnat, ← Int.natCast_dvd]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.2 hQ₀
  exact hφP (AddMonoid.addOrderOf_eq_one_iff.1 (Nat.dvd_one.1 hdvd))

end FiniteExtension

section Multiplicative

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  [IsMinimal 𝒪[K] W₁] [IsMinimal 𝒪[K] W₂]

/-- Isogenous minimal equations have the same Frobenius trace at multiplicative reduction.
In particular, their nodal reductions have the same splitting behavior. -/
theorem frobeniusTrace_reduction_eq_of_hasMultiplicativeReduction
    (h₁ : W₁.HasMultiplicativeReduction 𝒪[K])
    (φ : Isogeny W₁.toAffine W₂.toAffine) :
    (W₁.reduction 𝒪[K]).frobeniusTrace = (W₂.reduction 𝒪[K]).frobeniusTrace := by
  classical
  obtain ⟨ℓ, hℓ, hlt, hn⟩ := exists_prime_lt_natCast_ne_zero 𝓀[K]
    (max φ.degree (max 4 (W₂.localMinimalDiscriminantValuation 𝒪[K])))
  have hdeg : φ.degree < ℓ := (le_max_left _ _).trans_lt hlt
  have hidx : max 4 (W₂.localMinimalDiscriminantValuation 𝒪[K]) < ℓ :=
    (le_max_right _ _).trans_lt hlt
  obtain ⟨d, hd⟩ := Affine.Point.exists_addOrderOf_eq_unramifiedExtension h₁ hℓ hn
    (AlgebraicClosure K)
  let L := unramifiedExtension K (AlgebraicClosure K) d
  let _ := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L
  let _ := finiteIntermediateFieldTopology K (AlgebraicClosure K) L
  have _ := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) L
  have _ := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L
  have _ : IsUnramified K L := isUnramified_unramifiedExtension
  -- Use the coordinate-map presentation of base change, matching the domain of `Hom.map`.
  obtain ⟨P, hP₀, hord⟩ : ∃ P : (W₁.toAffine.map (algebraMap K L)).Point,
      P ∈ (W₁⁄L).toAffine.nonsingularReduction (valuation L) ∧ addOrderOf P = ℓ := hd
  have hP : ℓ • P = 0 := hord ▸ addOrderOf_nsmul_eq_zero P
  let f := (Hom.ofIsogeny φ).map (algebraMap K L)
  have hfdeg : f.degree = φ.degree :=
    (Hom.degree_map _ _).trans (Hom.degree_ofIsogeny φ)
  have hQ : ℓ • f.pointMap P = 0 :=
    (f.pointMap_nsmul ℓ P).symm.trans ((congrArg f.pointMap hP).trans f.pointMap_zero)
  have hQ0 : f.pointMap P ≠ 0 := by
    intro he
    have hzero := f.dual_pointMap_pointMap P
    rw [he, Hom.pointMap_zero] at hzero
    have hdiv := addOrderOf_dvd_of_nsmul_eq_zero hzero.symm
    rw [hord, hfdeg] at hdiv
    exact Nat.not_dvd_of_pos_of_lt φ.degree_pos hdeg hdiv
  have hQ₀ := Affine.Point.mem_nonsingularReduction_baseChange_of_isUnramified W₂ hℓ hidx hQ
  -- The finite unramified extension supplies arithmetic Frobenius over the original residue field.
  exact frobeniusTrace_reduction_eq_of_torsion_point h₁ φ
    (frobeniusAlgEquiv_smul_residueField (K := K) (L := L)) hn
    (hℓ.odd_of_ne_two (by omega)) hP hP₀ hQ₀ hQ0

/-- Isogenous minimal equations over a local field have multiplicative reduction together. -/
theorem hasMultiplicativeReduction_iff (φ : Isogeny W₁.toAffine W₂.toAffine) :
    W₁.HasMultiplicativeReduction 𝒪[K] ↔ W₂.HasMultiplicativeReduction 𝒪[K] := by
  have transfer {V₁ V₂ : WeierstrassCurve K} [V₁.IsElliptic] [V₂.IsElliptic]
      [IsMinimal 𝒪[K] V₁] [IsMinimal 𝒪[K] V₂]
      (ψ : Isogeny V₁.toAffine V₂.toAffine) (h : V₁.HasMultiplicativeReduction 𝒪[K]) :
      V₂.HasMultiplicativeReduction 𝒪[K] := by
    have he := frobeniusTrace_reduction_eq_of_hasMultiplicativeReduction h ψ
    rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction 𝒪[K]
      (W := V₂) with hg | hm | ha
    · exact absurd (ψ.hasGoodReduction_iff.mpr hg) h.not_hasGoodReduction
    · exact hm
    · rw [ha.frobeniusTrace_reduction_eq_zero 𝒪[K]] at he
      by_cases hs : V₁.HasSplitMultiplicativeReduction 𝒪[K]
      · rw [hs.frobeniusTrace_reduction_eq_one 𝒪[K]] at he
        norm_num at he
      · rw [h.frobeniusTrace_reduction_eq_neg_one 𝒪[K] hs] at he
        norm_num at he
  exact ⟨transfer φ, transfer φ.dual⟩

end Multiplicative

section LocalPolynomial

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]

/-- Isogenous minimal equations over a nonarchimedean local field have reductions with the same
Frobenius trace. At bad reduction this is the trace counted with the singular point included:
`1`, `-1`, or `0` at split multiplicative, nonsplit multiplicative, or additive reduction. -/
theorem frobeniusTrace_reduction_eq [IsMinimal 𝒪[K] W₁] [IsMinimal 𝒪[K] W₂]
    (φ : Isogeny W₁.toAffine W₂.toAffine) :
    (W₁.reduction 𝒪[K]).frobeniusTrace = (W₂.reduction 𝒪[K]).frobeniusTrace := by
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction 𝒪[K]
    (W := W₁) with hg | hm | ha
  · exact φ.frobeniusTrace_reduction_eq_of_hasGoodReduction hg
  · exact frobeniusTrace_reduction_eq_of_hasMultiplicativeReduction hm φ
  · have h₂ : W₂.HasAdditiveReduction 𝒪[K] := by
      rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction 𝒪[K]
        (W := W₂) with hg | hm | ha₂
      · exact absurd (φ.hasGoodReduction_iff.mpr hg) ha.not_hasGoodReduction
      · exact absurd (φ.hasMultiplicativeReduction_iff.mpr hm)
          ha.not_hasMultiplicativeReduction
      · exact ha₂
    rw [ha.frobeniusTrace_reduction_eq_zero 𝒪[K], h₂.frobeniusTrace_reduction_eq_zero 𝒪[K]]

/-- Isogenous minimal equations over a nonarchimedean local field have equally many nonsingular
points on their reductions. At good reduction this is `q + 1 - a_q`; at bad reduction it is
`q - a_q`, since the unique singular point is rational and is omitted from `Affine.Point`.
This common factor cancels when comparing formal-filtration indices of isogenous curves. -/
theorem natCard_point_reduction_eq [IsMinimal 𝒪[K] W₁] [IsMinimal 𝒪[K] W₂]
    (φ : Isogeny W₁.toAffine W₂.toAffine) :
    Nat.card (W₁.reduction 𝒪[K]).toAffine.Point = Nat.card (W₂.reduction 𝒪[K]).toAffine.Point := by
  have ht := φ.frobeniusTrace_reduction_eq
  by_cases hg : W₁.HasGoodReduction 𝒪[K]
  · have := (hasGoodReduction_iff_isElliptic_reduction 𝒪[K]).mp hg
    have := (hasGoodReduction_iff_isElliptic_reduction 𝒪[K]).mp (φ.hasGoodReduction_iff.mp hg)
    rw [frobeniusTrace_eq_card_point, frobeniusTrace_eq_card_point] at ht
    omega
  · obtain ⟨x₁, y₁, h₁⟩ := Affine.exists_isSingular_of_Δ_eq_zero
      (W₁.reduction 𝒪[K]).toAffine ((reduction_Δ_eq_zero_iff 𝒪[K]).mpr hg)
    obtain ⟨x₂, y₂, h₂⟩ := Affine.exists_isSingular_of_Δ_eq_zero
      (W₂.reduction 𝒪[K]).toAffine
        ((reduction_Δ_eq_zero_iff 𝒪[K]).mpr (φ.hasGoodReduction_iff.not.mp hg))
    rw [frobeniusTrace_def, frobeniusTrace_def,
      pointCount_eq_card_point_add_one_of_isSingular _ h₁,
      pointCount_eq_card_point_add_one_of_isSingular _ h₂] at ht
    omega

/-- Isogenous elliptic curves over a nonarchimedean local field have the same local polynomial,
at good, split or nonsplit multiplicative, and additive reduction alike. -/
theorem localPolynomial_eq_of_localField (φ : Isogeny W₁.toAffine W₂.toAffine) :
    W₁.localPolynomial 𝒪[K] = W₂.localPolynomial 𝒪[K] := by
  obtain ⟨ψ⟩ := φ.nonempty_isogeny_minimal 𝒪[K]
  by_cases hg : (W₁.minimal 𝒪[K]).HasGoodReduction 𝒪[K]
  · exact φ.localPolynomial_eq_of_hasGoodReduction hg
  rw [localPolynomial_eq_of_not_hasGoodReduction _ _ hg,
    localPolynomial_eq_of_not_hasGoodReduction _ _ (ψ.hasGoodReduction_iff.not.mp hg),
    ψ.frobeniusTrace_reduction_eq]

end LocalPolynomial

end TauCeti.Isogeny
