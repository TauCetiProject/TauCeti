/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Representation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Basic
public import TauCeti.RingTheory.DedekindDomain.Localization.AtPrime
-- Proof-only: reduction intertwines endomorphisms acting on residues.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction.ResidueAction
-- Proof-only: good reduction over the localization passes to a valuation ring above it.
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
-- Proof-only: the trace and the determinant of the Frobenius isogeny on torsion.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.PowTrace
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Torsion
-- Proof-only: localizations of the ring of algebraic integers at primes are valuation rings.
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.FinitePlace
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.Invariant.Profinite.ValuationSubring
import TauCeti.RingTheory.Valuation.Dominates
-- Proof-only: a Frobenius element raises residues to the `q`-th power.
import TauCeti.RingTheory.Valuation.FrobeniusElement

/-!
# The trace and the determinant of a Frobenius element on `E[n]`

Let `W` be an elliptic curve over a field `K`, let `L` be a separably closed extension of `K` with
a valuation `v` at which `W` has good reduction, and suppose that the reduced curve is the base
change of a curve `C` over a finite field `F` with `q` elements. A `K`-automorphism `g` of `L` is a
*Frobenius element* for `v` if `v (g x - x ^ q) < 1` for all `x` in the valuation ring. For `n`
invertible in `F`, reduction identifies `W(L)[n]` with the `n`-torsion of `C`
(`WeierstrassCurve.torsionSpecialization`) and carries `g` to the `q`-power Frobenius of `C`. So
on `W(L)[n]`, modulo `n`,

`tr g = a_q` and `det g = q`,

where `a_q = q + 1 - #C(F)` is the Frobenius trace of `C`.

Over a number field `K` the elements of the Frobenius set of a finite place `v`
(`TauCeti.GaloisRep.frobeniusSet`) are of this kind. If `W` has good reduction at `v` and `v` does
not contain `n`, every arithmetic Frobenius `σ ∈ G_K` above `v` acts on `E[n] = W(K^alg)[n]` with
trace `a_v` and determinant `N(v)` modulo `n`. Neither depends on `n`, which is what makes the mod
`n` representations of `W` a compatible system.

## Main results

* `WeierstrassCurve.trace_torsionGaloisRepresentation_of_forall_sub_pow_lt_one` and
  `WeierstrassCurve.det_torsionGaloisRepresentation_of_forall_sub_pow_lt_one`: the trace and the
  determinant of a Frobenius element of a valued field.
* `WeierstrassCurve.trace_torsionGaloisRepresentation_of_mem_frobeniusSet` and
  `WeierstrassCurve.det_torsionGaloisRepresentation_of_mem_frobeniusSet`: the trace and the
  determinant of an arithmetic Frobenius element above a finite place of a number field.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], V.2.3.1 and VII.3.1.
-/

public section

open IsLocalRing TauCeti TauCeti.Isogeny

namespace WeierstrassCurve

/-! ### Frobenius elements of a valued field -/

section Valued

variable {K L Γ₀ F : Type*} [Field K] [Field L] [Algebra K L] [DecidableEq L] [IsSepClosed L]
  [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀) {W : WeierstrassCurve K}
  [IsIntegral v.valuationSubring (W⁄L)] [(integralModel v.valuationSubring (W⁄L)).IsElliptic]
  [Field F] [Finite F] [Algebra F (ResidueField v.valuationSubring)] {C : WeierstrassCurve F}
  {g : L ≃ₐ[K] L} {n : ℕ}

/-- Reduction at `v` followed by an embedding `ψ` of the residue field conjugates the action of a
Frobenius element on `W(L)[n]` to that of the `q`-power Frobenius isogeny on the `n`-torsion of
`C`. -/
private theorem exists_conj_torsionGaloisRepresentation_eq [C.IsElliptic] {Ω : Type*} [Field Ω]
    [Algebra F Ω] [DecidableEq Ω]
    (ψ : ResidueField v.valuationSubring →ₐ[F] Ω)
    (hC : (integralModel v.valuationSubring (W⁄L)).map (residue v.valuationSubring) =
      C.baseChange (ResidueField v.valuationSubring))
    (hg : ∀ x, v x ≤ 1 → v (g x - x ^ Nat.card F) < 1) (hn : (n : F) ≠ 0) :
    ∃ e : AddSubgroup.torsionBy (W⁄L).toAffine.Point (n : ℤ) ≃ₗ[ZMod n]
      AddSubgroup.torsionBy (C⁄Ω).toAffine.Point (n : ℤ),
      e.conj (W.torsionGaloisRepresentation L n g) =
        (Hom.ofIsogeny (baseChangeFrobenius Ω C.toAffine)).torsionLinearMap n := by
  classical
  have := Fintype.ofFinite F
  simp only [Nat.card_eq_fintype_card] at hg
  have hnk : ((n : ℤ) : ResidueField v.valuationSubring) ≠ 0 := by
    rwa [Int.cast_natCast, ← map_natCast (algebraMap F _), _root_.map_ne_zero]
  obtain ⟨e, he, -⟩ := W.exists_linearEquiv_conj_torsionGaloisRepresentation_eq_of_bijective
    ((W⁄L).torsionSpecialization v hC ψ n) ((W⁄L).torsionSpecialization_bijective v hC ψ hnk)
  refine ⟨e, LinearMap.ext fun P' ↦ Subtype.ext ?_⟩
  obtain ⟨P, rfl⟩ := e.surjective P'
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply, he, he, coe_torsionSpecialization_apply,
    coe_torsionGaloisRepresentation_apply, Hom.torsionLinearMap_apply,
    Hom.pointMap_ofIsogeny_baseChangeFrobenius, coe_torsionSpecialization_apply]
  exact Affine.Point.map_cast_reductionHom_map_of_residue v hC (ψ := ψ)
    (σ := FiniteField.frobeniusAlgHom F Ω) (fun _ hx ↦ by
      obtain ⟨hgx, h⟩ := v.exists_le_one_and_residue_eq_pow hg hx
      -- `g.toAlgHom` is `g` as a function
      exact ⟨hgx, (congrArg ψ h).trans (by simp)⟩) _

omit [DecidableEq L] [IsSepClosed L] [Finite F] in
/-- If the reduction of `W` is the base change of `C` and `W` has good reduction, then `C` is
elliptic. -/
private theorem isElliptic_of_map_residue_eq
    (hC : (integralModel v.valuationSubring (W⁄L)).map (residue v.valuationSubring) =
      C.baseChange (ResidueField v.valuationSubring)) : C.IsElliptic := by
  have : (C.baseChange (ResidueField v.valuationSubring)).IsElliptic := hC ▸ inferInstance
  exact (isElliptic_map_iff (algebraMap F (ResidueField v.valuationSubring))).mp this

/-- **The trace of a Frobenius element on `E[n]`.** Let `W` have good reduction at a valuation `v`
of a separably closed field `L`, with reduced curve the base change of a curve `C` over a finite
field `F` with `q` elements, and let `g ∈ Gal(L/K)` satisfy `v (g x - x ^ q) < 1` for all `x` in
the valuation ring. For `n` invertible in `F`, the trace of `g` on `W(L)[n]` is the Frobenius trace
`a_q` of `C` modulo `n`. -/
theorem trace_torsionGaloisRepresentation_of_forall_sub_pow_lt_one
    (hC : (integralModel v.valuationSubring (W⁄L)).map (residue v.valuationSubring) =
      C.baseChange (ResidueField v.valuationSubring))
    (hg : ∀ x, v x ≤ 1 → v (g x - x ^ Nat.card F) < 1) (hn : (n : F) ≠ 0) :
    LinearMap.trace (ZMod n) _ (W.torsionGaloisRepresentation L n g) = C.frobeniusTrace := by
  classical
  have := isElliptic_of_map_residue_eq v hC
  obtain ⟨e, he⟩ := exists_conj_torsionGaloisRepresentation_eq v
    (IsScalarTower.toAlgHom F _ (AlgebraicClosure (ResidueField v.valuationSubring))) hC hg hn
  rw [← LinearMap.trace_conj' _ e, he, ← frobeniusPowTrace_one,
    ← Hom.trace_torsionLinearMap_pow_ofIsogeny_baseChangeFrobenius C.toAffine
      (K := AlgebraicClosure (ResidueField v.valuationSubring)) _ 1, pow_one]
  rwa [← map_natCast (algebraMap F _), _root_.map_ne_zero]

omit [Finite F] in
/-- **The determinant of a Frobenius element on `E[n]`.** In the situation of
`WeierstrassCurve.trace_torsionGaloisRepresentation_of_forall_sub_pow_lt_one`, the determinant of
`g` on `W(L)[n]` is the number `q` of elements of `F`, modulo `n`. -/
theorem det_torsionGaloisRepresentation_of_forall_sub_pow_lt_one
    (hC : (integralModel v.valuationSubring (W⁄L)).map (residue v.valuationSubring) =
      C.baseChange (ResidueField v.valuationSubring))
    (hg : ∀ x, v x ≤ 1 → v (g x - x ^ Nat.card F) < 1) (hn : (n : F) ≠ 0) :
    LinearMap.det (W.torsionGaloisRepresentation L n g) = Nat.card F := by
  classical
  -- for infinite `F` the Frobenius condition `hg` reads `v (g 0 - 1) < 1` at `0`
  have : Finite F := Nat.finite_of_card_ne_zero fun h ↦ by simpa [h] using hg 0 (by simp)
  have := isElliptic_of_map_residue_eq v hC
  obtain ⟨e, he⟩ := exists_conj_torsionGaloisRepresentation_eq v
    (IsScalarTower.toAlgHom F _ (AlgebraicClosure (ResidueField v.valuationSubring))) hC hg hn
  rw [← LinearMap.det_conj _ e, ← LinearMap.comp_assoc, ← LinearEquiv.conj_apply, he,
    Hom.det_torsionLinearMap_ofIsogeny_baseChangeFrobenius]
  rwa [← map_natCast (algebraMap F _), _root_.map_ne_zero]

end Valued

/-! ### Frobenius elements over a number field -/

section NumberField

open IsDedekindDomain NumberField TauCeti.GaloisRep

variable {K : Type*} [Field K] [NumberField K] {W : WeierstrassCurve K}
  {v : HeightOneSpectrum (𝓞 K)}

/-- Let `W` have good reduction at `v`, and let `σ` be an arithmetic Frobenius element above `v`.
There is a valuation ring `A` of `K^alg` at which `W` has good reduction, with reduced curve the
base change of the reduction of `W` at `v`, and for which `σ` is a Frobenius element. -/
private theorem exists_valuationSubring_of_mem_frobeniusSet
    [W.HasGoodReduction (Localization.AtPrime v.asIdeal)]
    {σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K} (hσ : σ ∈ frobeniusSet {v}) :
    ∃ (A : ValuationSubring (AlgebraicClosure K))
      (_ : Algebra (ResidueField (Localization.AtPrime v.asIdeal))
        (ResidueField A.valuation.valuationSubring))
      (_ : IsIntegral A.valuation.valuationSubring (W⁄(AlgebraicClosure K))),
      (integralModel A.valuation.valuationSubring (W⁄(AlgebraicClosure K))).IsElliptic ∧
      (integralModel A.valuation.valuationSubring (W⁄(AlgebraicClosure K))).map
          (residue A.valuation.valuationSubring) =
        (W.reduction (Localization.AtPrime v.asIdeal)).baseChange
          (ResidueField A.valuation.valuationSubring) ∧
      ∀ x, A.valuation x ≤ 1 → A.valuation (σ x - x ^
        Nat.card (ResidueField (Localization.AtPrime v.asIdeal))) < 1 := by
  obtain ⟨_, hv, Q, hQ, hQv, hσ⟩ := mem_frobeniusSet.mp hσ
  rw [Set.mem_singleton_iff.mp hv] at hQv
  have := hQ.isPrime
  let R := Localization.AtPrime v.asIdeal
  -- instance search finds for `𝓞 K` the scalar multiplication of `AlgebraicClosure K` as an
  -- extension of `K`, which is not reducibly that of the algebra structure
  have : @IsScalarTower (𝓞 K) R (AlgebraicClosure K) _ Algebra.toSMul Algebra.toSMul :=
    .of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K, IsScalarTower.algebraMap_apply R K,
        ← IsScalarTower.algebraMap_apply (𝓞 K) R K]
  obtain ⟨A, hA⟩ := Q.exists_valuationSubring_isCenteredAt (L := AlgebraicClosure K) <| by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective _ _)]
    exact bot_le
  -- the valuation ring `O` of `A.valuation`, which is `A`, dominates the localization `R` at `v`
  have hO : A.valuation.valuationSubring.Dominates R := by
    rw [A.valuationSubring_valuation]
    exact (hQv ▸ hA.under : A.IsCenteredAt v.asIdeal).dominates_of_isLocalization R
  let : Algebra R A.valuation.valuationSubring :=
    ((algebraMap R (AlgebraicClosure K)).codRestrict A.valuation.valuationSubring
      hO.isCenteredAt.algebraMap_mem).toAlgebra
  have : IsScalarTower R A.valuation.valuationSubring (AlgebraicClosure K) :=
    .of_algebraMap_eq fun r ↦ by
      rw [RingHom.algebraMap_toAlgebra, ValuationSubring.algebraMap_apply,
        RingHom.codRestrict_apply]
  have := ValuationSubring.dominates_iff_isLocalHom.mp hO
  have : (W.reduction R).IsElliptic := (hasGoodReduction_iff_isElliptic_reduction (R := R)).mp ‹_›
  -- `W.reduction R` is by definition the image of the integral model over `R` under the residue map
  have : (((integralModel R W).map (residue R)).baseChange
      (ResidueField A.valuation.valuationSubring)).IsElliptic :=
    inferInstanceAs ((W.reduction R).baseChange _).IsElliptic
  obtain ⟨h₁, h₂, h₃⟩ := exists_isElliptic_integralModel_baseChange_and_map_residue_eq
    (R := R) (S := A.valuation.valuationSubring) (L := AlgebraicClosure K) (π := residue R)
    (by rw [← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq])
    (fun r ↦ (ResidueField.algebraMap_residue r).symm) W
  refine ⟨A, inferInstance, h₁, h₂, h₃, fun x hx ↦ ?_⟩
  have := (hA.isArithFrobAt_iff_forall_smul_sub_pow_mem (R := 𝓞 K)
    (G := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)).mp hσ x ((A.valuation_le_one_iff x).mp hx)
  rw [hQv, ← Ideal.absNorm_eq_natCard, v.absNorm_eq_natCard_residueField] at this
  exact A.mem_nonunits_iff.mp this

omit [NumberField K] in
/-- A natural number outside `v` is invertible in the residue field at `v`. -/
private theorem natCast_residueField_ne_zero {n : ℕ} (hn : (n : 𝓞 K) ∉ v.asIdeal) :
    (n : ResidueField (Localization.AtPrime v.asIdeal)) ≠ 0 := by
  rw [← map_natCast (algebraMap (𝓞 K) _)]
  exact mt Ideal.algebraMap_residueField_eq_zero.mp hn

variable [W.HasGoodReduction (Localization.AtPrime v.asIdeal)]
  {σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K} [DecidableEq (AlgebraicClosure K)] {n : ℕ}

/-- **The trace of `Frob_v` on `E[n]` is `a_v`.** Let `W` be an elliptic curve over a number field
`K` with good reduction at a finite place `v`, and let `n ∉ v`. Every arithmetic Frobenius element
`σ ∈ Gal(K^alg/K)` above `v` acts on `W(K^alg)[n]` with trace the Frobenius trace of the reduction
of `W` at `v`, modulo `n`. -/
theorem trace_torsionGaloisRepresentation_of_mem_frobeniusSet
    (hσ : σ ∈ frobeniusSet {v}) (hn : (n : 𝓞 K) ∉ v.asIdeal) :
    LinearMap.trace (ZMod n) _ (W.torsionGaloisRepresentation (AlgebraicClosure K) n σ) =
      (W.reduction (Localization.AtPrime v.asIdeal)).frobeniusTrace := by
  have := v.finite_residueField
  obtain ⟨A, _, _, _, hC, hg⟩ := exists_valuationSubring_of_mem_frobeniusSet (W := W) hσ
  exact trace_torsionGaloisRepresentation_of_forall_sub_pow_lt_one A.valuation hC hg
    (natCast_residueField_ne_zero hn)

/-- **The determinant of `Frob_v` on `E[n]` is `N(v)`.** Let `W` be an elliptic curve over a number
field `K` with good reduction at a finite place `v`, and let `n ∉ v`. Every arithmetic Frobenius
element `σ ∈ Gal(K^alg/K)` above `v` acts on `W(K^alg)[n]` with determinant the norm of `v`, modulo
`n`. -/
theorem det_torsionGaloisRepresentation_of_mem_frobeniusSet
    (hσ : σ ∈ frobeniusSet {v}) (hn : (n : 𝓞 K) ∉ v.asIdeal) :
    LinearMap.det (W.torsionGaloisRepresentation (AlgebraicClosure K) n σ) =
      Ideal.absNorm v.asIdeal := by
  have := v.finite_residueField
  obtain ⟨A, _, _, _, hC, hg⟩ := exists_valuationSubring_of_mem_frobeniusSet (W := W) hσ
  rw [v.absNorm_eq_natCard_residueField]
  exact det_torsionGaloisRepresentation_of_forall_sub_pow_lt_one A.valuation hC hg
    (natCast_residueField_ne_zero hn)

end NumberField

end WeierstrassCurve
