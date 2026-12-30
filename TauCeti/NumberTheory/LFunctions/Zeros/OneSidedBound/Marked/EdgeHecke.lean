/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.IntegralSourceForms
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Marked.HeckeOperator
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.EdgeHecke
public import TauCeti.RingTheory.DedekindDomain.Localization.AtPrime

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Uniformizer
import TauCeti.NumberTheory.NumberField.CMField.PadicEmbedding
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.SplitHecke.Edge.Coordinates
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.WeakApproximation.IntegralOn
import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Localization
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.OneRow
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.GeneralLinearGroup
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# The scaled Hecke operator at a marked prime as an edge Hecke operator

Fix admissible data `D`, a prime `p`, an embedding `ι : ℂ →+* F` into an ultrametric normed field
over `ℚ_[p]` with integral scalars `𝒪 = ι.integralScalarSubring`, a marked set `Λ`, and `l ∈ Λ`.
Write `E = P.hostField (22 * D.e)` and `Φ = P.hostCMType (22 * D.e)`. Because the spherical
subgroup at `l` lies in `D.sourceLevel` (`IsMarked.sphericalSubgroup_le_sourceLevel`), the scaled
Hecke operator `Y_l = p ^ A_l • T_{l, 𝔯(p)}` (`IsMarked.sourceScaledHeckeOperator`) acts on
`D.sourceForms`.

Suppose `T` is a Frobenius cycle over the local ring `W = Localization.AtPrime l.asIdeal` and `𝒪`,
with letters `ZMod N` indexing via `t` the a-places `Q` that induce `l` or `l.conjPlace`, and
letter maps agreeing with `Φ.embedding (t s)` at even letters and its complex conjugate at odd
letters, restricted along `W → E`. Then necessarily `T.p = p` (`IsMarked.frobeniusCycle_p_eq`) and
the scaling exponent is `A_l = (x * D.b) * #{s | T.isEven s = true}`. Choosing class
representatives of `D.sourceLevel` integral at all places above `p`, we lift the split edge
coordinates of `T_{l, 𝔯(p)}` from the completion `l.adicCompletionIntegers E` to `W`, split the
source weight coordinates into Frobenius exponents at the places in `Q` and tableaux `H` outside
`Q`, and show that `Y_l` intertwines with `𝓔.edgeHeckeOperator T (x * D.b)` along a linear map `f`
whose range is `D.integralSourceForms p ι`
(`IsMarked.exists_edgeCoordinates_sourceScaledHeckeOperator_comp_eq`).
In particular, given a matching Frobenius cycle `T` as above, `Y_l` preserves
`D.integralSourceForms p ι` (`IsMarked.sourceScaledHeckeOperator_mem_integralSourceForms`).

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.frobeniusCycle_p_eq`: any Frobenius cycle over
  `Localization.AtPrime l.asIdeal` for `l ∈ Λ` has prime `p`.
* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.exists_edgeCoordinates_sourceScaledHeckeOperator_comp_eq`:
  given a matching Frobenius cycle `T`, `Y_l` intertwines with an edge Hecke operator of `T` on a
  coordinate presentation of `D.integralSourceForms p ι`.
* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.sourceScaledHeckeOperator_mem_integralSourceForms`:
  given a matching Frobenius cycle `T` as above, `Y_l` preserves `D.integralSourceForms p ι`.

## Provenance

Adapted from `New/UpperBound/Divisibility/HeckeEdges.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at commit `72fead102f663d5c7a407964a13dc0cf9d977207`
(`New.Columns.smul_transpose_map_eq_letterMatrix`,
`New.Columns.kroneckerPi_symPowMatrix_eq_letterRep`, `New.Columns.exists_weylIndex_equiv`,
`New.Columns.exists_schur_eq_map`, and the intertwining `h_lift` in
`New.Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle`).
-/

public noncomputable section

open Finset HeckeRing.GLn IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing Matrix
open MvPolynomial NumberField Representation TauCeti.DualWeylModule TauCeti.FrobeniusCycle
open TauCeti.GeneralLinear TauCeti.finiteAdelicUnitaryGroup
open scoped Kronecker NNReal NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

section EdgeHecke

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} {D : AdmissibleData P vacuumBound x}
  {F : Type*} [NormedField F] [IsUltrametricDist F] {p : ℕ} [Fact p.Prime]
  [NormedAlgebra ℚ_[p] F] {ι : ℂ →+* F}
  {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))}

local notation "E" => P.hostField (22 * D.e)
local notation "n₀" => ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e)
local notation "X₀" => FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n₀)
local notation "𝒪" => RingHom.integralScalarSubring ι
local notation "Q₀" => DoubleCoset.Quotient
  (FramedHermitianSpace.finiteRationalPoints X₀ : Set (finiteAdelicUnitaryGroup E (Fin n₀)))
  D.sourceLevel

omit [IsUltrametricDist F] [Fact p.Prime] [NormedAlgebra ℚ_[p] F] in
private theorem sourceLevel_le_integralOn (S : Set (HeightOneSpectrum (𝓞 E))) :
    D.sourceLevel ≤ integralOn E (Fin n₀) S :=
  D.isUnitaryLevel_sourceLevel.le_integralAdelicUnitaryGroup.trans
    (integralAdelicUnitaryGroup_le_integralOn S)

omit [IsUltrametricDist F] [Fact p.Prime] [NormedAlgebra ℚ_[p] F] in
private theorem sourceWeightDiagram_eq_rect_of_mem_aPlaces {τ : InfinitePlace E}
    (hτ : P.hostPlaceEquiv (22 * D.e) τ ∈ D.aPlaces) :
    D.sourceWeightDiagram τ = YoungDiagram.rect 1 (x * D.b) := by
  rw [D.sourceWeightDiagram_def, ite_eq_left (D.mem_aPlaces.mp hτ)]

omit [IsUltrametricDist F] in
/-- Any Frobenius cycle over `Localization.AtPrime l.asIdeal` for a marked prime `l ∈ Λ` at `p`
has prime `p`. -/
theorem IsMarked.frobeniusCycle_p_eq (h : D.IsMarked p ι Λ)
    {l : HeightOneSpectrum (𝓞 E)} (hl : l ∈ Λ) {R : Type*} [CommRing R] {N : ℕ}
    (T : FrobeniusCycle (Localization.AtPrime l.asIdeal) R N) : T.p = p := by
  by_contra hne
  have hcop : IsCoprime (T.p : ℤ) (p : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr ((T.prime.coprime_iff_not_dvd).mpr
      fun hdvd ↦ hne ((Nat.prime_dvd_prime_iff_eq T.prime Fact.out).mp hdvd))
  obtain ⟨a, b, hab⟩ := hcop
  have hp_mem : (p : Localization.AtPrime l.asIdeal) ∈
      maximalIdeal (Localization.AtPrime l.asIdeal) := by
    rw [← map_natCast (algebraMap (𝓞 E) (Localization.AtPrime l.asIdeal)),
      ← IsLocalization.AtPrime.map_eq_maximalIdeal l.asIdeal]
    exact Ideal.mem_map_of_mem _ (h.natCast_mem_asIdeal hl)
  have hTp_mem : (T.p : Localization.AtPrime l.asIdeal) ∈
      maximalIdeal (Localization.AtPrime l.asIdeal) :=
    (mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr T.not_isUnit_natCast_p)
  have h1 : (1 : Localization.AtPrime l.asIdeal) ∈
      maximalIdeal (Localization.AtPrime l.asIdeal) := by
    have hcast : (a : Localization.AtPrime l.asIdeal) * T.p +
        (b : Localization.AtPrime l.asIdeal) * p = 1 := by
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using
        congrArg (Int.cast (R := Localization.AtPrime l.asIdeal)) hab
    rw [← hcast]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hTp_mem) (Ideal.mul_mem_left _ _ hp_mem)
  exact Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

private theorem isEven_iff_hostPadicPrime_eq (h : D.IsMarked p ι Λ)
    {l : HeightOneSpectrum (𝓞 E)} (hl : l ∈ Λ) {N : ℕ}
    (T : FrobeniusCycle (Localization.AtPrime l.asIdeal) 𝒪 N)
    {Q : InfinitePlace E → Prop} (t : ZMod N ≃ Subtype Q)
    (hι : ∀ (s : ZMod N) (y : Localization.AtPrime l.asIdeal),
      (T.ι s y : ℂ) = (if T.isEven s then (P.hostCMType (22 * D.e)).embedding (t s).val
        else ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding (t s).val))
          (algebraMap (Localization.AtPrime l.asIdeal) E y))
    (s : ZMod N) :
    T.isEven s = true ↔
      P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) (t s).val) = l := by
  have hTp : T.p = p := h.frobeniusCycle_p_eq hl T
  have hle : ∀ (ψ : E →+* ℂ),
      (∀ y : Localization.AtPrime l.asIdeal,
        (T.ι s y : ℂ) = ψ (algebraMap (Localization.AtPrime l.asIdeal) E y)) →
      (ι.comp ψ).padicPrime p = l := fun ψ hψ ↦ by
    have hsub : l.asIdeal ≤ ((ι.comp ψ).padicPrime p).asIdeal := fun z hz ↦ by
      have hz_max : algebraMap (𝓞 E) (Localization.AtPrime l.asIdeal) z ∈
          maximalIdeal (Localization.AtPrime l.asIdeal) := by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal l.asIdeal]
        exact Ideal.mem_map_of_mem _ hz
      obtain ⟨u, hu⟩ := T.dvd_ι_of_mem_maximalIdeal hz_max s
      rw [RingHom.mem_padicPrime_iff, RingHom.comp_apply, RingOfIntegers.coe_eq_algebraMap,
        IsScalarTower.algebraMap_apply (𝓞 E) (Localization.AtPrime l.asIdeal) E, ← hψ, hu,
        Subring.coe_mul, Subring.coe_natCast, hTp, map_mul, map_natCast, norm_mul]
      have hp_lt : ‖(p : F)‖ < 1 := by
        have hmem := (RingHom.mem_padicPrime_iff (σ := ι.comp ψ) (p := p)).mp
          ((ι.comp ψ).natCast_p_mem_padicPrime p)
        simpa only [RingOfIntegers.coe_eq_algebraMap, map_natCast] using hmem
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (RingHom.mem_integralScalarSubring.mp u.property)).trans_lt hp_lt
    exact (HeightOneSpectrum.ext_iff.mpr
      ((l.isMaximal.eq_of_le ((ι.comp ψ).padicPrime p).isPrime.ne_top hsub).symm))
  have hprime_eq : P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) (t s).val) =
      (ι.comp ((P.hostCMType (22 * D.e)).embedding (t s).val)).padicPrime p := by
    simp only [Parameters.hostPadicPrime_def, Parameters.embedding_hostCMType]
    -- `AlgHom.toRingHom` and the coercion to `RingHom` are definitionally equal
    rfl
  cases hs : T.isEven s
  · simp only [Bool.false_eq_true, false_iff]
    have hconj : (ι.comp (ComplexEmbedding.conjugate
        ((P.hostCMType (22 * D.e)).embedding (t s).val))).padicPrime p = l :=
      hle _ fun y ↦ by simpa only [hs, Bool.false_eq_true, ↓reduceIte] using hι s y
    rw [RingHom.padicPrime_comp_star, ← hprime_eq] at hconj
    intro heq
    exact h.conjPlace_ne hl (heq ▸ hconj)
  · simp only [true_iff, hprime_eq]
    exact hle _ fun y ↦ by simpa only [hs, ↓reduceIte] using hι s y

private theorem heckeScalingExponent_eq_mul_card_isEven (h : D.IsMarked p ι Λ)
    {l : HeightOneSpectrum (𝓞 E)} (hl : l ∈ Λ) {N : ℕ}
    (T : FrobeniusCycle (Localization.AtPrime l.asIdeal) 𝒪 N)
    {Q : InfinitePlace E → Prop}
    (hQ : ∀ τ : InfinitePlace E, Q τ ↔ P.hostPlaceEquiv (22 * D.e) τ ∈ D.aPlaces ∧
      (P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ) = l ∨
        P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ) = l.conjPlace))
    (t : ZMod N ≃ Subtype Q)
    (hι : ∀ (s : ZMod N) (y : Localization.AtPrime l.asIdeal),
      (T.ι s y : ℂ) = (if T.isEven s then (P.hostCMType (22 * D.e)).embedding (t s).val
        else ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding (t s).val))
          (algebraMap (Localization.AtPrime l.asIdeal) E y)) :
    letI := T.neZero
    D.heckeScalingExponent p ι l =
      x * D.b * (Finset.univ.filter fun s : ZMod N ↦ T.isEven s = true).card := by
  have := T.neZero
  classical
  rw [D.heckeScalingExponent_def]
  congr 1
  refine Finset.card_bij
    (fun σ hσ ↦ t.symm ⟨(P.hostPlaceEquiv (22 * D.e)).symm σ, (hQ _).mpr ?_⟩)
    (fun σ hσ ↦ ?_) (fun σ₁ h₁ σ₂ h₂ heq ↦ ?_) (fun s hs ↦ ?_)
  · simp only [Finset.mem_filter] at hσ
    simpa only [Equiv.apply_symm_apply] using ⟨hσ.1, Or.inl hσ.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [isEven_iff_hostPadicPrime_eq h hl T t hι, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hσ.2
  · have := congrArg (fun s ↦ P.hostPlaceEquiv (22 * D.e) (t s).val) heq
    simpa only [Equiv.apply_symm_apply] using this
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨P.hostPlaceEquiv (22 * D.e) (t s).val, ?_, ?_⟩
    · simp only [Finset.mem_filter]
      exact ⟨((hQ (t s).val).mp (t s).property).1,
        (isEven_iff_hostPadicPrime_eq h hl T t hι s).mp hs⟩
    · apply t.injective
      ext
      simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

omit [NormedAlgebra ℚ_[p] F] in
private theorem letterMatrix_eq_transpose_map_of_not_isEven {l : HeightOneSpectrum (𝓞 E)} {N r : ℕ}
    (T : FrobeniusCycle (Localization.AtPrime l.asIdeal) 𝒪 N) (hTp : T.p = p)
    {s : ZMod N} (hs : T.isEven s = false) (τ : InfinitePlace E)
    (hι : ∀ y : Localization.AtPrime l.asIdeal,
      (T.ι s y : ℂ) = ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ)
        (algebraMap (Localization.AtPrime l.asIdeal) E y))
    (γ : unitaryGroupOf (X₀).gram) (hW gW : GL (Fin n₀) (Localization.AtPrime l.asIdeal))
    (hhW : GeneralLinearGroup.map (algebraMap (Localization.AtPrime l.asIdeal) E) hW =
      γ.val⁻¹ * (GeneralLinearGroup.map (algebraMap (Localization.AtPrime l.asIdeal) E)
        gW * minusculeDiag (Units.mk0 (p : E)
          (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) n₀ r)) :
    ((γ.val : Matrix (Fin n₀) (Fin n₀) E).map
        (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ)))ᵀ =
      (T.letterMatrix s hW *
        diagonal (fun i : Fin n₀ ↦ if T.IsDeep r (i, s) then (T.p : 𝒪) else 1) *
        T.letterMatrix s gW⁻¹).map (𝒪).subtype := by
  let W := Localization.AtPrime l.asIdeal
  let dE : GL (Fin n₀) E := minusculeDiag
    (Units.mk0 (p : E) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) n₀ r
  let dW : Fin n₀ → W := fun i ↦ if T.IsDeep r (i, s) then (T.p : W) else 1
  rw [show (diagonal fun i : Fin n₀ ↦ if T.IsDeep r (i, s) then (T.p : 𝒪) else 1) =
      diagonal (fun i ↦ T.ι s (dW i)) from by
        congr 1; funext i; simp only [dW, apply_ite (T.ι s), map_natCast, map_one],
    T.letterMatrix_mul_diagonal_mul_letterMatrix_of_not_isEven hs]
  have hdiagE : (diagonal dW).map (algebraMap W E) = (dE : Matrix (Fin n₀) (Fin n₀) E) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.map_apply, diagonal_apply_eq, dE, minusculeDiag_def, dW, hTp,
        T.isDeep_iff, hs, Bool.false_eq_true, false_and, true_and, false_or,
        apply_ite (algebraMap W E), map_natCast, map_one]
      by_cases hir : (i : ℕ) < r <;> simp [hir]
    · simp [dE, minusculeDiag_def, hij]
  have hγE : (γ.val : Matrix (Fin n₀) (Fin n₀) E) =
      ((gW : Matrix (Fin n₀) (Fin n₀) W) * diagonal dW *
        ((hW⁻¹ : GL (Fin n₀) W) : Matrix (Fin n₀) (Fin n₀) W)).map (algebraMap W E) := by
    have h1 : γ.val = GeneralLinearGroup.map (algebraMap W E) gW * dE *
        GeneralLinearGroup.map (algebraMap W E) hW⁻¹ := by
      have h' : γ.val * GeneralLinearGroup.map (algebraMap W E) hW =
          GeneralLinearGroup.map (algebraMap W E) gW * dE := by
        rw [hhW, mul_inv_cancel_left]
      rw [map_inv, ← h', mul_inv_cancel_right]
    rw [h1, Units.val_mul, Units.val_mul, Matrix.map_mul, Matrix.map_mul, hdiagE]
    simp only [GeneralLinearGroup.val_map_apply]
  ext a c
  simp only [transpose_apply, Matrix.map_apply, Subring.coe_subtype, hι, inv_inv, hγE, W]

omit [NormedAlgebra ℚ_[p] F] in
private theorem map_diagonal_depth_of_isEven {l : HeightOneSpectrum (𝓞 E)} {N r : ℕ}
    (T : FrobeniusCycle (Localization.AtPrime l.asIdeal) 𝒪 N) (hTp : T.p = p)
    {s : ZMod N} (hs : T.isEven s = true) :
    (diagonal fun i : Fin n₀ ↦
        if T.IsDeep r (i, s) then (T.p : Localization.AtPrime l.asIdeal) else 1).map
      (algebraMap (Localization.AtPrime l.asIdeal) E) =
      (p : E) • (((minusculeDiag (Units.mk0 (p : E)
        (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) n₀ r)⁻¹ : GL (Fin n₀) E) :
        Matrix (Fin n₀) (Fin n₀) E) := by
  have hp0 : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [minusculeDiag_inv]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq,
      minusculeDiag_def, hTp, T.isDeep_iff, hs, true_and,
      Bool.true_eq_false, false_and, or_false, apply_ite (algebraMap _ E), map_natCast, map_one]
    by_cases hir : (i : ℕ) < r
    · simp [hir, not_le.mpr hir, hp0]
    · simp [hir, not_lt.mp hir]
  · simp [diagonal_apply_ne _ hij, minusculeDiag_def]

omit [NormedAlgebra ℚ_[p] F] in
private theorem letterMatrix_eq_smul_transpose_map_of_isEven {l : HeightOneSpectrum (𝓞 E)} {N r : ℕ}
    (T : FrobeniusCycle (Localization.AtPrime l.asIdeal) 𝒪 N) (hTp : T.p = p)
    {s : ZMod N} (hs : T.isEven s = true) (τ : InfinitePlace E)
    (hι : ∀ y : Localization.AtPrime l.asIdeal,
      (T.ι s y : ℂ) = (P.hostCMType (22 * D.e)).embedding τ
        (algebraMap (Localization.AtPrime l.asIdeal) E y))
    (γ : unitaryGroupOf (X₀).gram) (hW gW : GL (Fin n₀) (Localization.AtPrime l.asIdeal))
    (hhW : GeneralLinearGroup.map (algebraMap (Localization.AtPrime l.asIdeal) E) hW =
      γ.val⁻¹ * (GeneralLinearGroup.map (algebraMap (Localization.AtPrime l.asIdeal) E)
        gW * minusculeDiag (Units.mk0 (p : E)
          (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) n₀ r)) :
    (p : ℂ) • ((γ.val : Matrix (Fin n₀) (Fin n₀) E).map
        (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ)))ᵀ =
      (T.letterMatrix s hW *
        diagonal (fun i : Fin n₀ ↦ if T.IsDeep r (i, s) then (T.p : 𝒪) else 1) *
        T.letterMatrix s gW⁻¹).map (𝒪).subtype := by
  let W := Localization.AtPrime l.asIdeal
  let Φ := P.hostCMType (22 * D.e)
  let dE : GL (Fin n₀) E := minusculeDiag
    (Units.mk0 (p : E) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) n₀ r
  let dW : Fin n₀ → W := fun i ↦ if T.IsDeep r (i, s) then (T.p : W) else 1
  rw [show (diagonal fun i : Fin n₀ ↦ if T.IsDeep r (i, s) then (T.p : 𝒪) else 1) =
      diagonal (fun i ↦ T.ι s (dW i)) from by
        congr 1; funext i; simp only [dW, apply_ite (T.ι s), map_natCast, map_one],
    T.letterMatrix_mul_diagonal_mul_letterMatrix_of_isEven hs]
  have hunitary : ((γ.val⁻¹ : GL (Fin n₀) E) : Matrix (Fin n₀) (Fin n₀) E) =
      (γ.val : Matrix (Fin n₀) (Fin n₀) E)ᴴ := by
    rw [val_inv_of_mem_unitaryGroupOf
      (by rw [FramedHermitianSpace.gram_standard]; exact isUnit_one) γ.property]
    simp [FramedHermitianSpace.gram_standard, star_eq_conjTranspose]
  have hγinv : (p : E) • ((γ.val⁻¹ : GL (Fin n₀) E) : Matrix (Fin n₀) (Fin n₀) E) =
      ((hW : Matrix (Fin n₀) (Fin n₀) W) * diagonal dW *
        ((gW⁻¹ : GL (Fin n₀) W) : Matrix (Fin n₀) (Fin n₀) W)).map (algebraMap W E) := by
    have h1 : γ.val⁻¹ = GeneralLinearGroup.map (algebraMap W E) hW * dE⁻¹ *
        GeneralLinearGroup.map (algebraMap W E) gW⁻¹ := by
      have h' : GeneralLinearGroup.map (algebraMap W E) hW *
          (dE⁻¹ * (GeneralLinearGroup.map (algebraMap W E) gW)⁻¹) = γ.val⁻¹ := by
        dsimp only [W, dE]; rw [hhW]; group
      simpa [dE, mul_assoc, map_inv] using h'.symm
    dsimp only [dW, W]
    rw [Matrix.map_mul, Matrix.map_mul, map_diagonal_depth_of_isEven T hTp hs, Matrix.mul_smul,
      Matrix.smul_mul, h1, Units.val_mul, Units.val_mul]
    simp only [GeneralLinearGroup.val_map_apply, dE, W]
  ext a c
  have hstar : ComplexEmbedding.conjugate (Φ.embedding τ)
      ((γ.val : Matrix (Fin n₀) (Fin n₀) E) c a) =
      Φ.embedding τ (((γ.val⁻¹ : GL (Fin n₀) E) : Matrix _ _ _) a c) := by
    rw [hunitary, conjTranspose_apply, ComplexEmbedding.conjugate_coe_eq,
      NumberField.IsCMField.complexEmbedding_star, starRingEnd_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, transpose_apply, Matrix.map_apply,
    Subring.coe_subtype, hι]
  rw [hstar]
  have hp_eq := congrFun (congrFun hγinv a) c
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at hp_eq
  rw [← map_natCast (Φ.embedding τ) p, ← map_mul, hp_eq]

omit [NormedAlgebra ℚ_[p] F] in
/-- Single-letter matrix identity for a unitary rational point `γ` factored at `l` as
`γ⁻¹ = h * diag(p 1_r, 1)⁻¹ * g⁻¹` over `W = Localization.AtPrime l.asIdeal`. -/
private theorem letterMatrix_eq_smul_transpose_map {l : HeightOneSpectrum (𝓞 E)} {N r : ℕ}
    (T : FrobeniusCycle (Localization.AtPrime l.asIdeal) 𝒪 N) (hTp : T.p = p)
    (s : ZMod N) (τ : InfinitePlace E)
    (hι : ∀ y : Localization.AtPrime l.asIdeal,
      (T.ι s y : ℂ) = (if T.isEven s then (P.hostCMType (22 * D.e)).embedding τ
        else ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ))
          (algebraMap (Localization.AtPrime l.asIdeal) E y))
    (γ : unitaryGroupOf (X₀).gram) (hW gW : GL (Fin n₀) (Localization.AtPrime l.asIdeal))
    (hhW : GeneralLinearGroup.map (algebraMap (Localization.AtPrime l.asIdeal) E) hW =
      γ.val⁻¹ * (GeneralLinearGroup.map (algebraMap (Localization.AtPrime l.asIdeal) E)
        gW * minusculeDiag (Units.mk0 (p : E)
          (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) n₀ r)) :
    ((if T.isEven s then (p : ℂ) else 1) •
        ((γ.val : Matrix (Fin n₀) (Fin n₀) E).map
          (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ)))ᵀ) =
      (T.letterMatrix s hW *
        diagonal (fun i : Fin n₀ ↦ if T.IsDeep r (i, s) then (T.p : 𝒪) else 1) *
        T.letterMatrix s gW⁻¹).map (𝒪).subtype := by
  cases hs : T.isEven s
  · simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
    exact letterMatrix_eq_transpose_map_of_not_isEven T hTp hs τ
      (fun y ↦ by simpa only [hs, Bool.false_eq_true, ↓reduceIte] using hι y) γ hW gW hhW
  · simp only [↓reduceIte]
    exact letterMatrix_eq_smul_transpose_map_of_isEven T hTp hs τ
      (fun y ↦ by simpa only [hs, ↓reduceIte] using hι y) γ hW gW hhW

omit [IsUltrametricDist F] [NormedAlgebra ℚ_[p] F] in
private theorem schurRep_eq_one_of_not_mem_aPlaces {τ : InfinitePlace E}
    [DecidableEq (BoundedSSYT n₀ (D.sourceWeightDiagram τ))]
    (hτ : P.hostPlaceEquiv (22 * D.e) τ ∉ D.aPlaces) (g : GL (Fin n₀) ℂ) :
    (schurRep (D.sourceWeightDiagram τ) 0 g).val = 1 := by
  have hdiag : D.sourceWeightDiagram τ = ⊥ := by
    rw [D.sourceWeightDiagram_def, ite_eq_right (by rwa [← D.mem_aPlaces]),
      YoungDiagram.rect_zero_right]
  have hcol : (D.sourceWeightDiagram τ).colLen 0 ≤ 1 := by rw [hdiag]; simp
  have hw0 (A : BoundedSSYT n₀ (D.sourceWeightDiagram τ)) : A.weight = 0 := by
    ext i
    have hsum := BoundedSSYT.sum_weight A
    rw [show (D.sourceWeightDiagram τ).card = 0 by rw [hdiag]; rfl,
      Finset.sum_eq_zero_iff] at hsum
    exact hsum i (Finset.mem_univ i)
  ext A B
  have hAB : A = B := BoundedSSYT.weight_injective_of_colLen_le_one hcol
    ((hw0 A).trans (hw0 B).symm)
  subst hAB
  simp only [coe_schurRep_apply, zpow_zero, Units.val_one, one_smul,
    schurMatrix_apply_eq_coeff_polynomialAction_of_colLen_le_one hcol, hw0 A,
    monomial_zero', map_one, coeff_one, ↓reduceIte, Matrix.one_apply_eq]

private theorem exists_offPlace_schur_single {l : HeightOneSpectrum (𝓞 E)}
    [∀ τ : InfinitePlace E, DecidableEq (BoundedSSYT n₀ (D.sourceWeightDiagram τ))]
    {Q : InfinitePlace E → Prop}
    (hQ : ∀ τ : InfinitePlace E, Q τ ↔ P.hostPlaceEquiv (22 * D.e) τ ∈ D.aPlaces ∧
      (P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ) = l ∨
        P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ) = l.conjPlace))
    (γ : unitaryGroupOf (X₀).gram)
    (hγ_int : ∀ v : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ v.asIdeal → v ≠ l → v ≠ l.conjPlace →
      proj E (Fin n₀) v ((X₀).finiteRationalEmbedding γ) ∈
        integralGL (v.adicCompletionIntegers E) (v.adicCompletion E) (Fin n₀))
    (τ : {τ : InfinitePlace E // ¬Q τ}) :
    ∃ m : GL (Fin n₀) 𝒪,
      (schurRep (D.sourceWeightDiagram τ.val) 0
          (GeneralLinearGroup.map
            (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ.val))
            γ.val)).val =
        (schurRep (D.sourceWeightDiagram τ.val) 0 (GeneralLinearGroup.map (𝒪).subtype m)).val := by
  classical
  let Φ := P.hostCMType (22 * D.e)
  by_cases hτ : P.hostPlaceEquiv (22 * D.e) τ.val ∈ D.aPlaces
  · let v : HeightOneSpectrum (𝓞 E) :=
      (ι.comp (ComplexEmbedding.conjugate (Φ.embedding τ.val))).padicPrime p
    have hv_eq : v = (P.hostPadicPrime (22 * D.e) p ι
        (P.hostPlaceEquiv (22 * D.e) τ.val)).conjPlace := by
      simp only [v, Φ, Parameters.embedding_hostCMType, Parameters.hostPadicPrime_def]
      exact RingHom.padicPrime_comp_star p ι _
    have hnot : ¬ (P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ.val) = l ∨
        P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ.val) = l.conjPlace) :=
      fun hor ↦ τ.property ((hQ τ.val).mpr ⟨hτ, hor⟩)
    rw [not_or] at hnot
    have hvl : v ≠ l ∧ v ≠ l.conjPlace :=
      ⟨fun h1 ↦ hnot.2 (by rw [← conjPlace_conjPlace (P.hostPadicPrime _ _ _ _), ← hv_eq, h1]),
       fun h2 ↦ hnot.1 (by rw [← conjPlace_conjPlace (P.hostPadicPrime _ _ _ _), ← hv_eq, h2,
         conjPlace_conjPlace])⟩
    have hpv : (p : 𝓞 E) ∈ v.asIdeal := RingHom.natCast_p_mem_padicPrime _ p
    obtain ⟨Mv, hMv⟩ := MonoidHom.mem_range.mp (hγ_int v hpv hvl.1 hvl.2)
    obtain ⟨Lv, hLv_E, -⟩ := v.exists_gl_localization_of_map_eq γ.val Mv
      (by simpa [FramedHermitianSpace.proj_finiteRationalEmbedding] using hMv.symm)
    let ψv : Localization.AtPrime v.asIdeal →+* 𝒪 :=
      RingHom.localizationToIntegralScalars (ComplexEmbedding.conjugate (Φ.embedding τ.val)) ι p
    refine ⟨GeneralLinearGroup.map ψv Lv, ?_⟩
    congr 2
    have hhom : (ComplexEmbedding.conjugate (Φ.embedding τ.val)).comp
          (algebraMap (Localization.AtPrime v.asIdeal) E) = (𝒪).subtype.comp ψv :=
      IsLocalization.ringHom_ext v.asIdeal.primeCompl (RingHom.ext fun z ↦ by
        simp only [RingHom.comp_apply, Subring.coe_subtype, ψv,
          ← IsScalarTower.algebraMap_apply (𝓞 E) (Localization.AtPrime v.asIdeal) E]
        exact (RingHom.coe_localizationToIntegralScalars_algebraMap
          (ComplexEmbedding.conjugate (Φ.embedding τ.val)) ι p z).symm)
    refine GeneralLinearGroup.ext fun a c ↦ ?_
    rw [← hLv_E]
    simpa only [GeneralLinearGroup.val_map_apply, Matrix.map_apply, RingHom.comp_apply] using
      RingHom.congr_fun hhom (Lv.val a c)
  · exact ⟨1, by simp [schurRep_eq_one_of_not_mem_aPlaces hτ]⟩

/-- Outside `Q`, a rational point `γ` integral at every prime above `p` other than `l` and
`l.conjPlace` acts by an invertible matrix over `𝒪`. -/
private theorem exists_offPlace_schur_gl {l : HeightOneSpectrum (𝓞 E)}
    [DecidableEq (InfinitePlace E)]
    [∀ τ : InfinitePlace E, DecidableEq (BoundedSSYT n₀ (D.sourceWeightDiagram τ))]
    {Q : InfinitePlace E → Prop} [DecidablePred Q]
    (hQ : ∀ τ : InfinitePlace E, Q τ ↔ P.hostPlaceEquiv (22 * D.e) τ ∈ D.aPlaces ∧
      (P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ) = l ∨
        P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ) = l.conjPlace))
    (γ : unitaryGroupOf (X₀).gram)
    (hγ_int : ∀ v : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ v.asIdeal → v ≠ l → v ≠ l.conjPlace →
      proj E (Fin n₀) v ((X₀).finiteRationalEmbedding γ) ∈
        integralGL (v.adicCompletionIntegers E) (v.adicCompletion E) (Fin n₀)) :
    ∃ m : GL (∀ τ : {τ : InfinitePlace E // ¬Q τ}, BoundedSSYT n₀ (D.sourceWeightDiagram τ.val)) 𝒪,
      (prodSchurRep (N := fun _ ↦ n₀)
          (fun τ : {τ : InfinitePlace E // ¬Q τ} ↦ D.sourceWeightDiagram τ.val) 0
          (fun τ ↦ GeneralLinearGroup.map
            (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ.val))
            γ.val)).val =
        m.val.map (𝒪).subtype := by
  classical
  choose m hm using exists_offPlace_schur_single hQ γ hγ_int
  refine ⟨prodSchurRep (N := fun _ ↦ n₀)
    (fun τ : {τ : InfinitePlace E // ¬Q τ} ↦ D.sourceWeightDiagram τ.val) 0 m, ?_⟩
  rw [← GeneralLinearGroup.val_map_apply, ← prodSchurRep_map]
  simp only [coe_prodSchurRep_eq_kroneckerPi]
  congr 1; funext τ; exact hm τ

omit [IsUltrametricDist F] [Fact p.Prime] [NormedAlgebra ℚ_[p] F] in
/-- At an a-place `τ`, `BoundedSSYT n₀ (D.sourceWeightDiagram τ)` is equivalent to size-`x * D.b`
multisets on `Fin n₀`. -/
private def sourceWeightPlaceEquivSym {τ : InfinitePlace E}
    (hτ : P.hostPlaceEquiv (22 * D.e) τ ∈ D.aPlaces) :
    BoundedSSYT n₀ (D.sourceWeightDiagram τ) ≃ Sym (Fin n₀) (x * D.b) :=
  let hcol : (D.sourceWeightDiagram τ).colLen 0 ≤ 1 := by
    rw [sourceWeightDiagram_eq_rect_of_mem_aPlaces hτ, YoungDiagram.colLen_rect]
    split_ifs <;> omega
  (BoundedSSYT.rowMultisetEquiv hcol).trans
    (Equiv.cast (congrArg (Sym (Fin n₀)) (by
      rw [sourceWeightDiagram_eq_rect_of_mem_aPlaces hτ]; simp [YoungDiagram.card_rect])))

omit [IsUltrametricDist F] [Fact p.Prime] [NormedAlgebra ℚ_[p] F] in
private theorem count_sourceWeightPlaceEquivSym {τ : InfinitePlace E}
    (hτ : P.hostPlaceEquiv (22 * D.e) τ ∈ D.aPlaces)
    (X : BoundedSSYT n₀ (D.sourceWeightDiagram τ)) (i : Fin n₀) :
    Multiset.count i (sourceWeightPlaceEquivSym hτ X : Multiset (Fin n₀)) = X.weight i := by
  have hcol : (D.sourceWeightDiagram τ).colLen 0 ≤ 1 := by
    rw [sourceWeightDiagram_eq_rect_of_mem_aPlaces hτ, YoungDiagram.colLen_rect]
    split_ifs <;> omega
  have hcast : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (u : Sym (Fin n₀) m₁),
      Multiset.count i (Equiv.cast (congrArg (Sym (Fin n₀)) h) u : Multiset (Fin n₀)) =
        Multiset.count i (u : Multiset (Fin n₀)) := by
    rintro _ _ rfl _; rfl
  simp only [sourceWeightPlaceEquivSym, Equiv.trans_apply]
  rw [hcast (by rw [sourceWeightDiagram_eq_rect_of_mem_aPlaces hτ]; simp [YoungDiagram.card_rect]),
    BoundedSSYT.rowMultisetEquiv_apply_coe, ← Multiset.toFinsupp_apply,
    BoundedSSYT.weight_eq_toFinsupp hcol]

omit [IsUltrametricDist F] [Fact p.Prime] [NormedAlgebra ℚ_[p] F] in
/-- Splitting the source-weight tableaux into Frobenius exponents at `Q` (indexed by `t : ZMod N ≃
Subtype Q`) and tableaux outside `Q`. -/
private def sourceWeightEquiv {N : ℕ} [NeZero N] {Q : InfinitePlace E → Prop} [DecidablePred Q]
    (t : ZMod N ≃ Subtype Q)
    (ha : ∀ s : ZMod N, P.hostPlaceEquiv (22 * D.e) (t s).val ∈ D.aPlaces) :
    (∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ)) ≃
      Exponent N n₀ (x * D.b) ×
        (∀ τ : {τ : InfinitePlace E // ¬Q τ}, BoundedSSYT n₀ (D.sourceWeightDiagram τ.val)) :=
  (Equiv.piEquivPiSubtypeProd Q _).trans
    ((((Equiv.piCongrLeft' (fun τ : Subtype Q ↦ BoundedSSYT n₀ (D.sourceWeightDiagram τ.val))
        t.symm).trans
      (Equiv.piCongrRight fun s ↦ sourceWeightPlaceEquivSym (ha s))).trans
      (exponentEquivFunSym n₀ (x * D.b)).symm).prodCongr (Equiv.refl _))

omit [IsUltrametricDist F] [Fact p.Prime] [NormedAlgebra ℚ_[p] F] in
private theorem sourceWeightEquiv_fst_apply {N : ℕ} [NeZero N] {Q : InfinitePlace E → Prop}
    [DecidablePred Q] (t : ZMod N ≃ Subtype Q)
    (ha : ∀ s : ZMod N, P.hostPlaceEquiv (22 * D.e) (t s).val ∈ D.aPlaces)
    (A : ∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ)) (s : ZMod N) :
    (Finsupp.equivFunOnFinite.symm fun i : Fin n₀ ↦
        (sourceWeightEquiv t ha A).1.val (i, s)) = (A (t s).val).weight := by
  ext i
  simp [sourceWeightEquiv, count_sourceWeightPlaceEquivSym]

omit [IsUltrametricDist F] [Fact p.Prime] [NormedAlgebra ℚ_[p] F] in
private theorem sourceWeightEquiv_snd_apply {N : ℕ} [NeZero N] {Q : InfinitePlace E → Prop}
    [DecidablePred Q] (t : ZMod N ≃ Subtype Q)
    (ha : ∀ s : ZMod N, P.hostPlaceEquiv (22 * D.e) (t s).val ∈ D.aPlaces)
    (A : ∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ))
    (τ : {τ : InfinitePlace E // ¬Q τ}) :
    (sourceWeightEquiv t ha A).2 τ = A τ.val := by
  simp [sourceWeightEquiv]

omit [IsUltrametricDist F] in
private theorem irreducible_natCast_adicCompletionIntegers (h : D.IsMarked p ι Λ)
    {l : HeightOneSpectrum (𝓞 E)} (hl : l ∈ Λ) :
    Irreducible (p : l.adicCompletionIntegers E) := by
  have : l.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
    obtain ⟨τ, -, rfl⟩ := h.exists_mem_aPlaces l hl
    rw [Parameters.hostPadicPrime_def]; infer_instance
  have hval : Valued.v ((p : l.adicCompletionIntegers E) : l.adicCompletion E) =
      WithZero.exp (-1) :=
    P.valued_natCast_hostField_eq_exp_neg_one_of_legendreSym_eq_neg_one
      h.isExceptional.legendreSym_eq_neg_one l
  exact (Valuation.irreducible_iff_isUniformizer _ _).2
    (TauCeti.isUniformizer_adicCompletion_iff.mpr hval)

omit [NormedAlgebra ℚ_[p] F] in
private theorem prod_Q_schurMatrix_eq_letterRep {l : HeightOneSpectrum (𝓞 E)} {N r : ℕ}
    [NeZero N] (T : FrobeniusCycle (Localization.AtPrime l.asIdeal) 𝒪 N) (hTp : T.p = p)
    {Q : InfinitePlace E → Prop} [DecidablePred Q] (t : ZMod N ≃ Subtype Q)
    (ha : ∀ s : ZMod N, P.hostPlaceEquiv (22 * D.e) (t s).val ∈ D.aPlaces)
    (hι : ∀ (s : ZMod N) (y : Localization.AtPrime l.asIdeal),
      (T.ι s y : ℂ) = (if T.isEven s then (P.hostCMType (22 * D.e)).embedding (t s).val
        else ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding (t s).val))
          (algebraMap (Localization.AtPrime l.asIdeal) E y))
    (γ : unitaryGroupOf (X₀).gram) (hW gW : GL (Fin n₀) (Localization.AtPrime l.asIdeal))
    (hhW : GeneralLinearGroup.map (algebraMap (Localization.AtPrime l.asIdeal) E) hW =
      γ.val⁻¹ * (GeneralLinearGroup.map (algebraMap (Localization.AtPrime l.asIdeal) E)
        gW * minusculeDiag (Units.mk0 (p : E)
          (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) n₀ r))
    (A B : ∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ)) :
    (∏ s : ZMod N,
      (if T.isEven s = true then (p : ℂ) else 1) ^ (x * D.b) *
        schurMatrix (D.sourceWeightDiagram (t s).val)
          ((γ.val : Matrix (Fin n₀) (Fin n₀) E).map
            (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding (t s).val)))
          (A (t s).val) (B (t s).val)) =
      (((T.letterRep (x * D.b) hW *
          diagonal (fun β : Exponent N n₀ (x * D.b) ↦ (T.p : 𝒪) ^ T.depth r β.val) *
          T.letterRep (x * D.b) gW⁻¹)ᵀ
        (sourceWeightEquiv t ha A).1 (sourceWeightEquiv t ha B).1 : 𝒪) : ℂ) := by
  classical
  let Φ := P.hostCMType (22 * D.e)
  let J := sourceWeightEquiv t ha
  have hfactor (s : ZMod N) :
      (if T.isEven s = true then (p : ℂ) else 1) ^ (x * D.b) *
        schurMatrix (D.sourceWeightDiagram (t s).val)
          ((γ.val : Matrix (Fin n₀) (Fin n₀) E).map
            (ComplexEmbedding.conjugate (Φ.embedding (t s).val))) (A (t s).val) (B (t s).val) =
      (polynomialAction ((if T.isEven s then (p : ℂ) else 1) •
          ((γ.val : Matrix (Fin n₀) (Fin n₀) E).map
            (ComplexEmbedding.conjugate (Φ.embedding (t s).val)))ᵀ)
        (monomial (Finsupp.equivFunOnFinite.symm fun i : Fin n₀ ↦ (J A).1.val (i, s)) 1)).coeff
        (Finsupp.equivFunOnFinite.symm fun i : Fin n₀ ↦ (J B).1.val (i, s)) := by
    have hdiag := sourceWeightDiagram_eq_rect_of_mem_aPlaces (D := D) (ha s)
    have hcol : (D.sourceWeightDiagram (t s).val).colLen 0 ≤ 1 := by
      rw [hdiag, YoungDiagram.colLen_rect]; split_ifs <;> omega
    have hcard : (D.sourceWeightDiagram (t s).val).card = x * D.b := by
      rw [hdiag]; simp [YoungDiagram.card_rect]
    have hsmul := congrFun (congrFun (schurMatrix_smul (D.sourceWeightDiagram (t s).val)
      (if T.isEven s = true then (p : ℂ) else 1)
      ((γ.val : Matrix (Fin n₀) (Fin n₀) E).map
        (ComplexEmbedding.conjugate (Φ.embedding (t s).val)))) (A (t s).val)) (B (t s).val)
    rw [Matrix.smul_apply, smul_eq_mul, hcard] at hsmul
    rw [← hsmul, schurMatrix_apply_eq_coeff_polynomialAction_of_colLen_le_one hcol,
      Matrix.transpose_smul, sourceWeightEquiv_fst_apply t ha A s,
      sourceWeightEquiv_fst_apply t ha B s]
  dsimp only [Φ] at hfactor
  simp_rw [hfactor]
  rw [← blockLetterRep_eq_prod_coeff,
    show (fun s : ZMod N ↦ (if T.isEven s then (p : ℂ) else 1) •
      ((γ.val : Matrix (Fin n₀) (Fin n₀) E).map
        (ComplexEmbedding.conjugate (Φ.embedding (t s).val)))ᵀ) =
      fun s : ZMod N ↦ (T.letterMatrix s hW *
        diagonal (fun i : Fin n₀ ↦ if T.IsDeep r (i, s) then (T.p : 𝒪) else 1) *
        T.letterMatrix s gW⁻¹).map (𝒪).subtype from funext fun s ↦
        letterMatrix_eq_smul_transpose_map T hTp s (t s).val (hι s) γ hW gW hhW,
    ← blockLetterRep_map (𝒪).subtype, blockLetterRep_mul, blockLetterRep_mul,
    blockLetterRep_letterMatrix, blockLetterRep_letterMatrix,
    T.blockLetterRep_diagonal_depth (x * D.b) r (T.p : 𝒪)]
  simp only [Matrix.map_apply, transpose_apply, Subring.coe_subtype, J]

omit [NormedAlgebra ℚ_[p] F] in
private theorem edgeHeckeBlock_eq_prod_schurMatrix {l : HeightOneSpectrum (𝓞 E)} {N r : ℕ}
    [DecidableEq (InfinitePlace E)]
    [∀ τ : InfinitePlace E, DecidableEq (BoundedSSYT n₀ (D.sourceWeightDiagram τ))]
    [NeZero N] (T : FrobeniusCycle (Localization.AtPrime l.asIdeal) 𝒪 N) (hTp : T.p = p)
    {Q : InfinitePlace E → Prop} [DecidablePred Q] (t : ZMod N ≃ Subtype Q)
    (ha : ∀ s : ZMod N, P.hostPlaceEquiv (22 * D.e) (t s).val ∈ D.aPlaces)
    (hι : ∀ (s : ZMod N) (y : Localization.AtPrime l.asIdeal),
      (T.ι s y : ℂ) = (if T.isEven s then (P.hostCMType (22 * D.e)).embedding (t s).val
        else ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding (t s).val))
          (algebraMap (Localization.AtPrime l.asIdeal) E y))
    {A_exp : ℕ}
    (h_exp : A_exp = x * D.b * (Finset.univ.filter fun s : ZMod N ↦ T.isEven s = true).card)
    (γ : unitaryGroupOf (X₀).gram) (hW gW : GL (Fin n₀) (Localization.AtPrime l.asIdeal))
    (hhW : GeneralLinearGroup.map (algebraMap (Localization.AtPrime l.asIdeal) E) hW =
      γ.val⁻¹ * (GeneralLinearGroup.map (algebraMap (Localization.AtPrime l.asIdeal) E)
        gW * minusculeDiag (Units.mk0 (p : E)
          (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) n₀ r))
    (μ : GL (∀ τ : {τ : InfinitePlace E // ¬Q τ}, BoundedSSYT n₀ (D.sourceWeightDiagram τ.val)) 𝒪)
    (hμ : (prodSchurRep (N := fun _ ↦ n₀)
        (fun τ : {τ : InfinitePlace E // ¬Q τ} ↦ D.sourceWeightDiagram τ.val) 0
        (fun τ ↦ GeneralLinearGroup.map
          (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ.val))
          γ.val)).val = μ.val.map (𝒪).subtype)
    (A B : ∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ)) :
    (p : ℂ) ^ A_exp *
      ((prodSchurRep (N := fun _ ↦ n₀) D.sourceWeightDiagram 0
        (fun τ ↦ GeneralLinearGroup.map
          (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ)) γ.val)).val A B) =
      ((((T.letterRep (x * D.b) hW *
          diagonal (fun β : Exponent N n₀ (x * D.b) ↦ (T.p : 𝒪) ^ T.depth r β.val) *
          T.letterRep (x * D.b) gW⁻¹)ᵀ ⊗ₖ μ.val)
        (sourceWeightEquiv t ha A) (sourceWeightEquiv t ha B) : 𝒪) : ℂ) := by
  classical
  let Φ := P.hostCMType (22 * D.e)
  let J := sourceWeightEquiv t ha
  rw [coe_prodSchurRep_apply]
  simp only [Pi.zero_apply, zpow_zero, Units.val_one, Finset.prod_const_one, one_smul,
    prodSchurMatrix_apply, GeneralLinearGroup.val_map_apply]
  rw [← Fintype.prod_subtype_mul_prod_subtype Q, ← t.prod_comp, h_exp, pow_mul',
    ← Finset.prod_const, Finset.prod_filter, ← Finset.prod_pow, ← mul_assoc,
    ← Finset.prod_mul_distrib, prod_Q_schurMatrix_eq_letterRep T hTp t ha hι γ hW gW hhW A B]
  have hnotQ_prod : (∏ τ : {τ : InfinitePlace E // ¬Q τ},
      schurMatrix (D.sourceWeightDiagram τ.val)
        ((γ.val : Matrix (Fin n₀) (Fin n₀) E).map
          (ComplexEmbedding.conjugate (Φ.embedding τ.val))) (A τ.val) (B τ.val)) =
      ((μ.val (J A).2 (J B).2 : 𝒪) : ℂ) := by
    have := congrFun (congrFun hμ (J A).2) (J B).2
    rw [coe_prodSchurRep_apply] at this
    simpa only [Pi.zero_apply, zpow_zero, Units.val_one, Finset.prod_const_one, one_smul,
      prodSchurMatrix_apply, GeneralLinearGroup.val_map_apply, Matrix.map_apply,
      Subring.coe_subtype, J, sourceWeightEquiv_snd_apply] using this
  rw [hnotQ_prod, Matrix.kroneckerMap_apply, Subring.coe_mul]

omit [IsUltrametricDist F] [NormedAlgebra ℚ_[p] F] in
private theorem exists_edgeLift_localization {l : HeightOneSpectrum (𝓞 E)} (hl_ne : l.conjPlace ≠ l)
    {r : ℕ} (c : Q₀ → finiteAdelicUnitaryGroup E (Fin n₀))
    (hc : ∀ q, DoubleCoset.mk (X₀).finiteRationalPoints D.sourceLevel (c q) = q)
    (hcl : ∀ q, c q ∈ integralOn E (Fin n₀) {l}) (q : Q₀)
    (tHat : ParahoricCosets (l.adicCompletionIntegers E) n₀ r → GL (Fin n₀) (l.adicCompletion E))
    (b' : ParahoricCosets (l.adicCompletionIntegers E) n₀ r)
    (gW : GL (Fin n₀) (Localization.AtPrime l.asIdeal))
    (htHat : tHat b' = (proj E (Fin n₀) l (c q))⁻¹ *
      (GeneralLinearGroup.map (algebraMap _ _)
        (GeneralLinearGroup.map (l.localizationToCompletionIntegers (K := E)) gW) *
        minusculeDiag (Units.mk0 (p : l.adicCompletion E)
          (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) n₀ r)) :
    ∃ L : GL (Fin n₀) (Localization.AtPrime l.asIdeal),
      GeneralLinearGroup.map (algebraMap (Localization.AtPrime l.asIdeal) E) L =
        ((X₀).splitEdgeRationalPart D.sourceLevel c hc hl_ne q tHat b').val⁻¹ *
          (GeneralLinearGroup.map (algebraMap (Localization.AtPrime l.asIdeal) E) gW *
            minusculeDiag (Units.mk0 (p : E)
              (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) n₀ r) ∧
      GeneralLinearGroup.map (l.localizationToCompletionIntegers (K := E)) L =
        (X₀).splitEdgeOriginChange D.sourceLevel c hc hl_ne q tHat b' (hcl _)
          (sourceLevel_le_integralOn {l}) := by
  refine l.exists_gl_localization_of_map_eq _ _ ?_
  rw [(X₀).map_splitEdgeOriginChange D.sourceLevel c hc hl_ne q tHat b' (hcl _)
    (sourceLevel_le_integralOn {l}), htHat]
  simp only [mul_inv_cancel_left, map_mul, map_inv]
  congr 1
  · congr 1
    have hstd := FramedHermitianSpace.proj_finiteRationalEmbedding (X₀) l
      ((X₀).splitEdgeRationalPart D.sourceLevel c hc hl_ne q tHat b')
    rw [FramedHermitianSpace.frame_standard] at hstd
    simpa using hstd.symm
  · congr 1
    · rw [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp_apply]
      exact congrArg (fun f ↦ GeneralLinearGroup.map f gW)
        (l.algebraMap_comp_localizationToCompletionIntegers (K := E)).symm
    · rw [map_minusculeDiag]; congr 1; exact Units.ext (by simp)

omit [IsUltrametricDist F] [Fact p.Prime] [NormedAlgebra ℚ_[p] F] in
private theorem splitEdgeRationalPart_mem_integralGL_of_ne {l : HeightOneSpectrum (𝓞 E)}
    (hl_ne : l.conjPlace ≠ l) {r : ℕ} (c : Q₀ → finiteAdelicUnitaryGroup E (Fin n₀))
    (hc : ∀ q, DoubleCoset.mk (X₀).finiteRationalPoints D.sourceLevel (c q) = q)
    (hcp : ∀ q, c q ∈ integralOn E (Fin n₀) {v : HeightOneSpectrum (𝓞 E) | (p : 𝓞 E) ∈ v.asIdeal})
    (q : Q₀)
    (tHat : ParahoricCosets (l.adicCompletionIntegers E) n₀ r → GL (Fin n₀) (l.adicCompletion E))
    (b' : ParahoricCosets (l.adicCompletionIntegers E) n₀ r)
    {v : HeightOneSpectrum (𝓞 E)} (hpv : (p : 𝓞 E) ∈ v.asIdeal)
    (hvl : v ≠ l) (hvlc : v ≠ l.conjPlace) :
    proj E (Fin n₀) v ((X₀).finiteRationalEmbedding
      ((X₀).splitEdgeRationalPart D.sourceLevel c hc hl_ne q tHat b')) ∈
      integralGL (v.adicCompletionIntegers E) (v.adicCompletion E) (Fin n₀) := by
  have hpt := (X₀).rep_mul_ofSplitPlace_eq D.sourceLevel c hc hl_ne q tHat b'
  have hγ_eq : (X₀).finiteRationalEmbedding
      ((X₀).splitEdgeRationalPart D.sourceLevel c hc hl_ne q tHat b') =
      c q * ofSplitPlace E (Fin n₀) l hl_ne (tHat b') *
        ((X₀).splitEdgeLevelPart D.sourceLevel c hc hl_ne q tHat b' :
          finiteAdelicUnitaryGroup E (Fin n₀))⁻¹ *
        (c ((X₀).splitEdgeOrigin D.sourceLevel c hl_ne q tHat b'))⁻¹ := by
    rw [hpt]; group
  rw [hγ_eq, map_mul, map_mul, map_mul, proj_ofSplitPlace_of_ne hl_ne hvl hvlc,
    mul_one, map_inv, map_inv]
  exact mul_mem (mul_mem (mem_integralOn_iff.mp (hcp q) v hpv)
    (inv_mem (mem_integralOn_iff.mp
      (sourceLevel_le_integralOn {v}
        ((X₀).splitEdgeLevelPart D.sourceLevel c hc hl_ne q tHat b').property) v rfl)))
    (inv_mem (mem_integralOn_iff.mp (hcp _) v hpv))

private theorem sourceScaledHeckeOperator_comp_eq_of_edgeBlock (h : D.IsMarked p ι Λ)
    [DecidableEq (InfinitePlace E)]
    [∀ τ : InfinitePlace E, DecidableEq (BoundedSSYT n₀ (D.sourceWeightDiagram τ))]
    {l : HeightOneSpectrum (𝓞 E)} (hl : l ∈ Λ) {N : ℕ}
    (T : FrobeniusCycle (Localization.AtPrime l.asIdeal) 𝒪 N)
    {H : Type*} [Fintype H] [DecidableEq H]
    (J : (∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ)) ≃
      Exponent N n₀ (x * D.b) × H)
    (c : Q₀ → finiteAdelicUnitaryGroup E (Fin n₀))
    (hc : ∀ q, DoubleCoset.mk (X₀).finiteRationalPoints D.sourceLevel (c q) = q)
    (hcl : ∀ q, c q ∈ integralOn E (Fin n₀) {l})
    (gHat : ParahoricCosets (l.adicCompletionIntegers E) n₀ (D.ceilLogLifts p) →
      GL (Fin n₀) (l.adicCompletionIntegers E))
    (hgHat : ∀ b', (QuotientGroup.mk (gHat b') :
      ParahoricCosets (l.adicCompletionIntegers E) n₀ (D.ceilLogLifts p)) = b')
    (tHat : Q₀ → ParahoricCosets (l.adicCompletionIntegers E) n₀ (D.ceilLogLifts p) →
      GL (Fin n₀) (l.adicCompletion E))
    (htHat : ∀ q b', tHat q b' = (proj E (Fin n₀) l (c q))⁻¹ *
      (GeneralLinearGroup.map (algebraMap _ _) (gHat b') *
        minusculeDiag (Units.mk0 (p : l.adicCompletion E)
          (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) n₀ (D.ceilLogLifts p)))
    (𝓔 : EdgeCoordinates (Localization.AtPrime l.asIdeal) 𝒪 Q₀ H n₀ (D.ceilLogLifts p))
    (horig : ∀ q b, 𝓔.origin (q, b) = (X₀).splitEdgeOrigin D.sourceLevel c (h.conjPlace_ne hl) q
      (tHat q) (l.parahoricCosetsEquivCompletion (K := E) (twoBlockLabel (D.ceilLogLifts p)) b))
    (hblock : ∀ q b A B, (p : ℂ) ^ D.heckeScalingExponent p ι l *
      ((prodSchurRep (N := fun _ ↦ n₀) D.sourceWeightDiagram 0
        (fun τ ↦ GeneralLinearGroup.map
          (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ))
          ((X₀).splitEdgeRationalPart D.sourceLevel c hc (h.conjPlace_ne hl) q (tHat q)
            (l.parahoricCosetsEquivCompletion (K := E)
              (twoBlockLabel (D.ceilLogLifts p)) b)).val)).val A B) =
      ((𝓔.edgeHeckeBlock T (x * D.b) (q, b) (J A) (J B) : 𝒪) : ℂ)) :
    let f : (Q₀ → Exponent N n₀ (x * D.b) × H → 𝒪) →ₗ[𝒪] D.sourceForms :=
      (D.sourceFormOfIntegralValues ι hc).comp
        ((LinearEquiv.funCongrLeft 𝒪 𝒪 J).toLinearMap.compLeft _)
    (h.sourceScaledHeckeOperator ⟨l, hl⟩).restrictScalars 𝒪 ∘ₗ f =
      f ∘ₗ 𝓔.edgeHeckeOperator T (x * D.b) := by
  classical
  intro f
  let r := D.ceilLogLifts p; let Φ := P.hostCMType (22 * D.e)
  let eP := l.parahoricCosetsEquivCompletion (K := E) (n := Fin n₀) (twoBlockLabel r)
  let π : (l.adicCompletion E)ˣ := Units.mk0 (p : l.adicCompletion E)
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have htHat' (q) : tHat q = fun b' ↦ (proj E (Fin n₀) l (c q))⁻¹ *
      (GeneralLinearGroup.map (algebraMap _ _) (gHat b') * minusculeDiag π n₀ r) :=
    funext (htHat q)
  have hcoord (G : Q₀ → Exponent N n₀ (x * D.b) × H → 𝒪) (q' A') :
      ((f G).val.val (c q')).coords A' = ((G q' (J A') : 𝒪) : ℂ) :=
    Φ.coords_formOfIntegralValues_apply_rep D.sourceWeightDiagram 0 ι
      D.isUnitaryLevel_sourceLevel.isOpen hc (fun q'' ↦ D.mackeySubgroup_sourceLevel_eq_bot (c q''))
      (fun q'' A'' ↦ G q'' (J A'')) q' A'
  refine LinearMap.ext fun F ↦
    (X₀).algebraicModularFormsOfLevel_ext D.sourceWeightRep c hc fun q ↦ ?_
  apply WeylCoord.ext; funext A
  let := T.finite_residueField
  let := Fintype.ofFinite (ParahoricCosets (Localization.AtPrime l.asIdeal) n₀ r)
  let := Fintype.ofEquiv _ eP
  have hval := congrArg (fun g : coindV _ _ ↦ (g.val (c q)).coords A)
    (h.coe_sourceScaledHeckeOperator_apply ⟨l, hl⟩ (f F))
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, WeylCoord.coords_smul, smul_eq_mul] at hval ⊢
  rw [hval, (X₀).splitHeckeOperator_apply_rep_eq_finsum_parahoric D.sourceWeightRep D.sourceLevel
    c hc (h.conjPlace_ne hl) (irreducible_natCast_adicCompletionIntegers h hl)
    (show algebraMap (l.adicCompletionIntegers E) (l.adicCompletion E) p = π by simp [π])
    gHat hgHat (hcl q) (h.sphericalSubgroup_le_sourceLevel hl) (f F).property,
    finsum_eq_sum_of_fintype, ← eP.sum_comp, ← htHat' q,
    show (∑ b, (X₀).coefficientRep D.sourceWeightRep _ _).coords A =
      ∑ b, ((X₀).coefficientRep D.sourceWeightRep _ _).coords A from by
        simpa only [WeylCoord.toCoords_apply, Finset.sum_apply] using congrFun
          (map_sum (WeylCoord.toCoords (fun _ ↦ n₀) D.sourceWeightDiagram) _ Finset.univ) A,
    Finset.mul_sum, hcoord, EdgeCoordinates.edgeHeckeOperator_apply, finsum_eq_sum_of_fintype,
    Finset.sum_apply, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Φ.coords_coefficientRep_schurWeightRep_standard D.sourceWeightDiagram 0, Matrix.mulVec,
    dotProduct, Finset.mul_sum, Matrix.mulVec, dotProduct, AddSubmonoidClass.coe_finsetSum,
    ← J.sum_comp]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [← horig q b, hcoord, ← mul_assoc, Subring.coe_mul, hblock q b A B]

omit [IsUltrametricDist F] in
private theorem splitEdgeOrigin_prodMk_inverseTranspose_injective (h : D.IsMarked p ι Λ)
    {l : HeightOneSpectrum (𝓞 E)} (hl : l ∈ Λ) (c : Q₀ → finiteAdelicUnitaryGroup E (Fin n₀))
    (hc : ∀ q, DoubleCoset.mk (X₀).finiteRationalPoints D.sourceLevel (c q) = q)
    (hcl : ∀ q, c q ∈ integralOn E (Fin n₀) {l})
    (gHat : ParahoricCosets (l.adicCompletionIntegers E) n₀ (D.ceilLogLifts p) →
      GL (Fin n₀) (l.adicCompletionIntegers E))
    (hgHat : ∀ b', (QuotientGroup.mk (gHat b') :
      ParahoricCosets (l.adicCompletionIntegers E) n₀ (D.ceilLogLifts p)) = b')
    (tHat : Q₀ → ParahoricCosets (l.adicCompletionIntegers E) n₀ (D.ceilLogLifts p) →
      GL (Fin n₀) (l.adicCompletion E))
    (htHat : ∀ q b', tHat q b' = (proj E (Fin n₀) l (c q))⁻¹ *
      (GeneralLinearGroup.map (algebraMap _ _) (gHat b') *
        minusculeDiag (Units.mk0 (p : l.adicCompletion E)
          (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) n₀ (D.ceilLogLifts p)))
    (hW : Q₀ × ParahoricCosets (Localization.AtPrime l.asIdeal) n₀ (D.ceilLogLifts p) →
      GL (Fin n₀) (Localization.AtPrime l.asIdeal))
    (hhW_hat : ∀ e, GeneralLinearGroup.map (l.localizationToCompletionIntegers (K := E)) (hW e) =
      (X₀).splitEdgeOriginChange D.sourceLevel c hc (h.conjPlace_ne hl) e.1 (tHat e.1)
        (l.parahoricCosetsEquivCompletion (K := E) (twoBlockLabel (D.ceilLogLifts p)) e.2)
        (hcl _) (sourceLevel_le_integralOn {l})) :
    Function.Injective fun e : Q₀ × ParahoricCosets (Localization.AtPrime l.asIdeal) n₀
        (D.ceilLogLifts p) ↦
      ((X₀).splitEdgeOrigin D.sourceLevel c (h.conjPlace_ne hl) e.1 (tHat e.1)
        (l.parahoricCosetsEquivCompletion (K := E) (twoBlockLabel (D.ceilLogLifts p)) e.2),
       (QuotientGroup.mk (GeneralLinearGroup.inverseTranspose (hW e)) :
         ParahoricCosets (Localization.AtPrime l.asIdeal) n₀ (D.ceilLogLifts p))) := by
  let r := D.ceilLogLifts p
  let eP := l.parahoricCosetsEquivCompletion (K := E) (n := Fin n₀) (twoBlockLabel r)
  let π : (l.adicCompletion E)ˣ := Units.mk0 (p : l.adicCompletion E)
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  let 𝓔Hat := (X₀).splitEdgeCoordinates D.sourceLevel c hc (h.conjPlace_ne hl) hcl
    (sourceLevel_le_integralOn {l}) (h.sphericalSubgroup_le_sourceLevel hl)
    (fun q ↦ D.mackeySubgroup_sourceLevel_eq_bot (c q))
    (irreducible_natCast_adicCompletionIntegers h hl)
    (show algebraMap (l.adicCompletionIntegers E) (l.adicCompletion E) p = π by simp [π])
    r gHat hgHat (fun _ ↦ (1 : GL Unit ℤ))
  have htHat' (q) : tHat q = fun b' ↦ (proj E (Fin n₀) l (c q))⁻¹ *
      (GeneralLinearGroup.map (algebraMap _ _) (gHat b') * minusculeDiag π n₀ r) :=
    funext (htHat q)
  have hcomp : (Prod.map id eP) ∘ (fun e ↦
        ((X₀).splitEdgeOrigin D.sourceLevel c (h.conjPlace_ne hl) e.1 (tHat e.1) (eP e.2),
         (QuotientGroup.mk (GeneralLinearGroup.inverseTranspose (hW e)) :
           ParahoricCosets (Localization.AtPrime l.asIdeal) n₀ r))) =
      (fun e' ↦ (𝓔Hat.origin e', QuotientGroup.mk
        (GeneralLinearGroup.inverseTranspose (𝓔Hat.originChange e')))) ∘ Prod.map id eP := by
    funext ⟨q, b⟩
    simp only [Function.comp_apply, Prod.map_apply, id_eq, eP,
      l.parahoricCosetsEquivCompletion_mk, GeneralLinearGroup.map_inverseTranspose, hhW_hat,
      𝓔Hat, FramedHermitianSpace.splitEdgeCoordinates_origin,
      FramedHermitianSpace.splitEdgeCoordinates_originChange, htHat', r]
  exact Function.Injective.of_comp (f := Prod.map id eP)
    (hcomp.symm ▸ 𝓔Hat.origin_prodMk_inverseTranspose_injective.comp
      (Function.Injective.prodMap Function.injective_id eP.injective))

omit [IsUltrametricDist F] in
private theorem exists_sourceLevel_rep_integral_over_prime :
    ∃ c : Q₀ → finiteAdelicUnitaryGroup E (Fin n₀),
      (∀ q, DoubleCoset.mk (X₀).finiteRationalPoints D.sourceLevel (c q) = q) ∧
      (∀ q, c q ∈ integralOn E (Fin n₀) {v : HeightOneSpectrum (𝓞 E) | (p : 𝓞 E) ∈ v.asIdeal}) ∧
      (∀ q, c q ∈ integralOn E (Fin n₀) (Set.range fun τ : InfinitePlace E ↦
        (ι.comp (ComplexEmbedding.conjugate
          ((P.hostCMType (22 * D.e)).embedding τ))).padicPrime p)) := by
  have hSp_fin : {v : HeightOneSpectrum (𝓞 E) | (p : 𝓞 E) ∈ v.asIdeal}.Finite :=
    (TauCeti.NumberField.heightOneSpectrumPrimesOverFinset (K := E) p).finite_toSet.subset
      fun v hv ↦ TauCeti.NumberField.mem_heightOneSpectrumPrimesOverFinset_iff.mpr hv
  obtain ⟨c, hc, hcp⟩ := (X₀).exists_rep_mem_integralOn D.sourceLevel hSp_fin
  refine ⟨c, hc, hcp, fun q ↦ integralOn_antitone ?_ (hcp q)⟩
  rintro _ ⟨τ, rfl⟩
  exact RingHom.natCast_p_mem_padicPrime _ p

private theorem range_sourceFormOfIntegralValues_comp_funCongrLeft
    [DecidableEq (InfinitePlace E)]
    [∀ τ : InfinitePlace E, DecidableEq (BoundedSSYT n₀ (D.sourceWeightDiagram τ))]
    {β : Type*}
    (J : (∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ)) ≃ β)
    (c : Q₀ → finiteAdelicUnitaryGroup E (Fin n₀))
    (hc : ∀ q, DoubleCoset.mk (X₀).finiteRationalPoints D.sourceLevel (c q) = q)
    (hc_ind : ∀ q, c q ∈ integralOn E (Fin n₀) (Set.range fun τ : InfinitePlace E ↦
      (ι.comp (ComplexEmbedding.conjugate
        ((P.hostCMType (22 * D.e)).embedding τ))).padicPrime p)) :
    ((D.sourceFormOfIntegralValues ι hc).comp
        ((LinearEquiv.funCongrLeft 𝒪 𝒪 J).toLinearMap.compLeft Q₀)).range =
      D.integralSourceForms p ι := by
  rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr, Submodule.map_top]
  · exact D.range_sourceFormOfIntegralValues p ι hc hc_ind
  · intro G; exact ⟨fun q p ↦ G q (J.symm p), funext fun q ↦ funext fun A ↦ by simp⟩

/-- **The scaled Hecke operator at a marked prime as an edge Hecke operator.**
Let `Λ` be a marked set at `(p, ι)`, `l ∈ Λ`, `Φ = P.hostCMType (22 * D.e)`, and `T` a Frobenius
cycle over `W = Localization.AtPrime l.asIdeal` and `𝒪 = ι.integralScalarSubring`, whose letters
`ZMod N` index via `t` the infinite places `Q` that are a-places inducing `l` or `l.conjPlace`, and
whose letter maps agree with `Φ.embedding (t s)` at even letters and its complex conjugate at odd
letters, restricted along `W → E`. Then there exist edge coordinates `𝓔` over `W` and `𝒪` for the
classes of `D.sourceLevel` with auxiliary tableau index `H` outside `Q`, and an `𝒪`-linear
presentation `f` of `D.integralSourceForms p ι` intertwining `Y_l` with
`𝓔.edgeHeckeOperator T (x * D.b)`. -/
theorem IsMarked.exists_edgeCoordinates_sourceScaledHeckeOperator_comp_eq (h : D.IsMarked p ι Λ)
    [DecidableEq (InfinitePlace E)]
    [∀ τ : InfinitePlace E, DecidableEq (BoundedSSYT n₀ (D.sourceWeightDiagram τ))]
    {l : HeightOneSpectrum (𝓞 E)} (hl : l ∈ Λ) {N : ℕ}
    (T : FrobeniusCycle (Localization.AtPrime l.asIdeal) 𝒪 N)
    {Q : InfinitePlace E → Prop} [DecidablePred Q]
    (hQ : ∀ τ : InfinitePlace E, Q τ ↔ P.hostPlaceEquiv (22 * D.e) τ ∈ D.aPlaces ∧
      (P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ) = l ∨
        P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ) = l.conjPlace))
    (t : ZMod N ≃ Subtype Q)
    (hι : ∀ (s : ZMod N) (y : Localization.AtPrime l.asIdeal),
      (T.ι s y : ℂ) = (if T.isEven s then (P.hostCMType (22 * D.e)).embedding (t s).val
        else ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding (t s).val))
          (algebraMap (Localization.AtPrime l.asIdeal) E y)) :
    let H := ∀ τ : {τ : InfinitePlace E // ¬Q τ}, BoundedSSYT n₀ (D.sourceWeightDiagram τ)
    ∃ (𝓔 : EdgeCoordinates (Localization.AtPrime l.asIdeal) 𝒪 Q₀ H n₀ (D.ceilLogLifts p))
      (f : (Q₀ → Exponent N n₀ (x * D.b) × H → 𝒪) →ₗ[𝒪] D.sourceForms),
      f.range = D.integralSourceForms p ι ∧
      (h.sourceScaledHeckeOperator ⟨l, hl⟩).restrictScalars 𝒪 ∘ₗ f =
        f ∘ₗ 𝓔.edgeHeckeOperator T (x * D.b) := by
  have := T.neZero; classical
  -- Step 1: derive `T.p = p` and the exponent identity, and choose integral class representatives.
  let r := D.ceilLogLifts p; let W := Localization.AtPrime l.asIdeal
  let π : (l.adicCompletion E)ˣ := Units.mk0 (p : l.adicCompletion E)
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  obtain ⟨c, hc, hcp, hc_ind⟩ :=
    exists_sourceLevel_rep_integral_over_prime (D := D) (p := p) (ι := ι)
  have hcl (q) : c q ∈ integralOn E (Fin n₀) {l} :=
    integralOn_antitone (Set.singleton_subset_iff.mpr (h.natCast_mem_asIdeal hl)) (hcp q)
  -- Step 2: lift parahoric coset reps and edge origin-change matrices from `𝒪_l` to `W`.
  let eP := l.parahoricCosetsEquivCompletion (K := E) (n := Fin n₀) (twoBlockLabel r)
  let gW : ParahoricCosets W n₀ r → GL (Fin n₀) W := Quotient.out
  let gHat (b') := GeneralLinearGroup.map (l.localizationToCompletionIntegers (K := E))
    (gW (eP.symm b'))
  have hgHat (b') : (QuotientGroup.mk (gHat b') :
      ParahoricCosets (l.adicCompletionIntegers E) n₀ r) = b' := by
    rw [← l.parahoricCosetsEquivCompletion_mk (K := E) (twoBlockLabel r),
      QuotientGroup.out_eq', eP.apply_symm_apply]
  let tHat (q) (b') := (proj E (Fin n₀) l (c q))⁻¹ *
    (GeneralLinearGroup.map (algebraMap _ _) (gHat b') * minusculeDiag π n₀ r)
  choose hW hhW_E hhW_hat using fun e : Q₀ × ParahoricCosets W n₀ r ↦
    exists_edgeLift_localization (p := p) (h.conjPlace_ne hl) c hc hcl e.1 (tHat e.1) (eP e.2)
      (gW e.2) (by dsimp only [tHat, gHat]; rw [eP.symm_apply_apply])
  choose μ hμ using fun e : Q₀ × ParahoricCosets W n₀ r ↦
    exists_offPlace_schur_gl hQ
      ((X₀).splitEdgeRationalPart D.sourceLevel c hc (h.conjPlace_ne hl) e.1 (tHat e.1) (eP e.2))
      fun v hpv hvl hvlc ↦ splitEdgeRationalPart_mem_integralGL_of_ne (h.conjPlace_ne hl) c hc hcp
        e.1 (tHat e.1) (eP e.2) hpv hvl hvlc
  -- Step 3: assemble edge coordinates `𝓔` and the integral presentation `f`.
  let 𝓔 : EdgeCoordinates W 𝒪 Q₀ _ n₀ r :=
    { origin := fun e ↦ (X₀).splitEdgeOrigin D.sourceLevel c (h.conjPlace_ne hl) e.1 (tHat e.1)
        (eP e.2)
      originChange := hW, targetChange := fun b ↦ (gW b)⁻¹
      mk_targetChange_inv := fun b ↦ by rw [inv_inv, QuotientGroup.out_eq']
      extra := μ
      origin_prodMk_inverseTranspose_injective :=
        splitEdgeOrigin_prodMk_inverseTranspose_injective h hl c hc hcl gHat hgHat
          tHat (fun _ _ ↦ rfl) hW hhW_hat }
  have ha (s : ZMod N) := ((hQ (t s).val).mp (t s).property).1
  exact ⟨𝓔, _, range_sourceFormOfIntegralValues_comp_funCongrLeft (sourceWeightEquiv t ha) c hc
    hc_ind, sourceScaledHeckeOperator_comp_eq_of_edgeBlock h hl T (sourceWeightEquiv t ha) c hc
      hcl gHat hgHat tHat (fun _ _ ↦ rfl) 𝓔 (fun _ _ ↦ rfl) fun q b A B ↦ by
        simpa only [EdgeCoordinates.edgeHeckeBlock_def, 𝓔] using
          edgeHeckeBlock_eq_prod_schurMatrix T (h.frobeniusCycle_p_eq hl T) t ha hι
            (heckeScalingExponent_eq_mul_card_isEven h hl T hQ t hι) _ (hW (q, b)) (gW b)
            (hhW_E (q, b)) (μ (q, b)) (hμ (q, b)) A B⟩

/-- **Integrality of the scaled Hecke operator.** Under a matching Frobenius cycle `T` for a
marked prime `l ∈ Λ`, the scaled Hecke operator `Y_l` preserves `D.integralSourceForms p ι`. -/
theorem IsMarked.sourceScaledHeckeOperator_mem_integralSourceForms (h : D.IsMarked p ι Λ)
    [DecidableEq (InfinitePlace E)]
    [∀ τ : InfinitePlace E, DecidableEq (BoundedSSYT n₀ (D.sourceWeightDiagram τ))]
    {l : HeightOneSpectrum (𝓞 E)} (hl : l ∈ Λ) {N : ℕ}
    (T : FrobeniusCycle (Localization.AtPrime l.asIdeal) 𝒪 N)
    {Q : InfinitePlace E → Prop}
    (hQ : ∀ τ : InfinitePlace E, Q τ ↔ P.hostPlaceEquiv (22 * D.e) τ ∈ D.aPlaces ∧
      (P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ) = l ∨
        P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ) = l.conjPlace))
    (t : ZMod N ≃ Subtype Q)
    (hι : ∀ (s : ZMod N) (y : Localization.AtPrime l.asIdeal),
      (T.ι s y : ℂ) = (if T.isEven s then (P.hostCMType (22 * D.e)).embedding (t s).val
        else ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding (t s).val))
          (algebraMap (Localization.AtPrime l.asIdeal) E y))
    {φ : D.sourceForms} (hφ : φ ∈ D.integralSourceForms p ι) :
    h.sourceScaledHeckeOperator ⟨l, hl⟩ φ ∈ D.integralSourceForms p ι := by
  classical
  obtain ⟨𝓔, f, hrange, hlift⟩ :=
    h.exists_edgeCoordinates_sourceScaledHeckeOperator_comp_eq hl T hQ t hι
  rw [← hrange] at hφ ⊢
  obtain ⟨F, rfl⟩ := hφ
  exact ⟨𝓔.edgeHeckeOperator T (x * D.b) F, (LinearMap.congr_fun hlift F).symm⟩

end EdgeHecke

end TauCeti.OneSidedBound.AdmissibleData
