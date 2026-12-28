/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Rect.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms.FreeLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.SplitHecke.Edge.Localization
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.SplitHecke.Level
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.OneRow
import TauCeti.Data.Fintype.BigOperators
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
import TauCeti.NumberTheory.NumberField.CMType.SchurMatrix
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Split Hecke operators as edge Hecke operators for a Frobenius cycle

Let `E` be a CM field with a CM type `Φ`, `j : ℂ → F` an embedding into an ultrametric normed
field over `ℚ_[p]` with valuation ring `𝒪 = {z | ‖j z‖ ≤ 1}`, and `v` a split finite place of `E`.
Given a Frobenius cycle `T` of length `N` from the localization `𝒪_{E,v}` to `𝒪`, suppose that
`t : ZMod N ≃ Subtype Q` indexes a set `Q` of infinite places of `E` at which the weight diagram
`μ` is a single row of length `a`, that `T.ι s` agrees with `Φ_{t s}` on `𝒪_{E,v}` for even `s`
and with `conj ∘ Φ_{t s}` for odd `s`, and that every place outside `Q` with nonempty diagram
induces a `p`-adic prime distinct from `v` and `conj v`. (The existence of `T` into `𝒪` already
forces `T.p = p` and `Irreducible (p : 𝒪_{E,v})`.)

Let `J` be a free open level containing `K_v` and integral at `v` and at the `p`-adic primes
induced by nonempty places outside `Q`, and let `c` be class representatives integral at `v` and
at those same remaining primes. This file proves that the scaled split Hecke operator
`p ^ (a * #{even letters}) • T_{v,r}` intertwines with the edge Hecke operator
`C.edgeHeckeOperator T a` (`TauCeti.FrobeniusCycle.EdgeCoordinates.edgeHeckeOperator`) on forms
with `𝒪`-integral coordinates at the chosen representatives — that is, on the image of
`TauCeti.CMType.formOfIntegralValues` via the coordinate splitting `oneRowCoordEquivExponentProd`
into `Exponent N n a × H`. Under the additional hypotheses of
`TauCeti.CMType.range_formOfIntegralValues` (that `J` and `c` are integral at the induced `p`-adic
primes of all infinite places of `E`), this image coincides with `integralFormsOfLevel`.

## Main results

* `TauCeti.FrobeniusCycle.smul_transpose_map_eq_letterMatrix`: at each letter `s`, the conjugate
  transpose `((conj ∘ φ) γ)ᵀ` of an edge rational part, scaled by `p` when `s` is even, equals
  `(T.letterMatrix s h * diag(p^{depth_r}) * T.letterMatrix s g⁻¹).map toC`.
* `TauCeti.FrobeniusCycle.blockLetterRep_eq_letterRep_mul_depth`: the `a`-th block symmetric power
  `blockLetterRep a` of the family `s ↦ (if T.isEven s then p else 1) • ((conj ∘ φ s) γ)ᵀ` equals
  `(T.letterRep a h * diag(p^{depth}) * T.letterRep a g⁻¹).map toC`.
* `TauCeti.CMType.exists_edgeCoordinates_scaled_splitHeckeOperator_eq`: under the integrality and
  prime-separation hypotheses on `J` and `c`, the scaled split Hecke operator
  `p ^ (a * #{even letters}) • T_{v,r}` on `formOfIntegralValues` intertwines with
  `C.edgeHeckeOperator T a`.

## Provenance

Adapted from `New/UpperBound/Divisibility/HeckeEdges.lean`
(`New.Columns.smul_transpose_map_eq_letterMatrix`,
`New.Columns.kroneckerPi_symPowMatrix_eq_letterRep`, and the intertwining step `h_lift` of
`New.Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle`) in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum HeckeRing.GLn IsLocalRing Matrix
  NumberField Representation TauCeti.DualWeylModule TauCeti.FrobeniusCycle
  TauCeti.GeneralLinear TauCeti.finiteAdelicUnitaryGroup
open scoped Kronecker

namespace TauCeti

/-! ### Letter matrices and symmetric powers of an edge rational part -/

namespace FrobeniusCycle

section EdgeAction

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {R : Type*} [CommRing R]
  {v : HeightOneSpectrum (𝓞 E)} {N n r : ℕ}

private lemma map_depthDiag_eq {W : Type*} [CommRing W] [IsLocalRing W]
    (T : FrobeniusCycle W R N) (s : ZMod N) :
    (fun i : Fin n ↦ T.ι s ((T.p : W) ^ (if T.IsDeep r (i, s) then 1 else 0))) =
      fun i : Fin n ↦ (T.p : R) ^ (if T.IsDeep r (i, s) then 1 else 0) :=
  funext fun _ ↦ by rw [map_pow, map_natCast]

private lemma diagonal_depthDiag_eq_minusculeDiagLift {W : Type*} [CommRing W] [IsLocalRing W]
    (T : FrobeniusCycle W R N) {s : ZMod N} (hs : T.isEven s = false) :
    diagonal (fun i : Fin n ↦ (T.p : W) ^ (if T.IsDeep r (i, s) then 1 else 0)) =
      minusculeDiagLift (T.p : W) n r := by
  rw [minusculeDiagLift_def]
  congr 1; funext i
  by_cases hi : (i : ℕ) < r <;> simp [isDeep_iff, hs, hi]

private lemma diagonal_depthDiag_eq_minusculeDiagLiftCompl {W : Type*} [CommRing W] [IsLocalRing W]
    (T : FrobeniusCycle W R N) {s : ZMod N} (hs : T.isEven s = true) :
    diagonal (fun i : Fin n ↦ (T.p : W) ^ (if T.IsDeep r (i, s) then 1 else 0)) =
      minusculeDiagLiftCompl (T.p : W) n r := by
  rw [minusculeDiagLiftCompl_def]
  congr 1; funext i
  by_cases hi : (i : ℕ) < r
  · simp [isDeep_iff, hs, hi, not_le.mpr hi]
  · simp [isDeep_iff, hs, hi, not_lt.mp hi]

private lemma smul_transpose_map_eq_letterMatrix_of_not_isEven
    (T : FrobeniusCycle (Localization.AtPrime v.asIdeal) R N) (toC : R →+* ℂ)
    {s : ZMod N} (hs : T.isEven s = false) (φ : E →+* ℂ)
    (hι : ∀ y : Localization.AtPrime v.asIdeal,
      toC (T.ι s y) = (if T.isEven s then φ else ComplexEmbedding.conjugate φ)
        (algebraMap (Localization.AtPrime v.asIdeal) E y))
    {γ : unitaryGroupOf (FramedHermitianSpace.standard E (Fin n)).gram}
    {h g : GL (Fin n) (Localization.AtPrime v.asIdeal)}
    (hγ : GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) h =
      γ.val⁻¹ *
        GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) g *
        minusculeDiag (Units.mk0 (T.p : E) (Nat.cast_ne_zero.mpr T.prime.ne_zero)) n r) :
    (γ.val.val.map (ComplexEmbedding.conjugate φ))ᵀ =
      (T.letterMatrix s h *
        diagonal (fun i : Fin n ↦ (T.p : R) ^ (if T.IsDeep r (i, s) then 1 else 0)) *
        T.letterMatrix s g⁻¹).map toC := by
  let W := Localization.AtPrime v.asIdeal
  let πE : Eˣ := Units.mk0 (T.p : E) (Nat.cast_ne_zero.mpr T.prime.ne_zero)
  have hπE : algebraMap W E (T.p : W) = πE := by simp [πE]
  let d : Fin n → W := fun i ↦ (T.p : W) ^ (if T.IsDeep r (i, s) then 1 else 0)
  have hγ_eq : γ.val.val =
      ((g : Matrix (Fin n) (Fin n) W) * diagonal d * (↑h⁻¹ : Matrix (Fin n) (Fin n) W)).map
        (algebraMap W E) := by
    rw [T.diagonal_depthDiag_eq_minusculeDiagLift hs]
    exact (HeckeRing.GLn.map_mul_minusculeDiagLift_mul_inv_eq hπE hγ).symm
  rw [← T.map_depthDiag_eq s, T.letterMatrix_mul_diagonal_mul_letterMatrix_of_not_isEven hs d h g⁻¹,
    inv_inv, Matrix.transpose_map, Matrix.map_map, hγ_eq, Matrix.map_map]
  congr 1; ext i k; simpa [hs] using (hι _).symm

private lemma smul_transpose_map_eq_letterMatrix_of_isEven
    (T : FrobeniusCycle (Localization.AtPrime v.asIdeal) R N) (toC : R →+* ℂ)
    {s : ZMod N} (hs : T.isEven s = true) (φ : E →+* ℂ)
    (hι : ∀ y : Localization.AtPrime v.asIdeal,
      toC (T.ι s y) = (if T.isEven s then φ else ComplexEmbedding.conjugate φ)
        (algebraMap (Localization.AtPrime v.asIdeal) E y))
    {γ : unitaryGroupOf (FramedHermitianSpace.standard E (Fin n)).gram}
    {h g : GL (Fin n) (Localization.AtPrime v.asIdeal)}
    (hγ : GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) h =
      γ.val⁻¹ *
        GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) g *
        minusculeDiag (Units.mk0 (T.p : E) (Nat.cast_ne_zero.mpr T.prime.ne_zero)) n r) :
    (T.p : ℂ) • (γ.val.val.map (ComplexEmbedding.conjugate φ))ᵀ =
      (T.letterMatrix s h *
        diagonal (fun i : Fin n ↦ (T.p : R) ^ (if T.IsDeep r (i, s) then 1 else 0)) *
        T.letterMatrix s g⁻¹).map toC := by
  let W := Localization.AtPrime v.asIdeal
  let πE : Eˣ := Units.mk0 (T.p : E) (Nat.cast_ne_zero.mpr T.prime.ne_zero)
  have hπE : algebraMap W E (T.p : W) = πE := by simp [πE]
  let d : Fin n → W := fun i ↦ (T.p : W) ^ (if T.IsDeep r (i, s) then 1 else 0)
  have hγ_inv : (T.p : E) • γ.val⁻¹.val =
      ((h : Matrix (Fin n) (Fin n) W) * diagonal d * (↑g⁻¹ : Matrix (Fin n) (Fin n) W)).map
        (algebraMap W E) := by
    rw [T.diagonal_depthDiag_eq_minusculeDiagLiftCompl hs]
    exact (HeckeRing.GLn.map_mul_minusculeDiagLiftCompl_mul_inv_eq_smul_inv hπE hγ).symm
  have hunitary : γ.val⁻¹.val = γ.val.valᴴ := by
    simpa [FramedHermitianSpace.gram_standard, Matrix.star_eq_conjTranspose] using
      Matrix.mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf γ.property
  have hconj : (γ.val.val.map (ComplexEmbedding.conjugate φ))ᵀ = γ.val⁻¹.val.map φ := by
    ext i k
    rw [Matrix.transpose_apply, Matrix.map_apply, Matrix.map_apply, hunitary,
      Matrix.conjTranspose_apply, ComplexEmbedding.conjugate_coe_eq,
      IsCMField.complexEmbedding_star, RCLike.star_def]
  rw [← T.map_depthDiag_eq s, T.letterMatrix_mul_diagonal_mul_letterMatrix_of_isEven hs d h g⁻¹,
    Matrix.map_map]
  have hsmul : (T.p : ℂ) • γ.val⁻¹.val.map φ = ((T.p : E) • γ.val⁻¹.val).map φ := by
    ext i k; simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_natCast]
  rw [hconj, hsmul, hγ_inv, Matrix.map_map]
  ext i k; simpa [hs] using (hι _).symm

/-- **Letter-matrix identity for an edge rational part.** Let `γ` be a rational unitary matrix of
the standard definite space over `E` with `h = γ⁻¹ · g · diag(p 1_r, 1_{n-r})` over `E`, where
`h, g ∈ GL_n(𝒪_{E,v})`. For a Frobenius cycle `T` on `𝒪_{E,v}` whose letter map `T.ι s` agrees via
`toC : R →+* ℂ` with `φ` (if `s` is even) or `conj ∘ φ` (if `s` is odd), scaling `((conj ∘ φ) γ)ᵀ`
by `p` at even letters yields
`(T.letterMatrix s h * diag(p^{depth_r}) * T.letterMatrix s g⁻¹).map toC`. -/
theorem smul_transpose_map_eq_letterMatrix
    (T : FrobeniusCycle (Localization.AtPrime v.asIdeal) R N) (toC : R →+* ℂ)
    (s : ZMod N) (φ : E →+* ℂ)
    (hι : ∀ y : Localization.AtPrime v.asIdeal,
      toC (T.ι s y) = (if T.isEven s then φ else ComplexEmbedding.conjugate φ)
        (algebraMap (Localization.AtPrime v.asIdeal) E y))
    {γ : unitaryGroupOf (FramedHermitianSpace.standard E (Fin n)).gram}
    {h g : GL (Fin n) (Localization.AtPrime v.asIdeal)}
    (hγ : GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) h =
      γ.val⁻¹ *
        GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) g *
        minusculeDiag (Units.mk0 (T.p : E) (Nat.cast_ne_zero.mpr T.prime.ne_zero)) n r) :
    (if T.isEven s then (T.p : ℂ) else 1) •
        (γ.val.val.map (ComplexEmbedding.conjugate φ))ᵀ =
      (T.letterMatrix s h *
        diagonal (fun i : Fin n ↦ (T.p : R) ^ (if T.IsDeep r (i, s) then 1 else 0)) *
        T.letterMatrix s g⁻¹).map toC := by
  cases hs : T.isEven s
  · simpa [hs] using T.smul_transpose_map_eq_letterMatrix_of_not_isEven toC hs φ hι hγ
  · simpa [hs] using T.smul_transpose_map_eq_letterMatrix_of_isEven toC hs φ hι hγ

/-- **`blockLetterRep` of the scaled edge rational part equals
`(T.letterRep a h * diag(p^{depth}) * T.letterRep a g⁻¹).map toC`.** Applying `blockLetterRep a`
to the family `s ↦ (if T.isEven s then p else 1) • ((conj ∘ φ s) γ)ᵀ` yields the `a`-th symmetric
power factorization of the edge action across all letters. -/
theorem blockLetterRep_eq_letterRep_mul_depth
    (T : FrobeniusCycle (Localization.AtPrime v.asIdeal) R N) (toC : R →+* ℂ)
    (a : ℕ) (φ : ZMod N → E →+* ℂ)
    (hι : ∀ (s : ZMod N) (y : Localization.AtPrime v.asIdeal),
      toC (T.ι s y) = (if T.isEven s then φ s else ComplexEmbedding.conjugate (φ s))
        (algebraMap (Localization.AtPrime v.asIdeal) E y))
    {γ : unitaryGroupOf (FramedHermitianSpace.standard E (Fin n)).gram}
    {h g : GL (Fin n) (Localization.AtPrime v.asIdeal)}
    (hγ : GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) h =
      γ.val⁻¹ *
        GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) g *
        minusculeDiag (Units.mk0 (T.p : E) (Nat.cast_ne_zero.mpr T.prime.ne_zero)) n r) :
    letI := T.neZero
    blockLetterRep a (fun s : ZMod N ↦
        (if T.isEven s then (T.p : ℂ) else 1) •
          (γ.val.val.map (ComplexEmbedding.conjugate (φ s)))ᵀ) =
      (T.letterRep a h * diagonal (fun β : Exponent N n a ↦ (T.p : R) ^ T.depth r β.val) *
        T.letterRep a g⁻¹).map toC := by
  let := T.neZero
  classical
  have hstep : (fun s : ZMod N ↦
      (if T.isEven s then (T.p : ℂ) else 1) •
        (γ.val.val.map (ComplexEmbedding.conjugate (φ s)))ᵀ) =
      fun s ↦ (T.letterMatrix s h *
        diagonal (fun i : Fin n ↦ (T.p : R) ^ (if T.IsDeep r (i, s) then 1 else 0)) *
        T.letterMatrix s g⁻¹).map toC :=
    funext fun s ↦ T.smul_transpose_map_eq_letterMatrix toC s (φ s) (hι s) hγ
  rw [hstep, ← blockLetterRep_map, blockLetterRep_mul, blockLetterRep_mul,
    blockLetterRep_letterMatrix, blockLetterRep_letterMatrix, T.blockLetterRep_diagonal_isDeep]

end EdgeAction

end FrobeniusCycle

/-! ### Integral remaining factor and the intertwining theorem -/

namespace CMType

section Intertwining

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n a r N : ℕ} (μ : InfinitePlace E → YoungDiagram)
  [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]
  {F : Type*} [NormedField F] [IsUltrametricDist F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
  (j : ℂ →+* F)

local notation "X" => FramedHermitianSpace.standard E (Fin n)
local notation "𝒪" => RingHom.integralScalarSubring j
local notation "vOf" => fun τ : InfinitePlace E ↦
  RingHom.padicPrime (RingHom.comp j (ComplexEmbedding.conjugate (Φ.embedding τ))) p

private lemma frobeniusCycle_p_eq_of_not_isUnit {W R : Type*} [CommRing W] [IsLocalRing W]
    [CommRing R] {p N : ℕ} [Fact p.Prime] (T : FrobeniusCycle W R N)
    (hp : ¬IsUnit (p : W)) : T.p = p := by
  have := T.neZero
  have := T.finite_residueField
  have hp0 : (p : ResidueField W) = 0 := by
    rw [← map_natCast (residue W)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_maximalIdeal _).mpr hp)
  have hord_dvd : addOrderOf (1 : ResidueField W) ∣ p :=
    addOrderOf_dvd_of_nsmul_eq_zero (by simpa using hp0)
  have hord_ne : addOrderOf (1 : ResidueField W) ≠ 1 := fun h ↦
    (one_ne_zero : (1 : ResidueField W) ≠ 0)
      (by simpa [h] using addOrderOf_nsmul_eq_zero (1 : ResidueField W))
  have hord : addOrderOf (1 : ResidueField W) = p :=
    ((Fact.out : p.Prime).eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne
  have hdvd_card : p ∣ T.p ^ (T.e * N) := by
    rw [pow_mul, ← T.card_residueField, ← hord]
    exact addOrderOf_dvd_natCard _
  have hdvd : p ∣ T.p := (Fact.out : p.Prime).dvd_of_dvd_pow hdvd_card
  exact ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) T.prime).mp hdvd).symm

omit [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)] in
private lemma not_isUnit_natCast_of_frobeniusCycle_integralScalarSubring
    {v : HeightOneSpectrum (𝓞 E)}
    (T : FrobeniusCycle (Localization.AtPrime v.asIdeal) 𝒪 N) :
    ¬IsUnit (p : Localization.AtPrime v.asIdeal) := fun hu ↦ by
  have hp_prime : p.Prime := Fact.out
  have hnorm_p : ‖j (p : ℂ)‖ = (p : ℝ)⁻¹ := by
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap, Padic.norm_p, norm_one,
      mul_one]
  have hnorm_p_lt : ‖j (p : ℂ)‖ < 1 := by
    rw [hnorm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp_prime.one_lt)
  have hu' : IsUnit (p : 𝒪) := by simpa only [map_natCast] using hu.map (T.ι 0)
  have h1 : ‖j (p : ℂ)‖ = 1 := by simpa using j.isUnit_integralScalarSubring_iff.mp hu'
  linarith

omit [IsCMField E] [DecidableEq (InfinitePlace E)] in
private lemma irreducible_of_frobeniusCycle_integralScalarSubring
    {v : HeightOneSpectrum (𝓞 E)}
    (T : FrobeniusCycle (Localization.AtPrime v.asIdeal) 𝒪 N) :
    Irreducible (p : Localization.AtPrime v.asIdeal) := by
  let W := Localization.AtPrime v.asIdeal
  have hp_prime : p.Prime := Fact.out
  have hnorm_p : ‖j (p : ℂ)‖ = (p : ℝ)⁻¹ := by
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap, Padic.norm_p, norm_one,
      mul_one]
  have hnorm_p_lt : ‖j (p : ℂ)‖ < 1 := by
    rw [hnorm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp_prime.one_lt)
  have hnorm_p_pos : 0 < ‖j (p : ℂ)‖ := by
    rw [hnorm_p]; exact inv_pos.mpr (by exact_mod_cast hp_prime.pos)
  have hp_not_unit := not_isUnit_natCast_of_frobeniusCycle_integralScalarSubring p j T
  have hTp : T.p = p := frobeniusCycle_p_eq_of_not_isUnit T hp_not_unit
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W
  have hp_ne : (p : W) ≠ 0 := fun h0 ↦ hp_prime.ne_zero (by
    simpa [map_natCast] using congrArg (algebraMap W E) h0)
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hp_ne hϖ
  have hnorm_eq (s : ZMod N) : ‖j ((T.ι s ϖ : 𝒪) : ℂ)‖ ^ k = ‖j (p : ℂ)‖ := by
    have hmap : j (p : ℂ) * j ((T.ι s (u : W) : 𝒪) : ℂ) = j ((T.ι s ϖ : 𝒪) : ℂ) ^ k := by
      simpa [map_mul, map_pow, map_natCast] using congrArg (fun x : W ↦ j ((T.ι s x : 𝒪) : ℂ)) hu
    have hu1 : ‖j ((T.ι s (u : W) : 𝒪) : ℂ)‖ = 1 :=
      j.isUnit_integralScalarSubring_iff.mp (u.isUnit.map (T.ι s))
    rw [← norm_pow, ← hmap, norm_mul, hu1, mul_one]
  have hk_ne : k ≠ 0 := fun h0 ↦ hp_not_unit
    (isUnit_of_mul_isUnit_left (by rw [hu, h0, pow_zero]; exact isUnit_one))
  have hnorm_01 : ‖j ((T.ι 1 ϖ : 𝒪) : ℂ)‖ = ‖j ((T.ι 0 ϖ : 𝒪) : ℂ)‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hk_ne).mp ((hnorm_eq 1).trans (hnorm_eq 0).symm)
  have hnorm_lt_one : ‖j ((T.ι 1 ϖ : 𝒪) : ℂ)‖ < 1 := by
    by_contra! hge; linarith [hnorm_eq 1 ▸ one_le_pow₀ hge]
  have hnorm_pos : 0 < ‖j ((T.ι 1 ϖ : 𝒪) : ℂ)‖ := by
    by_contra! hle
    have h0 : ‖j ((T.ι 1 ϖ : 𝒪) : ℂ)‖ = 0 := le_antisymm hle (norm_nonneg _)
    have : ‖j (p : ℂ)‖ = 0 := by rw [← hnorm_eq 1, h0, zero_pow hk_ne]
    linarith
  obtain ⟨c, hc⟩ := T.dvd_ι_add_one_sub_pow 0 ϖ
  have hdiff_le : ‖j ((T.ι 1 ϖ : 𝒪) : ℂ) - j ((T.ι 0 ϖ : 𝒪) : ℂ) ^ (T.p ^ T.e)‖ ≤ ‖j (p : ℂ)‖ := by
    have hhc : j ((T.ι 1 ϖ : 𝒪) : ℂ) - j ((T.ι 0 ϖ : 𝒪) : ℂ) ^ (T.p ^ T.e) =
        j (p : ℂ) * j (c : ℂ) := by
      simpa [hTp, map_sub, map_pow, map_mul, map_natCast] using congrArg (fun x : 𝒪 ↦ j (x : ℂ)) hc
    rw [hhc, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (RingHom.mem_integralScalarSubring.mp c.property)
  have hpow_lt : ‖j ((T.ι 0 ϖ : 𝒪) : ℂ) ^ (T.p ^ T.e)‖ < ‖j ((T.ι 1 ϖ : 𝒪) : ℂ)‖ := by
    rw [norm_pow, ← hnorm_01]
    exact pow_lt_self_of_lt_one₀ hnorm_pos hnorm_lt_one (by linarith [T.five_le_pow])
  have hle_diff : ‖j ((T.ι 1 ϖ : 𝒪) : ℂ)‖ ≤
      ‖j ((T.ι 1 ϖ : 𝒪) : ℂ) - j ((T.ι 0 ϖ : 𝒪) : ℂ) ^ (T.p ^ T.e)‖ := by
    have hmax := IsUltrametricDist.norm_add_le_max
      (j ((T.ι 1 ϖ : 𝒪) : ℂ) - j ((T.ι 0 ϖ : 𝒪) : ℂ) ^ (T.p ^ T.e))
      (j ((T.ι 0 ϖ : 𝒪) : ℂ) ^ (T.p ^ T.e))
    rw [sub_add_cancel] at hmax
    exact (le_max_iff.mp hmax).resolve_right (not_le.mpr hpow_lt)
  have hk_eq : k = 1 := by
    by_contra hne
    have hlt : ‖j (p : ℂ)‖ < ‖j ((T.ι 1 ϖ : 𝒪) : ℂ)‖ := by
      rw [← hnorm_eq 1]; exact pow_lt_self_of_lt_one₀ hnorm_pos hnorm_lt_one (by omega)
    linarith
  exact (Associated.symm ⟨u, by simpa [hk_eq] using hu⟩).irreducible hϖ

private lemma exists_extra_matrix_of_edge
    {v : HeightOneSpectrum (𝓞 E)} (hv : v.conjPlace ≠ v)
    {Q : InfinitePlace E → Prop} [DecidablePred Q]
    {J : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (hJ_rem : ∀ τ, ¬Q τ → μ τ ≠ ⊥ → J ≤ integralOn E (Fin n) {vOf τ})
    {c : DoubleCoset.Quotient ((X).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))) → finiteAdelicUnitaryGroup E (Fin n)}
    (hc : ∀ q, DoubleCoset.mk (X).finiteRationalPoints J (c q) = q)
    (hc_rem : ∀ τ, ¬Q τ → μ τ ≠ ⊥ → ∀ q, c q ∈ integralOn E (Fin n) {vOf τ})
    (hrem : ∀ τ, ¬Q τ → μ τ = ⊥ ∨ (vOf τ ≠ v ∧ vOf τ ≠ v.conjPlace))
    (πE : Eˣ) (g : ParahoricCosets (Localization.AtPrime v.asIdeal) n r →
      GL (Fin n) (Localization.AtPrime v.asIdeal))
    (e : DoubleCoset.Quotient ((X).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))) ×
      ParahoricCosets (Localization.AtPrime v.asIdeal) n r) :
    ∃ M : GL (∀ τ : {τ : InfinitePlace E // ¬Q τ}, BoundedSSYT n (μ τ)) 𝒪,
      prodSchurMatrix (fun τ : {τ : InfinitePlace E // ¬Q τ} ↦ μ τ.val)
          (fun τ ↦ (((X).splitEdgeRationalPart J c hc hv e.1
            (J.locEdgeCosetSystem c πE r g e.1) e.2 :
              unitaryGroupOf (X).gram).val.val).map
              (ComplexEmbedding.conjugate (Φ.embedding τ.val))) =
        (M : Matrix _ _ 𝒪).map (𝒪).subtype := by
  refine Φ.exists_prodSchurMatrix_eq_map_of_integral μ p j _ fun τ ↦ ?_
  rcases hrem τ.val τ.property with hbot | ⟨hvw, hvw'⟩
  · exact Or.inl hbot
  · by_cases hμτ : μ τ.val = ⊥
    · exact Or.inl hμτ
    · right
      have hrep := (X).rep_mul_ofSplitPlace_eq J c hc hv e.1
        (J.locEdgeCosetSystem c πE r g e.1) e.2
      have hproj := congrArg (proj E (Fin n) (vOf τ.val)) hrep
      simp only [map_mul, proj_ofSplitPlace_of_ne hv hvw hvw', mul_one] at hproj
      have hγ_proj : proj E (Fin n) (vOf τ.val) ((X).finiteRationalEmbedding
          ((X).splitEdgeRationalPart J c hc hv e.1
            (J.locEdgeCosetSystem c πE r g e.1) e.2)) =
          proj E (Fin n) (vOf τ.val) (c e.1) *
            (proj E (Fin n) (vOf τ.val) ((X).splitEdgeLevelPart J c hc hv e.1
              (J.locEdgeCosetSystem c πE r g e.1) e.2).val)⁻¹ *
            (proj E (Fin n) (vOf τ.val) (c ((X).splitEdgeOrigin J c hv e.1
              (J.locEdgeCosetSystem c πE r g e.1) e.2)))⁻¹ := by
        rw [hproj]; group
      rw [← FramedHermitianSpace.proj_finiteRationalEmbedding_standard, hγ_proj]
      exact mul_mem (mul_mem (mem_integralOn_iff.mp (hc_rem τ.val τ.property hμτ e.1) _ rfl)
        (inv_mem (mem_integralOn_iff.mp (hJ_rem τ.val τ.property hμτ
          ((X).splitEdgeLevelPart J c hc hv e.1 _ e.2).property) _ rfl)))
        (inv_mem (mem_integralOn_iff.mp (hc_rem τ.val τ.property hμτ _) _ rfl))

omit [NormedAlgebra ℚ_[p] F] in
private lemma scaled_prodSchurMatrix_eq_edgeHeckeBlock
    {v : HeightOneSpectrum (𝓞 E)} (hv : v.conjPlace ≠ v)
    (hϖ : Irreducible (p : Localization.AtPrime v.asIdeal))
    (T : FrobeniusCycle (Localization.AtPrime v.asIdeal) 𝒪 N)
    {Q : InfinitePlace E → Prop} [DecidablePred Q] (t : ZMod N ≃ Subtype Q)
    (hμ : ∀ s, μ (t s) = YoungDiagram.rect 1 a)
    (hι : ∀ (s : ZMod N) (y : Localization.AtPrime v.asIdeal),
      (T.ι s y : ℂ) = (if T.isEven s then Φ.embedding (t s)
        else ComplexEmbedding.conjugate (Φ.embedding (t s)))
        (algebraMap (Localization.AtPrime v.asIdeal) E y))
    {J : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (hJ_sph : sphericalSubgroup E (Fin n) v hv ≤ J) (hJv : J ≤ integralOn E (Fin n) {v})
    {c : DoubleCoset.Quotient ((X).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))) → finiteAdelicUnitaryGroup E (Fin n)}
    (hc : ∀ q, DoubleCoset.mk (X).finiteRationalPoints J (c q) = q)
    (hfree : ∀ q, mackeySubgroup (c q) J (X).finiteRationalPoints = ⊥)
    (hcv : ∀ q, c q ∈ integralOn E (Fin n) {v})
    (g : ParahoricCosets (Localization.AtPrime v.asIdeal) n r →
      GL (Fin n) (Localization.AtPrime v.asIdeal))
    (hg : ∀ b, QuotientGroup.mk (g b) = b)
    (extra : DoubleCoset.Quotient ((X).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))) ×
        ParahoricCosets (Localization.AtPrime v.asIdeal) n r →
      GL (∀ τ : {τ : InfinitePlace E // ¬Q τ}, BoundedSSYT n (μ τ)) 𝒪)
    (hextra : ∀ e,
      prodSchurMatrix (fun τ : {τ : InfinitePlace E // ¬Q τ} ↦ μ τ.val)
          (fun τ ↦ (((X).splitEdgeRationalPart J c hc hv e.1
            (J.locEdgeCosetSystem c
              (Units.mk0 (p : E) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) r g e.1)
            e.2 : unitaryGroupOf (X).gram).val.val).map
              (ComplexEmbedding.conjugate (Φ.embedding τ.val))) =
        (extra e : Matrix _ _ 𝒪).map (𝒪).subtype)
    (x : DoubleCoset.Quotient ((X).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))))
    (b : ParahoricCosets (Localization.AtPrime v.asIdeal) n r)
    (A B : ∀ τ : InfinitePlace E, BoundedSSYT n (μ τ)) :
    letI := T.neZero
    let πE : Eˣ := Units.mk0 (p : E) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    let C := J.splitEdgeCoordinatesLoc c hc hv hcv hJv hJ_sph hfree πE hϖ (by simp [πE]) r g hg
      extra
    ((p : ℂ) ^ (a * Fintype.card {s : ZMod N // T.isEven s = true})) *
      prodSchurMatrix μ (fun τ ↦ (((X).splitEdgeRationalPart J c hc hv x
        (J.locEdgeCosetSystem c πE r g x) b :
          unitaryGroupOf (X).gram).val.val).map
          (ComplexEmbedding.conjugate (Φ.embedding τ))) A B =
    ((C.edgeHeckeBlock T a (x, b) (oneRowCoordEquivExponentProd (n := n) t μ hμ A)
      (oneRowCoordEquivExponentProd (n := n) t μ hμ B) : 𝒪) : ℂ) := by
  let := T.neZero
  intro πE C
  have hTp : T.p = p := frobeniusCycle_p_eq_of_not_isUnit T hϖ.not_isUnit
  have hpow_eq : ((p : ℂ) ^ (a * Fintype.card {s : ZMod N // T.isEven s = true})) =
      (∏ s : ZMod N, if T.isEven s then (p : ℂ) else 1) ^ a := by
    rw [Fintype.prod_ite_eq_pow_card (f := fun _ ↦ (p : ℂ)) (fun _ _ ↦ rfl), ← pow_mul, mul_comm]
  rw [hpow_eq, prodSchurMatrix_eq_mul_blockLetterRep t μ hμ, hextra (x, b)]
  have hγ : GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E)
      (C.originChange (x, b)) =
      (((X).splitEdgeRationalPart J c hc hv x (J.locEdgeCosetSystem c πE r g x) b :
          unitaryGroupOf (X).gram).val)⁻¹ *
        GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) (g b) *
        minusculeDiag (Units.mk0 (T.p : E) (Nat.cast_ne_zero.mpr T.prime.ne_zero)) n r := by
    simpa [hTp, πE] using J.map_splitEdgeCoordinatesLoc_originChange c hc hv hcv hJv hJ_sph hfree
      πE hϖ (by simp [πE]) r g hg extra (x, b)
  have hblk := T.blockLetterRep_eq_letterRep_mul_depth (𝒪).subtype a
    (fun s ↦ Φ.embedding (t s)) hι hγ
  rw [← hTp, hblk, C.edgeHeckeBlock_def, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
  have htc : C.targetChange b = (g b)⁻¹ :=
    J.splitEdgeCoordinatesLoc_targetChange c hc hv hcv hJv hJ_sph hfree πE hϖ (by simp [πE]) r g
      hg extra b
  have hex : C.extra = extra :=
    J.splitEdgeCoordinatesLoc_extra c hc hv hcv hJv hJ_sph hfree πE hϖ (by simp [πE]) r g hg extra
  simp only [htc, hex, Matrix.map_apply, Subring.coe_subtype, Subring.coe_mul]
  rw [mul_comm]

private lemma coords_smul_splitHeckeOperator_apply_rep
    {v : HeightOneSpectrum (𝓞 E)} (hv : v.conjPlace ≠ v)
    (hϖ : Irreducible (p : Localization.AtPrime v.asIdeal))
    {J : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (hJ_sph : sphericalSubgroup E (Fin n) v hv ≤ J)
    {c : DoubleCoset.Quotient ((X).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))) → finiteAdelicUnitaryGroup E (Fin n)}
    (hc : ∀ q, DoubleCoset.mk (X).finiteRationalPoints J (c q) = q)
    (g : ParahoricCosets (Localization.AtPrime v.asIdeal) n r →
      GL (Fin n) (Localization.AtPrime v.asIdeal))
    (hg : ∀ b, QuotientGroup.mk (g b) = b)
    (s : ℂ) {F : (X).algebraicModularFormsOfLevel (Φ.schurWeightRep n μ 0) J 1}
    (x : DoubleCoset.Quotient ((X).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))))
    (hcvx : c x ∈ integralOn E (Fin n) {v})
    (A : ∀ τ : InfinitePlace E, BoundedSSYT n (μ τ)) :
    let πE : Eˣ := Units.mk0 (p : E) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    let _ := v.finite_residueField
    let _ := Fintype.ofFinite (ParahoricCosets (Localization.AtPrime v.asIdeal) n r)
    ((s • (coind (X).finiteRationalEmbedding
      ((X).coefficientRep (Φ.schurWeightRep n μ 0))).splitHeckeOperator v hv r F.val).val
        (c x)).coords A =
      ∑ b : ParahoricCosets (Localization.AtPrime v.asIdeal) n r,
        s * ((X).coefficientRep (Φ.schurWeightRep n μ 0)
          ((X).splitEdgeRationalPart J c hc hv x (J.locEdgeCosetSystem c πE r g x) b)
          (F.val.val (c ((X).splitEdgeOrigin J c hv x (J.locEdgeCosetSystem c πE r g x) b)))).coords
            A := by
  intro πE _ _
  rw [Submodule.coe_smul, Pi.smul_apply,
    J.splitHeckeOperator_apply_rep_eq_sum_locEdge c hc hv hJ_sph πE hϖ (by simp [πE]) r g hg
      (Φ.schurWeightRep n μ 0) hcvx,
    WeylCoord.coords_smul, Pi.smul_apply, smul_eq_mul, ← WeylCoord.toCoords_apply, map_sum,
    Finset.sum_apply, Finset.mul_sum]
  simp only [WeylCoord.toCoords_apply]

/-- **The scaled split Hecke operator as an edge Hecke operator.** Given a Frobenius cycle `T` on
`Localization.AtPrime v.asIdeal` with target `𝒪` matching the places in `Q` (where `μ` is a single
row of length `a`), a free open level `J` containing `K_v` and integral at `v` and at the `p`-adic
primes induced by nonempty places outside `Q`, and class representatives `c` integral at `v` and at
those same remaining primes — with each such remaining prime distinct from `v` and `v.conjPlace` —
there exist edge coordinates `C` over `Localization.AtPrime v.asIdeal` such that
`p ^ (a * #{even letters}) • T_{v,r}` intertwines with `C.edgeHeckeOperator T a` through
`formOfIntegralValues` and the coordinate splitting `oneRowCoordEquivExponentProd`. -/
theorem exists_edgeCoordinates_scaled_splitHeckeOperator_eq
    {v : HeightOneSpectrum (𝓞 E)} (hv : v.conjPlace ≠ v)
    (T : FrobeniusCycle (Localization.AtPrime v.asIdeal) 𝒪 N)
    {Q : InfinitePlace E → Prop} [DecidablePred Q] (t : ZMod N ≃ Subtype Q)
    (hμ : ∀ s, μ (t s) = YoungDiagram.rect 1 a)
    (hι : ∀ (s : ZMod N) (y : Localization.AtPrime v.asIdeal),
      (T.ι s y : ℂ) = (if T.isEven s then Φ.embedding (t s)
        else ComplexEmbedding.conjugate (Φ.embedding (t s)))
        (algebraMap (Localization.AtPrime v.asIdeal) E y))
    {J : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (hJ_open : IsOpen (J : Set (finiteAdelicUnitaryGroup E (Fin n))))
    (hJ_sph : sphericalSubgroup E (Fin n) v hv ≤ J)
    (hJv : J ≤ integralOn E (Fin n) {v})
    (hJ_rem : ∀ τ, ¬Q τ → μ τ ≠ ⊥ → J ≤ integralOn E (Fin n) {vOf τ})
    {c : DoubleCoset.Quotient ((X).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))) → finiteAdelicUnitaryGroup E (Fin n)}
    (hc : ∀ q, DoubleCoset.mk (X).finiteRationalPoints J (c q) = q)
    (hfree : ∀ q, mackeySubgroup (c q) J (X).finiteRationalPoints = ⊥)
    (hcv : ∀ q, c q ∈ integralOn E (Fin n) {v})
    (hc_rem : ∀ τ, ¬Q τ → μ τ ≠ ⊥ → ∀ q, c q ∈ integralOn E (Fin n) {vOf τ})
    (hrem : ∀ τ, ¬Q τ → μ τ = ⊥ ∨ (vOf τ ≠ v ∧ vOf τ ≠ v.conjPlace)) :
    letI := T.neZero
    let H := ∀ τ : {τ : InfinitePlace E // ¬Q τ}, BoundedSSYT n (μ τ)
    let J_eq := oneRowCoordEquivExponentProd (n := n) t μ hμ
    let f : (DoubleCoset.Quotient ((X).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E (Fin n)))
        (J : Set (finiteAdelicUnitaryGroup E (Fin n))) → Exponent N n a × H → 𝒪) →ₗ[𝒪]
        (X).algebraicModularFormsOfLevel (Φ.schurWeightRep n μ 0) J 1 :=
      (Φ.formOfIntegralValues μ 0 j hJ_open hc hfree) ∘ₗ
        ((LinearEquiv.funCongrLeft 𝒪 𝒪 J_eq).toLinearMap.compLeft _)
    ∃ C : EdgeCoordinates (Localization.AtPrime v.asIdeal) 𝒪
        (DoubleCoset.Quotient ((X).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
          (J : Set (finiteAdelicUnitaryGroup E (Fin n)))) H n r,
      ∀ F, ((p : ℂ) ^ (a * Fintype.card {s : ZMod N // T.isEven s = true})) •
          ((coind (X).finiteRationalEmbedding
            ((X).coefficientRep (Φ.schurWeightRep n μ 0))).splitHeckeOperator v hv r (f F).val) =
        (f (C.edgeHeckeOperator T a F)).val := by
  let := T.neZero
  intro H J_eq f
  have hϖ := irreducible_of_frobeniusCycle_integralScalarSubring p j T
  let W := Localization.AtPrime v.asIdeal
  let πE : Eˣ := Units.mk0 (p : E) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  let g : ParahoricCosets W n r → GL (Fin n) W := fun b ↦ b.out
  have hg : ∀ b, QuotientGroup.mk (g b) = b := fun b ↦ QuotientGroup.out_eq' b
  choose extra hextra using Φ.exists_extra_matrix_of_edge μ p j hv hJ_rem hc hc_rem hrem πE g
  let C := J.splitEdgeCoordinatesLoc c hc hv hcv hJv hJ_sph hfree πE hϖ (by simp [πE]) r g hg extra
  refine ⟨C, fun F ↦ ?_⟩
  classical
  have hJv' : J ≤ integralOn E (Fin n) {v, v.conjPlace} := by
    rw [integralOn_pair_eq_comap_proj]; exact fun u hu ↦ mem_integralOn_iff.mp (hJv hu) v rfl
  have hmem_lhs := Submodule.smul_mem
    ((X).algebraicModularFormsOfLevel (Φ.schurWeightRep n μ 0) J 1)
    ((p : ℂ) ^ (a * Fintype.card {s : ZMod N // T.isEven s = true}))
    (FramedHermitianSpace.splitHeckeOperator_apply_mem_algebraicModularFormsOfLevel
      hv hJ_sph (fun _ _ ↦ rfl) hJv' (f F).property r)
  have : Finite (ResidueField W) := v.finite_residueField
  let _ := Fintype.ofFinite (ParahoricCosets W n r)
  suffices hsub : (⟨_, hmem_lhs⟩ : (X).algebraicModularFormsOfLevel (Φ.schurWeightRep n μ 0) J 1) =
      f (C.edgeHeckeOperator T a F) from congrArg Subtype.val hsub
  refine (X).algebraicModularFormsOfLevel_ext _ c hc fun x ↦ WeylCoord.ext <| funext fun A ↦ ?_
  have hlhs := Φ.coords_smul_splitHeckeOperator_apply_rep μ p hv hϖ hJ_sph hc g hg
    ((p : ℂ) ^ (a * Fintype.card {s : ZMod N // T.isEven s = true})) (F := f F) x (hcv x) A
  have hrhs : ((f (C.edgeHeckeOperator T a F)).val.val (c x)).coords A =
      ∑ b : ParahoricCosets W n r,
        ((C.edgeHeckeBlock T a (x, b) *ᵥ F (C.origin (x, b))) (J_eq A) : ℂ) := by
    rw [show ((f (C.edgeHeckeOperator T a F)).val.val (c x)).coords A =
      ((C.edgeHeckeOperator T a F x (J_eq A) : 𝒪) : ℂ) by simp [f],
      C.edgeHeckeOperator_apply, finsum_eq_sum_of_fintype, Finset.sum_apply,
      ← Subring.coe_subtype, map_sum]
  dsimp only
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Φ.coords_coefficientRep_schurWeightRep_standard μ 0, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Matrix.mulVec, dotProduct, ← Subring.coe_subtype, map_sum]
  refine Fintype.sum_equiv J_eq _ _ fun B ↦ ?_
  simp only [coe_prodSchurRep_apply, Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one,
    one_smul, GeneralLinearGroup.val_map_apply, Subring.coe_subtype]
  rw [← mul_assoc, Φ.scaled_prodSchurMatrix_eq_edgeHeckeBlock μ p j hv hϖ T t hμ hι hJ_sph
    hJv hc hfree hcv g hg extra hextra x b A B, Subring.coe_mul]
  have horig : C.origin (x, b) =
      (X).splitEdgeOrigin J c hv x (J.locEdgeCosetSystem c πE r g x) b :=
    J.splitEdgeCoordinatesLoc_origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ (x, b)
  congr 1; simp [f, horig, πE]

end Intertwining

end CMType

end TauCeti
