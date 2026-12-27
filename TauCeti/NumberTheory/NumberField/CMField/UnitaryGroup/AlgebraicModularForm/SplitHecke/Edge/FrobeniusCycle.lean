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
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Edge.Localization

/-!
# Split Hecke operators as edge Hecke operators for a Frobenius cycle

Let `E` be a CM field with a CM type `Φ`, `j : ℂ → F` an embedding into an ultrametric normed
field over `ℚ_[p]` with valuation ring `𝒪 = {z | ‖j z‖ ≤ 1}`, and `v` a split finite place of `E`
at which `p` is a uniformizer. Given a Frobenius cycle `T` of length `N` from the localization
`𝒪_{E,v}` to `𝒪` whose prime is `p`, suppose that `t : ZMod N ≃ Subtype Q` indexes a set `Q` of
infinite places of `E` at which the weight diagram `μ` is a single row of length `a`, that `T.ι s`
agrees with `Φ_{t s}` on `𝒪_{E,v}` for even `s` and with `conj ∘ Φ_{t s}` for odd `s`, and that
every place outside `Q` with nonempty diagram induces a `p`-adic prime distinct from `v` and
`conj v`.

Let `J` be a free open level containing `K_v` and integral at `v` and at the `p`-adic primes
induced by nonempty places outside `Q`, and let `c` be class representatives integral at `v` and
at those same remaining primes. This file identifies the scaled split Hecke operator
`p ^ (a * #{even letters}) • T_{v,r}` on integral algebraic modular forms of weight `(μ, 0)` at
level `J` with the edge Hecke operator `C.edgeHeckeOperator T a`
(`TauCeti.FrobeniusCycle.EdgeCoordinates.edgeHeckeOperator`) through
`TauCeti.CMType.formOfIntegralValues` and the splitting `oneRowCoordEquivExponentProd` of the
tableau coordinates into `Exponent N n a × H`.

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
  have hγ_gl : γ.val =
      GeneralLinearGroup.map (algebraMap W E) g * minusculeDiag πE n r *
        (GeneralLinearGroup.map (algebraMap W E) h)⁻¹ := by
    dsimp only [W, πE]; rw [hγ]; group
  have hγ_eq : γ.val.val =
      ((g : Matrix (Fin n) (Fin n) W) * diagonal d * (↑h⁻¹ : Matrix (Fin n) (Fin n) W)).map
        (algebraMap W E) := by
    rw [hγ_gl, Units.val_mul, Units.val_mul, GeneralLinearGroup.val_map_apply,
      ← map_inv (GeneralLinearGroup.map (algebraMap W E)), GeneralLinearGroup.val_map_apply,
      ← map_minusculeDiagLift hπE, ← T.diagonal_depthDiag_eq_minusculeDiagLift hs,
      Matrix.map_mul, Matrix.map_mul]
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
  have hmap_prod :
      ((h : Matrix (Fin n) (Fin n) W) * diagonal d * (↑g⁻¹ : Matrix (Fin n) (Fin n) W)).map
        (algebraMap W E) =
      (↑γ.val⁻¹ : Matrix (Fin n) (Fin n) E) *
        (↑(GeneralLinearGroup.map (algebraMap W E) g) : Matrix (Fin n) (Fin n) E) *
        ((↑(minusculeDiag πE n r) : Matrix (Fin n) (Fin n) E) *
          (minusculeDiagLiftCompl (T.p : W) n r).map (algebraMap W E)) *
        (↑(GeneralLinearGroup.map (algebraMap W E) g)⁻¹ : Matrix (Fin n) (Fin n) E) := by
    rw [T.diagonal_depthDiag_eq_minusculeDiagLiftCompl hs, Matrix.map_mul, Matrix.map_mul,
      ← GeneralLinearGroup.val_map_apply, ← GeneralLinearGroup.val_map_apply, map_inv, hγ]
    simp only [Units.val_mul, Matrix.mul_assoc]
    rfl
  have hγ_inv : (T.p : E) • γ.val⁻¹.val =
      ((h : Matrix (Fin n) (Fin n) W) * diagonal d * (↑g⁻¹ : Matrix (Fin n) (Fin n) W)).map
        (algebraMap W E) := by
    rw [hmap_prod, minusculeDiag_mul_map_minusculeDiagLiftCompl hπE n r]
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    rfl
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
theorem blockLetterRep_eq_letterRep_mul_depth [NeZero N]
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
    blockLetterRep a (fun s : ZMod N ↦
        (if T.isEven s then (T.p : ℂ) else 1) •
          (γ.val.val.map (ComplexEmbedding.conjugate (φ s)))ᵀ) =
      (T.letterRep a h * diagonal (fun β : Exponent N n a ↦ (T.p : R) ^ T.depth r β.val) *
        T.letterRep a g⁻¹).map toC := by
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

private lemma splitHeckeOperator_apply_rep_eq_sum_locEdge
    {v : HeightOneSpectrum (𝓞 E)} (hv : v.conjPlace ≠ v)
    (hϖ : Irreducible (p : Localization.AtPrime v.asIdeal))
    [Finite (ResidueField (Localization.AtPrime v.asIdeal))]
    {J : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (hJ_sph : sphericalSubgroup E (Fin n) v hv ≤ J)
    {c : DoubleCoset.Quotient ((X).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))) → finiteAdelicUnitaryGroup E (Fin n)}
    (hc : ∀ q, DoubleCoset.mk (X).finiteRationalPoints J (c q) = q)
    (hcv : ∀ q, c q ∈ integralOn E (Fin n) {v})
    (g : ParahoricCosets (Localization.AtPrime v.asIdeal) n r →
      GL (Fin n) (Localization.AtPrime v.asIdeal))
    (hg : ∀ b, QuotientGroup.mk (g b) = b)
    {F : (X).algebraicModularFormsOfLevel (Φ.schurWeightRep n μ 0) J 1}
    (x : DoubleCoset.Quotient ((X).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n)))) :
    let πE : Eˣ := Units.mk0 (p : E) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    let _ := Fintype.ofFinite (ParahoricCosets (Localization.AtPrime v.asIdeal) n r)
    ((coind (X).finiteRationalEmbedding
      ((X).coefficientRep (Φ.schurWeightRep n μ 0))).splitHeckeOperator v hv r F.val).val (c x) =
      ∑ b : ParahoricCosets (Localization.AtPrime v.asIdeal) n r,
        (X).coefficientRep (Φ.schurWeightRep n μ 0)
          ((X).splitEdgeRationalPart J c hc hv x (J.locEdgeCosetSystem c πE r g x) b)
          (F.val.val (c ((X).splitEdgeOrigin J c hv x (J.locEdgeCosetSystem c πE r g x) b))) := by
  intro πE _
  let W := Localization.AtPrime v.asIdeal
  let ϖc := v.localizationToCompletionIntegers (K := E) (p : W)
  let πc := Units.map (algebraMap E (v.adicCompletion E)).toMonoidHom πE
  have hϖc : Irreducible ϖc := v.irreducible_localizationToCompletionIntegers_iff.mpr hϖ
  have hπc : algebraMap (v.adicCompletionIntegers E) (v.adicCompletion E) ϖc = πc := by
    have h :=
      RingHom.congr_fun (v.algebraMap_comp_localizationToCompletionIntegers (K := E)) (p : W)
    simp only [RingHom.comp_apply] at h
    exact h.trans (by simp [πE, πc])
  let gc : ParahoricCosets (v.adicCompletionIntegers E) n r →
      GL (Fin n) (v.adicCompletionIntegers E) :=
    fun b ↦ GeneralLinearGroup.map (v.localizationToCompletionIntegers (K := E))
      (g ((v.parahoricCosetsEquiv (K := E) n r).symm b))
  have hgc : ∀ b, QuotientGroup.mk (gc b) = b := fun b ↦ by
    rw [← (v.parahoricCosetsEquiv (K := E) n r).apply_symm_apply b]
    simp [gc, ← parahoricCosetsEquiv_mk, hg]
  rw [(X).splitHeckeOperator_apply_rep_eq_finsum_parahoric (Φ.schurWeightRep n μ 0) J c hc hv hϖc
    hπc gc hgc (hcv x) hJ_sph F.property,
    ← finsum_comp_equiv (v.parahoricCosetsEquiv (K := E) n r), finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hreidx : ((proj E (Fin n) v (c x))⁻¹ *
      (GeneralLinearGroup.map (algebraMap _ _)
        (gc (v.parahoricCosetsEquiv (K := E) n r b)) * minusculeDiag πc n r)) =
      J.locEdgeCosetSystem c πE r g x b := by
    simp [gc, Subgroup.locEdgeCosetSystem_def, πc]
  simp only [FramedHermitianSpace.splitEdgeRationalPart_def,
    FramedHermitianSpace.splitEdgeOrigin_def, hreidx]

omit [NormedAlgebra ℚ_[p] F] in
private lemma scaled_prodSchurMatrix_eq_edgeHeckeBlock [NeZero N]
    {v : HeightOneSpectrum (𝓞 E)} (hv : v.conjPlace ≠ v)
    (hϖ : Irreducible (p : Localization.AtPrime v.asIdeal))
    (T : FrobeniusCycle (Localization.AtPrime v.asIdeal) 𝒪 N) (hTp : T.p = p)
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
  intro πE C
  have hpow_eq : ((p : ℂ) ^ (a * Fintype.card {s : ZMod N // T.isEven s = true})) =
      (∏ s : ZMod N, if T.isEven s then (p : ℂ) else 1) ^ a := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← pow_mul, mul_comm]
    congr 2; exact Fintype.card_subtype _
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
    [Finite (ResidueField (Localization.AtPrime v.asIdeal))]
    {J : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (hJ_sph : sphericalSubgroup E (Fin n) v hv ≤ J)
    {c : DoubleCoset.Quotient ((X).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))) → finiteAdelicUnitaryGroup E (Fin n)}
    (hc : ∀ q, DoubleCoset.mk (X).finiteRationalPoints J (c q) = q)
    (hcv : ∀ q, c q ∈ integralOn E (Fin n) {v})
    (g : ParahoricCosets (Localization.AtPrime v.asIdeal) n r →
      GL (Fin n) (Localization.AtPrime v.asIdeal))
    (hg : ∀ b, QuotientGroup.mk (g b) = b)
    (s : ℂ) {F : (X).algebraicModularFormsOfLevel (Φ.schurWeightRep n μ 0) J 1}
    (x : DoubleCoset.Quotient ((X).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))))
    (A : ∀ τ : InfinitePlace E, BoundedSSYT n (μ τ)) :
    let πE : Eˣ := Units.mk0 (p : E) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    let _ := Fintype.ofFinite (ParahoricCosets (Localization.AtPrime v.asIdeal) n r)
    ((s • (coind (X).finiteRationalEmbedding
      ((X).coefficientRep (Φ.schurWeightRep n μ 0))).splitHeckeOperator v hv r F.val).val
        (c x)).coords A =
      ∑ b : ParahoricCosets (Localization.AtPrime v.asIdeal) n r,
        s * ((X).coefficientRep (Φ.schurWeightRep n μ 0)
          ((X).splitEdgeRationalPart J c hc hv x (J.locEdgeCosetSystem c πE r g x) b)
          (F.val.val (c ((X).splitEdgeOrigin J c hv x (J.locEdgeCosetSystem c πE r g x) b)))).coords
            A := by
  intro πE _
  rw [Submodule.coe_smul, Pi.smul_apply,
    Φ.splitHeckeOperator_apply_rep_eq_sum_locEdge μ p hv hϖ hJ_sph hc hcv g hg x,
    WeylCoord.coords_smul, Pi.smul_apply, smul_eq_mul, ← WeylCoord.toCoords_apply, map_sum,
    Finset.sum_apply, Finset.mul_sum]
  simp only [WeylCoord.toCoords_apply]
  rfl

/-- **The scaled split Hecke operator as an edge Hecke operator.** Given a Frobenius cycle `T` on
`Localization.AtPrime v.asIdeal` with prime `p` (a uniformizer at `v`) matching the places in `Q`
(where `μ` is a single row of length `a`), a free open level `J` containing `K_v` and integral at
`v` and at the `p`-adic primes induced by nonempty places outside `Q`, and class representatives
`c` integral at `v` and at those same remaining primes — with each such remaining prime distinct
from `v` and `v.conjPlace` — there exist edge coordinates `C` over `Localization.AtPrime v.asIdeal`
such that `p ^ (a * #{even letters}) • T_{v,r}` intertwines with `C.edgeHeckeOperator T a` through
`formOfIntegralValues` and the coordinate splitting `oneRowCoordEquivExponentProd`. -/
theorem exists_edgeCoordinates_scaled_splitHeckeOperator_eq [NeZero N]
    {v : HeightOneSpectrum (𝓞 E)} (hv : v.conjPlace ≠ v)
    (hϖ : Irreducible (p : Localization.AtPrime v.asIdeal))
    (T : FrobeniusCycle (Localization.AtPrime v.asIdeal) 𝒪 N) (hTp : T.p = p)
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
  intro H J_eq f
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
  have : Finite (ResidueField W) := T.finite_residueField
  let _ := Fintype.ofFinite (ParahoricCosets W n r)
  suffices hsub : (⟨_, hmem_lhs⟩ : (X).algebraicModularFormsOfLevel (Φ.schurWeightRep n μ 0) J 1) =
      f (C.edgeHeckeOperator T a F) from congrArg Subtype.val hsub
  refine (X).algebraicModularFormsOfLevel_ext _ c hc fun x ↦ WeylCoord.ext <| funext fun A ↦ ?_
  have hlhs := Φ.coords_smul_splitHeckeOperator_apply_rep μ p hv hϖ hJ_sph hc hcv g hg
    ((p : ℂ) ^ (a * Fintype.card {s : ZMod N // T.isEven s = true})) (F := f F) x A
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
  rw [← mul_assoc, Φ.scaled_prodSchurMatrix_eq_edgeHeckeBlock μ p j hv hϖ T hTp t hμ hι hJ_sph
    hJv hc hfree hcv g hg extra hextra x b A B, Subring.coe_mul]
  have horig : C.origin (x, b) =
      (X).splitEdgeOrigin J c hv x (J.locEdgeCosetSystem c πE r g x) b :=
    J.splitEdgeCoordinatesLoc_origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ (x, b)
  congr 1; simp [f, horig, πE]

end Intertwining

end CMType

end TauCeti
