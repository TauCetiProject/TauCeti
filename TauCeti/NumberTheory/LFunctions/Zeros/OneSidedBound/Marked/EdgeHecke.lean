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

import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Marked.FrobeniusCycle
import TauCeti.NumberTheory.NumberField.CMField.PadicEmbedding
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.SplitHecke.Edge.Coordinates
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.WeakApproximation.IntegralOn
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.OneRow
import TauCeti.RingTheory.DedekindDomain.AdicValuation.GeneralLinearGroup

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
The coordinates of the source weight are split by `sourceWeightEquiv`, which identifies the index
type of the presentation with the families of source tableaux. Since a matching Frobenius cycle
always exists (`IsMarked.exists_frobeniusCycle`), `Y_l` preserves `D.integralSourceForms p ι`
(`IsMarked.sourceScaledHeckeOperator_mem_integralSourceForms`).

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.sourceWeightEquiv`: the families of source tableaux as
  pairs of a Frobenius exponent at the places in `Q` and tableaux at the places outside `Q`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.exists_edgeCoordinates_sourceScaledHeckeOperator_comp_eq`:
  given a matching Frobenius cycle `T`, `Y_l` intertwines with an edge Hecke operator of `T` on a
  coordinate presentation of `D.integralSourceForms p ι`.
* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.sourceScaledHeckeOperator_mem_integralSourceForms`:
  `Y_l` preserves `D.integralSourceForms p ι`.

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
    have hd : diagonal dW = minusculeDiagLift (T.p : W) n₀ r := by
      simp only [minusculeDiagLift_def, dW, T.isDeep_iff, hs, Bool.false_eq_true, false_and,
        true_and, false_or]
    rw [hd]
    exact map_minusculeDiagLift (by simp [hTp]) n₀ r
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
  have hd : (diagonal fun i : Fin n₀ ↦
      if T.IsDeep r (i, s) then (T.p : Localization.AtPrime l.asIdeal) else 1) =
        minusculeDiagLiftCompl (T.p : Localization.AtPrime l.asIdeal) n₀ r := by
    simp only [minusculeDiagLiftCompl_def, T.isDeep_iff, hs, true_and, Bool.true_eq_false,
      false_and, or_false, ← not_lt, ite_not]
  have hp : algebraMap (Localization.AtPrime l.asIdeal) E T.p =
      Units.mk0 (p : E) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) := by simp [hTp]
  rw [hd]
  simpa [← Matrix.mul_assoc] using congrArg
    ((minusculeDiag (Units.mk0 (p : E) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
      n₀ r)⁻¹.val * ·) (minusculeDiag_mul_map_minusculeDiagLiftCompl hp n₀ r)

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
    have hnot : P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ.val) ∉
        ({l, l.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) :=
      fun hor ↦ τ.property ((hQ τ.val).mpr ⟨hτ, hor⟩)
    have hvl : v ≠ l ∧ v ≠ l.conjPlace := by
      rw [← preimage_conjPlace_pair, Set.mem_preimage, ← hv_eq] at hnot
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hnot
    have hpv : (p : 𝓞 E) ∈ v.asIdeal := RingHom.natCast_p_mem_padicPrime _ p
    have hγ := (padicComponents_mem_range_iff p
      (fun τ : InfinitePlace E ↦ ι.comp (ComplexEmbedding.conjugate (Φ.embedding τ)))
      ((X₀).finiteRationalEmbedding γ) τ.val).mpr (hγ_int v hpv hvl.1 hvl.2)
    rw [padicComponents_comp_finiteRationalEmbedding_standard,
      GeneralLinearGroup.map_mem_range_map_subtype_iff (r := 𝒪) fun _ ↦ by
        rw [Subring.mem_unitClosedBall, RingHom.mem_integralScalarSubring]] at hγ
    obtain ⟨m, hm⟩ := MonoidHom.mem_range.mp hγ
    exact ⟨m, by rw [hm]⟩
  · exact ⟨1, by rw [D.schurRep_sourceWeightDiagram_of_notMem_aPlaces hτ,
      D.schurRep_sourceWeightDiagram_of_notMem_aPlaces hτ]⟩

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

variable (D) in
omit [IsUltrametricDist F] [Fact p.Prime] [NormedAlgebra ℚ_[p] F] in
/-- **Coordinates of the source weight adapted to a Frobenius cycle.** Let `t` index a set `Q` of
a-places by the letters `ZMod N`. A family of source tableaux at all infinite places is a Frobenius
exponent of degree `x * D.b`, recording the weights of the tableaux at the places of `Q`, together
with the tableaux at the places outside `Q`. -/
def sourceWeightEquiv {N : ℕ} {Q : InfinitePlace E → Prop} [DecidablePred Q]
    (t : ZMod N ≃ Subtype Q)
    (ha : ∀ s : ZMod N, P.hostPlaceEquiv (22 * D.e) (t s).val ∈ D.aPlaces) :
    (∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ)) ≃
      Exponent N n₀ (x * D.b) ×
        (∀ τ : {τ : InfinitePlace E // ¬Q τ}, BoundedSSYT n₀ (D.sourceWeightDiagram τ.val)) :=
  have : NeZero N := ⟨by rintro rfl; exact Infinite.not_finite (α := ZMod 0) (.of_equiv _ t.symm)⟩
  (Equiv.piEquivPiSubtypeProd Q _).trans
    ((((Equiv.piCongrLeft' (fun τ : Subtype Q ↦ BoundedSSYT n₀ (D.sourceWeightDiagram τ.val))
        t.symm).trans
      (Equiv.piCongrRight fun s ↦ D.sourceWeightPlaceEquivSym (ha s))).trans
      (exponentEquivFunSym n₀ (x * D.b)).symm).prodCongr (Equiv.refl _))

omit [IsUltrametricDist F] [Fact p.Prime] [NormedAlgebra ℚ_[p] F] in
/-- The exponent of the variable `(i, s)` in `D.sourceWeightEquiv t ha A` is the weight at `i` of
the tableau at the place `t s`. -/
@[simp]
theorem sourceWeightEquiv_fst_val_apply {N : ℕ} {Q : InfinitePlace E → Prop}
    [DecidablePred Q] (t : ZMod N ≃ Subtype Q)
    (ha : ∀ s : ZMod N, P.hostPlaceEquiv (22 * D.e) (t s).val ∈ D.aPlaces)
    (A : ∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ)) (i : Fin n₀)
    (s : ZMod N) : (D.sourceWeightEquiv t ha A).1.val (i, s) = (A (t s).val).weight i := by
  simp [sourceWeightEquiv]

omit [IsUltrametricDist F] [Fact p.Prime] [NormedAlgebra ℚ_[p] F] in
/-- Outside `Q`, `D.sourceWeightEquiv t ha` keeps the tableaux. -/
@[simp]
theorem sourceWeightEquiv_snd_apply {N : ℕ} {Q : InfinitePlace E → Prop}
    [DecidablePred Q] (t : ZMod N ≃ Subtype Q)
    (ha : ∀ s : ZMod N, P.hostPlaceEquiv (22 * D.e) (t s).val ∈ D.aPlaces)
    (A : ∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ))
    (τ : {τ : InfinitePlace E // ¬Q τ}) :
    (D.sourceWeightEquiv t ha A).2 τ = A τ.val := by
  simp [sourceWeightEquiv]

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
        (D.sourceWeightEquiv t ha A).1 (D.sourceWeightEquiv t ha B).1 : 𝒪) : ℂ) := by
  classical
  let Φ := P.hostCMType (22 * D.e)
  let J := D.sourceWeightEquiv t ha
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
    have hcard := D.card_sourceWeightDiagram_of_mem_aPlaces (ha s)
    have hweight (C : ∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ)) :
        (Finsupp.equivFunOnFinite.symm fun i : Fin n₀ ↦ (J C).1.val (i, s)) =
          (C (t s).val).weight := by
      ext i; simp [J]
    have hsmul := congrFun (congrFun (schurMatrix_smul (D.sourceWeightDiagram (t s).val)
      (if T.isEven s = true then (p : ℂ) else 1)
      ((γ.val : Matrix (Fin n₀) (Fin n₀) E).map
        (ComplexEmbedding.conjugate (Φ.embedding (t s).val)))) (A (t s).val)) (B (t s).val)
    rw [Matrix.smul_apply, smul_eq_mul, hcard] at hsmul
    rw [← hsmul, schurMatrix_apply_eq_coeff_polynomialAction_of_colLen_le_one
      (D.colLen_sourceWeightDiagram_le_one _ 0), Matrix.transpose_smul, hweight, hweight]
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

omit [IsUltrametricDist F] [Fact p.Prime] [NormedAlgebra ℚ_[p] F] in
private theorem pow_mul_prod_infinitePlace_eq {N : ℕ} [NeZero N]
    {Q : InfinitePlace E → Prop} [DecidablePred Q] (t : ZMod N ≃ Subtype Q)
    (isEven : ZMod N → Bool) {A_exp : ℕ}
    (h_exp : A_exp = x * D.b * (Finset.univ.filter fun s : ZMod N ↦ isEven s = true).card)
    (c : ℂ) (f : InfinitePlace E → ℂ) :
    c ^ A_exp * ∏ τ : InfinitePlace E, f τ =
      (∏ s : ZMod N, (if isEven s = true then c else 1) ^ (x * D.b) * f (t s).val) *
        ∏ τ : {τ : InfinitePlace E // ¬Q τ}, f τ.val := by
  rw [← Fintype.prod_subtype_mul_prod_subtype Q, ← t.prod_comp, h_exp, pow_mul',
    ← Finset.prod_const, Finset.prod_filter, ← Finset.prod_pow, ← mul_assoc,
    ← Finset.prod_mul_distrib]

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
          γ.val)).val = μ.val.map (𝒪).subtype) :
    (p : ℂ) ^ A_exp •
      (prodSchurRep (N := fun _ ↦ n₀) D.sourceWeightDiagram 0
        (fun τ ↦ GeneralLinearGroup.map
          (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ)) γ.val)).val =
      (((T.letterRep (x * D.b) hW *
          diagonal (fun β : Exponent N n₀ (x * D.b) ↦ (T.p : 𝒪) ^ T.depth r β.val) *
          T.letterRep (x * D.b) gW⁻¹)ᵀ ⊗ₖ μ.val).submatrix
        (D.sourceWeightEquiv t ha) (D.sourceWeightEquiv t ha)).map (𝒪).subtype := by
  classical
  ext A B
  let Φ := P.hostCMType (22 * D.e)
  let J := D.sourceWeightEquiv t ha
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.submatrix_apply, Subring.coe_subtype,
    coe_prodSchurRep_apply]
  simp only [Pi.zero_apply, zpow_zero, Units.val_one, Finset.prod_const_one, one_smul,
    prodSchurMatrix_apply, GeneralLinearGroup.val_map_apply]
  rw [pow_mul_prod_infinitePlace_eq t T.isEven h_exp,
    prod_Q_schurMatrix_eq_letterRep T hTp t ha hι γ hW gW hhW A B]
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
          (D.sourceLevel_le_integralOn {l}) := by
  refine l.exists_gl_localization_of_map_eq _ _ ?_
  rw [(X₀).map_splitEdgeOriginChange D.sourceLevel c hc hl_ne q tHat b' (hcl _)
    (D.sourceLevel_le_integralOn {l}), htHat]
  simp only [mul_inv_cancel_left, map_mul, map_inv]
  congr 1
  · congr 1
    have hstd := FramedHermitianSpace.proj_finiteRationalEmbedding (X₀) l
      ((X₀).splitEdgeRationalPart D.sourceLevel c hc hl_ne q tHat b')
    rw [FramedHermitianSpace.frame_standard] at hstd
    simpa only [Prod.snd_one, map_one, inv_one, one_mul, mul_one] using hstd.symm
  · congr 1
    · rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ← GeneralLinearGroup.map_comp,
        ← GeneralLinearGroup.map_comp, l.algebraMap_comp_localizationToCompletionIntegers]
    · rw [map_minusculeDiag]; congr 1; exact Units.ext (by simp)

omit [Fact p.Prime] [NormedAlgebra ℚ_[p] F] in
variable (D ι) in
/-- The source form whose values at the representatives `c q` have the coordinates `G q ∘ J`, for a
bijection `J` of the coordinates of the source weight with another index type. -/
private def sourceFormOfReindexedValues {I : Type*}
    (J : (∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ)) ≃ I)
    [DecidableEq (InfinitePlace E)]
    [∀ τ : InfinitePlace E, DecidableEq (BoundedSSYT n₀ (D.sourceWeightDiagram τ))]
    {c : Q₀ → finiteAdelicUnitaryGroup E (Fin n₀)}
    (hc : ∀ q, DoubleCoset.mk (X₀).finiteRationalPoints D.sourceLevel (c q) = q) :
    (Q₀ → I → 𝒪) →ₗ[𝒪] D.sourceForms :=
  D.sourceFormOfIntegralValues ι hc ∘ₗ (LinearEquiv.funCongrLeft 𝒪 𝒪 J).toLinearMap.compLeft Q₀

/-- At representatives that are integral above `p`, the forms `sourceFormOfReindexedValues` are the
integral source forms. -/
private theorem range_sourceFormOfReindexedValues {I : Type*}
    (J : (∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ)) ≃ I)
    [DecidableEq (InfinitePlace E)]
    [∀ τ : InfinitePlace E, DecidableEq (BoundedSSYT n₀ (D.sourceWeightDiagram τ))]
    {c : Q₀ → finiteAdelicUnitaryGroup E (Fin n₀)}
    (hc : ∀ q, DoubleCoset.mk (X₀).finiteRationalPoints D.sourceLevel (c q) = q)
    (hcp : ∀ q,
      c q ∈ integralOn E (Fin n₀) {v : HeightOneSpectrum (𝓞 E) | (p : 𝓞 E) ∈ v.asIdeal}) :
    (D.sourceFormOfReindexedValues ι J hc).range = D.integralSourceForms p ι :=
  (LinearMap.range_comp_of_range_eq_top _ <| LinearMap.range_eq_top.mpr
    (LinearEquiv.funCongrLeft 𝒪 𝒪 J).surjective.comp_left).trans
    (D.range_sourceFormOfIntegralValues p ι hc fun q ↦
      integralOn_above_le_integralOn_range_padicPrime p _ (hcp q))

omit [Fact p.Prime] [NormedAlgebra ℚ_[p] F] in
/-- The value of `sourceFormOfReindexedValues` at the representative `c q` has the coordinates
`G q ∘ J`. -/
private theorem coords_sourceFormOfReindexedValues {I : Type*}
    (J : (∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ)) ≃ I)
    [DecidableEq (InfinitePlace E)]
    [∀ τ : InfinitePlace E, DecidableEq (BoundedSSYT n₀ (D.sourceWeightDiagram τ))]
    {c : Q₀ → finiteAdelicUnitaryGroup E (Fin n₀)}
    (hc : ∀ q, DoubleCoset.mk (X₀).finiteRationalPoints D.sourceLevel (c q) = q)
    (G : Q₀ → I → 𝒪) (q : Q₀) :
    ((D.sourceFormOfReindexedValues ι J hc G).val.val (c q)).coords = (𝒪).subtype ∘ G q ∘ J :=
  funext fun A ↦ (P.hostCMType (22 * D.e)).coords_formOfIntegralValues_apply_rep
    D.sourceWeightDiagram 0 ι D.isUnitaryLevel_sourceLevel.isOpen hc
    (fun q' ↦ D.mackeySubgroup_sourceLevel_eq_bot (c q')) (fun q' A' ↦ G q' (J A')) q A

/-- If `a • M` is the image of a matrix `K` along `φ`, reindexed along `J`, then `a • M` acts as `K`
does on the images of vectors, reindexed along `J`. -/
private theorem smul_mulVec_comp_eq {R S m n : Type*} [CommSemiring R] [CommSemiring S] [Fintype m]
    [Fintype n] {φ : R →+* S} {a : S} {M : Matrix m m S} {K : Matrix n n R} {J : m ≃ n}
    (h : a • M = (K.submatrix J J).map φ) (v : n → R) :
    a • (M *ᵥ (φ ∘ v ∘ J)) = φ ∘ (K *ᵥ v) ∘ J := by
  rw [← Matrix.smul_mulVec, h]
  funext i
  rw [← RingHom.map_mulVec, Matrix.submatrix_mulVec_equiv]
  simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, Function.comp_apply]

omit [Fact p.Prime] [NormedAlgebra ℚ_[p] F] in
variable (D) in
/-- The classes of the source level have representatives that are integral at every prime above
`p`. -/
private theorem exists_sourceLevel_rep_integralOn_above (hp : p ≠ 0) :
    ∃ c : Q₀ → finiteAdelicUnitaryGroup E (Fin n₀),
      (∀ q, DoubleCoset.mk (X₀).finiteRationalPoints D.sourceLevel (c q) = q) ∧
      ∀ q, c q ∈ integralOn E (Fin n₀) {v : HeightOneSpectrum (𝓞 E) | (p : 𝓞 E) ∈ v.asIdeal} :=
  (X₀).exists_rep_mem_integralOn D.sourceLevel
    (TauCeti.finite_setOf_mem_asIdeal (Nat.cast_ne_zero.mpr hp : (p : 𝓞 E) ≠ 0))

/-- If the edge blocks of `𝓔`, reindexed along a bijection `J` of the coordinates of the source
weight, are the scaled weight matrices of the rational parts of the edges of `T_{l, 𝔯(p)}`, then
`sourceFormOfReindexedValues` intertwines `Y_l` with the edge Hecke operator. -/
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
    (hblock : ∀ q b, (p : ℂ) ^ D.heckeScalingExponent p ι l •
      (prodSchurRep (N := fun _ ↦ n₀) D.sourceWeightDiagram 0
        (fun τ ↦ GeneralLinearGroup.map
          (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ))
          ((X₀).splitEdgeRationalPart D.sourceLevel c hc (h.conjPlace_ne hl) q (tHat q)
            (l.parahoricCosetsEquivCompletion (K := E)
              (twoBlockLabel (D.ceilLogLifts p)) b)).val)).val =
      ((𝓔.edgeHeckeBlock T (x * D.b) (q, b)).submatrix J J).map (𝒪).subtype) :
    (h.sourceScaledHeckeOperator ⟨l, hl⟩).restrictScalars 𝒪 ∘ₗ
        D.sourceFormOfReindexedValues ι J hc =
      D.sourceFormOfReindexedValues ι J hc ∘ₗ 𝓔.edgeHeckeOperator T (x * D.b) := by
  classical
  let f := D.sourceFormOfReindexedValues ι J hc; let r := D.ceilLogLifts p
  let eP := l.parahoricCosetsEquivCompletion (K := E) (n := Fin n₀) (twoBlockLabel r)
  let π : (l.adicCompletion E)ˣ := Units.mk0 (p : l.adicCompletion E)
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  refine LinearMap.ext fun F ↦
    (X₀).algebraicModularFormsOfLevel_ext D.sourceWeightRep c hc fun q ↦ ?_
  apply WeylCoord.ext
  let := T.finite_residueField
  let := Fintype.ofFinite (ParahoricCosets (Localization.AtPrime l.asIdeal) n₀ r)
  let := Fintype.ofEquiv _ eP
  -- Both sides are sums over the edges with target `q`.
  have hsource : ((h.sourceScaledHeckeOperator ⟨l, hl⟩ (f F)).val.val (c q)).coords =
      ∑ b, (𝒪).subtype ∘ (𝓔.edgeHeckeBlock T (x * D.b) (q, b) *ᵥ F (𝓔.origin (q, b))) ∘ J := by
    rw [h.coe_sourceScaledHeckeOperator_apply ⟨l, hl⟩ (f F), Submodule.coe_smul_of_tower,
      Pi.smul_apply, WeylCoord.coords_smul,
      (X₀).splitHeckeOperator_apply_rep_eq_finsum_parahoric D.sourceWeightRep D.sourceLevel
        c hc (h.conjPlace_ne hl) (h.irreducible_natCast_adicCompletionIntegers hl)
        (show algebraMap (l.adicCompletionIntegers E) (l.adicCompletion E) p = π by simp [π])
        gHat hgHat (hcl q)
        (h.sphericalSubgroup_le_sourceLevel hl) (f F).property,
      finsum_eq_sum_of_fintype, ← eP.sum_comp, WeylCoord.coords_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← funext (htHat q), (P.hostCMType _).coords_coefficientRep_schurWeightRep_standard
      D.sourceWeightDiagram 0, ← horig q b, coords_sourceFormOfReindexedValues,
      smul_mulVec_comp_eq (hblock q b)]
  have htarget : ((f (𝓔.edgeHeckeOperator T (x * D.b) F)).val.val (c q)).coords =
      ∑ b, (𝒪).subtype ∘ (𝓔.edgeHeckeBlock T (x * D.b) (q, b) *ᵥ F (𝓔.origin (q, b))) ∘ J := by
    rw [coords_sourceFormOfReindexedValues, EdgeCoordinates.edgeHeckeOperator_apply,
      finsum_eq_sum_of_fintype]
    funext A
    simp only [Function.comp_apply, Finset.sum_apply, map_sum]
  exact hsource.trans htarget.symm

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
        (hcl _) (D.sourceLevel_le_integralOn {l})) :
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
    (D.sourceLevel_le_integralOn {l}) (h.sphericalSubgroup_le_sourceLevel hl)
    (fun q ↦ D.mackeySubgroup_sourceLevel_eq_bot (c q))
    (h.irreducible_natCast_adicCompletionIntegers hl)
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
  -- Step 1: choose class representatives that are integral above `p`.
  let r := D.ceilLogLifts p; let W := Localization.AtPrime l.asIdeal
  let π : (l.adicCompletion E)ˣ := Units.mk0 (p : l.adicCompletion E)
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  obtain ⟨c, hc, hcp⟩ := D.exists_sourceLevel_rep_integralOn_above (Fact.out : p.Prime).ne_zero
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
      fun v hpv hvl hvlc ↦ (X₀).proj_splitEdgeRationalPart_mem_of_ne D.sourceLevel c hc
        (h.conjPlace_ne hl) e.1 (tHat e.1) (eP e.2) hvl hvlc
        (integralOn_antitone (Set.singleton_subset_iff.mpr hpv) (hcp _))
        (integralOn_antitone (Set.singleton_subset_iff.mpr hpv) (hcp _))
        (D.sourceLevel_le_integralOn _)
  -- Step 3: assemble the edge coordinates `𝓔` and identify their blocks with the weight matrices.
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
  refine ⟨𝓔, _, range_sourceFormOfReindexedValues (D.sourceWeightEquiv t ha) hc hcp,
    sourceScaledHeckeOperator_comp_eq_of_edgeBlock h hl T _ c hc hcl gHat hgHat tHat
    (fun _ _ ↦ rfl) 𝓔 (fun _ _ ↦ rfl) fun q b ↦ ?_⟩
  simpa only [EdgeCoordinates.edgeHeckeBlock_def, 𝓔] using
    edgeHeckeBlock_eq_prod_schurMatrix T (h.frobeniusCycle_p_eq hl T) t ha hι
      (D.heckeScalingExponent_eq_mul_card_isEven ι h.isExceptional.legendreSym_eq_neg_one
        h.isExceptional.odd_o₀ T hQ t) _ (hW (q, b)) (gW b)
      (hhW_E (q, b)) (μ (q, b)) (hμ (q, b))

/-- **Integrality of the scaled Hecke operator.** At a marked prime `l ∈ Λ`, the scaled Hecke
operator `Y_l` preserves the integral source forms `D.integralSourceForms p ι`. -/
theorem IsMarked.sourceScaledHeckeOperator_mem_integralSourceForms (h : D.IsMarked p ι Λ)
    [DecidableEq (InfinitePlace E)]
    [∀ τ : InfinitePlace E, DecidableEq (BoundedSSYT n₀ (D.sourceWeightDiagram τ))]
    {l : HeightOneSpectrum (𝓞 E)} (hl : l ∈ Λ)
    {φ : D.sourceForms} (hφ : φ ∈ D.integralSourceForms p ι) :
    h.sourceScaledHeckeOperator ⟨l, hl⟩ φ ∈ D.integralSourceForms p ι := by
  classical
  obtain ⟨N, T, t, -, -, hι⟩ := h.exists_frobeniusCycle hl
  obtain ⟨𝓔, f, hrange, hlift⟩ :=
    h.exists_edgeCoordinates_sourceScaledHeckeOperator_comp_eq hl T (fun _ ↦ Iff.rfl) t hι
  rw [← hrange] at hφ ⊢
  obtain ⟨F, rfl⟩ := hφ
  exact ⟨𝓔.edgeHeckeOperator T (x * D.b) F, (LinearMap.congr_fun hlift F).symm⟩

end EdgeHecke

end TauCeti.OneSidedBound.AdmissibleData
