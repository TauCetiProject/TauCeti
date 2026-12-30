/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Lower.Lift
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Good.Projection
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Reindex
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PadicComponents
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Level.ClassCount
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ReductionOrder
import TauCeti.NumberTheory.ModularForms.ThetaLift.LastLevel.Basic
import TauCeti.NumberTheory.NumberField.CMField.AbsNorm
import TauCeti.NumberTheory.NumberField.Ideal.LogNorm
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.GroupAlgebra.IdempotentCoefficients
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField.Basic

/-!
# Passage to good forms along the lower chain of theta lifts

Replacing a principal-level form `z` on `Y₀` by its scaled good projection translate
`D.goodProjTranslate _ _ _ T s z = |G₀| · e₀ · (s · z)` interacts directly with the lower chain
`AdmissibleData.lowerChain` of `m = 2 ^ D.e` theta lifts from `Y₀` to the definite space `Y_m`:

* **Expansion into integral translates** (`exists_lowerChain_goodProjTranslate_apply`): by the
  `G₀`-equivariance of `lowerChain` (`exists_toRepresentation_lowerChain_eq_principalRep`), there is
  a family `γ : G₀ → K₀(Y_m)` of integral points such that the value of
  `lowerChain (goodProjTranslate s z)` at `g` is the sum over `t ∈ G₀` of
  `(|G₀| · e₀(t)) • (lowerChain z) (g * γ(t * s))`.
* **Preservation of gauge integrality** (`weylGauge_lowerChain_goodProjTranslate_le_one`): since
  the coefficients `|G₀| · e₀(t)` are algebraic integers
  (`IsIdempotentElem.isIntegral_card_mul_coeff`) and the Weyl gauge is ultrametric and invariant
  under right multiplication by integral points, gauge integrality of `c • lowerChain z` at every
  finite adelic point is preserved by `goodProjTranslate s`.
* **Archimedean class-sum bound** (`doubleCosetClassSum_norm_sq_lowerChain_goodProjTranslate_le`):
  at the trivial twist, the class count of the chain level on `Y_m` is at most `exp (x ^ 30)` and
  the product of the residue field orders at the chosen places is at most `(p₀ * p₁) ^ f`, so a
  pointwise squared-norm bound `exp B` on `σ`-conjugates of `lowerChain 1 z` yields a class-sum
  bound `exp (x ^ 99 + B)` after applying `goodProjTranslate s`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.finiteRationalPoints_gridSpace_lowerChain_end`: at the
  end `j = 2 ^ D.e` of the lower chain, `Y_m` has the same finite rational points as the standard
  definite space.
* `TauCeti.OneSidedBound.AdmissibleData.principalUnitaryLevel_le_chainLevel_one`: the trivial-twist
  chain level contains the principal congruence subgroup of level `(D.auxiliaryLevelFactor * D.πN)`.
* `TauCeti.OneSidedBound.AdmissibleData.prod_natCard_residueField_auxiliaryPrimePlaces_le`: the
  product of residue field cardinalities at the chosen auxiliary places is at most `(p₀ * p₁) ^ f`.
* `TauCeti.OneSidedBound.AdmissibleData.exists_lowerChain_goodProjTranslate_apply`: expansion of
  `lowerChain (goodProjTranslate s z)` as a combination of right translates by integral points.
* `TauCeti.OneSidedBound.AdmissibleData.weylGauge_lowerChain_goodProjTranslate_le_one`:
  `goodProjTranslate` preserves gauge integrality of scaled lower-chain lifts.
* `TauCeti.OneSidedBound.AdmissibleData.doubleCosetClassSum_norm_sq_lowerChain_goodProjTranslate_le`:
  the class-sum squared-norm bound `exp (x ^ 99 + B)` for `goodProjTranslate` at the trivial twist.

## Attribution

Adapted from `New.Data.lowerChain_goodProjTranslate_apply`,
`New.Data.goodProjTranslate_mem_integralForms`, and `New.Data.normSqAt_goodProjTranslate_le` in
`grh/src/New/UpperBound/Size/ArchimedeanSize.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic,
PBC) at commit `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

noncomputable section

open IsDedekindDomain IsLocalRing Matrix MeasureTheory NumberField NumberField.IsCMField
open TauCeti.DualWeylModule TauCeti.GlobalNumberFields TauCeti.finiteAdelicUnitaryGroup
open scoped InnerProductSpace NNReal NumberField.AdeleRing

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

local notation "U" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (ideleNormMap (maximalRealSubfield (P.hostField (22 * D.e))) (P.hostField (22 * D.e))))

/-! ### Standard rational points, chain level, and residue cardinality bounds -/

/-- At the end `j = 2 ^ D.e` of the lower chain, `D.gridSpace W 0 false 0 (2 ^ D.e)` has Gram
matrix `1` and frame `1`, so its finite rational points coincide with those of the standard
definite space `FramedHermitianSpace.standard E (D.GridIndex false 0 (2 ^ D.e))`. -/
theorem finiteRationalPoints_gridSpace_lowerChain_end [IsCMField E]
    (W : WeilData (P.hostCMType (22 * D.e))) :
    (D.gridSpace W 0 false 0 (2 ^ D.e)).finiteRationalPoints =
      (FramedHermitianSpace.standard E (D.GridIndex false 0 (2 ^ D.e))).finiteRationalPoints := by
  have hm : 2 ^ D.e - 1 ≤ 2 ^ D.e := Nat.sub_le _ _
  have hgram : (D.gridSpace W 0 false 0 (2 ^ D.e)).gram = 1 := by
    rw [D.gridSpace_zero_false_zero, FramedHermitianSpace.gram_castSigns,
      FramedHermitianSpace.gram_reindex, D.gram_lowerChainSpace W (2 ^ D.e),
      D.lowerChainGram_eq_one_of_le E hm]
    simp
  have hframe : (D.gridSpace W 0 false 0 (2 ^ D.e)).frame = 1 := by
    rw [D.gridSpace_zero_false_zero, FramedHermitianSpace.frame_castSigns,
      FramedHermitianSpace.frame_reindex, D.frame_lowerChainSpace_of_le W hm]
    simp
  ext g
  simp only [FramedHermitianSpace.finiteRationalPoints_def, MonoidHom.mem_range,
    Subtype.ext_iff, FramedHermitianSpace.coe_finiteRationalEmbedding, hframe,
    FramedHermitianSpace.frame_standard, Prod.snd_one, inv_one, one_mul, mul_one]
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨⟨γ.val, by simpa [hgram] using γ.prop⟩, hγ⟩
  · rintro ⟨γ, hγ⟩
    refine ⟨⟨γ.val, by simpa [hgram] using γ.prop⟩, hγ⟩

/-- At the trivial twist, the chain level `D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) 1`
contains the principal congruence subgroup of level `(D.auxiliaryLevelFactor * D.πN)`. -/
theorem principalUnitaryLevel_le_chainLevel_one [IsCMField E] :
    principalUnitaryLevel E (D.GridIndex false 0 (2 ^ D.e))
        (Ideal.span {D.auxiliaryLevelFactor * D.πN}) ≤
      D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) 1 := by
  refine ThetaLift.principalUnitaryLevel_le_lastLevel (D.lowerChainBlockNumber (2 ^ D.e)) ?_
    (fun w hw ↦ absurd hw (by rw [MFoldTwist.modulus_one]; exact Finset.notMem_empty w))
  intro w hw
  rw [Ideal.span_singleton_le_iff_mem]
  exact w.asIdeal.mul_mem_right _ (D.mem_auxiliaryPrimePlaces_iff.mp hw)

/-- The product of the residue field cardinalities over the chosen auxiliary places of `D` is at
most `(p₀ * p₁) ^ f`, where `f` is the number of infinite places of the host field `E`. -/
theorem prod_natCard_residueField_auxiliaryPrimePlaces_le :
    (∏ w : D.auxiliaryPrimePlaces,
        Nat.card (ResidueField (w.val.adicCompletionIntegers E))) ≤
      (D.p₀ * D.p₁) ^ Fintype.card (InfinitePlace E) := by
  classical
  have habs : Ideal.absNorm (Ideal.span {D.auxiliaryLevelFactor}) =
      (D.p₀ * D.p₁) ^ Fintype.card (InfinitePlace E) := by
    refine TauCeti.absNorm_span_singleton_of_mul_complexConj_eq_natCast ?_
    have hc : complexConj E (D.auxiliaryLevelFactor : E) =
        (algebraMap (𝓞 P.baseField) (𝓞 E) D.πM : E) := by
      rw [← coe_ringOfIntegersComplexConj, D.ringOfIntegersComplexConj_auxiliaryLevelFactor]
    have h := congrArg ((↑) : 𝓞 E → E) D.auxiliaryLevelFactor_mul
    push_cast at h ⊢
    rw [hc]
    exact h
  have hI : Ideal.span {D.auxiliaryLevelFactor} ≠ ⊥ := fun h ↦ by
    have := pow_ne_zero (Fintype.card (InfinitePlace E))
      (Nat.mul_ne_zero D.prime_p₀.ne_zero D.prime_p₁.ne_zero)
    rw [← habs, h, Ideal.absNorm_bot] at this
    exact this rfl
  let e : HeightOneSpectrum (𝓞 E) ↪ Ideal (𝓞 E) :=
    ⟨HeightOneSpectrum.asIdeal, HeightOneSpectrum.asIdeal_injective⟩
  calc
    ∏ w : D.auxiliaryPrimePlaces, Nat.card (ResidueField (w.val.adicCompletionIntegers E))
      = ∏ w : D.auxiliaryPrimePlaces, Ideal.absNorm w.val.asIdeal := by
          refine Finset.prod_congr rfl fun w _ ↦
            w.val.natCard_residueField_adicCompletionIntegers_eq_absNorm
    _ = ∏ J ∈ D.auxiliaryPrimePlaces.map e, Ideal.absNorm J := by
          rw [Finset.prod_map]
          exact Finset.prod_coe_sort D.auxiliaryPrimePlaces fun w ↦ Ideal.absNorm w.asIdeal
    _ ≤ Ideal.absNorm (Ideal.span {D.auxiliaryLevelFactor}) := by
          refine prod_absNorm_le_absNorm hI ?_ ?_
          · intro J hJ
            obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hJ
            exact w.prime
          · intro J hJ
            obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hJ
            rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
            exact D.mem_auxiliaryPrimePlaces_iff.mp hw
    _ = (D.p₀ * D.p₁) ^ Fintype.card (InfinitePlace E) := habs

/-! ### Expansion, gauge integrality, and archimedean size of `goodProjTranslate` on `lowerChain` -/

section LowerChain

variable [IsCMField (P.hostField (22 * D.e))]
  {ζ₄ ζ₇ : P.hostField (22 * D.e)} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (W : WeilData (P.hostCMType (22 * D.e))) [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  {D} (T_types : D.TriangleTypes)
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W'] {v : W'}

/-- **Expansion of `lowerChain` on `goodProjTranslate`.** There is an integral lift
`γ : G₀ → K₀(Y_m)` such that for every `s ∈ G₀`, every principal-level form `z` on `Y₀`, and every
`g ∈ G_f(Y_m)`, the value at `g` of `lowerChain (goodProjTranslate s z)` is the sum over `t ∈ G₀`
of `(|G₀| · e₀(t)) • (lowerChain z)(g · γ(t · s))`. -/
theorem exists_lowerChain_goodProjTranslate_apply
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) W'}
    (hπ : ∀ w : W',
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : W'))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T_types.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T_types.e false 0 (2 ^ D.e) = fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)
    {e_υ : InfinitePlace E → ℤ} {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) e_υ 1 υ)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j))
    (T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ) :
    ∃ γ : (∀ w : D.auxiliaryPrimePlaces,
        GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E))) →
        integralAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e)),
      ∀ (s : ∀ w : D.auxiliaryPrimePlaces,
          GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E)))
        (z : (D.gridSpace W 0 false 0 0).principalForms (T_types.μ false 0 0)
          (T_types.e false 0 0) (fun w : D.auxiliaryPrimePlaces ↦ w.val))
        (g : finiteAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e))),
        letI : Fintype (∀ w : D.auxiliaryPrimePlaces,
            GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E))) :=
          Fintype.ofFinite _
        (lowerChain h₄ h₇ W T_types hπ hu hi hv hμ he υ ξ hχ θ hθ
            (D.goodProjTranslate (D.gridSpace W 0 false 0 0) (T_types.μ false 0 0)
              (T_types.e false 0 0) T s z).val).val.val g =
          ∑ t, ((Nat.card (∀ w : D.auxiliaryPrimePlaces,
              GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E))) : ℂ) *
              (D.goodIdempotent T (D.GridIndex false 0 0)).coeff t) •
            (lowerChain h₄ h₇ W T_types hπ hu hi hv hμ he υ ξ hχ θ hθ z).val.val
              (g * (γ (t * s)).val) := by
  classical
  choose γ _ _ hγ using fun s ↦
    exists_toRepresentation_lowerChain_eq_principalRep h₄ h₇ W T_types hπ hu hi hv hμ he hυ ξ
      hχ θ hθ s
  refine ⟨γ, fun s z g ↦ ?_⟩
  let : Fintype (∀ w : D.auxiliaryPrimePlaces,
      GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E))) :=
    Fintype.ofFinite _
  rw [coe_goodProjTranslate_apply, map_smul, Representation.asAlgebraHom_eq_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Submodule.coe_smul,
    Submodule.coe_sum, Pi.smul_apply, Finset.sum_apply, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← mul_apply_eq_comp, ← map_mul, hγ (t * s) z, Subrepresentation.coe_toRepresentation_apply,
    Representation.coe_coind_apply]

/-- **Gauge integrality under `goodProjTranslate`.** Let `W' = WeylCoord (fun _ ↦ n) μ` and let
`eqv : D.GridIndex false 0 (2 ^ D.e) ≃ Fin n`. For any prime `p`, normed field `F` over `ℚ_[p]`,
embedding `j : ℂ →+* F`, scalar `c : ℂ`, `m`-fold twist `ξ`, and `s ∈ G₀`: if the scaled
lower-chain lift `c • lowerChain ξ z` has Weyl gauge at most `1` at every finite adelic point `g`,
then so does `c • lowerChain ξ (goodProjTranslate s z)`. -/
theorem weylGauge_lowerChain_goodProjTranslate_le_one
    {n : ℕ} (eqv : D.GridIndex false 0 (2 ^ D.e) ≃ Fin n)
    (μ : InfinitePlace E → YoungDiagram) [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]
    (e_wt : InfinitePlace E → ℤ)
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)))
      (WeylCoord (fun _ : InfinitePlace E ↦ n) μ)}
    {v : WeylCoord (fun _ : InfinitePlace E ↦ n) μ}
    (hπ : ∀ w : WeylCoord (fun _ : InfinitePlace E ↦ n) μ,
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : WeylCoord (fun _ : InfinitePlace E ↦ n) μ))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T_types.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T_types.e false 0 (2 ^ D.e) = fun z ↦
      (Module.finrank ℂ (WeylCoord (fun _ : InfinitePlace E ↦ n) μ) : ℂ) * ⟪v, π z v⟫_ℂ)
    {e_υ : InfinitePlace E → ℤ} {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) e_υ 1 υ)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j))
    {T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ}
    (hT : ∀ w (Q : Polynomial (ResidueField (w.val.adicCompletionIntegers E))), Irreducible Q →
      Q.natDegree ≤ Fintype.card (D.GridIndex false 0 0) →
        Set.InjOn (T w) {y | y ^ (Nat.card (ResidueField (w.val.adicCompletionIntegers E)) ^
          Q.natDegree - 1) = 1})
    {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (j : ℂ →+* F) (c : ℂ)
    (s : ∀ w : D.auxiliaryPrimePlaces,
      GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E)))
    (z : (D.gridSpace W 0 false 0 0).principalForms (T_types.μ false 0 0)
      (T_types.e false 0 0) (fun w : D.auxiliaryPrimePlaces ↦ w.val))
    (h_int : ∀ g : finiteAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e)),
      weylGauge (N := fun _ ↦ n) j μ e_wt
        (padicComponents p fun τ ↦
          j.comp (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ)))
        (finiteAdelicUnitaryGroup.reindexEquiv E eqv g)
        (c • (lowerChain h₄ h₇ W T_types hπ hu hi hv hμ he υ ξ hχ θ hθ z).val.val g).coords ≤ 1)
    (g : finiteAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e))) :
    weylGauge (N := fun _ ↦ n) j μ e_wt
      (padicComponents p fun τ ↦
        j.comp (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ)))
      (finiteAdelicUnitaryGroup.reindexEquiv E eqv g)
      (c • (lowerChain h₄ h₇ W T_types hπ hu hi hv hμ he υ ξ hχ θ hθ
        (D.goodProjTranslate (D.gridSpace W 0 false 0 0) (T_types.μ false 0 0)
          (T_types.e false 0 0) T s z).val).val.val g).coords ≤ 1 := by
  classical
  have : IsUltrametricDist F := .of_normedAlgebra ℚ_[p]
  obtain ⟨γ, hγ⟩ := exists_lowerChain_goodProjTranslate_apply h₄ h₇ W T_types hπ hu hi hv hμ he hυ
    ξ hχ θ hθ T
  let : Fintype (∀ w : D.auxiliaryPrimePlaces,
      GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E))) :=
    Fintype.ofFinite _
  have hval : (c • (lowerChain h₄ h₇ W T_types hπ hu hi hv hμ he υ ξ hχ θ hθ
        (D.goodProjTranslate (D.gridSpace W 0 false 0 0) (T_types.μ false 0 0)
          (T_types.e false 0 0) T s z).val).val.val g).coords =
      ∑ t, ((Nat.card (∀ w : D.auxiliaryPrimePlaces,
          GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E))) : ℂ) *
          (D.goodIdempotent T (D.GridIndex false 0 0)).coeff t) •
        (c • (lowerChain h₄ h₇ W T_types hπ hu hi hv hμ he υ ξ hχ θ hθ z).val.val
          (g * (γ (t * s)).val)).coords := by
    rw [hγ s z g, Finset.smul_sum]
    have hsum : ∀ (s' : Finset (∀ w : D.auxiliaryPrimePlaces,
        GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E))))
        (f : _ → WeylCoord (fun _ : InfinitePlace E ↦ n) μ),
        (∑ t ∈ s', f t).coords = ∑ t ∈ s', (f t).coords := fun s' f ↦ by
      induction s' using Finset.induction_on with
      | empty => simp
      | insert a s' ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, WeylCoord.coords_add, ih]
    rw [hsum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [smul_comm, WeylCoord.coords_smul]
  rw [hval]
  have hna : IsNonarchimedean (weylGauge (N := fun _ ↦ n) j μ e_wt
      (padicComponents p fun τ ↦
        j.comp (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ)))
      (finiteAdelicUnitaryGroup.reindexEquiv E eqv g)) :=
    fun a b ↦ isNonarchimedean_weylGauge _ a b
  obtain ⟨t, ht⟩ := hna.finset_image_add
    (fun t ↦ ((Nat.card (∀ w : D.auxiliaryPrimePlaces,
        GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E))) : ℂ) *
        (D.goodIdempotent T (D.GridIndex false 0 0)).coeff t) •
      (c • (lowerChain h₄ h₇ W T_types hπ hu hi hv hμ he υ ξ hχ θ hθ z).val.val
        (g * (γ (t * s)).val)).coords)
    Finset.univ (fun _ ↦ by rw [map_zero]; exact apply_nonneg _ _)
  refine ht.2.trans ?_
  rw [weylGauge_smul]
  have hid := D.isIdempotentElem_goodIdempotent hT
  have hcent : D.goodIdempotent T (D.GridIndex false 0 0) ∈
      Subring.center (MonoidAlgebra ℂ _) :=
    Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp (D.goodIdempotent_mem_center T _))
  have hint_coeff : IsIntegral ℤ ((Nat.card (∀ w : D.auxiliaryPrimePlaces,
      GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E))) : ℂ) *
      (D.goodIdempotent T (D.GridIndex false 0 0)).coeff t) :=
    hid.isIntegral_card_mul_coeff hcent t
  have hnorm_le : ‖j ((Nat.card (∀ w : D.auxiliaryPrimePlaces,
      GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E))) : ℂ) *
      (D.goodIdempotent T (D.GridIndex false 0 0)).coeff t)‖ ≤ 1 :=
    RingHom.mem_integralScalarSubring.mp
      (j.mem_integralScalarSubring_of_isIntegral (fun _ _ _ ↦ norm_pow _ _) hint_coeff)
  have hk_int : finiteAdelicUnitaryGroup.reindexEquiv E eqv (γ (t * s)).val ∈
      integralOn E (Fin n) (Set.range fun τ ↦ (j.comp
        (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ))).padicPrime p) :=
    integralAdelicUnitaryGroup_le_integralOn _
      ((finiteAdelicUnitaryGroup.reindexEquiv_mem_integralAdelicUnitaryGroup_iff eqv).mpr
        (γ (t * s)).prop)
  have hgauge_le : weylGauge (N := fun _ ↦ n) j μ e_wt
      (padicComponents p fun τ ↦
        j.comp (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ)))
      (finiteAdelicUnitaryGroup.reindexEquiv E eqv g)
      (c • (lowerChain h₄ h₇ W T_types hπ hu hi hv hμ he υ ξ hχ θ hθ z).val.val
        (g * (γ (t * s)).val)).coords ≤ 1 := by
    rw [← weylGauge_padicComponents_mul p _ (finiteAdelicUnitaryGroup.reindexEquiv E eqv g) hk_int,
      ← map_mul]
    exact h_int (g * (γ (t * s)).val)
  exact (mul_le_of_le_one_left (apply_nonneg _ _) hnorm_le).trans hgauge_le

/-- **Archimedean class-sum bound for `goodProjTranslate` on `lowerChain`.** At the trivial twist,
for any `σ : ℂ ≃+* ℂ` and `σ`-semilinear map `c : W' →ₛₗ[σ.toRingHom] E'` into a complex
seminormed space `E'`, if `‖c ((lowerChain 1 z) g)‖ ^ 2 ≤ exp B` for every finite adelic point `g`,
then the class sum over `Γ(Y_m) \ G_f(Y_m) / J_1` of
`‖c ((lowerChain 1 (goodProjTranslate s z)) g)‖ ^ 2` is at most `exp (x ^ 99 + B)`. -/
theorem doubleCosetClassSum_norm_sq_lowerChain_goodProjTranslate_le
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) W'}
    (hπ : ∀ w : W',
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : W'))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T_types.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T_types.e false 0 (2 ^ D.e) = fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)
    {e_υ : InfinitePlace E → ℤ} {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) e_υ 1 υ)
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
        D.gridChar υ (1 : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j))
    {T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ}
    (hT : ∀ w (Q : Polynomial (ResidueField (w.val.adicCompletionIntegers E))), Irreducible Q →
      Q.natDegree ≤ Fintype.card (D.GridIndex false 0 0) →
        Set.InjOn (T w) {y | y ^ (Nat.card (ResidueField (w.val.adicCompletionIntegers E)) ^
          Q.natDegree - 1) = 1})
    {E' : Type*} [SeminormedAddCommGroup E'] [Module ℂ E'] [IsBoundedSMul ℂ E']
    {σ : ℂ ≃+* ℂ} (c : W' →ₛₗ[σ.toRingHom] E')
    (s : ∀ w : D.auxiliaryPrimePlaces,
      GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E)))
    (z : (D.gridSpace W 0 false 0 0).principalForms (T_types.μ false 0 0)
      (T_types.e false 0 0) (fun w : D.auxiliaryPrimePlaces ↦ w.val))
    {B : ℝ}
    (hB : ∀ g : finiteAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e)),
      ‖c ((lowerChain h₄ h₇ W T_types hπ hu hi hv hμ he υ
        (1 : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) hχ θ hθ z).val.val g)‖ ^ 2 ≤
        Real.exp B) :
    doubleCosetClassSum
        (D.gridSpace W 0 false 0 (2 ^ D.e)).finiteRationalPoints
        (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) 1)
        (fun g ↦ ‖c ((lowerChain h₄ h₇ W T_types hπ hu hi hv hμ he υ
          (1 : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) hχ θ hθ
          (D.goodProjTranslate (D.gridSpace W 0 false 0 0) (T_types.μ false 0 0)
            (T_types.e false 0 0) T s z).val).val.val g)‖ ^ 2) ≤
      Real.exp ((x : ℝ) ^ 99 + B) := by
  classical
  have hcard_end : Fintype.card (D.GridIndex false 0 (2 ^ D.e)) ≤
      2 * (3 ^ D.e' + 1 - 2 ^ D.e + 2 ^ D.e * (5 * 3 ^ D.e' + 1)) := by
    have h1 := D.chainLength_le_rank
    have h2 : Fintype.card (D.GridIndex false 0 (2 ^ D.e)) =
        3 ^ D.e' + 2 ^ D.e * (5 * 3 ^ D.e') := by
      rw [← Nat.card_eq_fintype_card, GridIndex, ThetaLift.card_gridIndex]
      simp only [Bool.toNat_false, add_zero, tsub_zero, zero_mul, zero_add]
      rw [D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow]
    have h3 : 2 ^ D.e * (5 * 3 ^ D.e') + 2 ^ D.e = 2 ^ D.e * (5 * 3 ^ D.e' + 1) := by ring
    omega
  obtain ⟨hfin_std, hclass_std⟩ :=
    D.finite_and_natCard_doubleCosetQuotient_standard_le_exp_of_principalUnitaryLevel_le
      hcard_end D.principalUnitaryLevel_le_chainLevel_one
  rw [D.finiteRationalPoints_gridSpace_lowerChain_end W]
  let : Finite (DoubleCoset.Quotient
      ((FramedHermitianSpace.standard E (D.GridIndex false 0 (2 ^ D.e))).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e))))
      (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) 1)) := hfin_std
  let : Fintype (∀ w : D.auxiliaryPrimePlaces,
      GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E))) :=
    Fintype.ofFinite _
  have hcard0 : Fintype.card (D.GridIndex false 0 0) = 3 ^ D.e' := by
    rw [← Nat.card_eq_fintype_card, GridIndex, ThetaLift.card_gridIndex]
    simp only [Bool.toNat_false, add_zero, tsub_zero, zero_mul]
    exact D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow
  let e₀ : D.GridIndex false 0 0 ≃ Fin (3 ^ D.e') := Fintype.equivFinOfCardEq hcard0
  let equiv : (∀ w : D.auxiliaryPrimePlaces,
      GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E))) ≃
      (∀ w : D.auxiliaryPrimePlaces,
        GL (Fin (3 ^ D.e')) (ResidueField (w.val.adicCompletionIntegers E))) :=
    Equiv.piCongrRight fun _ ↦ (GeneralLinearGroup.reindex _ e₀).toEquiv
  choose γ _ _ hγ using fun t ↦
    exists_toRepresentation_lowerChain_eq_principalRep h₄ h₇ W T_types hπ hu hi hv hμ he hυ
      (1 : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) hχ θ hθ t
  let F_map : (D.gridSpace W 0 false 0 0).principalForms (T_types.μ false 0 0)
      (T_types.e false 0 0) (fun w : D.auxiliaryPrimePlaces ↦ w.val) →ₗ[ℂ]
      finiteAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e)) → W' :=
    { toFun := fun y g ↦
        (lowerChain h₄ h₇ W T_types hπ hu hi hv hμ he υ
          (1 : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) hχ θ hθ y).val.val g
      map_add' := fun y₁ y₂ ↦ by ext g; simp
      map_smul' := fun a y ↦ by ext g; simp }
  have hcent : D.goodIdempotent T (D.GridIndex false 0 0) ∈
      Subring.center (MonoidAlgebra ℂ _) :=
    Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp (D.goodIdempotent_mem_center T _))
  simpa only [coe_goodProjTranslate_apply, Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ,
      F_map, LinearMap.coe_mk, AddHom.coe_mk] using
    D.doubleCosetClassSum_norm_sq_lift_card_nsmul_asAlgebraHom_apply_le
      (fun w : D.auxiliaryPrimePlaces ↦ ResidueField (w.val.adicCompletionIntegers E))
      hclass_std D.prod_natCard_residueField_auxiliaryPrimePlaces_le equiv
      ((D.gridSpace W 0 false 0 0).principalRep (T_types.μ false 0 0) (T_types.e false 0 0)
        (D.residuePi_auxiliaryPrimePlaces_surjective _))
      F_map (γ := fun t ↦ (γ t).val)
      (D.isIdempotentElem_goodIdempotent hT) hcent c s z
      (fun t g ↦ by
        simp only [F_map, LinearMap.coe_mk, AddHom.coe_mk, hγ t z,
          Subrepresentation.coe_toRepresentation_apply, Representation.coe_coind_apply])
      hB

end LowerChain

end TauCeti.OneSidedBound.AdmissibleData
