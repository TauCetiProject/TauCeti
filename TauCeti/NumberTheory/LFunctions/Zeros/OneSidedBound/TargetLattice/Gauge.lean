/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Lower.Lift
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms.TwistedLattice
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Reindex
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# The gauge target lattice of the lower chain on good forms

Let `D` be admissible data with chain length `m = 2 ^ D.e`, and let `ξ` run over the `m`-fold twists
of its host field `E = P.hostField (22 * D.e)` at level `p₀ p₁ N`. At the end `j = m` of the lower
chain, the space `Y_m = D.gridSpace W 0 false 0 m` is definite with signs `1`, Gram matrix `1`, and
frame `1`: along any equivalence `eqv : D.GridIndex false 0 m ≃ Fin n`, it is transported to the
standard definite space `FramedHermitianSpace.standard E (Fin n)`, carrying the level
`D.chainLevel (D.lowerChainBlockNumber m) ξ` and character `D.chainLevelChar _ ξ` to those for the
reindexed block numbering `D.lowerChainBlockNumber m ∘ eqv.symm`.

Restricting `TauCeti.OneSidedBound.AdmissibleData.lowerChainAtLevel` to the good forms
`D.goodForms` on `Y_0` and transporting its values along `eqv` gives the family of lifts
`TauCeti.OneSidedBound.AdmissibleData.lowerChainOnGoodForms` into the algebraic modular forms of
Schur–Weyl weight `(μ, e)` on `FramedHermitianSpace.standard E (Fin n)`. Applying
`TauCeti.CMType.twistedLatticeOfIntegralForms` to this family assembles the §5.1 **target lattice**
`TauCeti.OneSidedBound.AdmissibleData.targetLattice` on the good forms: a good form is integral at
a prime-adic pair `ι` exactly when, for every `m`-fold twist `ξ` allowed at the prime of `ι` (i.e.
with norm of its modulus prime to it), its transported lower chain lift is a form of gauge at most
`1` at every finite adelic point (`mem_integralVectors_targetLattice_iff`).

Gauge integrality of a lift is a supremum over all finite adelic points, not a test at chosen class
representatives, so it is insensitive to that choice. The sibling `TauCeti.OneSidedBound`
`.AdmissibleData.chainTargetLattice` of the parent file reads integrality through the Weyl
coordinates of the values at the representatives `q.out` instead; the two agree when the level is
integral at the induced primes *and* those representatives are themselves integral there, since
that is exactly the hypothesis of `TauCeti.CMType.mem_integralFormsOfLevel_iff_forall_rep` by which
the gauge condition reduces to a coordinate test. The gauge condition needs neither hypothesis.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.lowerChainOnGoodForms`: the lower chain `lowerChainAtLevel`
  restricted to `D.goodForms` on `Y_0` and transported along `eqv` to the standard definite space
  on `Fin n` with `CMType.schurWeightRep`.
* `TauCeti.OneSidedBound.AdmissibleData.targetLattice`: the §5.1 twisted lattice on `D.goodForms`
  assembled from `lowerChainOnGoodForms` with gauge integrality.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.adelicFunction_lowerChainOnGoodForms_reindexEquivOfEq`:
  the adelic scalar coefficient with `v` of the transported lower chain at the reindexed adelic
  point is `lowerChainUpTo` at the original adelic point.
* `TauCeti.OneSidedBound.AdmissibleData.inner_v_lowerChainOnGoodForms_apply`: the `v`-component of
  the transported lower chain at `g` is the scalar lower chain `lowerChainUpTo` at the reindexed
  finite adelic point.
* `TauCeti.OneSidedBound.AdmissibleData.mem_integralVectors_targetLattice_iff`: a good form is
  integral at a pair `ι` exactly when, for every twist allowed at its prime, its transported lower
  chain lift is a gauge-integral form of that chain level and character.

## Provenance

The lattice follows `New.Data.targetLattice` and `New.Data.mem_integralVectors_targetLattice` of
`New/Reduction/IntegralTargetForms.lean`, in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsLocalRing Matrix MeasureTheory
open NumberField TauCeti.DualWeylModule TauCeti.GlobalNumberFields
open scoped InnerProductSpace NNReal NumberField.AdeleRing

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)
local notation "Twists" => MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e)
local notation "U" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (ideleNormMap (maximalRealSubfield (P.hostField (22 * D.e))) (P.hostField (22 * D.e))))

/-! ### The reindexed Schur–Weyl representation on `Y_m` -/

private theorem gridSign_lowerChain_end_comp_symm {n : ℕ}
    (eqv : D.GridIndex false 0 (2 ^ D.e) ≃ Fin n) :
    D.gridSign false 0 0 (2 ^ D.e) ∘ eqv.symm = 1 := by
  rw [D.gridSign_lowerChain_end]
  rfl

private def reindexedSchurWeightRep [DecidableEq (InfinitePlace E)] {n : ℕ}
    (eqv : D.GridIndex false 0 (2 ^ D.e) ≃ Fin n)
    (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] :
    ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)))
      (WeylCoord (fun _ : InfinitePlace E ↦ n) μ) :=
  Representation.toContRepresentation <|
    ((P.hostCMType (22 * D.e)).schurWeightRep n μ e).comp
      (infiniteAdelicUnitaryGroup.reindexEquiv E eqv
        (D.gridSign_lowerChain_end_comp_symm eqv)).toMonoidHom

private theorem continuous_reindexedSchurWeightRep [DecidableEq (InfinitePlace E)] {n : ℕ}
    (eqv : D.GridIndex false 0 (2 ^ D.e) ≃ Fin n)
    (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]
    (w : WeylCoord (fun _ : InfinitePlace E ↦ n) μ) :
    Continuous fun z ↦ D.reindexedSchurWeightRep eqv μ e z w :=
  (((P.hostCMType (22 * D.e)).continuous_schurWeightRep_apply n μ e w).comp
    (infiniteAdelicUnitaryGroup.reindexEquiv E eqv
      (D.gridSign_lowerChain_end_comp_symm eqv)).continuous).congr fun z ↦ by
    simp [reindexedSchurWeightRep, Representation.toContRepresentation_apply]

private theorem isUnitary_reindexedSchurWeightRep [DecidableEq (InfinitePlace E)] {n : ℕ}
    (eqv : D.GridIndex false 0 (2 ^ D.e) ≃ Fin n)
    (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] :
    (D.reindexedSchurWeightRep eqv μ e).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).2 fun z x ↦ by
    simp [reindexedSchurWeightRep, Representation.toContRepresentation_apply]

private theorem isIrreducible_reindexedSchurWeightRep [DecidableEq (InfinitePlace E)] {n : ℕ}
    (eqv : D.GridIndex false 0 (2 ^ D.e) ≃ Fin n)
    {μ : InfinitePlace E → YoungDiagram} (hμ_rows : ∀ τ, (μ τ).colLen 0 ≤ n)
    (e : InfinitePlace E → ℤ) [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] :
    (D.reindexedSchurWeightRep eqv μ e).toRepresentation.IsIrreducible := by
  rw [reindexedSchurWeightRep, Representation.toContRepresentation_toRepresentation]
  exact (MonoidHom.isIrreducible_comp_surjective_iff _
    (infiniteAdelicUnitaryGroup.reindexEquiv E eqv
      (D.gridSign_lowerChain_end_comp_symm eqv)).surjective _).2
    ((P.hostCMType (22 * D.e)).isIrreducible_schurWeightRep hμ_rows e)

/-! ### Transporting level forms on `Y_m` to the standard space on `Fin n` -/

private theorem transportLowerChainForm_equivariant [DecidableEq (InfinitePlace E)]
    (W : WeilData (P.hostCMType (22 * D.e))) {n : ℕ}
    (eqv : D.GridIndex false 0 (2 ^ D.e) ≃ Fin n)
    (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] (ξ : Twists)
    (φ : (D.gridSpace W 0 false 0 (2 ^ D.e)).algebraicModularFormsOfLevel
      (D.reindexedSchurWeightRep eqv μ e).toRepresentation
      (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
      (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ))
    (γ : unitaryGroupOf (FramedHermitianSpace.standard E (Fin n)).gram)
    (g : finiteAdelicUnitaryGroup E (Fin n)) :
    φ.val.val ((finiteAdelicUnitaryGroup.reindexEquiv E eqv).symm
        ((FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding γ * g)) =
      (FramedHermitianSpace.standard E (Fin n)).coefficientRep
        ((P.hostCMType (22 * D.e)).schurWeightRep n μ e) γ
        (φ.val.val ((finiteAdelicUnitaryGroup.reindexEquiv E eqv).symm g)) := by
  let γ' : unitaryGroupOf (D.gridSpace W 0 false 0 (2 ^ D.e)).gram :=
    ⟨eqv.symm.reindexGL E γ, by
      rw [D.gram_gridSpace_lowerChain_end W]
      have h1 : Matrix.reindex eqv.symm eqv.symm (1 : Matrix (Fin n) (Fin n) E) = 1 := by
        rw [Matrix.reindex_apply, Matrix.submatrix_one_equiv]
      rw [← h1, Equiv.reindexGL_mem_unitaryGroupOf_iff]
      simpa [FramedHermitianSpace.gram_standard] using γ.prop⟩
  have hfin : (finiteAdelicUnitaryGroup.reindexEquiv E eqv).symm
      ((FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding γ) =
      (D.gridSpace W 0 false 0 (2 ^ D.e)).finiteRationalEmbedding γ' := by
    apply Subtype.ext
    rw [finiteAdelicUnitaryGroup.coe_reindexEquiv_symm,
      FramedHermitianSpace.coe_finiteRationalEmbedding_standard,
      FramedHermitianSpace.coe_finiteRationalEmbedding,
      D.frame_gridSpace_lowerChain_end W, Prod.snd_one, inv_one, one_mul, mul_one]
    apply Units.ext
    ext i j
    simp [γ', Equiv.coe_reindexGL, GeneralLinearGroup.map_apply]
  have hinf : infiniteAdelicUnitaryGroup.reindexEquiv E eqv
      (D.gridSign_lowerChain_end_comp_symm eqv)
      ((D.gridSpace W 0 false 0 (2 ^ D.e)).infiniteRationalEmbedding γ') =
      (FramedHermitianSpace.standard E (Fin n)).infiniteRationalEmbedding γ := by
    apply Subtype.ext
    rw [infiniteAdelicUnitaryGroup.coe_reindexEquiv,
      FramedHermitianSpace.coe_infiniteRationalEmbedding_standard,
      FramedHermitianSpace.coe_infiniteRationalEmbedding,
      D.frame_gridSpace_lowerChain_end W, Prod.fst_one, inv_one, one_mul, mul_one]
    apply Units.ext
    ext i j
    simp [γ', Equiv.coe_reindexGL, GeneralLinearGroup.map_apply]
  rw [map_mul, hfin, φ.val.prop γ']
  simp only [FramedHermitianSpace.coefficientRep_apply, reindexedSchurWeightRep,
    Representation.toContRepresentation_toRepresentation, MonoidHom.comp_apply]
  exact congrArg (fun z ↦ (P.hostCMType (22 * D.e)).schurWeightRep n μ e z _) hinf

private theorem transportLowerChainForm_mem [DecidableEq (InfinitePlace E)]
    (W : WeilData (P.hostCMType (22 * D.e))) {n : ℕ}
    (eqv : D.GridIndex false 0 (2 ^ D.e) ≃ Fin n)
    (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] (ξ : Twists)
    (φ : (D.gridSpace W 0 false 0 (2 ^ D.e)).algebraicModularFormsOfLevel
      (D.reindexedSchurWeightRep eqv μ e).toRepresentation
      (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
      (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ)) :
    (⟨fun g ↦ φ.val.val ((finiteAdelicUnitaryGroup.reindexEquiv E eqv).symm g),
      D.transportLowerChainForm_equivariant W eqv μ e ξ φ⟩ :
      Representation.coindV
        (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
        ((FramedHermitianSpace.standard E (Fin n)).coefficientRep
          ((P.hostCMType (22 * D.e)).schurWeightRep n μ e))) ∈
      (FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevel
        ((P.hostCMType (22 * D.e)).schurWeightRep n μ e)
        (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)
        (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ) := by
  rw [FramedHermitianSpace.mem_algebraicModularFormsOfLevel_iff]
  obtain ⟨hsmooth, hlev⟩ :=
    ((D.gridSpace W 0 false 0 (2 ^ D.e)).mem_algebraicModularFormsOfLevel_iff _).1 φ.prop
  refine ⟨?_, fun k g ↦ ?_⟩
  · rw [FramedHermitianSpace.mem_algebraicModularForms_iff] at hsmooth ⊢
    obtain ⟨U₀, hU₀⟩ := hsmooth
    refine ⟨⟨U₀.toSubgroup.comap (finiteAdelicUnitaryGroup.reindexEquiv E eqv).symm.toMonoidHom,
      U₀.isOpen.preimage (finiteAdelicUnitaryGroup.reindexEquiv E eqv).symm.continuous⟩,
      fun u hu g ↦ ?_⟩
    dsimp only
    rw [map_mul]
    exact hU₀ _ hu _
  · dsimp only
    rw [map_mul]
    have hk' := D.mem_chainLevel_comp_symm eqv (D.lowerChainBlockNumber (2 ^ D.e)) ξ k.prop
    rw [hlev ⟨_, hk'⟩, D.chainLevelChar_comp_symm eqv (D.lowerChainBlockNumber (2 ^ D.e)) ξ k]

private def transportLowerChainForm [DecidableEq (InfinitePlace E)]
    (W : WeilData (P.hostCMType (22 * D.e))) {n : ℕ}
    (eqv : D.GridIndex false 0 (2 ^ D.e) ≃ Fin n)
    (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] (ξ : Twists) :
    (D.gridSpace W 0 false 0 (2 ^ D.e)).algebraicModularFormsOfLevel
        (D.reindexedSchurWeightRep eqv μ e).toRepresentation
        (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
        (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ) →ₗ[ℂ]
      (FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevel
        ((P.hostCMType (22 * D.e)).schurWeightRep n μ e)
        (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)
        (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ) where
  toFun φ :=
    ⟨⟨fun g ↦ φ.val.val ((finiteAdelicUnitaryGroup.reindexEquiv E eqv).symm g),
      D.transportLowerChainForm_equivariant W eqv μ e ξ φ⟩,
      D.transportLowerChainForm_mem W eqv μ e ξ φ⟩
  map_add' _ _ := by ext g; rfl
  map_smul' _ _ := by ext g; rfl

/-! ### The §5.1 target lattice on `goodForms` -/

variable [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  {ζ₄ ζ₇ : P.hostField (22 * D.e)} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (W : WeilData (P.hostCMType (22 * D.e))) (T : D.TriangleTypes)
  {n : ℕ} (eqv : D.GridIndex false 0 (2 ^ D.e) ≃ Fin n)
  (μ : InfinitePlace (P.hostField (22 * D.e)) → YoungDiagram)
  (e : InfinitePlace (P.hostField (22 * D.e)) → ℤ)
  [∀ τ : InfinitePlace (P.hostField (22 * D.e)), DecidableEq (BoundedSSYT n (μ τ))]
  (hμ_rows : ∀ τ, (μ τ).colLen 0 ≤ n)
  {v : WeylCoord (fun _ : InfinitePlace (P.hostField (22 * D.e)) ↦ n) μ} (hv : ‖v‖ = 1)
  (hμ : T.μ false 0 (2 ^ D.e) =
    haarProb (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) (D.gridSign false 0 0 (2 ^ D.e))))
  (he : T.e false 0 (2 ^ D.e) = fun z ↦
    (Module.finrank ℂ (WeylCoord (fun _ : InfinitePlace (P.hostField (22 * D.e)) ↦ n) μ) : ℂ) *
      ⟪v, (P.hostCMType (22 * D.e)).schurWeightRep n μ e
        (infiniteAdelicUnitaryGroup.reindexEquiv (P.hostField (22 * D.e)) eqv
          (by rw [D.gridSign_lowerChain_end]; rfl) z) v⟫_ℂ)
  {eυ : InfinitePlace (P.hostField (22 * D.e)) → ℤ}
  {υ : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
    (ideleNormMap (maximalRealSubfield (P.hostField (22 * D.e)))
      (P.hostField (22 * D.e)))) →ₜ* Circle}
  (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) eυ 1 υ)
  (θ : ∀ j, W.spaceOfData
    (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
  (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
    ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j))
  (T_good : ∀ w : D.auxiliaryPrimePlaces,
    MulChar (AlgebraicClosure
      (ResidueField (w.val.adicCompletionIntegers (P.hostField (22 * D.e))))) ℂ)

/-- **The lower chain on good forms, transported to the standard definite space on `Fin n`:**
restricts `lowerChainAtLevel` to `D.goodForms` on `Y_0` and transports its values along `eqv` to
algebraic modular forms of Schur–Weyl weight `(μ, e)` on `FramedHermitianSpace.standard E (Fin n)`
of level `D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ` and character
`D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ`. -/
def lowerChainOnGoodForms (ξ : Twists)
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1) :
    D.goodForms (D.gridSpace W 0 false 0 0) (T.μ false 0 0) (T.e false 0 0) T_good →ₗ[ℂ]
      (FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevel
        ((P.hostCMType (22 * D.e)).schurWeightRep n μ e)
        (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)
        (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ) :=
  (D.transportLowerChainForm W eqv μ e ξ) ∘ₗ
    (lowerChainAtLevel h₄ h₇ W T
      (D.continuous_reindexedSchurWeightRep eqv μ e)
      (D.isUnitary_reindexedSchurWeightRep eqv μ e)
      (D.isIrreducible_reindexedSchurWeightRep eqv hμ_rows e)
      hv hμ (he.trans (funext fun z ↦ by
        simp [reindexedSchurWeightRep, Representation.toContRepresentation_apply]))
      hυ ξ hχ θ hθ) ∘ₗ
    (D.goodForms (D.gridSpace W 0 false 0 0) (T.μ false 0 0) (T.e false 0 0) T_good).subtype

/-- The adelic scalar coefficient with `v` of `lowerChainOnGoodForms` at the reindexed adelic
point is the scalar lower chain `lowerChainUpTo` at the original adelic point. -/
theorem adelicFunction_lowerChainOnGoodForms_reindexEquivOfEq (ξ : Twists)
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (y : D.goodForms (D.gridSpace W 0 false 0 0) (T.μ false 0 0) (T.e false 0 0) T_good)
    (h : D.gridSign false 0 0 (2 ^ D.e) ∘ eqv.symm = 1)
    (g : adelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) :
    Representation.adelicFunction ((P.hostCMType (22 * D.e)).schurWeightRep n μ e)
        (innerSL ℂ v).toLinearMap
        (D.lowerChainOnGoodForms h₄ h₇ W T eqv μ e hμ_rows hv hμ he hυ θ hθ T_good ξ hχ y).val.val
        (adelicUnitaryGroup.reindexEquivOfEq E eqv h g) =
      (lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e) y.val).val g := by
  have hinf : adelicUnitaryGroup.infinitePart E 1
        (adelicUnitaryGroup.reindexEquivOfEq E eqv h g) =
      infiniteAdelicUnitaryGroup.reindexEquiv E eqv h (adelicUnitaryGroup.infinitePart E _ g) := by
    apply Subtype.ext
    simp [adelicUnitaryGroup.coe_infinitePart]
  have hfin : adelicUnitaryGroup.finitePart E 1
        (adelicUnitaryGroup.reindexEquivOfEq E eqv h g) =
      finiteAdelicUnitaryGroup.reindexEquiv E eqv (adelicUnitaryGroup.finitePart E _ g) := by
    apply Subtype.ext
    simp [adelicUnitaryGroup.coe_finitePart]
  have hsc := congrFun (D.scalarCoefficient_lowerChain h₄ h₇ W T
    (D.continuous_reindexedSchurWeightRep eqv μ e)
    (D.isUnitary_reindexedSchurWeightRep eqv μ e)
    (D.isIrreducible_reindexedSchurWeightRep eqv hμ_rows e)
    hv hμ (he.trans (funext fun z ↦ by
      simp [reindexedSchurWeightRep, Representation.toContRepresentation_apply]))
    υ ξ hχ θ hθ y.val) g
  rw [FramedHermitianSpace.scalarCoefficient_apply, Representation.adelicFunction_apply] at hsc
  rw [Representation.adelicFunction_apply, hinf, hfin]
  have hval :
      (D.lowerChainOnGoodForms h₄ h₇ W T eqv μ e hμ_rows hv hμ he hυ θ hθ T_good ξ hχ y).val.val
        (finiteAdelicUnitaryGroup.reindexEquiv E eqv (adelicUnitaryGroup.finitePart E _ g)) =
      (lowerChain h₄ h₇ W T
        (D.continuous_reindexedSchurWeightRep eqv μ e)
        (D.isUnitary_reindexedSchurWeightRep eqv μ e)
        (D.isIrreducible_reindexedSchurWeightRep eqv hμ_rows e)
        hv hμ (he.trans (funext fun z ↦ by
          simp [reindexedSchurWeightRep, Representation.toContRepresentation_apply]))
        υ ξ hχ θ hθ y.val).val.val (adelicUnitaryGroup.finitePart E _ g) := by
    change (lowerChainAtLevel h₄ h₇ W T _ _ _ _ _ _ _ _ _ _ _ y.val).val.val
      ((finiteAdelicUnitaryGroup.reindexEquiv E eqv).symm
        (finiteAdelicUnitaryGroup.reindexEquiv E eqv (adelicUnitaryGroup.finitePart E _ g))) = _
    rw [ContinuousMulEquiv.symm_apply_apply, coe_lowerChainAtLevel_apply]
  rw [hval, ← map_inv]
  simpa [reindexedSchurWeightRep, Representation.toContRepresentation_toRepresentation] using hsc

/-- The `v`-component of `lowerChainOnGoodForms` at `g` is the scalar lower chain `lowerChainUpTo`
evaluated at the reindexed finite adelic point. -/
theorem inner_v_lowerChainOnGoodForms_apply (ξ : Twists)
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (y : D.goodForms (D.gridSpace W 0 false 0 0) (T.μ false 0 0) (T.e false 0 0) T_good)
    (g : finiteAdelicUnitaryGroup E (Fin n)) :
    ⟪v, (D.lowerChainOnGoodForms h₄ h₇ W T eqv μ e hμ_rows hv hμ he hυ θ hθ T_good ξ hχ y).val.val
        g⟫_ℂ =
      (lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e) y.val).val
        (adelicUnitaryGroup.ofFinite E _
          ((finiteAdelicUnitaryGroup.reindexEquiv E eqv).symm g)) := by
  have h := D.adelicFunction_lowerChainOnGoodForms_reindexEquivOfEq h₄ h₇ W T eqv μ e hμ_rows hv hμ
    he hυ θ hθ T_good ξ hχ y (D.gridSign_lowerChain_end_comp_symm eqv)
    (adelicUnitaryGroup.ofFinite E _ ((finiteAdelicUnitaryGroup.reindexEquiv E eqv).symm g))
  have hpt : adelicUnitaryGroup.reindexEquivOfEq E eqv (D.gridSign_lowerChain_end_comp_symm eqv)
      (adelicUnitaryGroup.ofFinite E _ ((finiteAdelicUnitaryGroup.reindexEquiv E eqv).symm g)) =
      adelicUnitaryGroup.ofFinite E _ g := by
    apply Subtype.ext
    ext <;> simp [adelicUnitaryGroup.coe_ofFinite]
  rw [hpt, Representation.adelicFunction_apply, adelicUnitaryGroup.infinitePart_ofFinite,
    adelicUnitaryGroup.finitePart_ofFinite, inv_one, map_one, one_apply_eq_self,
    ContinuousLinearMap.coe_coe, innerSL_apply_apply] at h
  exact h

variable
  (hχ : ∀ ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e),
    ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield (P.hostField (22 * D.e)))
      (P.hostField (22 * D.e)),
    x.val ∈ IdeleGroup.principalSubgroup (𝓞 (P.hostField (22 * D.e))) (P.hostField (22 * D.e)) →
      D.gridChar υ ξ true j r x = 1)
  [∀ ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e),
    Fintype (DoubleCoset.Quotient
      ((FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n)).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup (P.hostField (22 * D.e)) (Fin n)))
      (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ :
        Set (finiteAdelicUnitaryGroup (P.hostField (22 * D.e)) (Fin n))))]

local notation "Classes[" ξ "]" => DoubleCoset.Quotient
  (FramedHermitianSpace.finiteRationalPoints (FramedHermitianSpace.standard E (Fin n)) :
    Set (finiteAdelicUnitaryGroup E (Fin n)))
  (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ :
    Set (finiteAdelicUnitaryGroup E (Fin n)))
local notation "Forms[" ξ "]" => FramedHermitianSpace.algebraicModularFormsOfLevel
  (FramedHermitianSpace.standard E (Fin n))
  (CMType.schurWeightRep (P.hostCMType (22 * D.e)) n μ e)
  (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)
  (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)

/-- **The §5.1 target lattice** on the good forms `D.goodForms` on `Y_0`: the twisted lattice
assembled from `lowerChainOnGoodForms` with the class-sum inner product, the Weyl coordinates and
Gram matrix of `TauCeti.CMType.twistedLatticeOfIntegralForms`, gauge integrality at each prime-adic
pair `ι`, and a twist allowed at a prime exactly when the norm of its modulus is prime to it. It is
an abbreviation so that the lemmas on `TauCeti.CMType.twistedLatticeOfIntegralForms` apply directly
to it. -/
abbrev targetLattice :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      (FramedHermitianSpace.standard E (Fin n)).levelClassNormedAddCommGroup
        ((P.hostCMType (22 * D.e)).schurWeightRep n μ e)
        (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)
        (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      (FramedHermitianSpace.standard E (Fin n)).levelClassInnerProductSpace
        ((P.hostCMType (22 * D.e)).schurWeightRep n μ e)
        (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)
        (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)
    TwistedLattice (fun ξ : Twists ↦ Forms[ξ]) (Classes[1] × ∀ τ, BoundedSSYT n (μ τ))
      (D.goodForms (D.gridSpace W 0 false 0 0) (T.μ false 0 0) (T.e false 0 0) T_good) :=
  (P.hostCMType (22 * D.e)).twistedLatticeOfIntegralForms μ e
    (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm))
    (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm))
    (fun ξ ↦ D.lowerChainOnGoodForms h₄ h₇ W T eqv μ e hμ_rows hv hμ he hυ θ hθ T_good ξ (hχ ξ))
    fun ξ ℓ ↦ ξ.AllowedAt ℓ

/-- A good form is integral in `targetLattice` at a pair `ι` exactly when, for every `m`-fold twist
whose modulus has norm prime to the prime of `ι`, its transported lower chain lift is a
gauge-integral form of that chain level and character. -/
theorem mem_integralVectors_targetLattice_iff (ι : PrimePadicIso)
    {y : D.goodForms (D.gridSpace W 0 false 0 0) (T.μ false 0 0) (T.e false 0 0) T_good} :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      (FramedHermitianSpace.standard E (Fin n)).levelClassNormedAddCommGroup
        ((P.hostCMType (22 * D.e)).schurWeightRep n μ e)
        (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)
        (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      (FramedHermitianSpace.standard E (Fin n)).levelClassInnerProductSpace
        ((P.hostCMType (22 * D.e)).schurWeightRep n μ e)
        (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)
        (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)
    y ∈ (D.targetLattice h₄ h₇ W T eqv μ e hμ_rows hv hμ he hυ θ hθ T_good hχ).integralVectors ι ↔
      ∀ ξ : Twists, ξ.AllowedAt ι.primeIndex →
        D.lowerChainOnGoodForms h₄ h₇ W T eqv μ e hμ_rows hv hμ he hυ θ hθ T_good ξ (hχ ξ) y ∈
          (P.hostCMType (22 * D.e)).integralFormsOfLevel μ e ι.prime ι.iso.toRingHom
            (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ)
            (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm) ξ) :=
  (P.hostCMType (22 * D.e)).mem_integralVectors_twistedLatticeOfIntegralForms_iff μ e
    (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm))
    (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e) ∘ eqv.symm))
    (fun ξ ↦ D.lowerChainOnGoodForms h₄ h₇ W T eqv μ e hμ_rows hv hμ he hυ θ hθ T_good ξ (hχ ξ))
    _ ι

end TauCeti.OneSidedBound.AdmissibleData
