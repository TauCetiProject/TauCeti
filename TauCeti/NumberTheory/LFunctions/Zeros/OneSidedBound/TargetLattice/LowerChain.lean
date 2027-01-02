/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.ThetaFunctional
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TargetLattice.Definite
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TargetLattice.LowerChain.Types
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms.TwistedLattice

/-!
# The concrete gauge target lattice of the lower theta-lift chain

For admissible data `D` with chain length `m = 2 ^ D.e`, base rank `r = 3 ^ D.e'`, and step length
`t = 5 * r`, this file transports `lowerChainAtLevel` from the terminal definite space
`Y_m = D.gridSpace W 0 false 0 m` to `FramedHermitianSpace.standard E (Fin D.terminalRank)` via
`D.terminalLevelFormsEquiv`, wires the concrete lower-row types `D.lowerChainTypes` (with source
identified with `D.targetForms W T_char` via `D.lowerChainSourceEquiv`, weight-one splitting
character `υ`, and normalized theta functionals `ReproducingModel.IsThetaFunctional`) into
`D.lowerChainAtStandardLevel`, and constructs the concrete gauge target lattice
`D.lowerChainTargetLattice` via `CMType.twistedLatticeOfIntegralForms`.

The resulting twisted lattice `lowerChainTargetLattice` uses gauge-based integrality
(`CMType.integralFormsOfLevel`) rather than class-representative coordinates, has trivial class
stabilisers at every `m`-fold twist, and therefore identifies its conjugate squared norm with
`weylLevelFormNormSqAt` of the trivial-twist lift (`lowerChainTargetLattice_normSqAt`).

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.terminalLevelFormsEquiv`: the linear equivalence
  transporting level forms on `Y_m` to level forms on
  `FramedHermitianSpace.standard E (Fin D.terminalRank)`.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChainAtStandardLevel`: the concrete lower chain of
  theta lifts from principal-level forms on `D.targetSpace W` into level forms on
  `FramedHermitianSpace.standard E (Fin D.terminalRank)`.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChainTargetLattice`: the concrete gauge-based twisted
  lattice of `lowerChainAtStandardLevel` on `D.targetForms W T_char`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.mem_integralVectors_lowerChainTargetLattice_iff`:
  characterisation of integral target forms by the gauge of every allowed lower-chain lift.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChainTargetLattice_normSqAt`: the conjugate squared
  norm on `lowerChainTargetLattice` equals `weylLevelFormNormSqAt` of the trivial-twist lift.
* `TauCeti.OneSidedBound.AdmissibleData.injective_lift_lowerChainTargetLattice_iff`: injectivity of
  the lift at `ξ` reduces to injectivity of `lowerChainUpTo` at stage `2 ^ D.e` on good forms.

## Provenance

Adapted from `New.Data.targetLattice`, `New.Data.mem_integralVectors_targetLattice`,
`New.Data.normSqAt_targetLattice`, and `New.Data.injective_lift_targetLattice`
(`New/Reduction/IntegralTargetForms.lean`) in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open IsDedekindDomain IsLocalRing Matrix MeasureTheory NumberField TauCeti.DualWeylModule
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open TauCeti.integralAdelicUnitaryGroup (residueProj)
open scoped InnerProductSpace NNReal NumberField.AdeleRing

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)
local notation "Twists" => MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e)

variable [IsCMField (P.hostField (22 * D.e))]

/-! ### Transporting level forms on `Y_m` to the standard definite space -/

private theorem reindexEquiv_mem_chainLevel_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (b : ι → ℕ) (ξ : Twists)
    {g : finiteAdelicUnitaryGroup E ι} :
    finiteAdelicUnitaryGroup.reindexEquiv E e g ∈ D.chainLevel (b ∘ e.symm) ξ ↔
      g ∈ D.chainLevel b ξ := by
  simp only [mem_chainLevel_iff]
  constructor
  · rintro ⟨h, hh, hC, hQ⟩
    have hg : g ∈ integralAdelicUnitaryGroup E ι := by
      rw [← finiteAdelicUnitaryGroup.reindexEquiv_mem_integralAdelicUnitaryGroup_iff e, ← hh]
      exact h.prop
    refine ⟨⟨g, hg⟩, rfl, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · have hres := D.residueProj_reindexEquiv e w ⟨g, hg⟩
      have heq : (⟨finiteAdelicUnitaryGroup.reindexEquiv E e g,
          (finiteAdelicUnitaryGroup.reindexEquiv_mem_integralAdelicUnitaryGroup_iff e).2 hg⟩ :
            integralAdelicUnitaryGroup E κ) = h := Subtype.ext hh.symm
      rw [heq, hC w hw] at hres
      apply Units.ext
      ext i j
      have hval := congrFun (congrFun (congrArg (fun u : GL κ _ ↦ u.val) hres) (e i)) (e j)
      simpa [Equiv.coe_reindexGL, Matrix.one_apply] using hval.symm
    · have hres := D.residueProj_reindexEquiv e w ⟨g, hg⟩
      have heq : (⟨finiteAdelicUnitaryGroup.reindexEquiv E e g,
          (finiteAdelicUnitaryGroup.reindexEquiv_mem_integralAdelicUnitaryGroup_iff e).2 hg⟩ :
            integralAdelicUnitaryGroup E κ) = h := Subtype.ext hh.symm
      rw [heq] at hres
      intro i j hij
      have := hQ w hw (show (b ∘ e.symm) (e j) < (b ∘ e.symm) (e i) by simpa using hij)
      have hval := congrFun (congrFun (congrArg (fun u : GL κ _ ↦ u.val) hres) (e i)) (e j)
      simpa [Equiv.coe_reindexGL, this] using hval.symm
  · rintro ⟨h, rfl, hC, hQ⟩
    refine ⟨⟨finiteAdelicUnitaryGroup.reindexEquiv E e h.val,
      (finiteAdelicUnitaryGroup.reindexEquiv_mem_integralAdelicUnitaryGroup_iff e).2 h.prop⟩,
      rfl, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · rw [D.residueProj_reindexEquiv, hC w hw, map_one]
    · rw [D.residueProj_reindexEquiv, Equiv.coe_reindexGL]
      intro i j hij
      exact hQ w hw hij

private theorem chainLevelChar_reindexEquiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (b : ι → ℕ) (ξ : Twists)
    (k : D.chainLevel b ξ) :
    D.chainLevelChar (b ∘ e.symm) ξ
        ⟨finiteAdelicUnitaryGroup.reindexEquiv E e k.val,
          (D.reindexEquiv_mem_chainLevel_iff e b ξ).2 k.prop⟩ =
      D.chainLevelChar b ξ k := by
  simp only [chainLevelChar_apply]
  refine Finset.prod_congr rfl fun w _ ↦ Finset.prod_congr rfl fun a _ ↦ ?_
  refine congrArg (fun u ↦ (D.chainTamePart ξ a.val w.val u : ℂ)) ?_
  apply Units.ext
  obtain ⟨h, hh, -, -⟩ := D.mem_chainLevel_iff.1 k.prop
  have hk1 : (ThetaLift.lastLevelResidue (C := D.auxiliaryPrimePlaces) (Q := ξ.modulus)
      (b := b) w k : GL ι _) = residueProj E ι w.val h := by
    rw [ThetaLift.coe_lastLevelResidue_apply (C := D.auxiliaryPrimePlaces) (Q := ξ.modulus)
      (b := b) w k]
    exact congrArg (residueProj E ι w.val) (Subtype.ext hh.symm)
  let h' : integralAdelicUnitaryGroup E κ :=
    ⟨finiteAdelicUnitaryGroup.reindexEquiv E e h.val,
      (finiteAdelicUnitaryGroup.reindexEquiv_mem_integralAdelicUnitaryGroup_iff e).2 h.prop⟩
  have hk2 : (ThetaLift.lastLevelResidue (C := D.auxiliaryPrimePlaces) (Q := ξ.modulus)
      (b := b ∘ e.symm) w
      ⟨finiteAdelicUnitaryGroup.reindexEquiv E e k.val,
        (D.reindexEquiv_mem_chainLevel_iff e b ξ).2 k.prop⟩ : GL κ _) =
      e.reindexGL _ (residueProj E ι w.val h) := by
    rw [ThetaLift.coe_lastLevelResidue_apply (C := D.auxiliaryPrimePlaces) (Q := ξ.modulus)
      (b := b ∘ e.symm) w]
    have heq : (⟨finiteAdelicUnitaryGroup.reindexEquiv E e k.val,
        (finiteAdelicUnitaryGroup.reindexEquiv_mem_integralAdelicUnitaryGroup_iff e).2
          (hh ▸ h.prop)⟩ :
        integralAdelicUnitaryGroup E κ) = h' :=
      Subtype.ext (congrArg (finiteAdelicUnitaryGroup.reindexEquiv E e) hh.symm)
    exact (congrArg (residueProj E κ w.val) heq).trans (D.residueProj_reindexEquiv e w.val h)
  rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_det_apply,
    BlockTriangularGroup.coe_diagBlock, BlockTriangularGroup.coe_diagBlock]
  have hM1 : (ThetaLift.lastLevelResidue (C := D.auxiliaryPrimePlaces) (Q := ξ.modulus) (b := b)
      w k).val.val = (residueProj E ι w.val h).val :=
    congrArg Units.val hk1
  have hM2 : (ThetaLift.lastLevelResidue (C := D.auxiliaryPrimePlaces) (Q := ξ.modulus)
      (b := b ∘ e.symm) w ⟨finiteAdelicUnitaryGroup.reindexEquiv E e k.val,
        (D.reindexEquiv_mem_chainLevel_iff e b ξ).2 k.prop⟩).val.val =
      (residueProj E ι w.val h).val.submatrix e.symm e.symm :=
    (congrArg Units.val hk2).trans (Equiv.coe_reindexGL e _ _)
  let eqv : {i : κ // (b ∘ e.symm) i = a.val} ≃ {i : ι // b i = a.val} :=
    Equiv.subtypeEquiv e.symm fun _ ↦ Iff.rfl
  rw [← Matrix.det_reindex_self eqv.symm]
  congr 1
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [Matrix.toSquareBlock_def, Matrix.reindex_apply, Equiv.symm_symm,
    Matrix.submatrix_apply, eqv, Equiv.subtypeEquiv_apply]
  have h1 := congrFun (congrFun hM1 (e.symm i)) (e.symm j)
  have h2 := congrFun (congrFun hM2 i) j
  exact h2.trans h1.symm

private theorem reindex_rationalEmbedding_terminal (W : WeilData (P.hostCMType (22 * D.e)))
    (γ : unitaryGroupOf
      (FramedHermitianSpace.standard E (Fin D.terminalRank)).gram) :
    ∃ γ' : unitaryGroupOf (D.gridSpace W 0 false 0 (2 ^ D.e)).gram,
      (D.gridSpace W 0 false 0 (2 ^ D.e)).finiteRationalEmbedding γ' =
        (finiteAdelicUnitaryGroup.reindexEquiv E D.terminalIndexEquiv).symm
          ((FramedHermitianSpace.standard E (Fin D.terminalRank)).finiteRationalEmbedding γ) ∧
      D.terminalArchEquiv
          ((D.gridSpace W 0 false 0 (2 ^ D.e)).infiniteRationalEmbedding γ') =
        (FramedHermitianSpace.standard E (Fin D.terminalRank)).infiniteRationalEmbedding γ := by
  have hm : 2 ^ D.e - 1 ≤ 2 ^ D.e := Nat.sub_le _ _
  have hgram : (D.gridSpace W 0 false 0 (2 ^ D.e)).gram = 1 := by
    simp [D.gridSpace_zero_false_zero, D.lowerChainGram_eq_one_of_le E hm]
  have hframe : (D.gridSpace W 0 false 0 (2 ^ D.e)).frame = 1 := by
    simp [D.gridSpace_zero_false_zero]
  have hmem : D.terminalIndexEquiv.symm.reindexGL E (γ : GL (Fin D.terminalRank) E) ∈
      unitaryGroupOf (D.gridSpace W 0 false 0 (2 ^ D.e)).gram := by
    rw [hgram, Matrix.mem_unitaryGroupOf_iff]
    have hγ : (γ : GL (Fin D.terminalRank) E).valᴴ * (γ : GL (Fin D.terminalRank) E).val = 1 := by
      simpa [FramedHermitianSpace.gram_standard] using
        Matrix.unitaryGroupOf.conjTranspose_mul_mul_cancel γ
    rw [Matrix.mul_one, Equiv.coe_reindexGL, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hγ, Matrix.submatrix_one_equiv]
  refine ⟨⟨_, hmem⟩, ?_, ?_⟩
  · apply Subtype.ext; apply Units.ext; ext i j
    simp [FramedHermitianSpace.coe_finiteRationalEmbedding, hframe,
      FramedHermitianSpace.frame_standard, finiteAdelicUnitaryGroup.coe_reindexEquiv_symm,
      Equiv.coe_reindexGL]
  · apply Subtype.ext; apply Units.ext; ext i j
    simp [coe_terminalArchEquiv, FramedHermitianSpace.coe_infiniteRationalEmbedding, hframe,
      FramedHermitianSpace.frame_standard, Equiv.coe_reindexGL]

private theorem reindex_rationalEmbedding_terminal_inv (W : WeilData (P.hostCMType (22 * D.e)))
    (γ' : unitaryGroupOf (D.gridSpace W 0 false 0 (2 ^ D.e)).gram) :
    ∃ γ : unitaryGroupOf
        (FramedHermitianSpace.standard E (Fin D.terminalRank)).gram,
      finiteAdelicUnitaryGroup.reindexEquiv E D.terminalIndexEquiv
          ((D.gridSpace W 0 false 0 (2 ^ D.e)).finiteRationalEmbedding γ') =
        (FramedHermitianSpace.standard E (Fin D.terminalRank)).finiteRationalEmbedding γ ∧
      D.terminalArchEquiv
          ((D.gridSpace W 0 false 0 (2 ^ D.e)).infiniteRationalEmbedding γ') =
        (FramedHermitianSpace.standard E (Fin D.terminalRank)).infiniteRationalEmbedding γ := by
  have hm : 2 ^ D.e - 1 ≤ 2 ^ D.e := Nat.sub_le _ _
  have hgram : (D.gridSpace W 0 false 0 (2 ^ D.e)).gram = 1 := by
    simp [D.gridSpace_zero_false_zero, D.lowerChainGram_eq_one_of_le E hm]
  have hframe : (D.gridSpace W 0 false 0 (2 ^ D.e)).frame = 1 := by
    simp [D.gridSpace_zero_false_zero]
  have hmem : D.terminalIndexEquiv.reindexGL E (γ'.val : GL (D.GridIndex false 0 (2 ^ D.e)) E) ∈
      unitaryGroupOf (FramedHermitianSpace.standard E (Fin D.terminalRank)).gram := by
    rw [FramedHermitianSpace.gram_standard, Matrix.mem_unitaryGroupOf_iff]
    have hγ' : (γ'.val : GL (D.GridIndex false 0 (2 ^ D.e)) E).valᴴ *
        (γ'.val : GL (D.GridIndex false 0 (2 ^ D.e)) E).val = 1 := by
      simpa [hgram] using Matrix.unitaryGroupOf.conjTranspose_mul_mul_cancel γ'
    rw [Matrix.mul_one, Equiv.coe_reindexGL, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hγ', Matrix.submatrix_one_equiv]
  refine ⟨⟨_, hmem⟩, ?_, ?_⟩
  · apply Subtype.ext; apply Units.ext; ext i j
    simp [FramedHermitianSpace.coe_finiteRationalEmbedding, hframe,
      FramedHermitianSpace.frame_standard, finiteAdelicUnitaryGroup.coe_reindexEquiv,
      Equiv.coe_reindexGL]
  · apply Subtype.ext; apply Units.ext; ext i j
    simp [coe_terminalArchEquiv, FramedHermitianSpace.coe_infiniteRationalEmbedding, hframe,
      FramedHermitianSpace.frame_standard, Equiv.coe_reindexGL]

section TerminalEquiv

variable [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]

private def terminalLevelFormsToFun (W : WeilData (P.hostCMType (22 * D.e)))
    [∀ v : InfinitePlace E, DecidableEq (BoundedSSYT D.terminalRank (D.terminalWeightDiagram v))]
    (ξ : Twists)
    (φ : (D.gridSpace W 0 false 0 (2 ^ D.e)).algebraicModularFormsOfLevel
      D.terminalGridWeightContRep.toRepresentation
      (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
      (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ)) :
    (FramedHermitianSpace.standard E (Fin D.terminalRank)).algebraicModularFormsOfLevel
      D.terminalWeightRep
      (D.chainLevel D.terminalBlockNumber ξ)
      (D.chainLevelChar D.terminalBlockNumber ξ) := by
  let hfin := finiteAdelicUnitaryGroup.reindexEquiv E D.terminalIndexEquiv
  refine ⟨⟨fun g ↦ φ.val.val (hfin.symm g), fun γ g ↦ ?_⟩, ?_⟩
  · dsimp only
    obtain ⟨γ', hγf, hγi⟩ := D.reindex_rationalEmbedding_terminal W γ
    rw [map_mul, ← hγf, φ.val.prop γ' (hfin.symm g)]
    simp only [FramedHermitianSpace.coefficientRep_apply,
      terminalGridWeightContRep_toRepresentation_apply]
    exact congrArg (fun z ↦ D.terminalWeightRep z _) hγi
  · rw [FramedHermitianSpace.mem_algebraicModularFormsOfLevel_iff]
    have hφ := ((D.gridSpace W 0 false 0 (2 ^ D.e)).mem_algebraicModularFormsOfLevel_iff _).1 φ.prop
    refine ⟨?_, fun k g ↦ ?_⟩
    · rw [FramedHermitianSpace.mem_algebraicModularForms_iff] at hφ ⊢
      obtain ⟨K₀, hK₀⟩ := hφ.1
      refine ⟨⟨K₀.toSubgroup.map hfin.toMonoidHom,
        hfin.isOpenMap K₀.carrier K₀.isOpen⟩, fun u hu g ↦ ?_⟩
      obtain ⟨u', hu', hu_eq⟩ := hu
      dsimp only
      have hu'eq : hfin.symm u = u' := by rw [← hu_eq]; exact hfin.symm_apply_apply u'
      rw [map_mul, hu'eq]
      exact hK₀ u' hu' (hfin.symm g)
    · have hk : hfin.symm k.val ∈ D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ := by
        rw [← D.reindexEquiv_mem_chainLevel_iff D.terminalIndexEquiv
          (D.lowerChainBlockNumber (2 ^ D.e)) ξ, hfin.apply_symm_apply, ← D.terminalBlockNumber_eq]
        exact k.prop
      have hchar := D.chainLevelChar_reindexEquiv D.terminalIndexEquiv
        (D.lowerChainBlockNumber (2 ^ D.e)) ξ ⟨hfin.symm k.val, hk⟩
      have hchar' : D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ
          ⟨hfin.symm k.val, hk⟩ = D.chainLevelChar D.terminalBlockNumber ξ k := by
        rw [← hchar]
        revert k
        rw [D.terminalBlockNumber_eq]
        intro k _ _
        exact congrArg _ (Subtype.ext (hfin.apply_symm_apply k.val))
      dsimp only
      rw [map_mul, ← hchar']
      exact hφ.2 ⟨hfin.symm k.val, hk⟩ (hfin.symm g)

private def terminalLevelFormsInvFun (W : WeilData (P.hostCMType (22 * D.e)))
    [∀ v : InfinitePlace E, DecidableEq (BoundedSSYT D.terminalRank (D.terminalWeightDiagram v))]
    (ξ : Twists)
    (ψ : (FramedHermitianSpace.standard E (Fin D.terminalRank)).algebraicModularFormsOfLevel
      D.terminalWeightRep
      (D.chainLevel D.terminalBlockNumber ξ)
      (D.chainLevelChar D.terminalBlockNumber ξ)) :
    (D.gridSpace W 0 false 0 (2 ^ D.e)).algebraicModularFormsOfLevel
      D.terminalGridWeightContRep.toRepresentation
      (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
      (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ) := by
  let hfin := finiteAdelicUnitaryGroup.reindexEquiv E D.terminalIndexEquiv
  refine ⟨⟨fun g ↦ ψ.val.val (hfin g), fun γ' g ↦ ?_⟩, ?_⟩
  · dsimp only
    obtain ⟨γ, hγf, hγi⟩ := D.reindex_rationalEmbedding_terminal_inv W γ'
    rw [map_mul, hγf, ψ.val.prop γ (hfin g)]
    simp only [FramedHermitianSpace.coefficientRep_apply,
      terminalGridWeightContRep_toRepresentation_apply]
    exact (congrArg (fun z ↦ D.terminalWeightRep z _) hγi).symm
  · rw [FramedHermitianSpace.mem_algebraicModularFormsOfLevel_iff]
    have hψ := ((FramedHermitianSpace.standard E
      (Fin D.terminalRank)).mem_algebraicModularFormsOfLevel_iff _).1 ψ.prop
    refine ⟨?_, fun k g ↦ ?_⟩
    · rw [FramedHermitianSpace.mem_algebraicModularForms_iff] at hψ ⊢
      obtain ⟨K₀, hK₀⟩ := hψ.1
      refine ⟨⟨K₀.toSubgroup.map hfin.symm.toMonoidHom,
        hfin.symm.isOpenMap K₀.carrier K₀.isOpen⟩, fun u hu g ↦ ?_⟩
      obtain ⟨u', hu', hu_eq⟩ := hu
      dsimp only
      have hu'eq : hfin u = u' := by rw [← hu_eq]; exact hfin.apply_symm_apply u'
      rw [map_mul, hu'eq]
      exact hK₀ u' hu' (hfin g)
    · have hk : hfin k.val ∈ D.chainLevel D.terminalBlockNumber ξ := by
        rw [D.terminalBlockNumber_eq]
        exact (D.reindexEquiv_mem_chainLevel_iff D.terminalIndexEquiv
          (D.lowerChainBlockNumber (2 ^ D.e)) ξ).2 k.prop
      have hchar : D.chainLevelChar D.terminalBlockNumber ξ ⟨hfin k.val, hk⟩ =
          D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ k := by
        have h := D.chainLevelChar_reindexEquiv D.terminalIndexEquiv
          (D.lowerChainBlockNumber (2 ^ D.e)) ξ k
        revert hk
        rw [D.terminalBlockNumber_eq]
        intro _
        exact h
      dsimp only
      rw [map_mul, ← hchar]
      exact hψ.2 ⟨hfin k.val, hk⟩ (hfin g)

/-- Linear equivalence transporting algebraic modular forms on `Y_m = D.gridSpace W 0 false 0 m`
of level `(D.chainLevel (D.lowerChainBlockNumber m) ξ, D.chainLevelChar ...)` to algebraic modular
forms on `FramedHermitianSpace.standard E (Fin D.terminalRank)` of weight `D.terminalWeightRep`,
level `D.chainLevel D.terminalBlockNumber ξ`, and character
`D.chainLevelChar D.terminalBlockNumber ξ`. -/
def terminalLevelFormsEquiv (W : WeilData (P.hostCMType (22 * D.e)))
    [∀ v : InfinitePlace E, DecidableEq (BoundedSSYT D.terminalRank (D.terminalWeightDiagram v))]
    (ξ : Twists) :
    (D.gridSpace W 0 false 0 (2 ^ D.e)).algebraicModularFormsOfLevel
        D.terminalGridWeightContRep.toRepresentation
        (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
        (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ) ≃ₗ[ℂ]
      (FramedHermitianSpace.standard E (Fin D.terminalRank)).algebraicModularFormsOfLevel
        D.terminalWeightRep
        (D.chainLevel D.terminalBlockNumber ξ)
        (D.chainLevelChar D.terminalBlockNumber ξ) where
  toFun := D.terminalLevelFormsToFun W ξ
  invFun := D.terminalLevelFormsInvFun W ξ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := Subtype.ext <| Subtype.ext <| funext fun g ↦
    congrArg φ.val.val
      ((finiteAdelicUnitaryGroup.reindexEquiv E D.terminalIndexEquiv).symm_apply_apply g)
  right_inv ψ := Subtype.ext <| Subtype.ext <| funext fun g ↦
    congrArg ψ.val.val
      ((finiteAdelicUnitaryGroup.reindexEquiv E D.terminalIndexEquiv).apply_symm_apply g)

/-- Evaluating `terminalLevelFormsEquiv` at `g` evaluates the input form at `reindexEquiv.symm g`.
-/
@[simp] theorem terminalLevelFormsEquiv_apply (W : WeilData (P.hostCMType (22 * D.e)))
    [∀ v : InfinitePlace E, DecidableEq (BoundedSSYT D.terminalRank (D.terminalWeightDiagram v))]
    (ξ : Twists)
    (φ : (D.gridSpace W 0 false 0 (2 ^ D.e)).algebraicModularFormsOfLevel
      D.terminalGridWeightContRep.toRepresentation
      (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
      (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ))
    (g : finiteAdelicUnitaryGroup E (Fin D.terminalRank)) :
    (D.terminalLevelFormsEquiv W ξ φ).val.val g =
      φ.val.val ((finiteAdelicUnitaryGroup.reindexEquiv E D.terminalIndexEquiv).symm g) :=
  (rfl)

/-- Evaluating `(terminalLevelFormsEquiv W ξ).symm` at `g` evaluates the input form at
`reindexEquiv g`. -/
@[simp] theorem terminalLevelFormsEquiv_symm_apply (W : WeilData (P.hostCMType (22 * D.e)))
    [∀ v : InfinitePlace E, DecidableEq (BoundedSSYT D.terminalRank (D.terminalWeightDiagram v))]
    (ξ : Twists)
    (ψ : (FramedHermitianSpace.standard E (Fin D.terminalRank)).algebraicModularFormsOfLevel
      D.terminalWeightRep
      (D.chainLevel D.terminalBlockNumber ξ)
      (D.chainLevelChar D.terminalBlockNumber ξ))
    (g : finiteAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e))) :
    ((D.terminalLevelFormsEquiv W ξ).symm ψ).val.val g =
      ψ.val.val (finiteAdelicUnitaryGroup.reindexEquiv E D.terminalIndexEquiv g) :=
  (rfl)

end TerminalEquiv


/-! ### The concrete gauge target lattice of the lower theta-lift chain -/

section ConcreteTargetLattice

variable [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  [MeasurableSpace (Fock.unitaryGroup D.targetSign)]
  [BorelSpace (Fock.unitaryGroup D.targetSign)]
  {ζ₄ ζ₇ : P.hostField (22 * D.e)} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (W : WeilData (P.hostCMType (22 * D.e)))
  [∀ w : InfinitePlace (P.hostField (22 * D.e)),
    DecidableEq (BoundedSSYT D.terminalRank (D.terminalWeightDiagram w))]
  {v : WeylCoord (fun _ : InfinitePlace (P.hostField (22 * D.e)) ↦ D.terminalRank)
    D.terminalWeightDiagram}
  (hv : ‖v‖ = 1)
  {υ : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (ideleNormMap
    (maximalRealSubfield (P.hostField (22 * D.e))) (P.hostField (22 * D.e)))) →ₜ* Circle}
  (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) 1 1 υ)
  (θ : ∀ j, W.spaceOfData
    (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
  (hθ : ∀ j, ∃ ν, IsProbabilityMeasure ν ∧ ν.IsAddRightInvariant ∧
    ReproducingModel.IsThetaFunctional
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors
      ν (θ j))

/-- **The concrete lower chain of theta lifts** from principal-level forms on `D.targetSpace W`
into algebraic modular forms on `FramedHermitianSpace.standard E (Fin D.terminalRank)` of weight
`D.terminalWeightRep`, level `D.chainLevel D.terminalBlockNumber ξ`, and character
`D.chainLevelChar D.terminalBlockNumber ξ`, instantiated with the prescribed discrete-series types
`D.lowerChainTypes v`, weight-one splitting character `υ`, and normalized theta functionals `θ`. -/
def lowerChainAtStandardLevel (ξ : Twists)
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1) :
    (D.targetSpace W).principalForms
        ((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign) D.targetKernel
        (fun w : D.auxiliaryPrimePlaces ↦ w.val) →ₗ[ℂ]
      (FramedHermitianSpace.standard E (Fin D.terminalRank)).algebraicModularFormsOfLevel
        D.terminalWeightRep
        (D.chainLevel D.terminalBlockNumber ξ)
        (D.chainLevelChar D.terminalBlockNumber ξ) :=
  ((D.terminalLevelFormsEquiv W ξ).toLinearMap ∘ₗ
    lowerChainAtLevel h₄ h₇ W (D.lowerChainTypes v) D.continuous_terminalGridWeightContRep
      D.isUnitary_terminalGridWeightContRep D.isIrreducible_terminalGridWeightContRep
      hv (D.lowerChainTypes_μ_terminal v) (D.lowerChainTypes_e_terminal v) hυ ξ hχ θ
      (fun j ↦ (hθ j).choose_spec.2.2.isLatticeInvariant)) ∘ₗ
    (D.lowerChainSourceEquiv W v).toLinearMap

/-- Two images under `lowerChainAtStandardLevel` agree if and only if their `lowerChainUpTo` scalar
forms at stage `2 ^ D.e` agree. -/
@[simp] theorem lowerChainAtStandardLevel_eq_iff (ξ : Twists)
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (a b : (D.targetSpace W).principalForms
      ((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign) D.targetKernel
      (fun w : D.auxiliaryPrimePlaces ↦ w.val)) :
    D.lowerChainAtStandardLevel h₄ h₇ W hv hυ θ hθ ξ hχ a =
        D.lowerChainAtStandardLevel h₄ h₇ W hv hυ θ hθ ξ hχ b ↔
      lowerChainUpTo h₄ h₇ W (D.lowerChainTypes v) υ ξ hχ θ
          (fun j ↦ (hθ j).choose_spec.2.2.isLatticeInvariant) (2 ^ D.e)
          (D.lowerChainSourceEquiv W v a) =
        lowerChainUpTo h₄ h₇ W (D.lowerChainTypes v) υ ξ hχ θ
          (fun j ↦ (hθ j).choose_spec.2.2.isLatticeInvariant) (2 ^ D.e)
          (D.lowerChainSourceEquiv W v b) :=
  ((D.terminalLevelFormsEquiv W ξ).apply_eq_iff_eq).trans
    (lowerChainAtLevel_eq_iff h₄ h₇ W (D.lowerChainTypes v) D.continuous_terminalGridWeightContRep
      D.isUnitary_terminalGridWeightContRep D.isIrreducible_terminalGridWeightContRep
      hv (D.lowerChainTypes_μ_terminal v) (D.lowerChainTypes_e_terminal v) hυ ξ hχ θ
      (fun j ↦ (hθ j).choose_spec.2.2.isLatticeInvariant)
      (D.lowerChainSourceEquiv W v a) (D.lowerChainSourceEquiv W v b))

local notation "Xₘ" => FramedHermitianSpace.standard E (Fin D.terminalRank)
local notation "Classes[" ξ "]" => DoubleCoset.Quotient
  (FramedHermitianSpace.finiteRationalPoints Xₘ :
    Set (finiteAdelicUnitaryGroup E (Fin D.terminalRank)))
  (D.chainLevel D.terminalBlockNumber ξ : Set (finiteAdelicUnitaryGroup E (Fin D.terminalRank)))
local notation "Forms[" ξ "]" => FramedHermitianSpace.algebraicModularFormsOfLevel Xₘ
  D.terminalWeightRep (D.chainLevel D.terminalBlockNumber ξ)
  (D.chainLevelChar D.terminalBlockNumber ξ)

/-- **The concrete gauge target lattice of the lower theta-lift chain** on `D.targetForms W T_char`.
Its twists are the `(2 ^ D.e)`-fold twists `ξ`, allowed at primes coprime to `Nm Q(ξ)`; its lift at
`ξ` is `lowerChainAtStandardLevel` restricted to `D.targetForms W T_char`; and integrality at a
prime-adic pair `ι` is read through the gauge (`CMType.integralFormsOfLevel`). -/
def lowerChainTargetLattice
    (T_char : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ)
    (hχ : ∀ ξ : Twists, ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    [∀ ξ : Twists, Fintype Classes[ξ]] :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      (Xₘ).levelClassNormedAddCommGroup D.terminalWeightRep
        (D.chainLevel D.terminalBlockNumber ξ) (D.chainLevelChar D.terminalBlockNumber ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      (Xₘ).levelClassInnerProductSpace D.terminalWeightRep
        (D.chainLevel D.terminalBlockNumber ξ) (D.chainLevelChar D.terminalBlockNumber ξ)
    TwistedLattice (fun ξ : Twists ↦ Forms[ξ])
      (Classes[1] × ∀ τ, BoundedSSYT D.terminalRank (D.terminalWeightDiagram τ))
      (D.targetForms W T_char) :=
  (P.hostCMType (22 * D.e)).twistedLatticeOfIntegralForms
    D.terminalWeightDiagram D.terminalDetShift
    (D.chainLevel D.terminalBlockNumber) (D.chainLevelChar D.terminalBlockNumber)
    (fun ξ ↦ (D.lowerChainAtStandardLevel h₄ h₇ W hv hυ θ hθ ξ (hχ ξ)).comp
      (Submodule.subtype _))
    (fun ξ ℓ ↦ ξ.AllowedAt ℓ)

/-- A target form `y ∈ D.targetForms W T_char` is an integral vector of `lowerChainTargetLattice`
at a pair `ι` if and only if `lowerChainAtStandardLevel ξ y` lies in `CMType.integralFormsOfLevel`
for every `m`-fold twist `ξ` allowed at `ι.primeIndex`. -/
theorem mem_integralVectors_lowerChainTargetLattice_iff
    (T_char : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ)
    (hχ : ∀ ξ : Twists, ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    [∀ ξ : Twists, Fintype Classes[ξ]]
    (ι : PrimePadicIso)
    {y : D.targetForms W T_char} :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      (Xₘ).levelClassNormedAddCommGroup D.terminalWeightRep
        (D.chainLevel D.terminalBlockNumber ξ) (D.chainLevelChar D.terminalBlockNumber ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      (Xₘ).levelClassInnerProductSpace D.terminalWeightRep
        (D.chainLevel D.terminalBlockNumber ξ) (D.chainLevelChar D.terminalBlockNumber ξ)
    y ∈ (D.lowerChainTargetLattice h₄ h₇ W hv hυ θ hθ T_char hχ).integralVectors ι ↔
      ∀ ξ : Twists, ξ.AllowedAt ι.primeIndex →
        D.lowerChainAtStandardLevel h₄ h₇ W hv hυ θ hθ ξ (hχ ξ) y.val ∈
          (P.hostCMType (22 * D.e)).integralFormsOfLevel D.terminalWeightDiagram D.terminalDetShift
            ι.prime ι.iso.toRingHom
            (D.chainLevel D.terminalBlockNumber ξ) (D.chainLevelChar D.terminalBlockNumber ξ) :=
  (P.hostCMType (22 * D.e)).mem_integralVectors_twistedLatticeOfIntegralForms_iff
    D.terminalWeightDiagram D.terminalDetShift
    (D.chainLevel D.terminalBlockNumber) (D.chainLevelChar D.terminalBlockNumber)
    (fun ξ ↦ (D.lowerChainAtStandardLevel h₄ h₇ W hv hυ θ hθ ξ (hχ ξ)).comp
      (Submodule.subtype _))
    (fun ξ ℓ ↦ ξ.AllowedAt ℓ) ι

/-- Because every class stabiliser of `D.chainLevel D.terminalBlockNumber 1` on the standard
definite space is trivial, the conjugate squared norm on `lowerChainTargetLattice` equals
`weylLevelFormNormSqAt` of the trivial-twist lift. -/
theorem lowerChainTargetLattice_normSqAt
    (T_char : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ)
    (hχ : ∀ ξ : Twists, ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    [∀ ξ : Twists, Fintype Classes[ξ]]
    (σ : ℂ ≃+* ℂ)
    (y : D.targetForms W T_char) :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      (Xₘ).levelClassNormedAddCommGroup D.terminalWeightRep
        (D.chainLevel D.terminalBlockNumber ξ) (D.chainLevelChar D.terminalBlockNumber ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      (Xₘ).levelClassInnerProductSpace D.terminalWeightRep
        (D.chainLevel D.terminalBlockNumber ξ) (D.chainLevelChar D.terminalBlockNumber ξ)
    (D.lowerChainTargetLattice h₄ h₇ W hv hυ θ hθ T_char hχ).normSqAt σ y =
      (Xₘ).weylLevelFormNormSqAt (fun _ ↦ D.terminalRank) D.terminalWeightDiagram
        D.terminalWeightRep (D.chainLevel D.terminalBlockNumber 1)
        (D.chainLevelChar D.terminalBlockNumber 1) σ
        (D.lowerChainAtStandardLevel h₄ h₇ W hv hυ θ hθ 1 (hχ 1) y.val) :=
  (P.hostCMType (22 * D.e)).twistedLatticeOfIntegralForms_normSqAt_eq_weylLevelFormNormSqAt
    D.terminalWeightDiagram D.terminalDetShift
    (D.chainLevel D.terminalBlockNumber) (D.chainLevelChar D.terminalBlockNumber)
    (fun ξ ↦ (D.lowerChainAtStandardLevel h₄ h₇ W hv hυ θ hθ ξ (hχ ξ)).comp
      (Submodule.subtype _))
    (fun ξ ℓ ↦ ξ.AllowedAt ℓ)
    (fun q ↦ by rw [D.mackeySubgroup_chainLevel_eq_bot (Xₘ) D.terminalBlockNumber 1 q.out,
      Subgroup.card_bot])
    σ y

/-- The lift of `lowerChainTargetLattice` at a twist `ξ` is injective if and only if
`lowerChainUpTo` at stage `2 ^ D.e` is injective on the corresponding good forms on `Y_0`. -/
theorem injective_lift_lowerChainTargetLattice_iff
    (T_char : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ)
    (hχ : ∀ ξ : Twists, ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    [∀ ξ : Twists, Fintype Classes[ξ]] (ξ : Twists) :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      (Xₘ).levelClassNormedAddCommGroup D.terminalWeightRep
        (D.chainLevel D.terminalBlockNumber ξ) (D.chainLevelChar D.terminalBlockNumber ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      (Xₘ).levelClassInnerProductSpace D.terminalWeightRep
        (D.chainLevel D.terminalBlockNumber ξ) (D.chainLevelChar D.terminalBlockNumber ξ)
    Function.Injective ((D.lowerChainTargetLattice h₄ h₇ W hv hυ θ hθ T_char hχ).lift ξ) ↔
      Function.Injective ((lowerChainUpTo h₄ h₇ W (D.lowerChainTypes v) υ ξ (hχ ξ) θ
          (fun j ↦ (hθ j).choose_spec.2.2.isLatticeInvariant) (2 ^ D.e)).comp
        (Submodule.subtype
          (D.goodForms (D.gridSpace W 0 false 0 0) ((D.lowerChainTypes v).μ false 0 0)
            ((D.lowerChainTypes v).e false 0 0) T_char))) := by
  let _ : ∀ ξ' : Twists, NormedAddCommGroup Forms[ξ'] := fun ξ' ↦
    (Xₘ).levelClassNormedAddCommGroup D.terminalWeightRep
      (D.chainLevel D.terminalBlockNumber ξ') (D.chainLevelChar D.terminalBlockNumber ξ')
  let _ : ∀ ξ' : Twists, InnerProductSpace ℂ Forms[ξ'] := fun ξ' ↦
    (Xₘ).levelClassInnerProductSpace D.terminalWeightRep
      (D.chainLevel D.terminalBlockNumber ξ') (D.chainLevelChar D.terminalBlockNumber ξ')
  have hlift (z) :
      (D.lowerChainTargetLattice h₄ h₇ W hv hυ θ hθ T_char hχ).lift ξ z =
        D.lowerChainAtStandardLevel h₄ h₇ W hv hυ θ hθ ξ (hχ ξ) z.val := by
    have h := congrFun (CMType.twistedLatticeOfIntegralForms_lift
      (P.hostCMType (22 * D.e)) D.terminalWeightDiagram D.terminalDetShift
      (D.chainLevel D.terminalBlockNumber) (D.chainLevelChar D.terminalBlockNumber)
      (fun ξ' ↦ (D.lowerChainAtStandardLevel h₄ h₇ W hv hυ θ hθ ξ' (hχ ξ')).comp
        (Submodule.subtype (D.targetForms W T_char)))
      (fun ξ' ℓ ↦ ξ'.AllowedAt ℓ)) ξ
    exact congrFun (congrArg DFunLike.coe h) z
  have hcomp :
      Function.Injective ((lowerChainUpTo h₄ h₇ W (D.lowerChainTypes v) υ ξ (hχ ξ) θ
          (fun j ↦ (hθ j).choose_spec.2.2.isLatticeInvariant) (2 ^ D.e)).comp
        (Submodule.subtype
          (D.goodForms (D.gridSpace W 0 false 0 0) ((D.lowerChainTypes v).μ false 0 0)
            ((D.lowerChainTypes v).e false 0 0) T_char))) ↔
      Function.Injective (fun z : D.targetForms W T_char ↦
        lowerChainUpTo h₄ h₇ W (D.lowerChainTypes v) υ ξ (hχ ξ) θ
          (fun j ↦ (hθ j).choose_spec.2.2.isLatticeInvariant) (2 ^ D.e)
          (D.lowerChainSourceEquiv W v z.val)) := by
    constructor
    · intro hinj a b hab
      refine (D.targetFormsToLowerChainEquiv W v T_char).injective (hinj ?_)
      simpa only [LinearMap.comp_apply, Submodule.coe_subtype,
        D.coe_targetFormsToLowerChainEquiv_apply] using hab
    · intro hinj a b hab
      obtain ⟨a', rfl⟩ := (D.targetFormsToLowerChainEquiv W v T_char).surjective a
      obtain ⟨b', rfl⟩ := (D.targetFormsToLowerChainEquiv W v T_char).surjective b
      refine congrArg (D.targetFormsToLowerChainEquiv W v T_char) (hinj ?_)
      simpa only [LinearMap.comp_apply, Submodule.coe_subtype,
        D.coe_targetFormsToLowerChainEquiv_apply] using hab
  rw [hcomp]
  refine forall₂_congr fun a b ↦ imp_congr_left ?_
  rw [hlift a, hlift b]
  exact D.lowerChainAtStandardLevel_eq_iff h₄ h₇ W hv hυ θ hθ ξ (hχ ξ) a.val b.val

end ConcreteTargetLattice

end TauCeti.OneSidedBound.AdmissibleData
