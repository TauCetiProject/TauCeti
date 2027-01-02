/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Lower.Lift
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.TargetForms
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Upper
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Exchange.Index
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Weight
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Transport
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Reindex
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Grid.LastPath
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Basic

/-!
# Terminal weight, lower-row archimedean types, and source reindexing

For admissible data `D` with chain length `m = 2 ^ D.e`, base rank `r = 3 ^ D.e'`, and step length
`t = 5 * r`, this file supplies the archimedean data for the concrete lower theta-lift chain
`Y_0 → ⋯ → Y_m`:
* the terminal rank `D.terminalRank`, `Fin`-indexing `D.terminalIndexEquiv`, block numbering
  `D.terminalBlockNumber`, terminal weight (`D.keptColumnCount`, `D.terminalColumnCount`,
  `D.terminalWeightDiagram`, `D.terminalDetShift`, `D.terminalWeightRep`), and continuous unitary
  irreducible representation `D.terminalGridWeightContRep` on `G_∞(Y_m)`;
* the concrete lower-row archimedean types `D.lowerChainTypes` (pullbacks of `compactDualMeasure`
  and `discreteSeriesKernel` for `j < m`, using `D.targetKernel` at `j = 0`, and `haarProb` with
  the matrix-coefficient kernel of `D.terminalGridWeightContRep` at `j = m`);
* the reindexing equivalences `D.targetPrincipalFormsEquiv`, `D.targetFormsToGridEquiv`,
  `D.lowerChainSourceEquiv`, and `D.targetFormsToLowerChainEquiv` identifying `D.targetForms` with
  the good forms at `(false, 0, 0)`.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.terminalRank`,
  `TauCeti.OneSidedBound.AdmissibleData.terminalIndexEquiv`,
  `TauCeti.OneSidedBound.AdmissibleData.terminalBlockNumber`: rank, canonical `Fin`-indexing, and
  block numbering of `Y_m`.
* `TauCeti.OneSidedBound.AdmissibleData.keptColumnCount`,
  `TauCeti.OneSidedBound.AdmissibleData.terminalColumnCount`,
  `TauCeti.OneSidedBound.AdmissibleData.terminalWeightDiagram`,
  `TauCeti.OneSidedBound.AdmissibleData.terminalDetShift`,
  `TauCeti.OneSidedBound.AdmissibleData.terminalWeightRep`,
  `TauCeti.OneSidedBound.AdmissibleData.terminalArchEquiv`,
  `TauCeti.OneSidedBound.AdmissibleData.terminalGridWeightContRep`: the terminal weight and its
  unitary irreducible representation on `Y_m`.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChainTypes`: the concrete discrete-series and
  terminal archimedean types on the lower row.
* `TauCeti.OneSidedBound.AdmissibleData.targetPrincipalFormsEquiv`,
  `TauCeti.OneSidedBound.AdmissibleData.targetFormsToGridEquiv`,
  `TauCeti.OneSidedBound.AdmissibleData.lowerChainSourceEquiv`,
  `TauCeti.OneSidedBound.AdmissibleData.targetFormsToLowerChainEquiv`: identification of
  `D.targetForms` with the good forms at `(false, 0, 0)`.

## Provenance

Adapted from `New.Data.keptColumns` and `New.Data.columnsY` (`New/UpperBound/Objects/Weights.lean`)
in [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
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

/-! ### Terminal rank, indexing, and block numbering of `Y_m` -/

/-- The rank of the terminal lower space `Y_m`: `n_m - 1 = 3 ^ D.e' + 2 ^ D.e * (5 * 3 ^ D.e')`. -/
def terminalRank : ℕ :=
  D.upperChainRank (2 ^ D.e) - 1

/-- Closed form of `D.terminalRank`. -/
theorem terminalRank_eq : D.terminalRank = 3 ^ D.e' + 2 ^ D.e * (5 * 3 ^ D.e') := by
  have hm := D.chainLength_le_rank
  rw [terminalRank, upperChainRank_def]
  have hmul : 2 ^ D.e * (5 * 3 ^ D.e' + 1) = 2 ^ D.e * (5 * 3 ^ D.e') + 2 ^ D.e := by ring
  omega

/-- Canonical equivalence identifying the index type of the terminal lower space
`Y_m = D.GridIndex false 0 (2 ^ D.e)` with `Fin D.terminalRank`. -/
def terminalIndexEquiv : D.GridIndex false 0 (2 ^ D.e) ≃ Fin D.terminalRank :=
  ((Equiv.sumCongr (finCongr D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow)
      ((Equiv.emptySum _ _).trans finProdFinEquiv)).trans finSumFinEquiv).trans
    (finCongr D.terminalRank_eq.symm)

/-- The block numbering of `Y_m` transported to `Fin D.terminalRank`. -/
def terminalBlockNumber : Fin D.terminalRank → ℕ :=
  D.lowerChainBlockNumber (2 ^ D.e) ∘ D.terminalIndexEquiv.symm

/-- Unfolding lemma for `terminalBlockNumber`. -/
theorem terminalBlockNumber_eq :
    D.terminalBlockNumber = D.lowerChainBlockNumber (2 ^ D.e) ∘ D.terminalIndexEquiv.symm :=
  (rfl)

/-- Unfolding lemma for `terminalBlockNumber`. -/
@[simp] theorem terminalBlockNumber_apply (i : Fin D.terminalRank) :
    D.terminalBlockNumber i = D.lowerChainBlockNumber (2 ^ D.e) (D.terminalIndexEquiv.symm i) :=
  (rfl)

/-! ### The terminal weight on `Y_m` -/

/-- The number of columns of height `h` of the top upper-chain weight on `X_m` that keep their
height under branching to `Y_m`: `D.reducedHalfGap` at each starting rank `k + j * (t + 1)`
(`j < 2 ^ D.e`), and `0` elsewhere. -/
def keptColumnCount (h : ℕ) : ℕ :=
  ThetaLift.definiteColumnCount (3 ^ D.e' + 1 - 2 ^ D.e) ((5 * 3 ^ D.e' + 1) / 2) (2 ^ D.e) 0
    D.reducedHalfGap D.reducedHalfGap h

/-- Unfolding lemma for `keptColumnCount`. -/
theorem keptColumnCount_def (h : ℕ) :
    D.keptColumnCount h = ThetaLift.definiteColumnCount (3 ^ D.e' + 1 - 2 ^ D.e)
      ((5 * 3 ^ D.e' + 1) / 2) (2 ^ D.e) 0 D.reducedHalfGap D.reducedHalfGap h :=
  (rfl)

/-- The column multiplicities of the terminal weight on `Y_m` at an infinite place `v`, obtained by
branching `D.upperChainColumnCount (2 ^ D.e) v` with kept columns `D.keptColumnCount`. -/
def terminalColumnCount (v : InfinitePlace E) (h : ℕ) : ℕ :=
  branchColumnCount (D.upperChainColumnCount (2 ^ D.e) v) D.keptColumnCount h

/-- Unfolding lemma for `terminalColumnCount`. -/
theorem terminalColumnCount_def (v : InfinitePlace E) (h : ℕ) :
    D.terminalColumnCount v h =
      branchColumnCount (D.upperChainColumnCount (2 ^ D.e) v) D.keptColumnCount h :=
  (rfl)

/-- The Young diagram of the terminal weight on `Y_m` at an infinite place `v`. -/
def terminalWeightDiagram (v : InfinitePlace E) : YoungDiagram :=
  YoungDiagram.ofColCounts D.terminalRank (D.terminalColumnCount v)

/-- Unfolding lemma for `terminalWeightDiagram`. -/
theorem terminalWeightDiagram_def (v : InfinitePlace E) :
    D.terminalWeightDiagram v = YoungDiagram.ofColCounts D.terminalRank (D.terminalColumnCount v) :=
  (rfl)

/-- Every diagram of the terminal weight on `Y_m` has at most `D.terminalRank` rows. -/
theorem colLen_zero_terminalWeightDiagram_le (v : InfinitePlace E) :
    (D.terminalWeightDiagram v).colLen 0 ≤ D.terminalRank :=
  YoungDiagram.colLen_zero_ofColCounts_le (by simp)

/-- The determinant shift of the terminal weight on `Y_m`: `D.upperChainDetShift (2 ^ D.e)`. -/
abbrev terminalDetShift : InfinitePlace E → ℤ :=
  D.upperChainDetShift (2 ^ D.e)

/-! ### Archimedean weight representation on `Y_m` -/

variable [IsCMField (P.hostField (22 * D.e))]

/-- The archimedean group isomorphism `G_∞(Y_m) ≃ₜ* G_∞(1 : Fin D.terminalRank → ℤˣ)` induced by
`D.terminalIndexEquiv`. -/
def terminalArchEquiv :
    infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ≃ₜ*
      infiniteAdelicUnitaryGroup E (1 : Fin D.terminalRank → ℤˣ) :=
  infiniteAdelicUnitaryGroup.reindexEquiv E D.terminalIndexEquiv
    (by rw [D.gridSign_lastPath_eq_one]; rfl)

/-- `terminalArchEquiv` reindexes the matrix along `D.terminalIndexEquiv`. -/
@[simp] theorem coe_terminalArchEquiv
    (g : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) :
    (D.terminalArchEquiv g : GL (Fin D.terminalRank) (InfiniteAdeleRing E)) =
      D.terminalIndexEquiv.reindexGL _ g :=
  infiniteAdelicUnitaryGroup.coe_reindexEquiv D.terminalIndexEquiv _ g

section WeightRep

variable [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]

/-- The coefficient representation on the standard definite space of rank `D.terminalRank` for the
terminal weight `(D.terminalWeightDiagram, D.terminalDetShift)`. -/
abbrev terminalWeightRep
    [∀ v : InfinitePlace E, DecidableEq (BoundedSSYT D.terminalRank (D.terminalWeightDiagram v))] :
    Representation ℂ (infiniteAdelicUnitaryGroup E (1 : Fin D.terminalRank → ℤˣ))
      (WeylCoord (fun _ : InfinitePlace E ↦ D.terminalRank) D.terminalWeightDiagram) :=
  (P.hostCMType (22 * D.e)).schurWeightRep D.terminalRank D.terminalWeightDiagram D.terminalDetShift

/-- The terminal weight representation pulled back to `G_∞(Y_m)` as a continuous representation. -/
def terminalGridWeightContRep
    [∀ v : InfinitePlace E, DecidableEq (BoundedSSYT D.terminalRank (D.terminalWeightDiagram v))] :
    ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)))
      (WeylCoord (fun _ : InfinitePlace E ↦ D.terminalRank) D.terminalWeightDiagram) :=
  Representation.toContRepresentation
    (D.terminalWeightRep.comp D.terminalArchEquiv.toMonoidHom)

/-- The underlying representation of `terminalGridWeightContRep` is `terminalWeightRep` composed
with `terminalArchEquiv`. -/
theorem terminalGridWeightContRep_toRepresentation_apply
    [∀ v : InfinitePlace E, DecidableEq (BoundedSSYT D.terminalRank (D.terminalWeightDiagram v))]
    (z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)))
    (w : WeylCoord (fun _ : InfinitePlace E ↦ D.terminalRank) D.terminalWeightDiagram) :
    (D.terminalGridWeightContRep.toRepresentation) z w =
      D.terminalWeightRep (D.terminalArchEquiv z) w := by
  simp [terminalGridWeightContRep]

/-- The terminal weight representation on `G_∞(Y_m)` is strongly continuous. -/
theorem continuous_terminalGridWeightContRep
    [∀ v : InfinitePlace E, DecidableEq (BoundedSSYT D.terminalRank (D.terminalWeightDiagram v))]
    (w : WeylCoord (fun _ : InfinitePlace E ↦ D.terminalRank) D.terminalWeightDiagram) :
    Continuous fun z ↦ D.terminalGridWeightContRep z w := by
  have heq : (fun z ↦ D.terminalGridWeightContRep z w) =
      (fun z ↦ D.terminalWeightRep z w) ∘ D.terminalArchEquiv := by
    funext z
    rw [terminalGridWeightContRep, Representation.toContRepresentation_apply, MonoidHom.comp_apply]
    rfl
  rw [heq]
  exact ((P.hostCMType (22 * D.e)).continuous_schurWeightRep_apply D.terminalRank
    D.terminalWeightDiagram D.terminalDetShift w).comp D.terminalArchEquiv.continuous

/-- The terminal weight representation on `G_∞(Y_m)` is unitary. -/
theorem isUnitary_terminalGridWeightContRep
    [∀ v : InfinitePlace E, DecidableEq (BoundedSSYT D.terminalRank (D.terminalWeightDiagram v))] :
    D.terminalGridWeightContRep.IsUnitary := by
  refine (ContRepresentation.isUnitary_iff_norm_map _).2 fun z w ↦ ?_
  have heq : D.terminalGridWeightContRep z w =
      ((P.hostCMType (22 * D.e)).schurWeightRep D.terminalRank D.terminalWeightDiagram
        D.terminalDetShift).toContRepresentation (D.terminalArchEquiv z) w := by
    rw [terminalGridWeightContRep, Representation.toContRepresentation_apply,
      Representation.toContRepresentation_apply, MonoidHom.comp_apply]
    rfl
  rw [heq]
  exact ((P.hostCMType (22 * D.e)).isUnitary_schurWeightRep D.terminalRank
    D.terminalWeightDiagram D.terminalDetShift).norm_map (D.terminalArchEquiv z) w

/-- The terminal weight representation on `G_∞(Y_m)` is irreducible. -/
theorem isIrreducible_terminalGridWeightContRep
    [∀ v : InfinitePlace E, DecidableEq (BoundedSSYT D.terminalRank (D.terminalWeightDiagram v))] :
    D.terminalGridWeightContRep.toRepresentation.IsIrreducible := by
  rw [terminalGridWeightContRep, Representation.toContRepresentation_toRepresentation]
  exact (D.terminalArchEquiv.toMonoidHom.isIrreducible_comp_surjective_iff
    D.terminalArchEquiv.surjective _).2
    ((P.hostCMType (22 * D.e)).isIrreducible_schurWeightRep
      D.colLen_zero_terminalWeightDiagram_le D.terminalDetShift)

end WeightRep


/-- Reindexing an integral point commutes with reduction modulo a finite place `w`. -/
theorem residueProj_reindexEquiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (w : HeightOneSpectrum (𝓞 E))
    (h : integralAdelicUnitaryGroup E ι) :
    residueProj E κ w
        ⟨finiteAdelicUnitaryGroup.reindexEquiv E e h.val,
          (finiteAdelicUnitaryGroup.reindexEquiv_mem_integralAdelicUnitaryGroup_iff e).2 h.prop⟩ =
      e.reindexGL _ (residueProj E ι w h) := by
  have hint : integralAdelicUnitaryGroup.integralProj E κ w
        ⟨finiteAdelicUnitaryGroup.reindexEquiv E e h.val,
          (finiteAdelicUnitaryGroup.reindexEquiv_mem_integralAdelicUnitaryGroup_iff e).2 h.prop⟩ =
      e.reindexGL _ (integralAdelicUnitaryGroup.integralProj E ι w h) := by
    rw [integralAdelicUnitaryGroup.integralProj_eq_iff]
    apply Units.ext
    ext i j
    simp [GeneralLinearGroup.map_apply, Equiv.coe_reindexGL,
      finiteAdelicUnitaryGroup.coe_reindexEquiv]
  rw [integralAdelicUnitaryGroup.residueProj_apply, integralAdelicUnitaryGroup.residueProj_apply,
    hint]
  apply Units.ext
  ext i j
  simp [GeneralLinearGroup.map_apply, Equiv.coe_reindexGL]


/-! ### Concrete lower-row archimedean types and source reindexing -/

section LowerChainTypes

/-- The rank `3 ^ D.e' + j * (5 * 3 ^ D.e')` of the `j`-th lower space
`Y_j = D.gridSpace W 0 false 0 j`. -/
def lowerChainRank (j : ℕ) : ℕ :=
  3 ^ D.e' + j * (5 * 3 ^ D.e')

/-- Canonical equivalence identifying the index type of `Y_j = D.GridIndex false 0 j` with
`Fin (D.lowerChainRank j)`. -/
def lowerChainIndexEquiv (j : ℕ) : D.GridIndex false 0 j ≃ Fin (D.lowerChainRank j) :=
  (Equiv.sumCongr (finCongr D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow)
    ((Equiv.emptySum _ _).trans finProdFinEquiv)).trans finSumFinEquiv

/-- The signs of `Y_j` reindexed to `Fin (D.lowerChainRank j)`. -/
def lowerChainFinSign (j : ℕ) : Fin (D.lowerChainRank j) → ℤˣ :=
  D.gridSign false 0 0 j ∘ (D.lowerChainIndexEquiv j).symm

/-- The doubled discrete-series parameter of `Y_j` reindexed to `Fin (D.lowerChainRank j)`. -/
def lowerChainFinParam (j : ℕ) (τ : InfinitePlace E) : Fin (D.lowerChainRank j) → ℤ :=
  D.gridParam false 0 0 j τ ∘ (D.lowerChainIndexEquiv j).symm

/-- The archimedean group isomorphism `G_∞(Y_0) ≃ₜ* G_∞(D.targetSign)` induced by
`D.targetIndexEquiv`. -/
def targetArchEquiv :
    infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 0) ≃ₜ*
      infiniteAdelicUnitaryGroup E D.targetSign :=
  infiniteAdelicUnitaryGroup.reindexEquiv E D.targetIndexEquiv
    D.gridSign_comp_targetIndexEquiv_symm

/-- The archimedean group isomorphism `G_∞(Y_j) ≃ₜ* G_∞(D.lowerChainFinSign j)` induced by
`D.lowerChainIndexEquiv j`. -/
def lowerChainArchEquiv (j : ℕ) :
    infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 j) ≃ₜ*
      infiniteAdelicUnitaryGroup E (D.lowerChainFinSign j) :=
  infiniteAdelicUnitaryGroup.reindexEquiv E (D.lowerChainIndexEquiv j) rfl

private local instance instOpensMeasurableSpaceInfiniteAdelicUnitaryGroupHost {ι : Type*}
    [Fintype ι] [DecidableEq ι] (s : ι → ℤˣ) :
    OpensMeasurableSpace (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) s) :=
  inferInstance

private local instance instBorelSpaceInfiniteAdelicUnitaryGroupHost {ι : Type*} [Fintype ι]
    [DecidableEq ι] (s : ι → ℤˣ) :
    BorelSpace (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) s) :=
  inferInstance

private def lowerChainColumnMeasure [MeasurableSpace (Fock.unitaryGroup D.targetSign)]
    (z : Bool) : (i : ℕ) → Measure (infiniteAdelicUnitaryGroup E (D.gridSign z i 0 0))
  | 0 => match z with
    | false => ((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign).map
        D.targetArchEquiv.symm
    | true => infiniteAdelicUnitaryGroup.placeHaar E _
  | i + 1 => (lowerChainColumnMeasure z i).map
      (infiniteAdelicUnitaryGroup.negEquivOfEq (D.gridSign_succ_zero_zero z i))

private theorem isHaarMeasure_lowerChainColumnMeasure
    [MeasurableSpace (Fock.unitaryGroup D.targetSign)]
    [BorelSpace (Fock.unitaryGroup D.targetSign)] (z : Bool) :
    ∀ i, (D.lowerChainColumnMeasure z i).IsHaarMeasure
  | 0 => by
    cases z
    · exact D.targetArchEquiv.symm.isHaarMeasure_map _
    · change (infiniteAdelicUnitaryGroup.placeHaar E _).IsHaarMeasure
      infer_instance
  | i + 1 =>
    have := isHaarMeasure_lowerChainColumnMeasure z i
    (infiniteAdelicUnitaryGroup.negEquivOfEq (D.gridSign_succ_zero_zero z i)).isHaarMeasure_map _

private def lowerChainColumnKernel [MeasurableSpace (Fock.unitaryGroup D.targetSign)]
    (z : Bool) : (i : ℕ) → infiniteAdelicUnitaryGroup E (D.gridSign z i 0 0) → ℂ
  | 0 => match z with
    | false => D.targetKernel ∘ D.targetArchEquiv
    | true => 0
  | i + 1 => lowerChainColumnKernel z i ∘
      (infiniteAdelicUnitaryGroup.negEquivOfEq (D.gridSign_succ_zero_zero z i)).symm

private def lowerChainStepMeasure (j : ℕ) :
    Measure (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 j)) :=
  letI : MeasurableSpace (Fock.unitaryGroup (D.lowerChainFinSign j)) := borel _
  ((P.hostCMType (22 * D.e)).compactDualMeasure (D.lowerChainFinSign j)).map
    (D.lowerChainArchEquiv j).symm

private theorem isHaarMeasure_lowerChainStepMeasure (j : ℕ) :
    (D.lowerChainStepMeasure j).IsHaarMeasure := by
  let : MeasurableSpace (Fock.unitaryGroup (D.lowerChainFinSign j)) := borel _
  have : BorelSpace (Fock.unitaryGroup (D.lowerChainFinSign j)) := ⟨rfl⟩
  exact (D.lowerChainArchEquiv j).symm.isHaarMeasure_map _

private def lowerChainStepKernel (j : ℕ) :
    infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 j) → ℂ :=
  letI : MeasurableSpace (Fock.unitaryGroup (D.lowerChainFinSign j)) := borel _
  (P.hostCMType (22 * D.e)).discreteSeriesKernel (D.lowerChainFinSign j)
    (D.lowerChainFinParam j) ∘ D.lowerChainArchEquiv j

private def terminalTypeMeasure :
    Measure (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) :=
  haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)))

private def terminalTypeKernel [DecidableEq (InfinitePlace E)]
    [∀ w : InfinitePlace E, DecidableEq (BoundedSSYT D.terminalRank (D.terminalWeightDiagram w))]
    (v : WeylCoord (fun _ : InfinitePlace E ↦ D.terminalRank) D.terminalWeightDiagram) :
    infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) → ℂ :=
  fun z ↦ (Module.finrank ℂ
    (WeylCoord (fun _ : InfinitePlace E ↦ D.terminalRank) D.terminalWeightDiagram) : ℂ) *
    ⟪v, D.terminalGridWeightContRep z v⟫_ℂ

private def terminalOrStepMeasure (n : ℕ) :
    Measure (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 n)) :=
  if h : n = 2 ^ D.e then h ▸ D.terminalTypeMeasure else D.lowerChainStepMeasure n

private theorem isHaarMeasure_terminalOrStepMeasure (n : ℕ) :
    (D.terminalOrStepMeasure n).IsHaarMeasure := by
  unfold terminalOrStepMeasure
  split_ifs with h
  · subst h
    change (haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)))).IsHaarMeasure
    infer_instance
  · exact D.isHaarMeasure_lowerChainStepMeasure n

private theorem terminalOrStepMeasure_terminal :
    D.terminalOrStepMeasure (2 ^ D.e) = D.terminalTypeMeasure := by
  simp [terminalOrStepMeasure]

private def terminalOrStepKernel [DecidableEq (InfinitePlace E)]
    [∀ w : InfinitePlace E, DecidableEq (BoundedSSYT D.terminalRank (D.terminalWeightDiagram w))]
    (v : WeylCoord (fun _ : InfinitePlace E ↦ D.terminalRank) D.terminalWeightDiagram) (n : ℕ) :
    infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 n) → ℂ :=
  if h : n = 2 ^ D.e then h ▸ D.terminalTypeKernel v else D.lowerChainStepKernel n

private theorem terminalOrStepKernel_terminal [DecidableEq (InfinitePlace E)]
    [∀ w : InfinitePlace E, DecidableEq (BoundedSSYT D.terminalRank (D.terminalWeightDiagram w))]
    (v : WeylCoord (fun _ : InfinitePlace E ↦ D.terminalRank) D.terminalWeightDiagram) :
    D.terminalOrStepKernel v (2 ^ D.e) = D.terminalTypeKernel v := by
  simp [terminalOrStepKernel]

/-- **The concrete archimedean types of the lower theta-lift chain**:
* at the source node `(false, 0, 0)`, the pullback of `compactDualMeasure D.targetSign` and
  `D.targetKernel` along `D.targetArchEquiv`;
* at intermediate lower-row nodes `(false, 0, j)` (`0 < j < 2 ^ D.e`), the pullback of
  `compactDualMeasure` and `discreteSeriesKernel` for `D.gridParam false 0 0 j`;
* at the terminal definite node `(false, 0, 2 ^ D.e)`, `haarProb` and the matrix-coefficient kernel
  `(dim W') * ⟪v, D.terminalGridWeightContRep · v⟫_ℂ`. -/
def lowerChainTypes [DecidableEq (InfinitePlace E)]
    [MeasurableSpace (Fock.unitaryGroup D.targetSign)]
    [BorelSpace (Fock.unitaryGroup D.targetSign)]
    [∀ w : InfinitePlace E, DecidableEq (BoundedSSYT D.terminalRank (D.terminalWeightDiagram w))]
    (v : WeylCoord (fun _ : InfinitePlace E ↦ D.terminalRank) D.terminalWeightDiagram) :
    D.TriangleTypes where
  μ z i n := Nat.casesOn
    (motive := fun n ↦ Measure (infiniteAdelicUnitaryGroup E (D.gridSign z i 0 n)))
    n (D.lowerChainColumnMeasure z i) fun m ↦
      Bool.casesOn
        (motive := fun z ↦ Measure (infiniteAdelicUnitaryGroup E (D.gridSign z i 0 (m + 1))))
        z
        (Nat.casesOn
          (motive := fun i ↦ Measure (infiniteAdelicUnitaryGroup E (D.gridSign false i 0 (m + 1))))
          i (D.terminalOrStepMeasure (m + 1)) fun _ ↦ infiniteAdelicUnitaryGroup.placeHaar E _)
        (infiniteAdelicUnitaryGroup.placeHaar E _)
  e z i n := Nat.casesOn
    (motive := fun n ↦ infiniteAdelicUnitaryGroup E (D.gridSign z i 0 n) → ℂ)
    n (D.lowerChainColumnKernel z i) fun m ↦
      Bool.casesOn (motive := fun z ↦ infiniteAdelicUnitaryGroup E (D.gridSign z i 0 (m + 1)) → ℂ)
        z
        (Nat.casesOn
          (motive := fun i ↦ infiniteAdelicUnitaryGroup E (D.gridSign false i 0 (m + 1)) → ℂ)
          i (D.terminalOrStepKernel v (m + 1)) fun _ ↦ 0)
        0
  map_neg _ _ := rfl
  comp_neg _ _ := rfl
  isHaarMeasure z i n := by
    cases n with
    | zero => exact D.isHaarMeasure_lowerChainColumnMeasure z i
    | succ m =>
      cases z with
      | true => exact inferInstance
      | false =>
        cases i with
        | zero => exact D.isHaarMeasure_terminalOrStepMeasure (m + 1)
        | succ _ => exact inferInstance

/-- At `(false, 0, 0)`, the measure of `lowerChainTypes` is the pullback of
`compactDualMeasure D.targetSign` along `D.targetArchEquiv`. -/
@[simp] theorem lowerChainTypes_μ_zero [DecidableEq (InfinitePlace E)]
    [MeasurableSpace (Fock.unitaryGroup D.targetSign)]
    [BorelSpace (Fock.unitaryGroup D.targetSign)]
    [∀ w : InfinitePlace E, DecidableEq (BoundedSSYT D.terminalRank (D.terminalWeightDiagram w))]
    (v : WeylCoord (fun _ : InfinitePlace E ↦ D.terminalRank) D.terminalWeightDiagram) :
    (D.lowerChainTypes v).μ false 0 0 =
      ((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign).map D.targetArchEquiv.symm :=
  (rfl)

/-- At `(false, 0, 0)`, the kernel of `lowerChainTypes` is `D.targetKernel ∘ D.targetArchEquiv`. -/
@[simp] theorem lowerChainTypes_e_zero [DecidableEq (InfinitePlace E)]
    [MeasurableSpace (Fock.unitaryGroup D.targetSign)]
    [BorelSpace (Fock.unitaryGroup D.targetSign)]
    [∀ w : InfinitePlace E, DecidableEq (BoundedSSYT D.terminalRank (D.terminalWeightDiagram w))]
    (v : WeylCoord (fun _ : InfinitePlace E ↦ D.terminalRank) D.terminalWeightDiagram) :
    (D.lowerChainTypes v).e false 0 0 = D.targetKernel ∘ D.targetArchEquiv :=
  (rfl)

private theorem lowerChainTypes_μ_succ [DecidableEq (InfinitePlace E)]
    [MeasurableSpace (Fock.unitaryGroup D.targetSign)]
    [BorelSpace (Fock.unitaryGroup D.targetSign)]
    [∀ w : InfinitePlace E, DecidableEq (BoundedSSYT D.terminalRank (D.terminalWeightDiagram w))]
    (v : WeylCoord (fun _ : InfinitePlace E ↦ D.terminalRank) D.terminalWeightDiagram) (m : ℕ) :
    (D.lowerChainTypes v).μ false 0 (m + 1) = D.terminalOrStepMeasure (m + 1) :=
  (rfl)

private theorem lowerChainTypes_e_succ [DecidableEq (InfinitePlace E)]
    [MeasurableSpace (Fock.unitaryGroup D.targetSign)]
    [BorelSpace (Fock.unitaryGroup D.targetSign)]
    [∀ w : InfinitePlace E, DecidableEq (BoundedSSYT D.terminalRank (D.terminalWeightDiagram w))]
    (v : WeylCoord (fun _ : InfinitePlace E ↦ D.terminalRank) D.terminalWeightDiagram) (m : ℕ) :
    (D.lowerChainTypes v).e false 0 (m + 1) = D.terminalOrStepKernel v (m + 1) :=
  (rfl)

/-- At `(false, 0, 2 ^ D.e)`, the measure of `lowerChainTypes` is `haarProb`. -/
@[simp] theorem lowerChainTypes_μ_terminal [DecidableEq (InfinitePlace E)]
    [MeasurableSpace (Fock.unitaryGroup D.targetSign)]
    [BorelSpace (Fock.unitaryGroup D.targetSign)]
    [∀ w : InfinitePlace E, DecidableEq (BoundedSSYT D.terminalRank (D.terminalWeightDiagram w))]
    (v : WeylCoord (fun _ : InfinitePlace E ↦ D.terminalRank) D.terminalWeightDiagram) :
    (D.lowerChainTypes v).μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) := by
  have h : ∀ n, n = 2 ^ D.e →
      (D.lowerChainTypes v).μ false 0 n = D.terminalOrStepMeasure n := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hn ▸ (Nat.two_pow_pos D.e).ne')
    exact D.lowerChainTypes_μ_succ v m
  exact (h (2 ^ D.e) rfl).trans D.terminalOrStepMeasure_terminal

/-- At `(false, 0, 2 ^ D.e)`, the kernel of `lowerChainTypes` is the matrix-coefficient kernel
of `D.terminalGridWeightContRep` at `v`. -/
@[simp] theorem lowerChainTypes_e_terminal [DecidableEq (InfinitePlace E)]
    [MeasurableSpace (Fock.unitaryGroup D.targetSign)]
    [BorelSpace (Fock.unitaryGroup D.targetSign)]
    [∀ w : InfinitePlace E, DecidableEq (BoundedSSYT D.terminalRank (D.terminalWeightDiagram w))]
    (v : WeylCoord (fun _ : InfinitePlace E ↦ D.terminalRank) D.terminalWeightDiagram) :
    (D.lowerChainTypes v).e false 0 (2 ^ D.e) = fun z ↦
      (Module.finrank ℂ
        (WeylCoord (fun _ : InfinitePlace E ↦ D.terminalRank) D.terminalWeightDiagram) : ℂ) *
        ⟪v, D.terminalGridWeightContRep z v⟫_ℂ := by
  have h : ∀ n, n = 2 ^ D.e →
      (D.lowerChainTypes v).e false 0 n = D.terminalOrStepKernel v n := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hn ▸ (Nat.two_pow_pos D.e).ne')
    exact D.lowerChainTypes_e_succ v m
  exact (h (2 ^ D.e) rfl).trans (D.terminalOrStepKernel_terminal v)

/-! ### Identifying `D.targetForms` with the good forms at `(false, 0, 0)` -/

private def targetAdelicEquiv :
    adelicUnitaryGroup E D.targetSign ≃ₜ* adelicUnitaryGroup E (D.gridSign false 0 0 0) :=
  let eProd : infiniteAdelicUnitaryGroup E D.targetSign ×
      finiteAdelicUnitaryGroup E (Fin (3 ^ D.e')) ≃ₜ*
      infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 0) ×
      finiteAdelicUnitaryGroup E (D.GridIndex false 0 0) :=
    { toMulEquiv := MulEquiv.prodCongr D.targetArchEquiv.symm.toMulEquiv
        (finiteAdelicUnitaryGroup.reindexEquiv E D.targetIndexEquiv).symm.toMulEquiv
      continuous_toFun := (D.targetArchEquiv.symm.continuous.comp continuous_fst).prodMk
        ((finiteAdelicUnitaryGroup.reindexEquiv E D.targetIndexEquiv).symm.continuous.comp
          continuous_snd)
      continuous_invFun := (D.targetArchEquiv.continuous.comp continuous_fst).prodMk
        ((finiteAdelicUnitaryGroup.reindexEquiv E D.targetIndexEquiv).continuous.comp
          continuous_snd) }
  ((adelicUnitaryGroup.prodEquiv E D.targetSign).trans eProd).trans
    (adelicUnitaryGroup.prodEquiv E (D.gridSign false 0 0 0)).symm

private theorem targetAdelicEquiv_ofFinite (k : finiteAdelicUnitaryGroup E (Fin (3 ^ D.e'))) :
    D.targetAdelicEquiv (adelicUnitaryGroup.ofFinite E D.targetSign k) =
      adelicUnitaryGroup.ofFinite E (D.gridSign false 0 0 0)
        ((finiteAdelicUnitaryGroup.reindexEquiv E D.targetIndexEquiv).symm k) := by
  apply (adelicUnitaryGroup.prodEquiv E (D.gridSign false 0 0 0)).injective
  simp [targetAdelicEquiv]

private theorem targetAdelicEquiv_ofInfinite (z : infiniteAdelicUnitaryGroup E D.targetSign) :
    D.targetAdelicEquiv (adelicUnitaryGroup.ofInfinite E D.targetSign z) =
      adelicUnitaryGroup.ofInfinite E (D.gridSign false 0 0 0) (D.targetArchEquiv.symm z) := by
  apply (adelicUnitaryGroup.prodEquiv E (D.gridSign false 0 0 0)).injective
  simp [targetAdelicEquiv]

private theorem targetAdelicEquiv_mem_rationalPoints_iff (W : WeilData (P.hostCMType (22 * D.e)))
    (g : adelicUnitaryGroup E D.targetSign) :
    D.targetAdelicEquiv g ∈ (D.gridSpace W 0 false 0 0).rationalPoints ↔
      g ∈ (D.targetSpace W).rationalPoints := by
  let g₀ : adelicUnitaryGroup E (D.gridSign false 0 0 0 ∘ D.targetIndexEquiv.symm) :=
    (MulEquiv.subgroupCongr (congrArg (adelicUnitaryGroup E)
      D.gridSign_comp_targetIndexEquiv_symm)).symm g
  have heq : D.targetAdelicEquiv g =
      (adelicUnitaryGroup.reindexEquiv E D.targetIndexEquiv (D.gridSign false 0 0 0)).symm g₀ := by
    apply Subtype.ext
    rw [adelicUnitaryGroup.coe_reindexEquiv_symm]
    have hg₀ : (g₀ : GL (Fin (3 ^ D.e')) (InfiniteAdeleRing E) × GL (Fin (3 ^ D.e')) 𝔸ᶠ[E]) =
        (g : GL (Fin (3 ^ D.e')) (InfiniteAdeleRing E) × GL (Fin (3 ^ D.e')) 𝔸ᶠ[E]) := by
      simp [g₀, MulEquiv.subgroupCongr_symm_apply]
    rw [hg₀]
    apply Prod.ext
    · simp [targetAdelicEquiv, targetArchEquiv, infiniteAdelicUnitaryGroup.coe_reindexEquiv_symm]
    · simp [targetAdelicEquiv, finiteAdelicUnitaryGroup.coe_reindexEquiv_symm]
  rw [heq, targetSpace_def]
  have hcast : ∀ {s₁ s₂ : Fin (3 ^ D.e') → ℤˣ} (hs : s₁ = s₂)
      (V : FramedHermitianSpace E s₁) (h : adelicUnitaryGroup E s₂),
      h ∈ (V.castSigns hs).rationalPoints ↔
        (MulEquiv.subgroupCongr (congrArg (adelicUnitaryGroup E) hs)).symm h ∈
          V.rationalPoints := by
    rintro s₁ _ rfl V h
    rw [FramedHermitianSpace.castSigns_rfl]
    have h1 : (MulEquiv.subgroupCongr
        (congrArg (adelicUnitaryGroup E) (rfl : s₁ = s₁))).symm h = h :=
      Subtype.ext (by simp [MulEquiv.subgroupCongr_symm_apply])
    rw [h1]
  rw [hcast, FramedHermitianSpace.rationalPoints_reindex, Subgroup.mem_map_equiv]

private theorem coeff_labelIdempotent_reindexGL {k K : Type*} [Field k] [Finite k] [Field K]
    [Algebra k K] (T : MulChar K ℂ) {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ) (c : Polynomial k) (g : GL ι k) :
    (HallAlgebra.labelIdempotent T ι c).coeff g =
      (HallAlgebra.labelIdempotent T κ c).coeff (e.reindexGL k g) := by
  let : Fintype (GL ι k) := Fintype.ofFinite _
  let : Fintype (GL κ k) := Fintype.ofFinite _
  rw [HallAlgebra.labelIdempotent_eq_classFunctionIdempotent_ite,
    HallAlgebra.labelIdempotent_eq_classFunctionIdempotent_ite,
    Representation.classFunctionIdempotent_coeff, Representation.classFunctionIdempotent_coeff,
    Nat.card_congr (e.reindexGL k).toEquiv, Fintype.card_congr e]
  split_ifs with h
  · rw [HallAlgebra.toClassFunction_reindexGL _ e 1, map_one,
      HallAlgebra.toClassFunction_reindexGL _ e g⁻¹, map_inv]
  · simp

omit [IsCMField (P.hostField (22 * D.e))] in
private theorem coeff_goodIdempotent_reindexGL {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (T_char : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ)
    (g : ∀ w : D.auxiliaryPrimePlaces, GL ι (ResidueField (w.val.adicCompletionIntegers E))) :
    (D.goodIdempotent T_char ι).coeff g =
      (D.goodIdempotent T_char κ).coeff (fun w ↦ e.reindexGL _ (g w)) := by
  let _ (w : D.auxiliaryPrimePlaces) :
      Algebra (ResidueField (w.val.adicCompletionIntegers E))
        (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) :=
    AlgebraicClosure.instAlgebra _
  rw [goodIdempotent_def, goodIdempotent_def, SecondMoment.goodIdempotent_def,
    SecondMoment.goodIdempotent_def, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_sum,
    sum_apply, sum_apply, Fintype.card_congr e]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [HallAlgebra.coeff_tupleIdempotent, HallAlgebra.coeff_tupleIdempotent]
  exact Finset.prod_congr rfl fun w _ ↦ coeff_labelIdempotent_reindexGL (T_char w) e (c w) (g w)

private def targetFormsOfTypeEquiv [MeasurableSpace (Fock.unitaryGroup D.targetSign)]
    (W : WeilData (P.hostCMType (22 * D.e))) :
    ((D.targetSpace W).formsOfType
        ((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign) D.targetKernel).toSubmodule
      ≃ₗ[ℂ]
      ((D.gridSpace W 0 false 0 0).formsOfType
        (((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign).map D.targetArchEquiv.symm)
        (D.targetKernel ∘ D.targetArchEquiv)).toSubmodule :=
  FramedHermitianSpace.formsOfTypeTransport D.targetAdelicEquiv_ofFinite
    (D.targetAdelicEquiv_mem_rationalPoints_iff W) D.targetAdelicEquiv_ofInfinite
    ((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign) D.targetKernel

private theorem reindexEquiv_mem_auxiliaryResidueLevel_iff
    {k : finiteAdelicUnitaryGroup E (D.GridIndex false 0 0)} :
    finiteAdelicUnitaryGroup.reindexEquiv E D.targetIndexEquiv k ∈
        residueLevel E (Fin (3 ^ D.e')) (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥ ↔
      k ∈ residueLevel E (D.GridIndex false 0 0) (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥ := by
  simp only [mem_residueLevel_iff, Subgroup.mem_bot, funext_iff,
    integralAdelicUnitaryGroup.residuePi_apply, Pi.one_apply]
  constructor
  · rintro ⟨hk_int, hres⟩
    have hk' : k ∈ integralAdelicUnitaryGroup E (D.GridIndex false 0 0) :=
      (finiteAdelicUnitaryGroup.reindexEquiv_mem_integralAdelicUnitaryGroup_iff
        D.targetIndexEquiv).1 hk_int
    refine ⟨hk', fun w ↦ ?_⟩
    have h1 := D.residueProj_reindexEquiv D.targetIndexEquiv w.val ⟨k, hk'⟩
    rw [hres w] at h1
    exact (D.targetIndexEquiv.reindexGL _).injective (h1.symm.trans (map_one _).symm)
  · rintro ⟨hk_int, hres⟩
    refine ⟨(finiteAdelicUnitaryGroup.reindexEquiv_mem_integralAdelicUnitaryGroup_iff
      D.targetIndexEquiv).2 hk_int, fun w ↦ ?_⟩
    rw [D.residueProj_reindexEquiv D.targetIndexEquiv w.val ⟨k, hk_int⟩, hres w, map_one]

/-- Linear equivalence transporting principal-level forms on `D.targetSpace W` (with
`compactDualMeasure D.targetSign` and `D.targetKernel`) to principal-level forms on
`Y_0 = D.gridSpace W 0 false 0 0` (with the pulled-back measure and kernel). -/
def targetPrincipalFormsEquiv [MeasurableSpace (Fock.unitaryGroup D.targetSign)]
    (W : WeilData (P.hostCMType (22 * D.e))) :
    (D.targetSpace W).principalForms
        ((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign) D.targetKernel
        (fun w : D.auxiliaryPrimePlaces ↦ w.val) ≃ₗ[ℂ]
      (D.gridSpace W 0 false 0 0).principalForms
        (((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign).map D.targetArchEquiv.symm)
        (D.targetKernel ∘ D.targetArchEquiv)
        (fun w : D.auxiliaryPrimePlaces ↦ w.val) :=
  (D.targetFormsOfTypeEquiv W).ofSubmodules _ _ <| by
    let hfin := finiteAdelicUnitaryGroup.reindexEquiv E D.targetIndexEquiv
    ext F
    obtain ⟨F, rfl⟩ := (D.targetFormsOfTypeEquiv W).surjective F
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap,
      (D.targetFormsOfTypeEquiv W).injective.eq_iff, exists_eq_right,
      FramedHermitianSpace.principalForms_def, Representation.mem_invariants,
      MonoidHom.comp_apply, Subgroup.coe_subtype]
    constructor
    · intro hF ⟨k, hk⟩
      have hmem' := D.reindexEquiv_mem_auxiliaryResidueLevel_iff.2 hk
      have hrep := FramedHermitianSpace.formsOfTypeTransport_toRepresentation
        D.targetAdelicEquiv_ofFinite (D.targetAdelicEquiv_mem_rationalPoints_iff W)
        D.targetAdelicEquiv_ofInfinite (hfin k) F
      rw [hfin.symm_apply_apply k] at hrep
      exact hrep.symm.trans (congrArg (D.targetFormsOfTypeEquiv W) (hF ⟨hfin k, hmem'⟩))
    · intro hF ⟨k, hk⟩
      have hmem' : hfin.symm k ∈
          residueLevel E (D.GridIndex false 0 0) (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥ := by
        rw [← D.reindexEquiv_mem_auxiliaryResidueLevel_iff, hfin.apply_symm_apply]
        exact hk
      have hrep := FramedHermitianSpace.formsOfTypeTransport_toRepresentation
        D.targetAdelicEquiv_ofFinite (D.targetAdelicEquiv_mem_rationalPoints_iff W)
        D.targetAdelicEquiv_ofInfinite k F
      exact (D.targetFormsOfTypeEquiv W).injective (hrep.trans (hF ⟨hfin.symm k, hmem'⟩))

private theorem targetPrincipalFormsEquiv_principalRep
    [MeasurableSpace (Fock.unitaryGroup D.targetSign)]
    (W : WeilData (P.hostCMType (22 * D.e)))
    (y : ∀ w : D.auxiliaryPrimePlaces,
      GL (Fin (3 ^ D.e')) (ResidueField (w.val.adicCompletionIntegers E)))
    (F : (D.targetSpace W).principalForms
      ((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign) D.targetKernel
      (fun w : D.auxiliaryPrimePlaces ↦ w.val)) :
    D.targetPrincipalFormsEquiv W
        ((D.targetSpace W).principalRep
          ((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign) D.targetKernel
          (D.residuePi_auxiliaryPrimePlaces_surjective (Fin (3 ^ D.e'))) y F) =
      (D.gridSpace W 0 false 0 0).principalRep
        (((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign).map D.targetArchEquiv.symm)
        (D.targetKernel ∘ D.targetArchEquiv)
        (D.residuePi_auxiliaryPrimePlaces_surjective (D.GridIndex false 0 0))
        (fun w ↦ D.targetIndexEquiv.symm.reindexGL _ (y w))
        (D.targetPrincipalFormsEquiv W F) := by
  obtain ⟨h, rfl⟩ := D.residuePi_auxiliaryPrimePlaces_surjective (Fin (3 ^ D.e')) y
  let hfin := finiteAdelicUnitaryGroup.reindexEquiv E D.targetIndexEquiv
  let h' : integralAdelicUnitaryGroup E (D.GridIndex false 0 0) :=
    ⟨hfin.symm h.val,
      (finiteAdelicUnitaryGroup.reindexEquiv_symm_mem_integralAdelicUnitaryGroup_iff
        D.targetIndexEquiv).2 h.prop⟩
  have hres : integralAdelicUnitaryGroup.residuePi E (D.GridIndex false 0 0)
      (fun w : D.auxiliaryPrimePlaces ↦ w.val) h' =
      fun w ↦ D.targetIndexEquiv.symm.reindexGL _
        (integralAdelicUnitaryGroup.residuePi E (Fin (3 ^ D.e'))
          (fun w : D.auxiliaryPrimePlaces ↦ w.val) h w) := by
    ext w i j
    have h1 := D.residueProj_reindexEquiv D.targetIndexEquiv w.val h'
    have heq : (⟨hfin h'.val,
        (finiteAdelicUnitaryGroup.reindexEquiv_mem_integralAdelicUnitaryGroup_iff
          D.targetIndexEquiv).2 h'.prop⟩ : integralAdelicUnitaryGroup E (Fin (3 ^ D.e'))) = h :=
      Subtype.ext (hfin.apply_symm_apply h.val)
    rw [heq] at h1
    have h2 := congrFun (congrFun (congrArg (fun u : GL (Fin (3 ^ D.e')) _ ↦ u.val) h1)
      (D.targetIndexEquiv i)) (D.targetIndexEquiv j)
    rw [integralAdelicUnitaryGroup.residuePi_apply, integralAdelicUnitaryGroup.residuePi_apply,
      Equiv.coe_reindexGL, Matrix.submatrix_apply]
    simpa [Equiv.coe_reindexGL] using h2.symm
  rw [← hres]
  apply Subtype.ext
  change D.targetFormsOfTypeEquiv W
    (((D.targetSpace W).principalRep
      ((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign) D.targetKernel
      (D.residuePi_auxiliaryPrimePlaces_surjective (Fin (3 ^ D.e')))
      (integralAdelicUnitaryGroup.residuePi E (Fin (3 ^ D.e'))
        (fun w : D.auxiliaryPrimePlaces ↦ w.val) h) F) :
      ((D.targetSpace W).formsOfType
        ((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign) D.targetKernel).toSubmodule) =
    (((D.gridSpace W 0 false 0 0).principalRep
      (((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign).map D.targetArchEquiv.symm)
      (D.targetKernel ∘ D.targetArchEquiv)
      (D.residuePi_auxiliaryPrimePlaces_surjective (D.GridIndex false 0 0))
      (integralAdelicUnitaryGroup.residuePi E (D.GridIndex false 0 0)
        (fun w : D.auxiliaryPrimePlaces ↦ w.val) h')
      (D.targetPrincipalFormsEquiv W F)) :
      ((D.gridSpace W 0 false 0 0).formsOfType
        (((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign).map D.targetArchEquiv.symm)
        (D.targetKernel ∘ D.targetArchEquiv)).toSubmodule)
  rw [FramedHermitianSpace.coe_principalRep_apply_residuePi,
    FramedHermitianSpace.coe_principalRep_apply_residuePi]
  exact FramedHermitianSpace.formsOfTypeTransport_toRepresentation
    D.targetAdelicEquiv_ofFinite (D.targetAdelicEquiv_mem_rationalPoints_iff W)
    D.targetAdelicEquiv_ofInfinite h.val F.val

/-- Linear equivalence identifying the target forms `D.targetForms W T_char` with the good forms
on `Y_0 = D.gridSpace W 0 false 0 0` for the pulled-back compact-dual measure and target kernel. -/
def targetFormsToGridEquiv [MeasurableSpace (Fock.unitaryGroup D.targetSign)]
    (W : WeilData (P.hostCMType (22 * D.e)))
    (T_char : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ) :
    D.targetForms W T_char ≃ₗ[ℂ]
      D.goodForms (D.gridSpace W 0 false 0 0)
        (((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign).map D.targetArchEquiv.symm)
        (D.targetKernel ∘ D.targetArchEquiv) T_char :=
  (D.targetPrincipalFormsEquiv W).ofSubmodules _ _ <| by
    have heq_idem (F : (D.targetSpace W).principalForms
        ((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign) D.targetKernel
        (fun w : D.auxiliaryPrimePlaces ↦ w.val)) :
        D.targetPrincipalFormsEquiv W
          (((D.targetSpace W).principalRep
              ((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign) D.targetKernel
              (D.residuePi_auxiliaryPrimePlaces_surjective (Fin (3 ^ D.e')))).asAlgebraHom
            (D.goodIdempotent T_char (Fin (3 ^ D.e'))) F) =
          ((D.gridSpace W 0 false 0 0).principalRep
              (((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign).map
                D.targetArchEquiv.symm)
              (D.targetKernel ∘ D.targetArchEquiv)
              (D.residuePi_auxiliaryPrimePlaces_surjective (D.GridIndex false 0 0))).asAlgebraHom
            (D.goodIdempotent T_char (D.GridIndex false 0 0))
            (D.targetPrincipalFormsEquiv W F) := by
      let : Fintype (∀ w : D.auxiliaryPrimePlaces,
          GL (Fin (3 ^ D.e')) (ResidueField (w.val.adicCompletionIntegers E))) :=
        Fintype.ofFinite _
      let : Fintype (∀ w : D.auxiliaryPrimePlaces,
          GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E))) :=
        Fintype.ofFinite _
      let eqv : (∀ w : D.auxiliaryPrimePlaces,
            GL (Fin (3 ^ D.e')) (ResidueField (w.val.adicCompletionIntegers E))) ≃
          (∀ w : D.auxiliaryPrimePlaces,
            GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E))) :=
        Equiv.piCongrRight fun _ ↦ (D.targetIndexEquiv.symm.reindexGL _).toEquiv
      simp only [Representation.asAlgebraHom_eq_sum, LinearMap.sum_apply, LinearMap.smul_apply]
      change (D.targetPrincipalFormsEquiv W).toLinearMap _ = _
      rw [map_sum]
      refine Fintype.sum_equiv eqv _ _ fun y ↦ ?_
      rw [LinearEquiv.coe_toLinearMap, (D.targetPrincipalFormsEquiv W).map_smul,
        D.targetPrincipalFormsEquiv_principalRep W y F,
        D.coeff_goodIdempotent_reindexGL D.targetIndexEquiv.symm T_char y]
      rfl
    ext G
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, targetForms_def, goodForms_def,
      LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨F, rfl⟩, rfl⟩
      exact ⟨D.targetPrincipalFormsEquiv W F, (heq_idem F).symm⟩
    · rintro ⟨F', rfl⟩
      obtain ⟨F, rfl⟩ := (D.targetPrincipalFormsEquiv W).surjective F'
      exact ⟨_, ⟨F, rfl⟩, heq_idem F⟩

/-- `targetFormsToGridEquiv` agrees with `targetPrincipalFormsEquiv` on underlying principal-level
forms. -/
@[simp] theorem coe_targetFormsToGridEquiv_apply
    [MeasurableSpace (Fock.unitaryGroup D.targetSign)]
    (W : WeilData (P.hostCMType (22 * D.e)))
    (T_char : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ)
    (y : D.targetForms W T_char) :
    (D.targetFormsToGridEquiv W T_char y).val = D.targetPrincipalFormsEquiv W y.val :=
  (rfl)

/-- `targetPrincipalFormsEquiv` typed at `(D.lowerChainTypes v).μ false 0 0` and
`(D.lowerChainTypes v).e false 0 0`. -/
def lowerChainSourceEquiv [DecidableEq (InfinitePlace E)]
    [MeasurableSpace (Fock.unitaryGroup D.targetSign)]
    [BorelSpace (Fock.unitaryGroup D.targetSign)]
    [∀ w : InfinitePlace E, DecidableEq (BoundedSSYT D.terminalRank (D.terminalWeightDiagram w))]
    (W : WeilData (P.hostCMType (22 * D.e)))
    (v : WeylCoord (fun _ : InfinitePlace E ↦ D.terminalRank) D.terminalWeightDiagram) :
    (D.targetSpace W).principalForms
        ((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign) D.targetKernel
        (fun w : D.auxiliaryPrimePlaces ↦ w.val) ≃ₗ[ℂ]
      (D.gridSpace W 0 false 0 0).principalForms
        ((D.lowerChainTypes v).μ false 0 0) ((D.lowerChainTypes v).e false 0 0)
        (fun w : D.auxiliaryPrimePlaces ↦ w.val) :=
  D.targetPrincipalFormsEquiv W

/-- `targetFormsToGridEquiv` typed at `(D.lowerChainTypes v).μ false 0 0` and
`(D.lowerChainTypes v).e false 0 0`. -/
def targetFormsToLowerChainEquiv [DecidableEq (InfinitePlace E)]
    [MeasurableSpace (Fock.unitaryGroup D.targetSign)]
    [BorelSpace (Fock.unitaryGroup D.targetSign)]
    [∀ w : InfinitePlace E, DecidableEq (BoundedSSYT D.terminalRank (D.terminalWeightDiagram w))]
    (W : WeilData (P.hostCMType (22 * D.e)))
    (v : WeylCoord (fun _ : InfinitePlace E ↦ D.terminalRank) D.terminalWeightDiagram)
    (T_char : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ) :
    D.targetForms W T_char ≃ₗ[ℂ]
      D.goodForms (D.gridSpace W 0 false 0 0)
        ((D.lowerChainTypes v).μ false 0 0) ((D.lowerChainTypes v).e false 0 0) T_char :=
  D.targetFormsToGridEquiv W T_char

/-- `targetFormsToLowerChainEquiv` agrees with `lowerChainSourceEquiv` on underlying
principal-level forms. -/
@[simp] theorem coe_targetFormsToLowerChainEquiv_apply [DecidableEq (InfinitePlace E)]
    [MeasurableSpace (Fock.unitaryGroup D.targetSign)]
    [BorelSpace (Fock.unitaryGroup D.targetSign)]
    [∀ w : InfinitePlace E, DecidableEq (BoundedSSYT D.terminalRank (D.terminalWeightDiagram w))]
    (W : WeilData (P.hostCMType (22 * D.e)))
    (v : WeylCoord (fun _ : InfinitePlace E ↦ D.terminalRank) D.terminalWeightDiagram)
    (T_char : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ)
    (y : D.targetForms W T_char) :
    (D.targetFormsToLowerChainEquiv W v T_char y).val = D.lowerChainSourceEquiv W v y.val :=
  (rfl)

end LowerChainTypes


end TauCeti.OneSidedBound.AdmissibleData
