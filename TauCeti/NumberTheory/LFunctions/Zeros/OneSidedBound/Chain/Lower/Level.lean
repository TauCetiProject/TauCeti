/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Lower.Grading
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.GluedLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RowLevel
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.SmallPrimeDisjointness

/-!
# The glued lattice and level compatibility of the lower theta chain

Let `D` be admissible data with cyclotomic host `E`, and let `W` be Weil data of `E`. With the last
coordinate of its definite block split off (`lowerChainGluedGrading`), the lower space `Y_j` spans
the glued lattice for the chain scale `u_j`, the chain idele `a` and the level idele `π_N`
(`spansGluedLattice_lowerChainSpace`). Because `π_N` is a split squarefree witness along
`levelPrimePlaces` and the auxiliary places and their conjugates are disjoint from
`levelPrimePlaces`, the Bessel Levi embedding sends integral finite points of the definite block
that reduce to `1` at the auxiliary places and whose last row is congruent to `1` modulo `π_N` into
the auxiliary residue level of `Y_j`.

The constant `c` of the grading is arbitrary throughout. The Levi embedding of
`lowerChainGluedGrading` is that of `lowerChainGrading` up to reindexing the definite block
(`besselLeviSection_lowerChainGluedGrading`).

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.spansGluedLattice_lowerChainSpace`: `Y_j` spans the glued
  lattice for `u_j`, `a`, and `π_N`.
* `finitePart_besselLeviSection_lowerChainGluedGrading_mem_residueLevel` and its row-level corollary
  `finitePart_besselLeviSection_lowerChainGluedGrading_mem_residueLevel_of_mem_rowUnitaryLevel`, in
  the namespace `TauCeti.OneSidedBound.AdmissibleData`: the Bessel Levi embedding maps the upper
  level into the auxiliary residue level of `Y_j`.

## References

Adapted from `New.Data.spansLattice_gradingY` in `New/UpperBound/Seesaw/LevelIdeles.lean` and
`New.Data.inclXFin_mem_chosenLevel` in `New/UpperBound/Seesaw/UnfoldingStages.lean` of
[lsernau/grh-lean][short-proof] (Apache 2.0, Copyright 2026 Anthropic, PBC).

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/LevelIdeles.lean
-/

public section

open Ideal IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
  NumberField.IsCMField TauCeti TauCeti.adelicUnitaryGroup
open scoped NNReal NumberField NumberField.AdeleRing

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

/-- **The lower space `Y_j` spans the glued lattice** for `u_j = D.chainScale W j`,
`a = D.chainIdele W`, and `π = D.levelIdele`. -/
theorem spansGluedLattice_lowerChainSpace (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ)
    (c : E) :
    (D.lowerChainSpace W j).SpansGluedLattice (D.lowerChainGluedGrading W j c)
      (D.chainScale W j) (D.chainIdele W) D.levelIdele := by
  obtain ⟨k, -, hk⟩ := D.exists_frame_snd_lowerChainSpace_eq W j
  refine FramedHermitianSpace.spansGluedLattice_iff.mpr ⟨k, ?_⟩
  rw [hk, lowerChainGluedGrading_indexEquiv, lowerChainBasis_def, submatrix_mul_equiv]
  simp [Matrix.submatrix_submatrix]

/-- **Level compatibility of the Bessel Levi embedding on `Y_j`.** For an integral finite point
`h` of the definite block that reduces to `1` at the auxiliary places and whose last row is
congruent to `1` modulo `π_N`, the finite part of `besselLeviSection` lies in the auxiliary
residue level of `Y_j`. -/
theorem finitePart_besselLeviSection_lowerChainGluedGrading_mem_residueLevel
    (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) (c : E)
    {h : finiteAdelicUnitaryGroup E (Fin (D.lowerChainDefiniteRank j - 1) ⊕ Unit)}
    (hh : h ∈ residueLevel E _ (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥)
    (hrow : ∀ i, ((D.levelIdele⁻¹ : 𝔸ᶠ[E]ˣ) : 𝔸ᶠ[E]) *
      ((h : GL (Fin (D.lowerChainDefiniteRank j - 1) ⊕ Unit) 𝔸ᶠ[E]).val - 1) (.inr ()) i ∈
      integralAdeles (𝓞 E) E) :
    finitePart E (D.lowerChainSign j)
        ((D.lowerChainSpace W j).besselLeviSection (D.lowerChainGluedGrading W j c)
          (ofFinite E 1 h)) ∈
      residueLevel E (D.LowerChainIndex j) (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥ :=
  (D.spansGluedLattice_lowerChainSpace W j c).finitePart_besselLeviSection_mem_residueLevel
    D.isSplitSquarefree_levelIdele
    (fun w ↦ ⟨D.notMem_levelPrimePlaces_of_mem_auxiliaryPrimePlaces w.property,
      D.conjPlace_notMem_levelPrimePlaces_of_mem_auxiliaryPrimePlaces w.property⟩) hh hrow

/-- **Row-level form of `finitePart_besselLeviSection_lowerChainGluedGrading_mem_residueLevel`**:
if `h` lies in the row unitary level for the auxiliary level factor and `π_N` at the split-off
coordinate `.inr ()`, then the finite part of `besselLeviSection` lies in the auxiliary residue
level of `Y_j`. -/
theorem finitePart_besselLeviSection_lowerChainGluedGrading_mem_residueLevel_of_mem_rowUnitaryLevel
    (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) (c : E)
    {h : finiteAdelicUnitaryGroup E (Fin (D.lowerChainDefiniteRank j - 1) ⊕ Unit)}
    (hh : h ∈ rowUnitaryLevel E (span {D.auxiliaryLevelFactor}) (span {D.πN}) (.inr ())) :
    finitePart E (D.lowerChainSign j)
        ((D.lowerChainSpace W j).besselLeviSection (D.lowerChainGluedGrading W j c)
          (ofFinite E 1 h)) ∈
      residueLevel E (D.LowerChainIndex j) (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥ := by
  refine D.finitePart_besselLeviSection_lowerChainGluedGrading_mem_residueLevel W j c ?_ fun i ↦ ?_
  · exact principalUnitaryLevel_le_residueLevel
      (fun w ↦ Ideal.span_le.mpr
        (Set.singleton_subset_iff.mpr (D.mem_auxiliaryPrimePlaces_iff.mp w.property)))
      (rowUnitaryLevel_le_principalUnitaryLevel _ _ _ hh)
  · have hinv : ((D.levelIdele⁻¹ : 𝔸ᶠ[E]ˣ) : 𝔸ᶠ[E]) =
        algebraMap E 𝔸ᶠ[E] (algebraMap (𝓞 E) E D.πN)⁻¹ := by
      rw [levelIdele_def, ← map_inv, unitEmbedding_apply, Units.val_inv_eq_inv_val, Units.val_mk0,
        RingOfIntegers.coe_eq_algebraMap]
    rw [hinv]
    exact algebraMap_inv_mul_sub_one_mem_of_mem_rowUnitaryLevel hh i

end TauCeti.OneSidedBound.AdmissibleData
