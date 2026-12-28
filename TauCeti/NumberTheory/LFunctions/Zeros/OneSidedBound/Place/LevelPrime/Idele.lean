/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime.Factorization
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.SplitSquarefree
import TauCeti.NumberTheory.NumberField.CMField.Basic

/-!
# The level idele of admissible data

Let `D` be admissible data with cyclotomic host `E` and stored integral norm witness `π_N` of the
level prime `N`. The *level idele* `levelIdele` is the principal finite idele of `π_N` in
`𝔸ᶠ[E]ˣ`. Transporting the integral identity `π_N * conj π_N = N` to the finite adeles yields
`levelIdele_mul_star`, which supplies the norm hypothesis for the finite-frame construction of
the lower theta chain. Since `π_N` has multiplicity one at each place of `levelPrimePlaces` and
is a unit outside them (with no conjugate pair in `levelPrimePlaces`), `levelIdele` is a split
squarefree witness along `levelPrimePlaces` (`isSplitSquarefree_levelIdele`).

## Main definitions and results

* `TauCeti.OneSidedBound.AdmissibleData.levelIdele`: the principal finite idele of `π_N`.
* `TauCeti.OneSidedBound.AdmissibleData.levelIdele_def`: unit-level definition of `levelIdele`.
* `TauCeti.OneSidedBound.AdmissibleData.coe_levelIdele`: underlying finite adele of `levelIdele`.
* `TauCeti.OneSidedBound.AdmissibleData.levelIdele_mul_star`: `π_N * conj π_N = N` in `𝔸ᶠ[E]`.
* `TauCeti.OneSidedBound.AdmissibleData.isSplitSquarefree_levelIdele`: `π_N` is a split
  squarefree witness along `levelPrimePlaces`.

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/New/UpperBound/Objects/Rows.lean`, declarations `New.Data.piNIdele` and
`New.Data.isSplitSquarefree_piNIdele`.
-/

public noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField
open scoped NNReal NumberField NumberField.AdeleRing

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)

local notation "E" => P.hostField (22 * D.e)

/-- The level idele `π_N`: the principal finite idele of the norm witness `π_N` of the level
prime. -/
def levelIdele : 𝔸ᶠ[E]ˣ :=
  FiniteAdeleRing.unitEmbedding (𝓞 E) E
    (Units.mk0 (D.πN : E) (RingOfIntegers.coe_ne_zero_iff.mpr D.πN_ne_zero))

/-- Unit-level definition of `levelIdele` as the principal finite idele of the stored norm witness
`π_N`. -/
theorem levelIdele_def :
    D.levelIdele = FiniteAdeleRing.unitEmbedding (𝓞 E) E
      (Units.mk0 (D.πN : E) (RingOfIntegers.coe_ne_zero_iff.mpr D.πN_ne_zero)) :=
  (rfl)

/-- The finite adele underlying `levelIdele` is the principal adele of `π_N`. -/
@[simp]
theorem coe_levelIdele : (D.levelIdele : 𝔸ᶠ[E]) = algebraMap E 𝔸ᶠ[E] (D.πN : E) := by
  rw [levelIdele, FiniteAdeleRing.unitEmbedding_apply, Units.val_mk0]

/-- **`π_N * conj π_N = N`** in the finite adeles. -/
theorem levelIdele_mul_star :
    (D.levelIdele : 𝔸ᶠ[E]) * star (D.levelIdele : 𝔸ᶠ[E]) = D.N := by
  have hE := congrArg (algebraMap (𝓞 E) E) D.πN_mul_conj
  simp only [map_mul, coe_ringOfIntegersComplexConj, ← star_eq_complexConj, map_natCast] at hE
  have hA := congrArg (algebraMap E 𝔸ᶠ[E]) hE
  simp only [map_mul, algebraMap_star_comm, map_natCast] at hA
  rw [coe_levelIdele]
  exact hA

/-- The level idele `π_N` is a split squarefree witness along `levelPrimePlaces`. -/
theorem isSplitSquarefree_levelIdele :
    IsSplitSquarefree D.levelPrimePlaces D.levelIdele where
  conjPlace_notMem _ hw := D.conjPlace_notMem_levelPrimePlaces hw
  valued_of_mem w hw := by
    rw [coe_levelIdele, FiniteAdeleRing.algebraMap_apply,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation', RingOfIntegers.coe_eq_algebraMap,
      w.valuation_of_algebraMap]
    exact (D.intValuation_πN_eq_and_intValuation_conjPlace_πN_eq_one_of_mem hw).1
  valued_of_notMem w hw := by
    rw [coe_levelIdele, FiniteAdeleRing.algebraMap_apply,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation', RingOfIntegers.coe_eq_algebraMap,
      w.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.mpr
      (mt D.mem_levelPrimePlaces_iff.mpr hw)

end TauCeti.OneSidedBound.AdmissibleData
