/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Homology.ModuleCat.FlatCycles
import TauCeti.Algebra.Homology.ModuleCat.Tensor.FlatHomology
import TauCeti.Algebra.Homology.TotalComplex.Basic

/-!
# Vanishing of the homology of a tensor product in low degrees

Let `K` be a chain complex of flat modules over a commutative ring, indexed by `ℕ`. If `K` is exact
in the degrees at most `n`, then `K ⊗ M` and `K ⊗ L` are exact in degree `n`, for every module `M`
and every chain complex `L`. If the homology of `K` is flat, this follows from the Künneth theorem
(`ChainComplex.isIso_homologyKunneth_of_flat_homology_left`); here nothing is assumed about the
homology of `K` in the degrees above `n`.

## Main results

* `ChainComplex.exactAt_mapHomologicalComplex_tensorRight_of_exactAt`: the statement for `K ⊗ M`.
* `ChainComplex.exactAt_tensorObj_of_exactAt_left`: the statement for `K ⊗ L`.
-/

public section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

universe u

namespace ChainComplex

variable {R : Type u} [CommRing R] (K : ChainComplex (ModuleCat.{u} R) ℕ)
  [∀ p, Module.Flat R (K.X p)] {n : ℕ} (hK : ∀ p ≤ n, K.ExactAt p)

include hK

/-- If a chain complex of flat modules is exact in the degrees at most `n`, then it stays exact in
degree `n` after the tensor product with any module. -/
theorem exactAt_mapHomologicalComplex_tensorRight_of_exactAt (M : ModuleCat.{u} R) :
    (((tensorRight M).mapHomologicalComplex _).obj K).ExactAt n := by
  have hflat (q : ℕ) (hq : q ≤ n) : Module.Flat R (K.opcycles q) :=
    K.flat_opcycles_of_flat_homology q (fun _ _ ↦ inferInstance) fun i hi ↦
      have := ModuleCat.subsingleton_of_isZero (hK i (hi.trans hq)).isZero_homology
      inferInstance
  have : Module.Flat R (K.opcycles ((ComplexShape.down ℕ).next n)) :=
    hflat _ (by cases n <;> simp)
  have := K.isIso_homologyTensorToHomology_of_flat_opcycles n M
  rw [exactAt_iff_isZero_homology]
  exact ((tensorRight M).map_isZero (hK n le_rfl).isZero_homology).of_iso
    (asIso (K.homologyTensorToHomology M n)).symm

/-- If a chain complex `K` of flat modules is exact in the degrees at most `n`, then `K ⊗ L` is
exact in degree `n` for every chain complex `L`. -/
theorem exactAt_tensorObj_of_exactAt_left (L : ChainComplex (ModuleCat.{u} R) ℕ) :
    (HomologicalComplex.tensorObj K L).ExactAt n := by
  -- `K ⊗ L` is by definition the total complex of a bicomplex, whose row `q` is by definition the
  -- complex `K ⊗ L_q`.
  refine HomologicalComplex₂.exactAt_total_of_rows _ n fun p q hpq ↦ ?_
  exact K.exactAt_mapHomologicalComplex_tensorRight_of_exactAt (fun i hi ↦ hK i (by omega)) (L.X q)

end ChainComplex
