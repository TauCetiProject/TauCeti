/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.SingleHomology
public import TauCeti.Algebra.Homology.Monoidal.Homology.Coefficients.Basic
public import TauCeti.Algebra.Homology.Monoidal.Homology.Cross
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Single

/-!
# The homology of a complex with coefficients as a cross product

Let `K` be a homological complex in a preadditive monoidal category and `M` an object. The complex
`K ⊗ M` with coefficients in `M` is the tensor product of `K` with the complex `M[0]` concentrated
in degree `0` (`HomologicalComplex.tensorSingleIso`), and `M` is the homology of `M[0]` in degree
`0`. Under these identifications the comparison map `Hₙ(K) ⊗ M ⟶ Hₙ(K ⊗ M)` is the homology cross
product of `K` and `M[0]`.

## Main results

* `HomologicalComplex.cyclesTensorToCycles_eq_cyclesCross`: the statement for cycles.
* `HomologicalComplex.homologyTensorToHomology_eq_homologyCross`: the statement for homology.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace HomologicalComplex

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasZeroObject C] {I : Type*} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns] [DecidableEq I]
  (K : HomologicalComplex C c) (M : C) [HasTensor K ((single C c 0).obj M)] (n : I)
  [K.HasHomology n] [(((tensorRight M).mapHomologicalComplex c).obj K).HasHomology n]
  [(tensorObj K ((single C c 0).obj M)).HasHomology n]

/-- The map `HomologicalComplex.cyclesTensorToCycles` is the cross product of cycles of `K` and
`M[0]`. -/
lemma cyclesTensorToCycles_eq_cyclesCross :
    cyclesTensorToCycles K M n = (K.cycles n ◁ (singleObjCyclesSelfIso c 0 M).inv) ≫
      cyclesCross K ((single _ c 0).obj M) n 0 n (add_zero n) ≫
        cyclesMap (tensorSingleIso K M).inv n := by
  have h : (K.cycles n ◁ (singleObjCyclesSelfIso c 0 M).inv) ≫
        (K.iCycles n ⊗ₘ ((single _ c 0).obj M).iCycles 0) =
      (K.iCycles n ▷ M) ≫ (K.X n ◁ (singleObjXSelf c 0 M).inv) := by
    rw [tensorHom_def', ← whiskerLeft_comp_assoc, singleObjCyclesSelfIso_inv_iCycles,
      whisker_exchange]
  rw [← cancel_mono (iCycles _ n)]
  simp [reassoc_of% h]

variable [PreservesColimit (parallelPair (K.toCycles (c.prev n) n) 0) (tensorRight M)]
  [PreservesColimitsOfShape WalkingParallelPair (tensorLeft (K.homology n))]
  [PreservesColimitsOfShape WalkingParallelPair (tensorRight (((single C c 0).obj M).cycles 0))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((single C c 0).obj M).X (c.prev 0)))]

/-- The map `HomologicalComplex.homologyTensorToHomology` is the homology cross product of `K` and
`M[0]` with `M = H₀(M[0])`, under the identification `HomologicalComplex.tensorSingleIso`. -/
lemma homologyTensorToHomology_eq_homologyCross :
    homologyTensorToHomology K M n = (K.homology n ◁ (singleObjHomologySelfIso c 0 M).inv) ≫
      homologyCross K ((single _ c 0).obj M) n 0 n (add_zero n) ≫
        homologyMap (tensorSingleIso K M).inv n := by
  have h : (K.homologyπ n ▷ M) ≫ (K.homology n ◁ (singleObjHomologySelfIso c 0 M).inv) =
      (K.cycles n ◁ (singleObjCyclesSelfIso c 0 M).inv) ≫
        (K.homologyπ n ⊗ₘ ((single _ c 0).obj M).homologyπ 0) := by
    rw [tensorHom_def', ← whiskerLeft_comp_assoc, singleObjCyclesSelfIso_inv_homologyπ,
      whisker_exchange]
  rw [← cancel_epi (K.homologyπ n ▷ M), reassoc_of% h]
  simp [cyclesTensorToCycles_eq_cyclesCross]

end HomologicalComplex
