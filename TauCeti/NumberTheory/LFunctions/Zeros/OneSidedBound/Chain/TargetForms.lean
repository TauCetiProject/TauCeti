/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Triangle.Space
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Descent.Parameter
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Good.Forms
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.DiscreteSeriesKernel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar.CompactDual
import TauCeti.NumberTheory.ModularForms.ThetaLift.Target.Gap

/-!
# The target forms of the theta chain

For admissible data `D` with Weil data `W`, set `r = 3 ^ D.e'`, `k = 3 ^ D.e' + 1 - 2 ^ D.e`,
and let `ς` be `D.targetRow`. This file defines the **target forms** `𝒯 = e₀ · 𝒜(Y₀)`: the good
forms of `D` on the first lower space `Y₀` of the theta chain, reindexed to `Fin r` with signs
`+1` on the stem `i + 1 ≤ k` and alternating `(-1) ^ (i + 1 - k)` (truncated subtraction) after
that, matching the node `(0, 0)` of the grid `Y`
(`TauCeti.OneSidedBound.AdmissibleData.targetSpace`), for the discrete-series kernel of the
doubled target row `2 ς` (`TauCeti.OneSidedBound.AdmissibleData.targetKernel`) and the product of
the compact-dual measures (`TauCeti.CMType.compactDualMeasure`). The normalised Poincaré
translates carry the source forms on `X₀` to these forms, and the chains of theta lifts
`Y₀ → ⋯ → Y_m` start from them.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.targetIndexEquiv`: the canonical identification
  `D.GridIndex false 0 0 ≃ Fin (3 ^ D.e')`.
* `TauCeti.OneSidedBound.AdmissibleData.targetSign`: the signs on `Fin (3 ^ D.e')` that are `+1`
  for `i + 1 ≤ k` and `(-1) ^ (i + 1 - k)` (truncated subtraction) for `i + 1 > k`.
* `TauCeti.OneSidedBound.AdmissibleData.targetSpace`: the first lower space `Y₀` reindexed to
  `Fin (3 ^ D.e')` with signs `targetSign`, obtained from `D.gridSpace W 0 false 0 0`.
* `TauCeti.OneSidedBound.AdmissibleData.targetKernel`: the discrete-series kernel of `2 ς`
  (`TauCeti.OneSidedBound.AdmissibleData.paramW`) on `G_∞(targetSign)`.
* `TauCeti.OneSidedBound.AdmissibleData.targetForms`: the target forms `𝒯 = e₀ · 𝒜(Y₀)`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.gridSign_comp_targetIndexEquiv_symm`: `targetIndexEquiv`
  carries the signs of the node `(0, 0)` of `Y` to `targetSign`.
* `TauCeti.OneSidedBound.AdmissibleData.gridParam_targetIndexEquiv_symm`: `targetIndexEquiv`
  identifies the parameter of the node `(0, 0)` of `Y` with `paramW`.
* `TauCeti.OneSidedBound.AdmissibleData.hasGap_targetSign_paramW`: `paramW` has gap `2 r ^ 8` for
  `targetSign`.
* `TauCeti.OneSidedBound.AdmissibleData.continuous_targetKernel`: `targetKernel` is continuous.
* `TauCeti.OneSidedBound.AdmissibleData.mem_targetForms_iff`: for characters injective on the
  relevant roots of unity, a form of principal level on `targetSpace` is a target form exactly
  when the good idempotent fixes it.
* `TauCeti.OneSidedBound.AdmissibleData.principalRep_apply_mem_targetForms`: the target forms are
  stable under the action of `∏_w GL_r(𝔽_w)` through integral lifts.

## Attribution

The target forms follow `New.Data.targetForms` in `src/New/UpperBound/Objects/Rows.lean` of
leanprover-community/riemann-hypothesis (https://github.com/leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6`, Apache 2.0), which descends from lsernau/grh-lean (Copyright 2026
Anthropic, PBC).
-/

public section
noncomputable section

open IsDedekindDomain IsLocalRing MeasureTheory NumberField TauCeti.DiscreteSeries
open TauCeti.integralAdelicUnitaryGroup
open scoped Polynomial

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

/-! ### The reindexed first lower space and the doubled target parameter -/

/-- The canonical identification of the index type of the corner `(0, 0)` of the grid `Y` with
`Fin (3 ^ D.e')`, dropping the empty added blocks. -/
def targetIndexEquiv : D.GridIndex false 0 0 ≃ Fin (3 ^ D.e') :=
  (Equiv.sumEmpty _ _).trans (finCongr D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow)

/-- On a base index, `targetIndexEquiv` is `finCongr`. -/
@[simp]
theorem targetIndexEquiv_apply_inl
    (i : Fin (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e + Bool.toNat false)) :
    D.targetIndexEquiv (.inl i) =
      finCongr D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow i :=
  (rfl)

/-- The inverse of `targetIndexEquiv` sends `i : Fin (3 ^ D.e')` to the corresponding base index
of `D.GridIndex false 0 0`. -/
@[simp]
theorem targetIndexEquiv_symm_apply (i : Fin (3 ^ D.e')) :
    D.targetIndexEquiv.symm i =
      .inl ((finCongr D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow).symm i) :=
  (rfl)

/-- The signs of the target space `Y₀` in the numbering of `2 ς` (`ς = D.targetRow`), with
`k = 3 ^ D.e' + 1 - 2 ^ D.e`: `+1` on the stem `i + 1 ≤ k` and alternating `(-1) ^ (i + 1 - k)`
(truncated subtraction) on the tail. -/
def targetSign (i : Fin (3 ^ D.e')) : ℤˣ :=
  (-1 : ℤˣ) ^ (i.val + 1 - (3 ^ D.e' + 1 - 2 ^ D.e))

/-- Unfolding lemma for `targetSign`. -/
theorem targetSign_apply (i : Fin (3 ^ D.e')) :
    D.targetSign i = (-1 : ℤˣ) ^ (i.val + 1 - (3 ^ D.e' + 1 - 2 ^ D.e)) :=
  (rfl)

/-- `targetIndexEquiv` carries the signs of the node `(0, 0)` of `Y` to `targetSign`. -/
theorem gridSign_comp_targetIndexEquiv_symm :
    D.gridSign false 0 0 0 ∘ D.targetIndexEquiv.symm = D.targetSign := by
  funext i
  simp only [Function.comp_apply, targetIndexEquiv_symm_apply, ThetaLift.gridSign_inl,
    finCongr_symm_apply, Fin.val_cast, zero_add, Nat.sub_zero, Nat.min_zero, add_zero,
    targetSign_apply]
  rcases Nat.even_or_odd (i.val + 1 - (3 ^ D.e' + 1 - 2 ^ D.e)) with h | h
  · simp [Nat.not_odd_iff_even.mpr h, h.neg_one_pow]
  · simp [h, h.neg_one_pow]

/-- The first lower space `Y₀` of the theta chain, reindexed to `Fin (3 ^ D.e')` with the
signs `D.targetSign` of the node `(0, 0)` of the grid `Y`. -/
def targetSpace (W : WeilData (P.hostCMType (22 * D.e))) :
    FramedHermitianSpace E D.targetSign :=
  ((D.gridSpace W 0 false 0 0).reindex D.targetIndexEquiv).castSigns
    D.gridSign_comp_targetIndexEquiv_symm

/-- Unfolding lemma for `targetSpace`. -/
theorem targetSpace_def (W : WeilData (P.hostCMType (22 * D.e))) :
    D.targetSpace W = ((D.gridSpace W 0 false 0 0).reindex D.targetIndexEquiv).castSigns
      D.gridSign_comp_targetIndexEquiv_symm :=
  (rfl)

/-- `targetIndexEquiv` carries the parameter of the node `(0, 0)` of `Y` to `paramW`. -/
theorem gridParam_targetIndexEquiv_symm (τ : InfinitePlace E) (i : Fin (3 ^ D.e')) :
    D.gridParam false 0 0 0 τ (D.targetIndexEquiv.symm i) = D.paramW τ i := by
  rw [gridParam_def, ThetaLift.gridParam_apply, targetIndexEquiv_symm_apply,
    ThetaLift.gridEntry_inl, paramW_def, targetRow_def]
  simp

/-- For the alternating signs `targetSign`, the doubled target row `paramW` has gap `2 r ^ 8`. -/
theorem hasGap_targetSign_paramW (τ : InfinitePlace E) :
    HasGap (2 * (3 ^ D.e') ^ 8) D.targetSign (D.paramW τ) := by
  have hκ := D.rank_le_cutoffWeight (P.hostPlaceEquiv (22 * D.e) τ)
  have hm := Nat.one_le_two_pow (n := D.e)
  have hparam : D.paramW τ = fun i ↦ 2 * targetParameter (3 ^ D.e' + 1 - 2 ^ D.e)
      (D.cutoffWeight (P.hostPlaceEquiv (22 * D.e) τ)) ((3 ^ D.e') ^ 8) i.val :=
    funext fun i ↦ by rw [paramW_def, targetRow_def]
  rw [hparam]
  exact hasGap_targetParameter_alternating (Odd.pow (by decide)) (by positivity) (by omega)

/-! ### The discrete-series kernel and target forms `𝒯 = e₀ · 𝒜(Y₀)` -/

section TargetForms

variable [MeasurableSpace (Fock.unitaryGroup D.targetSign)]

/-- The discrete-series kernel of the doubled target row `2 ς` on `G_∞(D.targetSign)`. -/
def targetKernel : infiniteAdelicUnitaryGroup E D.targetSign → ℂ :=
  (P.hostCMType (22 * D.e)).discreteSeriesKernel D.targetSign D.paramW

/-- Unfolding lemma for `targetKernel`. -/
theorem targetKernel_def :
    D.targetKernel = (P.hostCMType (22 * D.e)).discreteSeriesKernel D.targetSign D.paramW :=
  (rfl)

/-- The discrete-series kernel `targetKernel` is continuous. -/
theorem continuous_targetKernel : Continuous D.targetKernel :=
  (P.hostCMType (22 * D.e)).continuous_discreteSeriesKernel D.targetSign D.paramW

variable (W : WeilData (P.hostCMType (22 * D.e)))
  [MeasurableSpace (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) D.targetSign)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) D.targetSign)]
  (T : ∀ w : D.auxiliaryPrimePlaces, MulChar (AlgebraicClosure
    (ResidueField (w.val.adicCompletionIntegers (P.hostField (22 * D.e))))) ℂ)

/-- The **target forms** `𝒯 = e₀ · 𝒜(Y₀)` of `D` with Weil data `W`: the good forms of `D` on
the reindexed first lower space `D.targetSpace W`, for the discrete-series kernel `D.targetKernel`
of `2 ς` and the compact-dual product Haar measure. -/
def targetForms :
    Submodule ℂ ((D.targetSpace W).principalForms
      ((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign) D.targetKernel
      (fun w : D.auxiliaryPrimePlaces ↦ w.val)) :=
  D.goodForms (D.targetSpace W)
    ((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign) D.targetKernel T

/-- The target forms are the good forms of `D` on `D.targetSpace W` for the `2 ς` discrete-series
kernel and the compact-dual measure. -/
theorem targetForms_def :
    D.targetForms W T = D.goodForms (D.targetSpace W)
      ((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign) D.targetKernel T :=
  (rfl)

/-- When each `T w` is injective on the relevant roots of unity, a form of principal level on
`D.targetSpace W` is a target form exactly when the good idempotent fixes it. -/
theorem mem_targetForms_iff
    (hT : ∀ w (Q : Polynomial (ResidueField (w.val.adicCompletionIntegers E))), Irreducible Q →
      Q.natDegree ≤ Fintype.card (Fin (3 ^ D.e')) →
        Set.InjOn (T w) {y | y ^ (Nat.card (ResidueField (w.val.adicCompletionIntegers E)) ^
          Q.natDegree - 1) = 1})
    {F : (D.targetSpace W).principalForms
      ((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign) D.targetKernel
      (fun w : D.auxiliaryPrimePlaces ↦ w.val)} :
    F ∈ D.targetForms W T ↔
      ((D.targetSpace W).principalRep
          ((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign) D.targetKernel
          (D.residuePi_auxiliaryPrimePlaces_surjective (Fin (3 ^ D.e')))).asAlgebraHom
        (D.goodIdempotent T (Fin (3 ^ D.e'))) F = F := by
  rw [D.targetForms_def]
  exact D.mem_goodForms_iff (D.targetSpace W)
    ((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign) D.targetKernel hT

/-- The target forms are stable under the action of `∏_w GL_r(𝔽_w)` through integral lifts. -/
theorem principalRep_apply_mem_targetForms
    (y : ∀ w : D.auxiliaryPrimePlaces,
      GL (Fin (3 ^ D.e')) (ResidueField (w.val.adicCompletionIntegers E)))
    {F : (D.targetSpace W).principalForms
      ((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign) D.targetKernel
      (fun w : D.auxiliaryPrimePlaces ↦ w.val)}
    (hF : F ∈ D.targetForms W T) :
    (D.targetSpace W).principalRep
        ((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign) D.targetKernel
        (D.residuePi_auxiliaryPrimePlaces_surjective (Fin (3 ^ D.e'))) y F ∈
      D.targetForms W T := by
  rw [D.targetForms_def] at hF ⊢
  exact D.principalRep_apply_mem_goodForms (D.targetSpace W)
    ((P.hostCMType (22 * D.e)).compactDualMeasure D.targetSign) D.targetKernel T y hF

end TargetForms

end TauCeti.OneSidedBound.AdmissibleData
