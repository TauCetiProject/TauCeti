/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Good.Forms
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Lower.Space

/-!
# The target forms of the theta chain

For admissible data `D` with Weil data `W`, this file specialises the good forms of `D` to the
first lower space `Y₀` of the theta chain (`TauCeti.OneSidedBound.AdmissibleData.lowerChainSpace`),
obtaining the **target forms** `𝒯 = e₀ · 𝒜(Y₀)`: the forms of an archimedean type `e` and
principal level at the chosen auxiliary places of `D` on the unitary group of `Y₀`, cut out by the
good idempotent. These are the target of the chains of theta lifts and the target side of the
seesaw identity.

The archimedean type `(μ, e)` is a **parameter**: taking `e` to be the discrete-series kernel of
the doubled parameter `2ς` gives the target forms of the theta-lift argument, whose finiteness then
comes from cuspidality.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.targetForms`: the target forms `𝒯 = e₀ · 𝒜(Y₀)`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.mem_targetForms_iff`: for characters injective on the
  relevant roots of unity, a form of principal level is a target form exactly when the good
  idempotent fixes it.
* `TauCeti.OneSidedBound.AdmissibleData.principalRep_apply_mem_targetForms`: the target forms are
  stable under the action of `∏_w GL_n(𝔽_w)` through integral lifts.
* `TauCeti.OneSidedBound.AdmissibleData.finiteDimensional_goodForms_lowerChainSpace_of_le`: from
  the penultimate stage on, where `Y_j` is definite, the good forms of `D` on `Y_j` are
  finite-dimensional.

The finite-dimensionality of `𝒯` itself needs `e` to be a cusp kernel, since `Y₀` is indefinite.
On the definite stages of the chain it holds for any integrable type, by
`TauCeti.FramedHermitianSpace.finiteDimensional_goodForms_of_forall_eq`.

## Attribution

The target forms follow `New.Data.targetForms` in `src/New/UpperBound/Objects/Rows.lean` of
leanprover-community/riemann-hypothesis (https://github.com/leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6`, Apache 2.0), which descends from lsernau/grh-lean (Copyright 2026
Anthropic, PBC). There the type is the discrete-series kernel of `2ς`; here it is a parameter `e`.
-/

public section
noncomputable section

open IsDedekindDomain IsLocalRing MeasureTheory NumberField TauCeti.integralAdelicUnitaryGroup
open scoped Polynomial

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "m" => (2 ^ D.e : ℕ)
local notation "E" => P.hostField (22 * D.e)

/-! ### The target forms `𝒯 = e₀ · 𝒜(Y₀)` -/

section TargetForms

variable (W : WeilData (P.hostCMType (22 * D.e)))
  [MeasurableSpace (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) (D.lowerChainSign 0))]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) (D.lowerChainSign 0))]
  (μ : Measure (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) (D.lowerChainSign 0)))
  (e : infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) (D.lowerChainSign 0) → ℂ)
  (T : ∀ w : D.auxiliaryPrimePlaces, MulChar (AlgebraicClosure
    (ResidueField (w.val.adicCompletionIntegers (P.hostField (22 * D.e))))) ℂ)

/-- The **target forms** `𝒯 = e₀ · 𝒜(Y₀)` of `D` with Weil data `W`: the good forms of `D` of the
archimedean type `e` on the first lower space `Y₀` of the theta chain. -/
def targetForms :
    Submodule ℂ ((D.lowerChainSpace W 0).principalForms μ e
      (fun w : D.auxiliaryPrimePlaces ↦ w.val)) :=
  D.goodForms (D.lowerChainSpace W 0) μ e T

/-- The target forms are the good forms of `D` on `Y₀`. -/
theorem targetForms_def :
    D.targetForms W μ e T = D.goodForms (D.lowerChainSpace W 0) μ e T :=
  (rfl)

/-- When each `T w` is injective on the relevant roots of unity, a form of principal level on `Y₀`
is a target form exactly when the good idempotent fixes it. -/
theorem mem_targetForms_iff
    (hT : ∀ w (Q : Polynomial (ResidueField (w.val.adicCompletionIntegers E))), Irreducible Q →
      Q.natDegree ≤ Fintype.card (D.LowerChainIndex 0) →
        Set.InjOn (T w) {y | y ^ (Nat.card (ResidueField (w.val.adicCompletionIntegers E)) ^
          Q.natDegree - 1) = 1})
    {F : (D.lowerChainSpace W 0).principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val)} :
    F ∈ D.targetForms W μ e T ↔
      ((D.lowerChainSpace W 0).principalRep μ e
          (D.residuePi_auxiliaryPrimePlaces_surjective (D.LowerChainIndex 0))).asAlgebraHom
        (D.goodIdempotent T (D.LowerChainIndex 0)) F = F := by
  rw [D.targetForms_def]
  exact D.mem_goodForms_iff (D.lowerChainSpace W 0) μ e hT

/-- The target forms are stable under the action of `∏_w GL_n(𝔽_w)` through integral lifts. -/
theorem principalRep_apply_mem_targetForms
    (y : ∀ w : D.auxiliaryPrimePlaces,
      GL (D.LowerChainIndex 0) (ResidueField (w.val.adicCompletionIntegers E)))
    {F : (D.lowerChainSpace W 0).principalForms μ e (fun w : D.auxiliaryPrimePlaces ↦ w.val)}
    (hF : F ∈ D.targetForms W μ e T) :
    (D.lowerChainSpace W 0).principalRep μ e
        (D.residuePi_auxiliaryPrimePlaces_surjective (D.LowerChainIndex 0)) y F ∈
      D.targetForms W μ e T := by
  rw [D.targetForms_def] at hF ⊢
  exact D.principalRep_apply_mem_goodForms (D.lowerChainSpace W 0) μ e T y hF

end TargetForms

/-! ### Finite-dimensionality on the definite stages -/

/-- From the penultimate stage on, where `Y_j` is the standard definite space
(`TauCeti.OneSidedBound.AdmissibleData.lowerChainSign_eq_one_of_le`), the good forms of `D` on
`Y_j` of an integrable archimedean type `e` make up a finite-dimensional space. On `Y₀` one
instead needs `e` to be a cusp kernel. -/
theorem finiteDimensional_goodForms_lowerChainSpace_of_le
    (W : WeilData (P.hostCMType (22 * D.e))) {j : ℕ} (hj : m - 1 ≤ j)
    [MeasurableSpace (infiniteAdelicUnitaryGroup E (D.lowerChainSign j))]
    [BorelSpace (infiniteAdelicUnitaryGroup E (D.lowerChainSign j))]
    {μ : Measure (infiniteAdelicUnitaryGroup E (D.lowerChainSign j))} [μ.IsMulLeftInvariant]
    [IsLocallyFiniteMeasure μ] {e : infiniteAdelicUnitaryGroup E (D.lowerChainSign j) → ℂ}
    (he : Integrable e μ)
    (T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ) :
    Module.Finite ℂ (D.goodForms (D.lowerChainSpace W j) μ e T) :=
  D.finiteDimensional_goodForms_of_forall_eq (D.lowerChainSpace W j) μ e
    (fun i ↦ congrFun (D.lowerChainSign_eq_one_of_le hj) i) he T

end TauCeti.OneSidedBound.AdmissibleData
