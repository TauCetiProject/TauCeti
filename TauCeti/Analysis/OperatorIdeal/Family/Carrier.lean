/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family
public import TauCeti.Analysis.OperatorIdeal.Carrier

/-!
# The normed ideals of an operator-ideal family

An operator-ideal family `Φ` restricts, on each Hilbert-space pair `E`, `F`, to the operator gauge
`Φ.operatorGauge E F`. Its finite-gauge submodule is the operator ideal of the family, which is
stable under composition with bounded operators on either side, and its carrier is the normed
space of operators of finite gauge.

A family is complete (`OperatorIdealFamily.IsComplete`) when all of its carriers are Banach spaces.
This holds as soon as every gauge is lower semicontinuous for the operator-norm topology.

## Main declarations

* `TauCeti.OperatorIdealFamily.operatorGauge`: the operator gauge of a family on a Hilbert-space
  pair.
* `TauCeti.OperatorIdealFamily.comp_left_mem_finiteSubmodule`,
  `TauCeti.OperatorIdealFamily.comp_right_mem_finiteSubmodule`: the ideal is stable under
  composition.
* `TauCeti.OperatorIdealFamily.compLeft`,
  `TauCeti.OperatorIdealFamily.toContinuousLinearMap_compLeft` and
  `TauCeti.OperatorIdealFamily.norm_compLeft_le`: bounded postcomposition on the normed carriers.
* `TauCeti.OperatorIdealFamily.compRight`,
  `TauCeti.OperatorIdealFamily.toContinuousLinearMap_compRight` and
  `TauCeti.OperatorIdealFamily.norm_compRight_le`: bounded precomposition on the normed carriers.
* `TauCeti.OperatorIdealFamily.mul_left_mem_finiteSubmodule`,
  `TauCeti.OperatorIdealFamily.mul_right_mem_finiteSubmodule`: on a single Hilbert space, the
  ideal is a two-sided ideal of the bounded operators.
* `TauCeti.OperatorIdealFamily.conjStarAlgEquiv_mem_finiteSubmodule_iff`,
  `TauCeti.OperatorIdealFamily.conjStarAlgAut_mem_finiteSubmodule_iff`: the ideal is invariant
  under conjugation by an isometric equivalence, in particular by a unitary operator.
* `TauCeti.OperatorIdealFamily.IsComplete`: every carrier of the family is complete.
* `TauCeti.OperatorIdealFamily.isComplete_of_lowerSemicontinuous`: a family with lower
  semicontinuous gauges is complete.

## References

* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 2.
* I. C. Gohberg, M. G. Krein, *Introduction to the Theory of Linear Nonselfadjoint Operators*,
  AMS, 1969, Chapter III.
-/

public section

open scoped ENNReal

universe u v w

namespace TauCeti

namespace OperatorIdealFamily

variable {𝕜 : Type u} [RCLike 𝕜]
variable (Φ : OperatorIdealFamily.{u, v, w} 𝕜)
variable (E : Type v) (F : Type w)
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The gauge of an operator-ideal family on the bounded operators between a Hilbert-space
pair. -/
def operatorGauge : OperatorGauge 𝕜 E F where
  toFun := Φ.gauge
  map_add_le' := Φ.gauge_add_le
  map_smul' := Φ.gauge_smul
  enorm_le' := Φ.enorm_le_gauge

variable {Φ E F}

@[simp]
theorem operatorGauge_apply (A : E →L[𝕜] F) : Φ.operatorGauge E F A = Φ.gauge A := (rfl)

/-- The ideal of a family is stable under composition on the left with a bounded operator. -/
theorem comp_left_mem_finiteSubmodule {G : Type w}
    [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
    (L : F →L[𝕜] G) {A : E →L[𝕜] F} (hA : A ∈ (Φ.operatorGauge E F).finiteSubmodule) :
    L ∘L A ∈ (Φ.operatorGauge E G).finiteSubmodule := by
  simp only [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply] at hA ⊢
  exact (Φ.gauge_comp_left_le L A).trans_lt (ENNReal.mul_lt_top eNorm_lt_top hA)

section CompLeft

variable (Φ) {G : Type w} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- Postcomposition by a bounded operator on the normed carriers of an operator ideal. -/
noncomputable def compLeft (L : F →L[𝕜] G) :
    (Φ.operatorGauge E F).Carrier →L[𝕜] (Φ.operatorGauge E G).Carrier :=
  let f := (ContinuousLinearMap.compL 𝕜 E F G L ∘L OperatorGauge.Carrier.toContinuousLinearMapL
    (Φ.operatorGauge E F)).toLinearMap.liftOperatorGaugeCarrier
    (g := Φ.operatorGauge E G) fun A ↦ by
      simpa using comp_left_mem_finiteSubmodule L A.mem_finiteSubmodule
  f.mkContinuous ‖L‖ fun A ↦ by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (norm_nonneg L)]
    simpa [f, ofReal_norm] using Φ.gauge_comp_left_le L A.toContinuousLinearMap

@[simp] theorem toContinuousLinearMap_compLeft (L : F →L[𝕜] G)
    (A : (Φ.operatorGauge E F).Carrier) :
    (Φ.compLeft L A).toContinuousLinearMap = L ∘L A.toContinuousLinearMap := by
  simp [compLeft, LinearMap.mkContinuous_apply]

theorem norm_compLeft_le (L : F →L[𝕜] G) :
    ‖Φ.compLeft (E := E) L‖ ≤ ‖L‖ := by
  unfold compLeft
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

end CompLeft

/-- The ideal of a family is stable under composition on the right with a bounded operator. -/
theorem comp_right_mem_finiteSubmodule {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {A : E →L[𝕜] F} (hA : A ∈ (Φ.operatorGauge E F).finiteSubmodule) (R : H →L[𝕜] E) :
    A ∘L R ∈ (Φ.operatorGauge H F).finiteSubmodule := by
  simp only [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply] at hA ⊢
  exact (Φ.gauge_comp_right_le A R).trans_lt (ENNReal.mul_lt_top hA eNorm_lt_top)

section CompRight

variable (Φ) {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

open ContinuousLinearMap in
/-- Precomposition by a bounded operator on the normed carriers of an operator ideal. -/
noncomputable def compRight (R : H →L[𝕜] E) :
    (Φ.operatorGauge E F).Carrier →L[𝕜] (Φ.operatorGauge H F).Carrier :=
  let f := ((compL 𝕜 H E F).flip R ∘L OperatorGauge.Carrier.toContinuousLinearMapL
    (Φ.operatorGauge E F)).toLinearMap.liftOperatorGaugeCarrier
    (g := Φ.operatorGauge H F) fun A ↦ by
      simpa using comp_right_mem_finiteSubmodule A.mem_finiteSubmodule R
  f.mkContinuous ‖R‖ fun A ↦ by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (norm_nonneg R),
      mul_comm (ENNReal.ofReal ‖R‖)]
    simpa [f, ofReal_norm] using Φ.gauge_comp_right_le A.toContinuousLinearMap R

@[simp] theorem toContinuousLinearMap_compRight (R : H →L[𝕜] E)
    (A : (Φ.operatorGauge E F).Carrier) :
    (Φ.compRight R A).toContinuousLinearMap = A.toContinuousLinearMap ∘L R := by
  simp [compRight, LinearMap.mkContinuous_apply]

/-- Precomposition increases the ideal norm by at most the operator norm of the right factor. -/
theorem norm_compRight_le (R : H →L[𝕜] E) :
    ‖Φ.compRight (F := F) R‖ ≤ ‖R‖ := by
  unfold compRight
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

end CompRight

/-- The ideal of a family is a left ideal of the bounded operators on a Hilbert space. -/
theorem mul_left_mem_finiteSubmodule {Φ : OperatorIdealFamily.{u, v, v} 𝕜} {E : Type v}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (L : E →L[𝕜] E) {A : E →L[𝕜] E} (hA : A ∈ (Φ.operatorGauge E E).finiteSubmodule) :
    L * A ∈ (Φ.operatorGauge E E).finiteSubmodule :=
  comp_left_mem_finiteSubmodule L hA

/-- The ideal of a family is a right ideal of the bounded operators on a Hilbert space. -/
theorem mul_right_mem_finiteSubmodule {Φ : OperatorIdealFamily.{u, v, v} 𝕜} {E : Type v}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {A : E →L[𝕜] E} (hA : A ∈ (Φ.operatorGauge E E).finiteSubmodule) (R : E →L[𝕜] E) :
    A * R ∈ (Φ.operatorGauge E E).finiteSubmodule :=
  comp_right_mem_finiteSubmodule hA R

/-- Conjugation by a linear isometric equivalence preserves and reflects membership in the ideal
of a family. -/
theorem conjStarAlgEquiv_mem_finiteSubmodule_iff (Φ : OperatorIdealFamily.{u, v, v} 𝕜)
    {E F : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (e : E ≃ₗᵢ[𝕜] F) {A : E →L[𝕜] E} :
    e.conjStarAlgEquiv A ∈ (Φ.operatorGauge F F).finiteSubmodule ↔
      A ∈ (Φ.operatorGauge E E).finiteSubmodule := by
  simp

/-- Conjugation by a unitary operator preserves and reflects membership in the ideal of a
family. -/
theorem conjStarAlgAut_mem_finiteSubmodule_iff (Φ : OperatorIdealFamily.{u, v, v} 𝕜)
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (U : unitary (E →L[𝕜] E)) {A : E →L[𝕜] E} :
    Unitary.conjStarAlgAut 𝕜 (E →L[𝕜] E) U A ∈ (Φ.operatorGauge E E).finiteSubmodule ↔
      A ∈ (Φ.operatorGauge E E).finiteSubmodule := by
  rw [← Unitary.conjStarAlgEquiv_unitaryLinearIsometryEquiv,
    conjStarAlgEquiv_mem_finiteSubmodule_iff]

/-! ### Completeness -/

variable (Φ) in
/-- An operator-ideal family is complete when the normed carrier of every Hilbert-space pair is a
Banach space. -/
class IsComplete : Prop where
  /-- Every carrier of the family is complete. -/
  completeSpace_carrier : ∀ (E : Type v) (F : Type w)
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F],
    CompleteSpace (Φ.operatorGauge E F).Carrier

instance [Φ.IsComplete] : CompleteSpace (Φ.operatorGauge E F).Carrier :=
  IsComplete.completeSpace_carrier E F

/-- An operator-ideal family whose gauges are lower semicontinuous for the operator-norm topology
is complete. -/
theorem isComplete_of_lowerSemicontinuous
    (h : ∀ (E : Type v) (F : Type w)
      [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
      [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F],
      LowerSemicontinuous fun A : E →L[𝕜] F ↦ Φ.gauge A) :
    Φ.IsComplete :=
  ⟨fun E F _ _ _ _ _ _ ↦ OperatorGauge.completeSpace_carrier_of_lowerSemicontinuous (h E F)⟩

end OperatorIdealFamily

end TauCeti
