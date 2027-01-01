/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt
import TauCeti.Analysis.Normed.Operator.Compact.Eigenspace
import TauCeti.Analysis.OperatorIdeal.Family.Carrier

/-!
# The identity operator and the Hilbert–Schmidt ideal

The Hilbert–Schmidt energy of the identity of a Hilbert space `E` in a Hilbert basis indexed by
`ι` is `∑' i, ‖bᵢ‖ₑ² = #ι`. Hence the identity is Hilbert–Schmidt exactly when the basis is finite:
on a Hilbert space with an infinite (for instance `ℕ`-indexed) Hilbert basis it has no
representative in the Hilbert–Schmidt ideal, while on an `n`-dimensional space it does, with
Hilbert–Schmidt norm `√n`. Since the real-valued Hilbert–Schmidt norm is `0` at infinite energy,
non-membership is stated for the ideal rather than read off from the norm. More generally, a bounded
projection, not necessarily orthogonal, is Hilbert–Schmidt exactly when its range has finite
dimension.

## Main declarations

* `TauCeti.OperatorIdealFamily.id_mem_finiteSubmodule_hilbertSchmidt_iff`: the identity lies in
  the Hilbert–Schmidt ideal iff some (equivalently every) Hilbert basis is finite.
* `TauCeti.OperatorIdealFamily.id_notMem_finiteSubmodule_hilbertSchmidt`: no Hilbert–Schmidt
  identity in the presence of an infinite Hilbert basis.
* `TauCeti.OperatorIdealFamily.id_mem_finiteSubmodule_hilbertSchmidt`: in finite dimension the
  identity is Hilbert–Schmidt; its norm `√(finrank 𝕜 E)` is
  `ContinuousLinearMap.hilbertSchmidtNorm_id`.
* `TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff_of_isProj`: a bounded
  projection onto `W` is Hilbert–Schmidt iff `W` has finite dimension.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS, 2014, §6.3.
-/

public section

universe v

namespace TauCeti.OperatorIdealFamily

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- The identity lies in the Hilbert–Schmidt ideal exactly when the Hilbert basis `b` is
finite. -/
theorem id_mem_finiteSubmodule_hilbertSchmidt_iff {ι : Type*} (b : HilbertBasis ι 𝕜 E) :
    ContinuousLinearMap.id 𝕜 E ∈ ((hilbertSchmidt 𝕜).operatorGauge E E).finiteSubmodule ↔
      Finite ι := by
  rw [mem_finiteSubmodule_hilbertSchmidt_iff _ b, ContinuousLinearMap.hilbertSchmidtEnergy_id,
    ne_eq, ENat.toENNReal_eq_top, ENat.card_eq_top, not_infinite_iff_finite]

/-- **The identity is not Hilbert–Schmidt** on a Hilbert space with an infinite Hilbert basis, for
instance an `ℕ`-indexed one. -/
theorem id_notMem_finiteSubmodule_hilbertSchmidt {ι : Type*} [Infinite ι]
    (b : HilbertBasis ι 𝕜 E) :
    ContinuousLinearMap.id 𝕜 E ∉ ((hilbertSchmidt 𝕜).operatorGauge E E).finiteSubmodule := by
  rw [id_mem_finiteSubmodule_hilbertSchmidt_iff b, not_finite_iff_infinite]
  infer_instance

/-- In finite dimension the identity is Hilbert–Schmidt; its Hilbert–Schmidt norm is
`ContinuousLinearMap.hilbertSchmidtNorm_id`. -/
theorem id_mem_finiteSubmodule_hilbertSchmidt [FiniteDimensional 𝕜 E] :
    ContinuousLinearMap.id 𝕜 E ∈ ((hilbertSchmidt 𝕜).operatorGauge E E).finiteSubmodule :=
  (id_mem_finiteSubmodule_hilbertSchmidt_iff (stdOrthonormalBasis 𝕜 E).toHilbertBasis).2
    inferInstance

/-- A bounded operator that projects onto a subspace `W`, not necessarily orthogonally, is
Hilbert–Schmidt if and only if `W` is finite dimensional. -/
theorem mem_finiteSubmodule_hilbertSchmidt_iff_of_isProj {W : Submodule 𝕜 E} {P : E →L[𝕜] E}
    (hP : LinearMap.IsProj W P) :
    P ∈ ((hilbertSchmidt 𝕜).operatorGauge E E).finiteSubmodule ↔ FiniteDimensional 𝕜 W := by
  refine ⟨fun hHS ↦ (isCompactOperator_of_mem_finiteSubmodule_hilbertSchmidt
    hHS).finiteDimensional_of_isProj hP, fun _ ↦ ?_⟩
  -- `P` factors through the identity of `W`.
  have hfac : P = W.subtypeL ∘L (ContinuousLinearMap.id 𝕜 W ∘L P.codRestrict W hP.map_mem) := by
    ext v
    simp
  rw [hfac]
  exact comp_left_mem_finiteSubmodule _
    (comp_right_mem_finiteSubmodule id_mem_finiteSubmodule_hilbertSchmidt _)

end TauCeti.OperatorIdealFamily
