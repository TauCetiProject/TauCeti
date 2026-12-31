/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.NumberTheory.LocalField.Units.Decomposition

/-!
# Powers of a scalar uniformizer in the general linear group

Let `F` be a nonarchimedean local field and `ϖ` a uniformizer. The powers of the scalar matrix `ϖ`
form a discrete central subgroup of `GL_n(F)`, on which the valuation of the determinant is `n`
times the exponent.

## Main results

* `TauCeti.normalizedValuation_det_scalar_zpow`: the valuation of the determinant of a power of the
  scalar matrix `ϖ`.
* `TauCeti.discreteTopology_zpowers_scalar`: the powers of the scalar matrix `ϖ` form a discrete
  subgroup.
-/

public section

open Matrix ValuativeRel
open Matrix.GeneralLinearGroup (scalar det)

namespace TauCeti

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ϖ : Fˣ}

/-- The determinant of the `k`-th power of the scalar matrix `ϖ` in `GL_n(F)` has valuation
`n k`. -/
theorem normalizedValuation_det_scalar_zpow (hϖ : IsUniformizer F ϖ) (k : ℤ) :
    normalizedValuation F (det (scalar ι ϖ ^ k)) = .ofAdd (Fintype.card ι * k) := by
  rw [map_zpow, map_zpow, GeneralLinearGroup.det_scalar, map_pow, (isUniformizer_def ϖ).1 hϖ,
    ← ofAdd_nsmul, ← ofAdd_zsmul]
  simp [mul_comm]

variable (ι) in
/-- The powers of the scalar matrix `ϖ` form a discrete subgroup of `GL_n(F)`. -/
theorem discreteTopology_zpowers_scalar (hϖ : IsUniformizer F ϖ) :
    DiscreteTopology (Subgroup.zpowers (scalar ι ϖ)) := by
  cases isEmpty_or_nonempty ι
  · infer_instance
  refine .of_continuous_injective
    (f := fun g : Subgroup.zpowers (scalar ι ϖ) ↦ normalizedValuation F (det g.val))
    ((TauCeti.continuous_normalizedValuation F).comp
      (GeneralLinearGroup.continuous_det.comp continuous_subtypeVal)) ?_
  rintro ⟨_, k, rfl⟩ ⟨_, l, rfl⟩ h
  have h' : k = l := by
    simpa only [normalizedValuation_det_scalar_zpow hϖ, EmbeddingLike.apply_eq_iff_eq,
      mul_eq_mul_left_iff, Nat.cast_eq_zero, Fintype.card_ne_zero, or_false] using h
  simp [h']

end TauCeti
