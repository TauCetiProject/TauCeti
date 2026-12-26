/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale

/-!
# The extended Schatten gauge at `p = 2`

The extended Schatten gauge `TauCeti.schattenGauge 2` is the Hilbert–Schmidt gauge
(`TauCeti.schattenGauge_two`), by `TauCeti.OperatorIdealFamily.schatten_two`. Its real value is
the Hilbert–Schmidt norm (`TauCeti.toReal_schattenGauge_two`), and its square is the
Hilbert–Schmidt energy `∑ᵢ ‖X bᵢ‖²` in any Hilbert basis `b` of the source
(`ContinuousLinearMap.sq_schattenGauge_two`). Consequently an operator of `S₂(E, F)` is
identified with its square-summable family of columns `i ↦ A bᵢ`:
`HilbertBasis.schattenColumnEquiv` is a linear isometric equivalence `S₂(E, F) ≃ ℓ²(ι, F)`, whose
inverse is `HilbertBasis.columnOperator`. It transfers identities for functions with values in the
inner product space `ℓ²(ι, F)` to functions with values in `S₂(E, F)`.
-/

public section

open scoped ENNReal lp

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **The Hilbert–Schmidt endpoint of the extended scale.** The extended Schatten gauge at
`p = 2` is the Hilbert–Schmidt gauge. -/
theorem schattenGauge_two (X : E →L[𝕜] F) :
    schattenGauge 2 X = (OperatorIdealFamily.hilbertSchmidt 𝕜).gauge X := by
  -- `schattenGauge 2` unfolds to `schatten 𝕜 (2 : ℝ≥0∞).toReal h`, where the proof `h` of
  -- `1 ≤ (2 : ℝ≥0∞).toReal` depends on the exponent, so `ENNReal.toReal_ofNat` cannot rewrite
  -- the exponent in place. Generalise the exponent with its proof and substitute `r = 2`.
  have key : ∀ (r : ℝ) (hr : 1 ≤ r), r = 2 →
      (OperatorIdealFamily.schatten 𝕜 r hr).gauge X =
        (OperatorIdealFamily.hilbertSchmidt 𝕜).gauge X := by
    rintro r hr rfl
    rw [OperatorIdealFamily.schatten_two]
  rw [schattenGauge_of_ne_top 2 ENNReal.ofNat_ne_top]
  exact key _ _ (ENNReal.toReal_ofNat 2)

/-- The real value of the extended Schatten gauge at `p = 2` is the Hilbert–Schmidt norm. -/
theorem toReal_schattenGauge_two (X : E →L[𝕜] F) :
    (schattenGauge 2 X).toReal = X.hilbertSchmidtNorm := by
  rw [schattenGauge_two, OperatorIdealFamily.toReal_gauge_hilbertSchmidt]

/-- The square of the extended Schatten gauge at `p = 2` is the Hilbert–Schmidt energy
`∑ᵢ ‖X bᵢ‖²`, in any Hilbert basis `b` of the source. -/
theorem _root_.ContinuousLinearMap.sq_schattenGauge_two {ι : Type*} (X : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) :
    schattenGauge 2 X ^ 2 = X.hilbertSchmidtEnergy b := by
  rw [schattenGauge_two, OperatorIdealFamily.gauge_hilbertSchmidt X b]
  simpa [one_div] using ENNReal.rpow_inv_natCast_pow two_ne_zero (X.hilbertSchmidtEnergy b)

/-- The columns `i ↦ A bᵢ` of an operator of `S₂(E, F)` are square-summable. -/
theorem SchattenClass.memℓp_two_apply {ι : Type*} (A : SchattenClass 𝕜 2 E F)
    (b : HilbertBasis ι 𝕜 E) : Memℓp (fun i ↦ A.toContinuousLinearMap (b i)) 2 := by
  refine (A.toContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_memℓp b).1 ?_
  rw [← ContinuousLinearMap.sq_schattenGauge_two, ← SchattenClass.enorm_eq_schattenGauge]
  exact ENNReal.pow_ne_top eNorm_ne_top

end TauCeti

namespace HilbertBasis

open TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {E F ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] (b : HilbertBasis ι 𝕜 E)

/-- The **column isometry** of a Hilbert basis `b` of `E`: an operator `A` of the
Hilbert–Schmidt class `S₂(E, F)` corresponds to its square-summable family of columns
`i ↦ A bᵢ` in `ℓ²(ι, F)`, and `‖A‖₂` is the `ℓ²` norm of the columns. The inverse sends a family
of columns to the operator `HilbertBasis.columnOperator b` it represents. -/
noncomputable def schattenColumnEquiv : SchattenClass 𝕜 2 E F ≃ₗᵢ[𝕜] ℓ²(ι, F) where
  toFun A := ⟨fun i ↦ A.toContinuousLinearMap (b i), A.memℓp_two_apply b⟩
  invFun f := ⟨b.columnOperator f, by
    rw [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply]
    have h := (b.columnOperator f).sq_schattenGauge_two b
    rw [hilbertSchmidtEnergy_columnOperator] at h
    have h2 : schattenGauge 2 (b.columnOperator f) ^ 2 < ∞ := h ▸ ENNReal.pow_lt_top eNorm_lt_top
    exact (ENNReal.pow_lt_top_iff.1 h2).resolve_right two_ne_zero⟩
  map_add' A B := lp.ext (funext fun i ↦ by simp)
  map_smul' c A := lp.ext (funext fun i ↦ by simp)
  left_inv A := OperatorGauge.Carrier.ext (b.columnOperator_mk _ _)
  right_inv f := lp.ext (funext fun i ↦ b.columnOperator_apply_self f i)
  norm_map' A := by
    rw [OperatorGauge.Carrier.norm_def, schattenOperatorGauge_apply, toReal_schattenGauge_two,
      ← b.columnOperator_mk A.toContinuousLinearMap (A.memℓp_two_apply b),
      hilbertSchmidtNorm_columnOperator]
    -- Both sides are the norm of the column family of `A`, which is `toFun A` by definition.
    rfl

@[simp]
theorem schattenColumnEquiv_apply_apply (A : SchattenClass 𝕜 2 E F) (i : ι) :
    b.schattenColumnEquiv A i = A.toContinuousLinearMap (b i) :=
  (rfl)

@[simp]
theorem toContinuousLinearMap_schattenColumnEquiv_symm_apply (f : ℓ²(ι, F)) :
    (b.schattenColumnEquiv.symm f).toContinuousLinearMap = b.columnOperator f :=
  (rfl)

end HilbertBasis
