/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Elementary
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.MapNorm

/-!
# The `S_p` norm of a Schur multiplier

For `1 ≤ p ≤ ∞` and an essentially bounded symbol `M ∈ L^∞(μ ⊗ ν)`, the **`S_p` norm** of the
Schur multiplier `S_M` is the `S_p` norm of a linear map on Hilbert–Schmidt operators
(`TauCeti.schattenMapNorm`) applied to `S_M`:

`‖S_M‖_p = sup { ‖S_M(A)‖_p : A ∈ S₂, ‖A‖_p ≤ 1 } ∈ [0, ∞]`

(`TauCeti.schurMultiplierNorm`). It is a function of the class of `M` in `L^∞(μ ⊗ ν)`, so it is
unchanged when `M` is changed on a null set.

* `‖S_M(A)‖_p ≤ ‖S_M‖_p ‖A‖_p` for `A` of finite `p`-gauge
  (`TauCeti.schattenGauge_schurMultiplierOperator_le`), and `‖S_M‖_p ≤ c` once
  `‖S_M(A)‖_p ≤ c` whenever `‖A‖_p ≤ 1` (`TauCeti.schurMultiplierNorm_le`).
* `M ↦ ‖S_M‖_p` is a norm with values in `[0, ∞]` (`TauCeti.schurMultiplierNorm_zero`,
  `TauCeti.schurMultiplierNorm_smul`, `TauCeti.schurMultiplierNorm_add_le`,
  `TauCeti.schurMultiplierNorm_eq_zero_iff`), and
  `‖S_{MN}‖_p ≤ ‖S_M‖_p ‖S_N‖_p` in `[0, ∞]` with no exception
  (`TauCeti.schurMultiplierNorm_mul_le`), because `S_M` is bounded on `S₂`.
* At `p = 2` the norm is the essential supremum of the symbol: `‖S_M‖₂ = ‖M‖_∞`
  (`TauCeti.schurMultiplierNorm_two`).
* The norm is also the supremum of `‖S_M(A)‖_p` over finite-rank `A` with `‖A‖_p ≤ 1`
  (`TauCeti.schurMultiplierNorm_eq_iSup_finiteRange`), and, through kernels, the supremum of
  `‖T_{M k}‖_p` over `k ∈ L²(μ ⊗ ν)` with `‖T_k‖_p ≤ 1`
  (`TauCeti.schurMultiplierNorm_eq_iSup_integralOperatorL2`).
* An elementary symbol `(x, y) ↦ f x * g y` has `‖S_{f ⊗ g}‖_p ≤ ‖f‖_∞ ‖g‖_∞` for every `p`
  (`TauCeti.schurMultiplierNorm_prodMul_le`), since `S_{f ⊗ g}(A) = D_f A D_g`.
* When `L²(μ) ≠ 0` and `L²(ν) ≠ 0`, the constant symbol `c` has `‖S_c‖_p = |c|` for every
  `p` (`TauCeti.schurMultiplierNorm_smul_one`); in particular `‖S_1‖_p = 1`
  (`TauCeti.schurMultiplierNorm_one`). On the zero space every norm is `0`
  (`TauCeti.schurMultiplierNorm_of_subsingleton`).

## References

* V. Lafforgue and M. de la Salle, *Noncommutative Lp-spaces without the completely bounded
  approximation property*, Duke Math. J. **160** (2011), 71–116, for the norms of Schur
  multipliers on `S_p`.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal

namespace TauCeti

variable {α β 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The **`S_p` norm** `‖S_M‖_p ∈ [0, ∞]` of the Schur multiplier with symbol `M`: the supremum
of `‖S_M(A)‖_p` over Hilbert–Schmidt operators `A` with `‖A‖_p ≤ 1`. -/
def schurMultiplierNorm (M : Lp 𝕜 ∞ (μ.prod ν)) : ℝ≥0∞ :=
  schattenMapNorm p (schurMultiplierOperator M :
    SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) →ₗ[𝕜] SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ))

theorem schurMultiplierNorm_def (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierNorm p M = schattenMapNorm p (schurMultiplierOperator M :
      SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) →ₗ[𝕜] SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :=
  (rfl)

variable {p}

/-- **The defining bound.** `‖S_M(A)‖_p ≤ ‖S_M‖_p ‖A‖_p` for `A` of finite `p`-gauge. -/
theorem schattenGauge_schurMultiplierOperator_le (M : Lp 𝕜 ∞ (μ.prod ν))
    {A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)}
    (hA : schattenGauge p A.toContinuousLinearMap ≠ ∞) :
    schattenGauge p (schurMultiplierOperator M A).toContinuousLinearMap ≤
      schurMultiplierNorm p M * schattenGauge p A.toContinuousLinearMap :=
  schattenGauge_apply_le_schattenMapNorm_mul _ hA

/-- **Bounding the norm.** If `‖S_M(A)‖_p ≤ c` for every Hilbert–Schmidt `A` with `‖A‖_p ≤ 1`,
then `‖S_M‖_p ≤ c`. -/
theorem schurMultiplierNorm_le {M : Lp 𝕜 ∞ (μ.prod ν)} {c : ℝ≥0∞}
    (h : ∀ A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ),
      schattenGauge p A.toContinuousLinearMap ≤ 1 →
        schattenGauge p (schurMultiplierOperator M A).toContinuousLinearMap ≤ c) :
    schurMultiplierNorm p M ≤ c :=
  schattenMapNorm_le h

@[simp]
theorem schurMultiplierNorm_zero : schurMultiplierNorm p (0 : Lp 𝕜 ∞ (μ.prod ν)) = 0 := by
  rw [schurMultiplierNorm_def, schurMultiplierOperator_zero, ContinuousLinearMap.toLinearMap_zero,
    schattenMapNorm_zero]

theorem schurMultiplierNorm_smul (c : 𝕜) (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierNorm p (c • M) = ‖c‖ₑ * schurMultiplierNorm p M := by
  rw [schurMultiplierNorm_def, schurMultiplierOperator_smul, ContinuousLinearMap.toLinearMap_smul,
    schattenMapNorm_smul, schurMultiplierNorm_def]

@[simp]
theorem schurMultiplierNorm_neg (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierNorm p (-M) = schurMultiplierNorm p M := by
  rw [← neg_one_smul 𝕜 M, schurMultiplierNorm_smul, eNorm_neg, eNorm_one, one_mul]

theorem schurMultiplierNorm_add_le (M N : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierNorm p (M + N) ≤ schurMultiplierNorm p M + schurMultiplierNorm p N := by
  rw [schurMultiplierNorm_def, schurMultiplierOperator_add, ContinuousLinearMap.toLinearMap_add]
  exact schattenMapNorm_add_le _ _

/-- **Definiteness.** `‖S_M‖_p = 0` only for `M = 0`: `S_M` is bounded on `S₂`, and `M ↦ S_M` is
injective. -/
@[simp]
theorem schurMultiplierNorm_eq_zero_iff {M : Lp 𝕜 ∞ (μ.prod ν)} :
    schurMultiplierNorm p M = 0 ↔ M = 0 := by
  refine ⟨fun h ↦ schurMultiplierOperator_injective ?_, fun h ↦ h ▸ schurMultiplierNorm_zero⟩
  rw [eq_zero_of_schattenMapNorm_eq_zero h, schurMultiplierOperator_zero]

/-- **Products of symbols.** `‖S_{MN}‖_p ≤ ‖S_M‖_p ‖S_N‖_p`, read in `[0, ∞]` with no
exception: `S_M` is bounded on `S₂`, so `‖S_M‖_p = 0` forces `S_M = 0`. -/
theorem schurMultiplierNorm_mul_le (M N : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierNorm p (M * N) ≤ schurMultiplierNorm p M * schurMultiplierNorm p N := by
  rw [schurMultiplierNorm_def, schurMultiplierOperator_mul, ContinuousLinearMap.toLinearMap_comp]
  exact schattenMapNorm_coe_comp_le _ _

/-- **The Hilbert–Schmidt endpoint.** `‖S_M‖₂ = ‖M‖_∞`. -/
@[simp]
theorem schurMultiplierNorm_two (M : Lp 𝕜 ∞ (μ.prod ν)) : schurMultiplierNorm 2 M = ‖M‖ₑ := by
  rw [schurMultiplierNorm_def, schattenMapNorm_two, ← ofReal_norm, norm_schurMultiplierOperator,
    ofReal_norm]

/-- **Bounding the norm on finite-rank operators.** If `‖S_M(A)‖_p ≤ c` for every finite-rank `A`
with `‖A‖_p ≤ 1`, then `‖S_M‖_p ≤ c`. -/
theorem schurMultiplierNorm_le_of_finiteRange {M : Lp 𝕜 ∞ (μ.prod ν)} {c : ℝ≥0∞}
    (h : ∀ A : ContinuousLinearMap.finiteRange 𝕜 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ),
      schattenGauge p A.val ≤ 1 → schattenGauge p
        (schurMultiplierOperator M (finiteRankToSchatten 2 A)).toContinuousLinearMap ≤ c) :
    schurMultiplierNorm p M ≤ c :=
  schattenMapNorm_le_of_finiteRange h

/-- **The norm through finite-rank operators.**
`‖S_M‖_p = sup { ‖S_M(A)‖_p : A of finite rank, ‖A‖_p ≤ 1 }`. -/
theorem schurMultiplierNorm_eq_iSup_finiteRange (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierNorm p M =
      ⨆ (A : ContinuousLinearMap.finiteRange 𝕜 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ))
        (_ : schattenGauge p A.val ≤ 1), schattenGauge p
          (schurMultiplierOperator M (finiteRankToSchatten 2 A)).toContinuousLinearMap :=
  schattenMapNorm_eq_iSup_finiteRange _

/-- **The norm through kernels.** `‖S_M‖_p` is the supremum of `‖T_{M k}‖_p` over square-integrable
kernels `k` whose integral operator has `‖T_k‖_p ≤ 1`. -/
theorem schurMultiplierNorm_eq_iSup_integralOperatorL2 (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierNorm p M =
      ⨆ (k : Lp 𝕜 2 (μ.prod ν)) (_ : schattenGauge p (integralOperatorL2 μ ν k) ≤ 1),
        schattenGauge p (integralOperatorL2 μ ν (multiplicationOperator M k)) := by
  refine le_antisymm (schurMultiplierNorm_le fun A hA ↦ ?_) (iSup₂_le fun k hk ↦ ?_)
  · rw [SchattenClass.toContinuousLinearMap_schurMultiplierOperator]
    exact le_iSup₂_of_le (SchattenClass.kernel A) (by simpa using hA) le_rfl
  · have h := schattenGauge_apply_le_schattenMapNorm (p := p)
      (schurMultiplierOperator M).toLinearMap (A := kernelUnitary 𝕜 μ ν k) (by simpa using hk)
    simpa [SchattenClass.toContinuousLinearMap_schurMultiplierOperator,
      schurMultiplierNorm_def] using h

/-- **Elementary symbols.** For `f ∈ L^∞(μ)` and `g ∈ L^∞(ν)`, the Schur multiplier with symbol
`(x, y) ↦ f x * g y` has `‖S_{f ⊗ g}‖_p ≤ ‖f‖_∞ ‖g‖_∞` for every `p`. -/
theorem schurMultiplierNorm_prodMul_le (f : Lp 𝕜 ∞ μ) (g : Lp 𝕜 ∞ ν) :
    schurMultiplierNorm p (prodMul f g) ≤ ‖f‖ₑ * ‖g‖ₑ := by
  have h : (schurMultiplierOperator (prodMul f g) :
      SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) →ₗ[𝕜] SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) =
        SchattenClass.compCompₗ (multiplicationOperator f) (multiplicationOperator g) :=
    LinearMap.ext fun A ↦ OperatorGauge.Carrier.ext (by simp)
  rw [schurMultiplierNorm_def, h]
  refine (schattenMapNorm_compCompₗ_le _ _).trans_eq ?_
  simp_rw [← ofReal_norm, norm_multiplicationOperator]

/-- On the zero space every Schur multiplier has `‖S_M‖_p = 0`. -/
theorem schurMultiplierNorm_of_subsingleton
    [Subsingleton (SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ))] (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierNorm p M = 0 :=
  schattenMapNorm_of_subsingleton _

/-- **The constant symbol.** When `L²(μ) ≠ 0` and `L²(ν) ≠ 0`, the Schur multiplier with the
constant symbol `c` has `‖S_c‖_p = |c|` for every `p`. -/
theorem schurMultiplierNorm_smul_one [Nontrivial (Lp 𝕜 2 μ)] [Nontrivial (Lp 𝕜 2 ν)] (c : 𝕜) :
    schurMultiplierNorm p (c • (1 : Lp 𝕜 ∞ (μ.prod ν))) = ‖c‖ₑ := by
  rw [schurMultiplierNorm_smul, schurMultiplierNorm_def, schurMultiplierOperator_one,
    ContinuousLinearMap.one_def, ContinuousLinearMap.coe_id, schattenMapNorm_id, mul_one]

/-- **The identity multiplier.** When `L²(μ) ≠ 0` and `L²(ν) ≠ 0`, `‖S_1‖_p = 1`. -/
@[simp]
theorem schurMultiplierNorm_one [Nontrivial (Lp 𝕜 2 μ)] [Nontrivial (Lp 𝕜 2 ν)] :
    schurMultiplierNorm p (1 : Lp 𝕜 ∞ (μ.prod ν)) = 1 := by
  simpa using schurMultiplierNorm_smul_one (p := p) (μ := μ) (ν := ν) (1 : 𝕜)

end TauCeti
