/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Realization
public import TauCeti.Analysis.PDE.Vortex.Sobolev.Vacuum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# The frozen normal model at the vacuum is invertible at every frequency

Near a pseudoholomorphic curve, Taubes's rescaled large-parameter Seiberg–Witten solutions are
modelled on `ℂ_base × ℂ_normal` by a plane vortex `x` in the normal factor; away from the curve
the model field is the vacuum `x₀ = (0, 0, 1/2, 0)` (`TauCeti.Vortex.vacuumField`). At a base
frequency `ξ ∈ ℂ` the frozen normal model is the bounded operator
(`TauCeti.SeibergWitten.sobolevFrequencyNormalModel`)

`T_ξ (u, v) = (L_x u - b_N(ξ) v, L_x* v + b_P(ξ) u) : H¹(ℂ)⁴ × H¹(ℂ)⁴ → L² ⊕₂ L²`.

At a vortex of degree `m ≥ 1` it is invertible only for `ξ ≠ 0`: at `ξ = 0` it is the block sum of
`L_x` and `L_x*`, with a kernel and a cokernel of dimension `2m`, and the `L²` bound of its inverse
at `ξ ≠ 0` is `1 / |ξ|`
(`TauCeti.SeibergWitten.mul_norm_sq_add_norm_sq_sobolevFrequencyNormalModelEquiv_symm_le`). At the
vacuum the mass `1 / 4` of `L₀` and `L₀*` removes this degeneration. The energy identity
`‖T_ξ (u, v)‖² = ‖L₀ u‖² + ‖L₀* v‖² + |ξ|² (‖u‖² + ‖v‖²)`
(`TauCeti.SeibergWitten.norm_sobolevFrequencyNormalModel_sq`) and the vacuum lower bounds
`‖u‖² ≤ 4 ‖L₀ u‖²`, `‖v‖² ≤ 4 ‖L₀* v‖²` on `H¹`
(`TauCeti.Vortex.norm_sobolevFieldValues_sq_le_four_mul_norm_sobolevGaugeFixedOperator_sq`,
`TauCeti.Vortex.norm_sobolevFieldValues_sq_le_four_mul_norm_sobolevGaugeFixedAdjoint_sq`) give

`(1 / 4 + |ξ|²) (‖u‖²_{L²} + ‖v‖²_{L²}) ≤ ‖T_ξ (u, v)‖²`

for every frequency, zero included
(`TauCeti.SeibergWitten.`
`mul_norm_sq_add_norm_sq_le_norm_sobolevFrequencyNormalModel_sq_of_ae_eq_vacuumField`).
This is the symbol bound `‖L₀ x‖² ≥ (|ξ|² + 1 / 4) ‖x‖²` of the flat vacuum operator on
`ℂ_base × ℂ_normal` in the base frequency.

Since `L₀` and `L₀*` are isomorphisms `H¹ → L²`
(`TauCeti.Vortex.isInvertible_sobolevGaugeFixedOperator_of_ae_eq_vacuumField`,
`TauCeti.Vortex.isInvertible_sobolevGaugeFixedAdjoint_of_ae_eq_vacuumField`), and the energy
identity bounds `‖L₀ u‖` and `‖L₀* v‖` by `‖T_ξ (u, v)‖`, there is `C` with
`‖(u, v)‖_{H¹} ≤ C ‖T_ξ (u, v)‖` for every frequency
(`TauCeti.SeibergWitten.`
`exists_forall_norm_le_mul_norm_sobolevFrequencyNormalModel_of_ae_eq_vacuumField`). So every `T_ξ`
is injective, and together with its index `0`
(`TauCeti.SeibergWitten.index_sobolevFrequencyNormalModel`) it is invertible
(`TauCeti.SeibergWitten.isInvertible_sobolevFrequencyNormalModel_of_ae_eq_vacuumField`), with
inverses bounded uniformly in the frequency, also in the `H¹` norm: `‖T_ξ⁻¹‖ ≤ C` for every `ξ ∈ ℂ`
(`TauCeti.SeibergWitten.`
`exists_forall_norm_inverse_sobolevFrequencyNormalModel_le_of_ae_eq_vacuumField`).
The inverse is a smooth function of the frequency on all of `ℂ`
(`TauCeti.SeibergWitten.contDiff_inverse_sobolevFrequencyNormalModel_of_ae_eq_vacuumField`).

As an application, `forall_inner_sobolevFrequencyNormalModel_eq_iff` identifies the full
adjoint domain for every `L∞` coefficient. The difference from the vacuum acts by bounded
multiplication on `L² ⊕₂ L²`, so it can be transferred to the weak datum.

## Main results

* `TauCeti.SeibergWitten.`
  `mul_norm_sq_add_norm_sq_le_norm_sobolevFrequencyNormalModel_sq_of_ae_eq_vacuumField`: the lower
  bound `(1 / 4 + |ξ|²) ‖(u, v)‖²_{L²} ≤ ‖T_ξ (u, v)‖²` at the vacuum.
* `TauCeti.SeibergWitten.isInvertible_sobolevFrequencyNormalModel_of_ae_eq_vacuumField`: at the
  vacuum, the frozen normal model is invertible at every frequency.
* `TauCeti.SeibergWitten.`
  `exists_forall_norm_inverse_sobolevFrequencyNormalModel_le_of_ae_eq_vacuumField`: its inverses
  are bounded uniformly in the frequency.
* `TauCeti.SeibergWitten.contDiff_inverse_sobolevFrequencyNormalModel_of_ae_eq_vacuumField`: the
  inverse is smooth in the frequency.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology ContDiff

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

variable {a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤}

/-- **The vacuum lower bound of the frozen normal model.** At an `L∞` class `a` of the vacuum, for
every frequency `ξ` and every pair `(u, v) ∈ H¹(ℂ)⁴ × H¹(ℂ)⁴`,

`(1 / 4 + |ξ|²) (‖u‖²_{L²} + ‖v‖²_{L²}) ≤ ‖T_ξ (u, v)‖²`. -/
theorem mul_norm_sq_add_norm_sq_le_norm_sobolevFrequencyNormalModel_sq_of_ae_eq_vacuumField
    (ha : a =ᵐ[μ⊤] Vortex.vacuumField) (ξ : ℂ)
    (y : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) × (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)) :
    (1 / 4 + ‖ξ‖ ^ 2) *
        (‖Vortex.sobolevFieldValues y.1‖ ^ 2 + ‖Vortex.sobolevFieldValues y.2‖ ^ 2) ≤
      ‖sobolevFrequencyNormalModel a ξ y‖ ^ 2 := by
  rw [norm_sobolevFrequencyNormalModel_sq ξ (Vortex.contDiff_vacuumField (n := 0)).continuous ha]
  nlinarith [Vortex.norm_sobolevFieldValues_sq_le_four_mul_norm_sobolevGaugeFixedOperator_sq ha y.1,
    Vortex.norm_sobolevFieldValues_sq_le_four_mul_norm_sobolevGaugeFixedAdjoint_sq ha y.2]

/-- **The uniform coercive estimate of the frozen normal model at the vacuum.** At an `L∞` class
of the vacuum there is `C` with `‖(u, v)‖_{H¹} ≤ C ‖T_ξ (u, v)‖` for every frequency `ξ` and every
pair in `H¹(ℂ)⁴ × H¹(ℂ)⁴`. -/
theorem exists_forall_norm_le_mul_norm_sobolevFrequencyNormalModel_of_ae_eq_vacuumField
    (ha : a =ᵐ[μ⊤] Vortex.vacuumField) :
    ∃ C ≥ 0, ∀ ξ y, ‖y‖ ≤ C * ‖sobolevFrequencyNormalModel a ξ y‖ := by
  have h₁ := (Vortex.isInvertible_sobolevGaugeFixedOperator_of_ae_eq_vacuumField ha
    ).norm_le_norm_inverse_mul_norm
  have h₂ := (Vortex.isInvertible_sobolevGaugeFixedAdjoint_of_ae_eq_vacuumField ha
    ).norm_le_norm_inverse_mul_norm
  have hC : 0 ≤ max ‖(Vortex.sobolevGaugeFixedOperator a).inverse‖
      ‖(Vortex.sobolevGaugeFixedAdjoint a).inverse‖ :=
    le_max_of_le_left (ContinuousLinearMap.opNorm_nonneg _)
  set C₁ := ‖(Vortex.sobolevGaugeFixedOperator a).inverse‖
  set C₂ := ‖(Vortex.sobolevGaugeFixedAdjoint a).inverse‖
  refine ⟨max C₁ C₂, hC, fun ξ y ↦ ?_⟩
  set T := ‖sobolevFrequencyNormalModel a ξ y‖
  -- By the energy identity, `‖L₀ u‖ ≤ ‖T_ξ (u, v)‖` and `‖L₀* v‖ ≤ ‖T_ξ (u, v)‖`.
  have hE :=
    norm_sobolevFrequencyNormalModel_sq ξ (Vortex.contDiff_vacuumField (n := 0)).continuous ha y
  have hN : 0 ≤ ‖ξ‖ ^ 2 * (‖Vortex.sobolevFieldValues y.1‖ ^ 2 +
      ‖Vortex.sobolevFieldValues y.2‖ ^ 2) := by positivity
  have hL : ‖Vortex.sobolevGaugeFixedOperator a y.1‖ ≤ T :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by
      nlinarith [sq_nonneg ‖Vortex.sobolevGaugeFixedAdjoint a y.2‖])
  have hA : ‖Vortex.sobolevGaugeFixedAdjoint a y.2‖ ≤ T :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by
      nlinarith [sq_nonneg ‖Vortex.sobolevGaugeFixedOperator a y.1‖])
  rw [Prod.norm_def]
  exact max_le ((h₁ y.1).trans (mul_le_mul (le_max_left _ _) hL (norm_nonneg _) hC))
    ((h₂ y.2).trans (mul_le_mul (le_max_right _ _) hA (norm_nonneg _) hC))

/-- At an `L∞` class of the vacuum, the frozen normal model is injective at every frequency. -/
theorem injective_sobolevFrequencyNormalModel_of_ae_eq_vacuumField
    (ha : a =ᵐ[μ⊤] Vortex.vacuumField) (ξ : ℂ) :
    Function.Injective (sobolevFrequencyNormalModel a ξ) := by
  obtain ⟨C, -, h⟩ :=
    exists_forall_norm_le_mul_norm_sobolevFrequencyNormalModel_of_ae_eq_vacuumField ha
  exact ContinuousLinearMap.injective_of_forall_norm_le (h ξ)

/-- **At the vacuum, the frozen normal model is invertible at every frequency**, zero included: it
is injective by the uniform coercive estimate and has index `0`. -/
theorem isInvertible_sobolevFrequencyNormalModel_of_ae_eq_vacuumField
    (ha : a =ᵐ[μ⊤] Vortex.vacuumField) (ξ : ℂ) :
    (sobolevFrequencyNormalModel a ξ).IsInvertible := by
  have hF := isFredholm_sobolevFrequencyNormalModel ξ Vortex.contDiff_vacuumField
    Vortex.equation_vacuumField Vortex.tendsto_normSq_vacuumField
    Vortex.tendsto_covariantDerivative_vacuumField ha
  have := hF.finite_coker
  exact ContinuousLinearMap.isInvertible_iff_bijective.2
    ((sobolevFrequencyNormalModel a ξ).bijective_of_injective_of_index_eq_zero
      (injective_sobolevFrequencyNormalModel_of_ae_eq_vacuumField ha ξ)
      (index_sobolevFrequencyNormalModel ξ Vortex.contDiff_vacuumField Vortex.equation_vacuumField
        Vortex.tendsto_normSq_vacuumField Vortex.tendsto_covariantDerivative_vacuumField ha))

/-- **The `L²` bound of the inverse at the vacuum**: for `(u, v) = T_ξ⁻¹ f`,
`(1 / 4 + |ξ|²) (‖u‖²_{L²} + ‖v‖²_{L²}) ≤ ‖f‖²`, at every frequency `ξ`. -/
theorem mul_norm_sq_add_norm_sq_inverse_sobolevFrequencyNormalModel_le_of_ae_eq_vacuumField
    (ha : a =ᵐ[μ⊤] Vortex.vacuumField) (ξ : ℂ)
    (f : WithLp 2 (Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ × Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤)) :
    (1 / 4 + ‖ξ‖ ^ 2) *
        (‖Vortex.sobolevFieldValues ((sobolevFrequencyNormalModel a ξ).inverse f).1‖ ^ 2 +
          ‖Vortex.sobolevFieldValues ((sobolevFrequencyNormalModel a ξ).inverse f).2‖ ^ 2) ≤
      ‖f‖ ^ 2 := by
  have h := mul_norm_sq_add_norm_sq_le_norm_sobolevFrequencyNormalModel_sq_of_ae_eq_vacuumField
    ha ξ ((sobolevFrequencyNormalModel a ξ).inverse f)
  rwa [(isInvertible_sobolevFrequencyNormalModel_of_ae_eq_vacuumField ha ξ).self_apply_inverse f]
    at h

/-- **The inverses of the frozen normal model at the vacuum are bounded uniformly in the
frequency**: at an `L∞` class of the vacuum there is `C` with `‖T_ξ⁻¹‖ ≤ C` for every `ξ ∈ ℂ`, in
the operator norm from `L² ⊕₂ L²` to `H¹(ℂ)⁴ × H¹(ℂ)⁴`. -/
theorem exists_forall_norm_inverse_sobolevFrequencyNormalModel_le_of_ae_eq_vacuumField
    (ha : a =ᵐ[μ⊤] Vortex.vacuumField) :
    ∃ C ≥ 0, ∀ ξ, ‖(sobolevFrequencyNormalModel a ξ).inverse‖ ≤ C := by
  obtain ⟨C, hC, h⟩ :=
    exists_forall_norm_le_mul_norm_sobolevFrequencyNormalModel_of_ae_eq_vacuumField ha
  refine ⟨C, hC, fun ξ ↦ ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦ ?_⟩
  have hf := h ξ ((sobolevFrequencyNormalModel a ξ).inverse f)
  rwa [(isInvertible_sobolevFrequencyNormalModel_of_ae_eq_vacuumField ha ξ).self_apply_inverse f]
    at hf

/-- **The inverse of the frozen normal model at the vacuum is smooth in the frequency** on all of
`ℂ`, in operator norm. -/
theorem contDiff_inverse_sobolevFrequencyNormalModel_of_ae_eq_vacuumField
    (ha : a =ᵐ[μ⊤] Vortex.vacuumField) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun ξ ↦ (sobolevFrequencyNormalModel a ξ).inverse :=
  (contDiff_sobolevFrequencyNormalModel.comp (contDiff_const.prodMk contDiff_id)).clm_inverse
    (isInvertible_sobolevFrequencyNormalModel_of_ae_eq_vacuumField ha)

/-! ### The full adjoint domain by perturbation of the vacuum -/

open ContinuousLinearMap
open scoped RealInnerProductSpace ComplexConjugate

local notation "H¹" => Fin 4 → W1p (volume : Measure ℂ) ⊤ 2
local notation "L²" => Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤
local notation "Y" => WithLp 2 (L² × L²)
local notation "S" => LinearIsometryEquiv.withLpProdComm 2 ℝ L² L²

/-- **The maximal adjoint domain of the frozen model for any `L∞` coefficient.** If an `L²` pair `g`
satisfies the adjoint equation weakly with an `L²` datum `f`, its components in reverse order
are Sobolev fields solving the model at the conjugate frequency, and conversely. -/
theorem forall_inner_sobolevFrequencyNormalModel_eq_iff (ξ : ℂ) (f g : Y) :
    (∀ y : H¹ × H¹, ⟪sobolevFrequencyNormalModel a ξ y, g⟫ = ⟪sobolevPairValues y, f⟫) ↔
      ∃ z : H¹ × H¹, S (sobolevPairValues z) = g ∧
        S (sobolevFrequencyNormalModel a (conj ξ) z) = f := by
  constructor
  · intro h
    have hv : MemLp Vortex.vacuumField ∞ μ⊤ := by
      rw [Vortex.vacuumField_eq_const]
      exact memLp_top_const _
    let b := hv.toLp Vortex.vacuumField
    have onto (η : ℂ) : Function.Surjective (sobolevFrequencyNormalModel b η) :=
      (isInvertible_iff_bijective.1
        (isInvertible_sobolevFrequencyNormalModel_of_ae_eq_vacuumField hv.coeFn_toLp η)).2
    -- Move the bounded perturbation to the datum before solving at the vacuum.
    let Z := Vortex.gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (a - b)
    let d := WithLp.toLp 2 (adjoint Z g.fst, Z g.snd)
    have weak (y : H¹ × H¹) :
        ⟪sobolevFrequencyNormalModel b ξ y, g⟫ = ⟪sobolevPairValues y, f - d⟫ := by
      rw [inner_sub_right, ← h, sobolevFrequencyNormalModel_eq_add a b, inner_add_left]
      simp only [d, Z, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
        sobolevPairValues_apply, adjoint_inner_left, adjoint_inner_right, add_sub_cancel_right]
    obtain ⟨z, hz⟩ := (onto (conj ξ)) (S (f - d))
    have hsol : S (sobolevFrequencyNormalModel b (conj ξ) z) = f - d := by
      rw [hz]
      have hs := (S).symm_apply_apply (f - d)
      rwa [LinearIsometryEquiv.withLpProdComm_symm] at hs
    have hg : S (sobolevPairValues z) = g := by
      refine ext_inner_left ℝ fun u ↦ ?_
      obtain ⟨y, rfl⟩ := onto ξ u
      rw [weak, inner_sobolevFrequencyNormalModel_sobolevPairValues, hsol]
    refine ⟨z, hg, ?_⟩
    rw [sobolevFrequencyNormalModel_eq_add a b, map_add, hsol,
      add_comm, ← eq_sub_iff_add_eq, sub_sub_cancel]
    simp only [d, Z, ← hg, LinearIsometryEquiv.withLpProdComm_apply, sobolevPairValues_apply,
      WithLp.toLp_fst, WithLp.toLp_snd]
  · rintro ⟨z, rfl, rfl⟩ y
    exact inner_sobolevFrequencyNormalModel_sobolevPairValues ξ y z

end TauCeti.SeibergWitten
