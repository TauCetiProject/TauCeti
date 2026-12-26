/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Multiplier.CompactOperator.Strict
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Basic
public import TauCeti.Analysis.Normed.Lp.Shift

/-!
# Multipliers of the compact operators on `ℓ²`

Concrete checks of `TauCeti.compactOperatorIdeal.multiplierStarAlgEquiv` and of the strict topology
on the multiplier algebra `B(H)` of the compact operators on a Hilbert space `H`:

1. The projections `Pₙ` onto the span of the first `n + 1` vectors of a countable Hilbert basis
   converge strong-star to `1` (`tendsto_ofCLM_finiteProjection`), hence strictly
   (`tendsto_strict_finiteProjection`).
2. On `ℓ²(ℕ, ℂ)`, the powers `S*ⁿ` of the adjoint of the unilateral shift `S` converge strongly
   to `0` (`tendsto_adjointShift_pow_apply`), but have no strict limit
   (`not_tendsto_strict_adjointShift_pow`): their adjoints `Sⁿ` have no strong limit
   (`not_tendsto_shift_pow_apply`). So strict convergence of a bounded sequence is not implied by
   strong convergence alone.
-/

public section

open Filter Topology TauCeti.DoubleCentralizerStrict TauCeti.compactOperatorIdeal
open TauCeti.ContinuousLinearMapStrongStar (ofCLM)
open scoped MultiplierAlgebra lp

namespace TauCeti.MultiplierCompactOperatorExample

/-! ### 1. Finite-coordinate projections -/

section Projection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Strong-star convergence.** The projections `Pₙ` onto the span of the first `n + 1` vectors of
a Hilbert basis converge strong-star to `1`. -/
theorem tendsto_ofCLM_finiteProjection (b : HilbertBasis ℕ ℂ H) :
    Tendsto (fun n => ofCLM (b.finiteProjection n)) atTop (𝓝 1) := by
  refine ContinuousLinearMapStrongStar.tendsto_iff_forall_tendsto.2 ⟨fun x => ?_, fun x => ?_⟩
  · simpa using b.tendsto_finiteProjection x
  · simpa [ContinuousLinearMap.one_def] using b.tendsto_finiteProjection x

/-- **Strict convergence.** The projections `Pₙ` onto the span of the first `n + 1` vectors of a
Hilbert basis, as multipliers of `K(H)`, converge strictly to `1`. -/
theorem tendsto_strict_finiteProjection (b : HilbertBasis ℕ ℂ H) :
    Tendsto (fun n => ofDoubleCentralizer ((multiplierStarAlgEquiv H).symm (b.finiteProjection n)))
      atTop (𝓝 1) := by
  refine (tendsto_strict_iff_tendsto_ofCLM ⟨1, .of_forall fun n => ?_⟩).2 ?_
  · rw [toDoubleCentralizer_ofDoubleCentralizer]
    exact (StarAlgEquiv.norm_map (multiplierStarAlgEquiv H).symm _).trans_le
      (b.norm_finiteProjection_le n)
  · simpa using tendsto_ofCLM_finiteProjection b

end Projection

/-! ### 2. Powers of the unilateral shift and of its adjoint -/

/-- **No strong limit.** The powers `Sⁿ` of the unilateral shift on `ℓ²(ℕ, ℂ)` have no strong
limit. -/
theorem not_tendsto_shift_pow_apply (T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) :
    ¬ ∀ x, Tendsto (fun n => (lp.rightShift ℂ ℂ 2 ^ n) x) atTop (𝓝 (T x)) := fun h =>
  lp.not_tendsto_rightShift_pow_apply ℂ ℂ 2 (f := lp.single 2 0 1)
    (fun h0 => one_ne_zero (by simpa using congr($h0 0) : (1 : ℂ) = 0)) _ (h _)

/-- **Strong convergence.** The powers `S*ⁿ` of the adjoint of the unilateral shift on `ℓ²(ℕ, ℂ)`
converge strongly to `0`. -/
theorem tendsto_adjointShift_pow_apply (x : ℓ²(ℕ, ℂ)) :
    Tendsto (fun n => (star (lp.rightShift ℂ ℂ 2) ^ n) x) atTop (𝓝 0) := by
  rw [lp.star_rightShift]
  exact lp.tendsto_leftShift_pow_apply ℂ ℂ 2 (by simp) x

/-- **No strict limit.** The powers `S*ⁿ` of the adjoint of the unilateral shift on `ℓ²(ℕ, ℂ)`, as
multipliers of the compact operators, have no strict limit, although they are contractions and
converge strongly to `0`. -/
theorem not_tendsto_strict_adjointShift_pow (m₀ : 𝓜ₛ(ℂ, compactOperatorIdeal ℂ ℓ²(ℕ, ℂ))) :
    ¬ Tendsto (fun n => ofDoubleCentralizer
      ((multiplierStarAlgEquiv ℓ²(ℕ, ℂ)).symm (star (lp.rightShift ℂ ℂ 2) ^ n))) atTop (𝓝 m₀) := by
  intro h
  have hstar := (ContinuousLinearMapStrongStar.tendsto_iff_forall_tendsto.1
    ((continuous_ofCLM_multiplierStarAlgEquiv.tendsto m₀).comp h)).2
  refine not_tendsto_shift_pow_apply _ fun x => (hstar x).congr fun n => ?_
  simp [← ContinuousLinearMap.star_eq_adjoint, star_pow]

end TauCeti.MultiplierCompactOperatorExample
