/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
public import TauCeti.Analysis.HeisenbergModel.ThetaFunctional

/-!
# Theta values at finite points bound the norm

Let `𝒮(V)` be the space of data `W.spaceOfData s` of signs `s` on `n`, with Heisenberg operators
`ϱ` and finite vectors `finVec z = (0, α z)`, `z ∈ 𝔸_fⁿ`. Let `V` be a hermitian space with an
adelic frame of signs `s` and rational vectors `Λ_V = x⁻¹ Eⁿ`. A vector `f` is read through its
values `θ(ϱ(y) f)` under a bounded form `θ` invariant under `Λ_V`, typically a theta functional.

The values at the finite points control all values: if `|θ(ϱ(finVec z) f)| ≤ M` for every
`z ∈ 𝔸_fⁿ`, then `|θ(ϱ(y) f)| ≤ M` for every adelic vector `y`. Indeed the set of `y` where the
bound holds is closed, and it contains every `y = (x_∞⁻¹ γ, b)`, `γ ∈ Eⁿ`: we have
`y = (0, b − x_f⁻¹ γ) + x⁻¹ γ`, and translating by the rational vector `x⁻¹ γ` multiplies the value
by the datum `β(·, x⁻¹ γ)`
(`TauCeti.ReproducingModel.IsLatticeInvariant.apply_heisenbergRep_add`), which has modulus one
(`TauCeti.HeisenbergDatum.norm_apply`). These `y` are dense since the infinite parts `x_∞⁻¹ γ` are
dense in `E_∞ⁿ` (`TauCeti.FramedHermitianSpace.denseRange_fst_rationalVectors`).

For a theta functional `θ` and a right-invariant probability measure on `𝔸ⁿ / Λ_V`, the inner
product `⟨f, f⟩` is the mean of `|θ(ϱ(y) f)|²` (the case `f' = f` of
`TauCeti.ReproducingModel.IsThetaFunctional.innerSL_eq_integral`), so `|⟨f, f⟩| ≤ M²`. The
companion statement, that every automorphism of `ℂ` has the same absolute values as some
automorphism of `ℂ` over `K` when `K` has only one infinite place, is
`RingEquiv.exists_algEquiv_complex_norm_eq`.

## Main results

* `TauCeti.WeilData.norm_apply_dataHeisenbergRep_le_of_forall_finVec`: a bound at the finite points
  is a bound at every adelic vector.
* `TauCeti.WeilData.norm_innerSL_self_le_of_forall_finVec`: a bound `M` at the finite points gives
  `|⟨f, f⟩| ≤ M²`.
* `TauCeti.WeilData.eq_zero_of_apply_dataHeisenbergRep_finVec_eq_zero`: a vector whose theta values
  at the finite points vanish is zero.
* `TauCeti.WeilData.exists_apply_dataHeisenbergRep_finVec_dataVacuum_ne_zero`: some theta value of
  the vacuum at a finite point is nonzero.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/New/Derivatives/Vacuum/IntegralVacuum.lean`, declarations
`New.Parameters.norm_dataInner_self_le` and `New.Parameters.exists_intVacuum_ne_zero`. There the
space is standard and the vector is read through a fixed theta functional; here the frame is any
adelic frame and the theta functional is a parameter. The proofs were written independently.
-/

public section

noncomputable section

open NumberField MeasureTheory
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : FramedHermitianSpace E s)

/-- **A bound at the finite points bounds every theta value**: for a bounded form `θ` invariant
under the rational vectors `Λ_V`, if `|θ(ϱ(finVec z) f)| ≤ M` for every `z ∈ 𝔸_fⁿ`, then
`|θ(ϱ(y) f)| ≤ M` for every adelic vector `y`. -/
theorem norm_apply_dataHeisenbergRep_le_of_forall_finVec {θ : W.spaceOfData s →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant V.rationalVectors θ) {f : W.spaceOfData s}
    {M : ℝ} (hM : ∀ z, ‖θ (W.dataHeisenbergRep s (W.finVec z) f)‖ ≤ M)
    (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    ‖θ (W.dataHeisenbergRep s y f)‖ ≤ M := by
  rw [dataHeisenbergRep_eq] at hM ⊢
  obtain ⟨a, b⟩ := y
  -- The bound holds at `(x_∞⁻¹ γ, b) = finVec(α⁻¹ (b - x_f⁻¹ γ)) + x⁻¹ γ`.
  refine V.denseRange_fst_rationalVectors.induction_on a
    (isClosed_le (by fun_prop) continuous_const) fun γ ↦ ?_
  have hy : (((V.rationalVectors γ).1, b) : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) =
      W.finVec (W.finCoord.symm (b - (V.rationalVectors γ).2)) + V.rationalVectors γ :=
    Prod.ext (by simp [finVec_eq_coordEquiv]) (by simp [finVec_eq_coordEquiv])
  rw [hy, hθ.apply_heisenbergRep_add, norm_mul, HeisenbergDatum.norm_apply, one_mul]
  exact hM _

variable {V}
variable {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)}
  {θ : W.spaceOfData s →L[ℂ] ℂ}

/-- **The vacuum has a nonzero theta value at a finite point**: for a theta functional `θ` of
`Λ_V`, some `z ∈ 𝔸_fⁿ` has `θ(ϱ(finVec z) vac) ≠ 0`. -/
theorem exists_apply_dataHeisenbergRep_finVec_dataVacuum_ne_zero
    (hθ : ReproducingModel.IsThetaFunctional V.rationalVectors ν θ) :
    ∃ z, θ (W.dataHeisenbergRep s (W.finVec z) (W.dataVacuum s)) ≠ 0 := by
  by_contra! h
  have h0 := W.norm_apply_dataHeisenbergRep_le_of_forall_finVec V hθ.isLatticeInvariant
    (M := 0) fun z ↦ by rw [h z, norm_zero]
  rw [dataHeisenbergRep_eq, dataVacuum_eq] at h0
  have h1 := hθ.integral_norm_sq_eq_one
  simp_rw [norm_le_zero_iff.1 (h0 _), norm_zero, zero_pow two_ne_zero, integral_zero] at h1
  exact zero_ne_one h1

variable [MeasurableAdd (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)]
  [ν.IsAddRightInvariant]

/-- **The norm is bounded by the theta values at the finite points**: for a theta functional `θ`
of `Λ_V` and a right-invariant probability measure on `𝔸ⁿ / Λ_V`, if `|θ(ϱ(finVec z) f)| ≤ M` for
every `z ∈ 𝔸_fⁿ`, then `|⟨f, f⟩| ≤ M²`. -/
theorem norm_innerSL_self_le_of_forall_finVec [IsProbabilityMeasure ν]
    (hθ : ReproducingModel.IsThetaFunctional V.rationalVectors ν θ) {f : W.spaceOfData s}
    {M : ℝ} (hM : ∀ z, ‖θ (W.dataHeisenbergRep s (W.finVec z) f)‖ ≤ M) :
    ‖ReproducingModel.innerSL f f‖ ≤ M ^ 2 := by
  have h := W.norm_apply_dataHeisenbergRep_le_of_forall_finVec V hθ.isLatticeInvariant hM
  rw [dataHeisenbergRep_eq] at h
  rw [hθ.innerSL_eq_integral, ← mul_one (M ^ 2), ← probReal_univ (μ := ν)]
  refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun q ↦ ?_)
  rw [norm_mul, Complex.norm_conj, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (h _) 2

/-- **Theta values at the finite points determine a vector**: for a theta functional `θ` of
`Λ_V`, if `θ(ϱ(finVec z) f) = 0` for every `z ∈ 𝔸_fⁿ`, then `f = 0`. -/
theorem eq_zero_of_apply_dataHeisenbergRep_finVec_eq_zero [IsFiniteMeasure ν]
    (hθ : ReproducingModel.IsThetaFunctional V.rationalVectors ν θ) {f : W.spaceOfData s}
    (hf : ∀ z, θ (W.dataHeisenbergRep s (W.finVec z) f) = 0) : f = 0 := by
  have h := W.norm_apply_dataHeisenbergRep_le_of_forall_finVec V hθ.isLatticeInvariant
    (M := 0) fun z ↦ by rw [hf z, norm_zero]
  rw [dataHeisenbergRep_eq] at h
  refine hθ.injective_apply_heisenbergRep (funext fun y ↦ ?_)
  simpa using h y

end TauCeti.WeilData
