/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExponentialSum
public import TauCeti.Analysis.PDE.Schrodinger.BoundedPotential

/-!
# Schrödinger operators with quasi-periodic trigonometric potentials

Let `ω : ι → E` be a finite family of basic frequencies in a finite-dimensional real inner product
space, and let `c : (ι → ℤ) →₀ ℂ` be finitely many coefficients with `c₋ₙ` conjugate to `cₙ`. With
the frequencies `θₙ = ∑ⱼ nⱼ ωⱼ`, the *quasi-periodic potential* is the real trigonometric polynomial

`V(x) = ∑ₙ cₙ exp (i ⟪x, θₙ⟫)`.

It is smooth and `|V| ≤ ∑ₙ ‖cₙ‖`. So `-Δ + V` is self-adjoint on the Sobolev space `H²`, the test
functions and the Schwartz functions are cores, and its spectrum lies in `[-∑ₙ ‖cₙ‖, ∞)`.

The definition `TauCeti.quasiPeriodicPotential` takes the real part of the sum, so that it is a real
function for all coefficients. For conjugate symmetric coefficients nothing is lost
(`TauCeti.ofReal_quasiPeriodicPotential`). The bounds and the statements about the operator do not
need the symmetry.

## Main definitions

* `TauCeti.quasiPeriodicPotential ω c`: the potential with basic frequencies `ω` and coefficients
  `c`.

## Main results

* `TauCeti.ofReal_quasiPeriodicPotential`: the potential is the sum `∑ₙ cₙ exp (i ⟪x, θₙ⟫)` when
  the coefficients are conjugate symmetric.
* `TauCeti.abs_quasiPeriodicPotential_le`, `TauCeti.contDiff_quasiPeriodicPotential`,
  `TauCeti.memLp_top_quasiPeriodicPotential`: the potential is bounded and smooth.
* `TauCeti.realSpectrum_schrodingerOperator_quasiPeriodicPotential_subset_Ici`:
  `σ(-Δ + V) ⊆ [-∑ₙ ‖cₙ‖, ∞)`.

The other statements about `-Δ + V` are those for bounded potentials, applied to
`TauCeti.memLp_top_quasiPeriodicPotential ω c volume`:

* `TauCeti.isSelfAdjoint_schrodingerOperator` and
  `TauCeti.mem_domain_schrodingerOperator_iff_memSobolev`: `-Δ + V` is self-adjoint on `H²`.
* `TauCeti.hasCore_schrodingerOperator_testFunction` and
  `TauCeti.hasCore_schrodingerOperator_schwartzMap`: `-Δ + V` is essentially self-adjoint on test
  functions and on Schwartz functions.

## References

* Yu. Karpeshina, L. Parnovski, R. Shterenberg, *Bethe–Sommerfeld conjecture and absolutely
  continuous spectrum of multi-dimensional quasi-periodic Schrödinger operators*, Ann. of Math. 203
  (2026), arXiv:2010.05881, (1.1)–(1.6), for the potential.
* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Theorem 6.4 and Section 7.2, for bounded
  perturbations of `-Δ`.
-/

public section

noncomputable section

namespace TauCeti

open BoundedContinuousFunction Complex Finset MeasureTheory
open scoped ComplexConjugate ENNReal RealInnerProductSpace

section Potential

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **quasi-periodic trigonometric potential** `x ↦ Re (∑ₙ cₙ exp (i ⟪x, ∑ⱼ nⱼ ωⱼ⟫))` with
basic frequencies `ω` and coefficients `c`. It equals the full sum when `c₋ₙ` is the conjugate of
`cₙ` (`TauCeti.ofReal_quasiPeriodicPotential`). -/
def quasiPeriodicPotential (ω : ι → E) (c : (ι → ℤ) →₀ ℂ) (x : E) : ℝ :=
  (Finsupp.linearCombination ℂ (fun n ↦ innerProbChar (Fintype.linearCombination ℤ ω n)) c x).re

theorem quasiPeriodicPotential_apply (ω : ι → E) (c : (ι → ℤ) →₀ ℂ) (x : E) :
    quasiPeriodicPotential ω c x =
      (Finsupp.linearCombination ℂ
        (fun n ↦ innerProbChar (Fintype.linearCombination ℤ ω n)) c x).re :=
  (rfl)

/-- **The potential is the full exponential sum** when the coefficients are conjugate symmetric:
the sum `∑ₙ cₙ exp (i ⟪x, ∑ⱼ nⱼ ωⱼ⟫)` is real. -/
theorem ofReal_quasiPeriodicPotential (ω : ι → E) {c : (ι → ℤ) →₀ ℂ}
    (hc : ∀ n, c (-n) = conj (c n)) (x : E) :
    (quasiPeriodicPotential ω c x : ℂ) =
      ∑ n ∈ c.support, c n * exp (⟪x, ∑ j, n j • ω j⟫ * I) := by
  rw [quasiPeriodicPotential_apply,
    conj_eq_iff_re.1 (conj_linearCombination_innerProbChar (map_neg _) hc x)]
  simp only [linearCombination_innerProbChar_apply, Finsupp.sum, Fintype.linearCombination_apply]

/-- A quasi-periodic potential is bounded by the sum of the norms of its coefficients. -/
theorem abs_quasiPeriodicPotential_le (ω : ι → E) (c : (ι → ℤ) →₀ ℂ) (x : E) :
    |quasiPeriodicPotential ω c x| ≤ ∑ n ∈ c.support, ‖c n‖ := by
  rw [quasiPeriodicPotential_apply]
  exact (abs_re_le_norm _).trans <|
    (norm_coe_le_norm _ x).trans (norm_linearCombination_innerProbChar_le _ c)

/-- **Quasi-periodic potentials are smooth**, and in fact analytic. -/
@[fun_prop]
theorem contDiff_quasiPeriodicPotential (ω : ι → E) (c : (ι → ℤ) →₀ ℂ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (quasiPeriodicPotential ω c) := by
  simp only [funext (quasiPeriodicPotential_apply ω c), ← reCLM_apply]
  exact reCLM.contDiff.fun_comp (contDiff_linearCombination_innerProbChar _ c)

@[fun_prop]
theorem continuous_quasiPeriodicPotential (ω : ι → E) (c : (ι → ℤ) →₀ ℂ) :
    Continuous (quasiPeriodicPotential ω c) :=
  (contDiff_quasiPeriodicPotential ω c (m := 0)).continuous

/-- A quasi-periodic potential is essentially bounded, for every measure. -/
theorem memLp_top_quasiPeriodicPotential [MeasurableSpace E] [OpensMeasurableSpace E]
    (ω : ι → E) (c : (ι → ℤ) →₀ ℂ) (μ : Measure E) :
    MemLp (quasiPeriodicPotential ω c) ∞ μ :=
  memLp_top_of_bound (continuous_quasiPeriodicPotential ω c).aestronglyMeasurable _
    (.of_forall (abs_quasiPeriodicPotential_le ω c))

end Potential

section Operator

variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **The spectrum of `-Δ + V` lies in `[-∑ₙ ‖cₙ‖, ∞)`** for the quasi-periodic potential `V` with
coefficients `c`. -/
theorem realSpectrum_schrodingerOperator_quasiPeriodicPotential_subset_Ici (ω : ι → E)
    (c : (ι → ℤ) →₀ ℂ) :
    LinearPMap.realSpectrum (schrodingerOperator F (quasiPeriodicPotential ω c)) ⊆
      Set.Ici (-∑ n ∈ c.support, ‖c n‖) :=
  have hV := memLp_top_quasiPeriodicPotential ω c volume
  (isSelfAdjoint_schrodingerOperator hV).realSpectrum_subset_Ici
    (mul_norm_sq_le_re_inner_schrodingerOperator
      (.of_forall fun x ↦ (abs_le.1 (abs_quasiPeriodicPotential_le ω c x)).1))

end Operator

end TauCeti
