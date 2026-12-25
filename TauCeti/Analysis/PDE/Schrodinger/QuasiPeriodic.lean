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

`V(x) = ∑ₙ cₙ exp (i ⟪θₙ, x⟫)`.

It is smooth and `|V| ≤ ∑ₙ ‖cₙ‖`. So `-Δ + V` is self-adjoint on the Sobolev space `H²`, the test
functions and the Schwartz functions are cores, and its spectrum lies in `[-∑ₙ ‖cₙ‖, ∞)`.

The definition `TauCeti.quasiPeriodicPotential` takes the real part of the sum, so that it is a real
function for all coefficients. For conjugate symmetric coefficients nothing is lost
(`TauCeti.ofReal_quasiPeriodicPotential`). The bounds and the statements about the operator do not
need the symmetry.

## Main definitions

* `TauCeti.quasiPeriodicFrequency ω`: the additive map `n ↦ ∑ⱼ nⱼ ωⱼ`.
* `TauCeti.quasiPeriodicPotential ω c`: the potential with basic frequencies `ω` and coefficients
  `c`.

## Main results

* `TauCeti.ofReal_quasiPeriodicPotential`: the potential is the sum `∑ₙ cₙ exp (i ⟪θₙ, x⟫)` when
  the coefficients are conjugate symmetric.
* `TauCeti.abs_quasiPeriodicPotential_le`, `TauCeti.contDiff_quasiPeriodicPotential`,
  `TauCeti.memLp_top_quasiPeriodicPotential`: the potential is bounded and smooth.
* `TauCeti.isSelfAdjoint_schrodingerOperator_quasiPeriodicPotential`,
  `TauCeti.mem_domain_schrodingerOperator_quasiPeriodicPotential_iff`: `-Δ + V` is self-adjoint on
  `H²`.
* `TauCeti.hasCore_schrodingerOperator_quasiPeriodicPotential_testFunction`,
  `TauCeti.hasCore_schrodingerOperator_quasiPeriodicPotential_schwartzMap`: `-Δ + V` is essentially
  self-adjoint on test functions and on Schwartz functions.
* `TauCeti.realSpectrum_schrodingerOperator_quasiPeriodicPotential_subset_Ici`:
  `σ(-Δ + V) ⊆ [-∑ₙ ‖cₙ‖, ∞)`.
-/

public section

noncomputable section

namespace TauCeti

open Complex Finset MeasureTheory TemperedDistribution TopologicalSpace
open scoped ComplexConjugate Distributions ENNReal RealInnerProductSpace SchwartzMap

section Potential

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The frequency `θₙ = ∑ⱼ nⱼ ωⱼ` of the index `n`, for basic frequencies `ω`. -/
def quasiPeriodicFrequency (ω : ι → E) : (ι → ℤ) →+ E where
  toFun n := ∑ j, n j • ω j
  map_zero' := by simp
  map_add' n m := by simp [add_smul, sum_add_distrib]

@[simp]
theorem quasiPeriodicFrequency_apply (ω : ι → E) (n : ι → ℤ) :
    quasiPeriodicFrequency ω n = ∑ j, n j • ω j :=
  (rfl)

variable [InnerProductSpace ℝ E]

/-- The **quasi-periodic trigonometric potential** `x ↦ ∑ₙ cₙ exp (i ⟪∑ⱼ nⱼ ωⱼ, x⟫)` with basic
frequencies `ω` and coefficients `c`. The real part makes it a real function for all `c`; the sum is
real when `c₋ₙ` is the conjugate of `cₙ` (`TauCeti.ofReal_quasiPeriodicPotential`). -/
def quasiPeriodicPotential (ω : ι → E) (c : (ι → ℤ) →₀ ℂ) (x : E) : ℝ :=
  (exponentialSum (quasiPeriodicFrequency ω) c x).re

theorem quasiPeriodicPotential_apply (ω : ι → E) (c : (ι → ℤ) →₀ ℂ) (x : E) :
    quasiPeriodicPotential ω c x = (exponentialSum (quasiPeriodicFrequency ω) c x).re :=
  (rfl)

/-- **The potential is the full exponential sum** when the coefficients are conjugate symmetric:
the sum `∑ₙ cₙ exp (i ⟪∑ⱼ nⱼ ωⱼ, x⟫)` is real. -/
theorem ofReal_quasiPeriodicPotential (ω : ι → E) {c : (ι → ℤ) →₀ ℂ}
    (hc : ∀ n, c (-n) = conj (c n)) (x : E) :
    (quasiPeriodicPotential ω c x : ℂ) = exponentialSum (quasiPeriodicFrequency ω) c x :=
  conj_eq_iff_re.1 (conj_exponentialSum (map_neg _) hc x)

/-- A quasi-periodic potential is bounded by the sum of the norms of its coefficients. -/
theorem abs_quasiPeriodicPotential_le (ω : ι → E) (c : (ι → ℤ) →₀ ℂ) (x : E) :
    |quasiPeriodicPotential ω c x| ≤ ∑ n ∈ c.support, ‖c n‖ :=
  (abs_re_le_norm _).trans (norm_exponentialSum_le _ c x)

/-- **Quasi-periodic potentials are smooth**, and in fact analytic. -/
@[fun_prop]
theorem contDiff_quasiPeriodicPotential (ω : ι → E) (c : (ι → ℤ) →₀ ℂ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (quasiPeriodicPotential ω c) :=
  reCLM.contDiff.comp (contDiff_exponentialSum _ c)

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

/-- **`-Δ + V` is self-adjoint** for a quasi-periodic potential `V`. -/
theorem isSelfAdjoint_schrodingerOperator_quasiPeriodicPotential (ω : ι → E)
    (c : (ι → ℤ) →₀ ℂ) :
    IsSelfAdjoint (schrodingerOperator F (quasiPeriodicPotential ω c)) :=
  isSelfAdjoint_schrodingerOperator (memLp_top_quasiPeriodicPotential ω c volume)

/-- The domain of `-Δ + V` is the Sobolev space `H²` for a quasi-periodic potential `V`. -/
theorem mem_domain_schrodingerOperator_quasiPeriodicPotential_iff (ω : ι → E)
    (c : (ι → ℤ) →₀ ℂ) {u : Lp F 2 (volume : Measure E)} :
    u ∈ (schrodingerOperator F (quasiPeriodicPotential ω c)).domain ↔
      MemSobolev 2 2 (u : 𝓢'(E, F)) :=
  mem_domain_schrodingerOperator_iff_memSobolev (memLp_top_quasiPeriodicPotential ω c volume)

/-- **Test functions form a core for `-Δ + V`** for a quasi-periodic potential `V`. -/
theorem hasCore_schrodingerOperator_quasiPeriodicPotential_testFunction (ω : ι → E)
    (c : (ι → ℤ) →₀ ℂ) :
    (schrodingerOperator F (quasiPeriodicPotential ω c)).HasCore
      (LinearMap.range (TestFunction.ambientToLp ℂ 2 (volume : Measure E) :
        𝓓((⊤ : Opens E), F) →L[ℂ] Lp F 2 (volume : Measure E)).toLinearMap) :=
  hasCore_schrodingerOperator_testFunction (memLp_top_quasiPeriodicPotential ω c volume)

/-- **Schwartz functions form a core for `-Δ + V`** for a quasi-periodic potential `V`. -/
theorem hasCore_schrodingerOperator_quasiPeriodicPotential_schwartzMap (ω : ι → E)
    (c : (ι → ℤ) →₀ ℂ) :
    (schrodingerOperator F (quasiPeriodicPotential ω c)).HasCore
      (LinearMap.range (SchwartzMap.toLpCLM ℂ F 2 (volume : Measure E)).toLinearMap) :=
  hasCore_schrodingerOperator_schwartzMap (memLp_top_quasiPeriodicPotential ω c volume)

/-- **The spectrum of `-Δ + V` lies in `[-∑ₙ ‖cₙ‖, ∞)`** for the quasi-periodic potential `V` with
coefficients `c`. -/
theorem realSpectrum_schrodingerOperator_quasiPeriodicPotential_subset_Ici (ω : ι → E)
    (c : (ι → ℤ) →₀ ℂ) :
    LinearPMap.realSpectrum (schrodingerOperator F (quasiPeriodicPotential ω c)) ⊆
      Set.Ici (-∑ n ∈ c.support, ‖c n‖) :=
  (isSelfAdjoint_schrodingerOperator_quasiPeriodicPotential ω c).realSpectrum_subset_Ici
    (mul_norm_sq_le_re_inner_schrodingerOperator
      (.of_forall fun x ↦ (abs_le.1 (abs_quasiPeriodicPotential_le ω c x)).1))

end Operator

end TauCeti
