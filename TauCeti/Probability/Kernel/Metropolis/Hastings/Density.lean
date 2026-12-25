/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Metropolis.Hastings
public import TauCeti.Statistics.Bayes.MetropolisHastings

/-!
# The Metropolis–Hastings acceptance ratio for densities

Let `p : X → ℝ≥0∞` be the density of a target measure and `q x y` the density of the proposal
from `x` at `y`, both against one reference measure `lam`. The Metropolis–Hastings acceptance
probability of a move from `x` to `y` is

  `TauCeti.metropolisHastingsAcceptance p q x y = min 1 (p y * q y x / (p x * q x y))`,

computed in `ℝ≥0∞` with its conventions `0 / 0 = 0` and `c / 0 = ∞` for `c ≠ 0`. Whenever
`p x * q x y` is finite, the accepted flux `p x * q x y` times the acceptance is
`min (p x * q x y) (p y * q y x)`, which is symmetric in `x` and `y`. With Tonelli's theorem this
gives detailed balance: if the proposal kernel is `Q x = lam.withDensity (q x)` for an s-finite
`lam`, then the Metropolis–Hastings kernel `Q.metropolisHastings (metropolisHastingsAcceptance p q)`
is reversible with respect to `lam.withDensity p`. The target density `p` need not be normalized,
and the acceptance does not change when `p` is multiplied by a positive finite constant.

On a finite state space with the counting measure, positive weights and a substochastic proposal
matrix, this kernel is the finite Metropolis–Hastings kernel `TauCeti.metropolisHastingsKernel`:
the two acceptance functions differ only where no mass is proposed.

## Main definitions

* `TauCeti.metropolisHastingsAcceptance p q x y`: the acceptance probability of a move from `x`
  to `y`.

## Main statements

* `TauCeti.mul_mul_metropolisHastingsAcceptance_eq_min`: the accepted flux is
  `min (p x * q x y) (p y * q y x)`.
* `ProbabilityTheory.Kernel.isReversible_metropolisHastings_metropolisHastingsAcceptance`:
  reversibility of the Metropolis–Hastings kernel with respect to `lam.withDensity p`.
* `TauCeti.metropolisHastings_metropolisHastingsAcceptance_eq_metropolisHastingsKernel`: the
  comparison with the finite Metropolis–Hastings kernel.

## References

* L. Tierney, *A note on Metropolis-Hastings kernels for general state spaces*,
  Ann. Appl. Probab. 8 (1998), §2, special case 1.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {X : Type*}

/-- The **Metropolis–Hastings acceptance probability** `min 1 (p y * q y x / (p x * q x y))` of a
move from `x` to `y`, for a target density `p` and proposal densities `q x` against a common
reference measure. It is computed in `ℝ≥0∞`: it is `0` when `p x * q x y = 0 = p y * q y x`, and
`1` when `p x * q x y = 0 ≠ p y * q y x`. -/
noncomputable def metropolisHastingsAcceptance (p : X → ℝ≥0∞) (q : X → X → ℝ≥0∞) (x y : X) :
    ℝ≥0∞ :=
  min 1 (p y * q y x / (p x * q x y))

theorem metropolisHastingsAcceptance_def (p : X → ℝ≥0∞) (q : X → X → ℝ≥0∞) (x y : X) :
    metropolisHastingsAcceptance p q x y = min 1 (p y * q y x / (p x * q x y)) := (rfl)

/-- The acceptance probability is at most `1`. -/
theorem metropolisHastingsAcceptance_le_one (p : X → ℝ≥0∞) (q : X → X → ℝ≥0∞) (x y : X) :
    metropolisHastingsAcceptance p q x y ≤ 1 :=
  min_le_left _ _

/-- The accepted flux `p x * q x y` times the acceptance probability is
`min (p x * q x y) (p y * q y x)`, provided `p x * q x y` is finite. -/
theorem mul_mul_metropolisHastingsAcceptance_eq_min {p : X → ℝ≥0∞} {q : X → X → ℝ≥0∞} {x y : X}
    (h : p x * q x y ≠ ∞) :
    p x * q x y * metropolisHastingsAcceptance p q x y = min (p x * q x y) (p y * q y x) := by
  rcases eq_or_ne (p x * q x y) 0 with h0 | h0
  · simp [h0]
  · rw [metropolisHastingsAcceptance_def, mul_min, mul_one, ENNReal.mul_div_cancel h0 h]

/-- The acceptance probability does not change when the target density is multiplied by a
positive finite constant: no normalization of `p` is needed. -/
@[simp]
theorem metropolisHastingsAcceptance_smul {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞)
    (p : X → ℝ≥0∞) (q : X → X → ℝ≥0∞) :
    metropolisHastingsAcceptance (c • p) q = metropolisHastingsAcceptance p q := by
  ext x y
  simp only [metropolisHastingsAcceptance_def, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ENNReal.mul_div_mul_left _ _ hc hc']

/-- For a symmetric proposal density, with `q x y` positive and finite, the acceptance probability
is `min 1 (p y / p x)`. -/
theorem metropolisHastingsAcceptance_of_eq {p : X → ℝ≥0∞} {q : X → X → ℝ≥0∞} {x y : X}
    (hq : q y x = q x y) (hq₀ : q x y ≠ 0) (hq_top : q x y ≠ ∞) :
    metropolisHastingsAcceptance p q x y = min 1 (p y / p x) := by
  rw [metropolisHastingsAcceptance_def, hq, ENNReal.mul_div_mul_right _ _ hq₀ hq_top]

variable [MeasurableSpace X]

/-- For a measurable target density and jointly measurable proposal densities, the acceptance
probability is jointly measurable. -/
@[fun_prop]
theorem measurable_metropolisHastingsAcceptance {p : X → ℝ≥0∞} {q : X → X → ℝ≥0∞}
    (hp : Measurable p) (hq : Measurable (Function.uncurry q)) :
    Measurable (Function.uncurry (metropolisHastingsAcceptance p q)) := by
  have hq' : Measurable fun z : X × X ↦ q z.2 z.1 := hq.comp measurable_swap
  simp only [Function.uncurry_def, metropolisHastingsAcceptance_def]
  exact measurable_const.min
    (((hp.comp measurable_snd).mul hq').div ((hp.comp measurable_fst).mul hq))

end TauCeti

namespace ProbabilityTheory.Kernel

open TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- The flow of the accepted part of the Metropolis–Hastings kernel from `A` to `B`, against
`lam.withDensity p`, is the double integral of `min (p x * q x y) (p y * q y x)` over `A × B`. -/
private theorem setLIntegral_withDensity_metropolisHastingsAcceptance {lam : Measure X}
    {p : X → ℝ≥0∞} {q : X → X → ℝ≥0∞} {Q : Kernel X X} [IsSFiniteKernel Q]
    (hQ : ∀ x, Q x = lam.withDensity (q x)) (hp : Measurable p)
    (hq : Measurable (Function.uncurry q)) (hpq : ∀ x y, p x * q x y ≠ ∞) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x in A, Q.withDensity (metropolisHastingsAcceptance p q) x B ∂lam.withDensity p =
      ∫⁻ x in A, ∫⁻ y in B, min (p x * q x y) (p y * q y x) ∂lam ∂lam := by
  have ha := measurable_metropolisHastingsAcceptance hp hq
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hp
    ((Q.withDensity _).measurable_coe hB) hA]
  refine setLIntegral_congr_fun hA fun x _ ↦ ?_
  rw [Pi.mul_apply, Kernel.withDensity_apply' _ ha, hQ,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hq.of_uncurry_left ha.of_uncurry_left hB,
    ← lintegral_const_mul _ (hq.of_uncurry_left.mul ha.of_uncurry_left)]
  refine lintegral_congr fun y ↦ ?_
  rw [Pi.mul_apply, ← mul_assoc, mul_mul_metropolisHastingsAcceptance_eq_min (hpq x y)]

/-- **Detailed balance of the Metropolis–Hastings kernel for densities.** Let `lam` be an s-finite
measure, `p` a measurable target density and `q` jointly measurable proposal densities with
`p x * q x y` finite for all `x`, `y` (for instance, `p` and `q` with finite values), and let `Q`
be an s-finite kernel with `Q x = lam.withDensity (q x)`. Then the Metropolis–Hastings kernel of
`Q` with the acceptance probability `metropolisHastingsAcceptance p q` is reversible with respect
to `lam.withDensity p`. The density `p` need not be normalized. -/
theorem isReversible_metropolisHastings_metropolisHastingsAcceptance {lam : Measure X}
    [SFinite lam] {p : X → ℝ≥0∞} {q : X → X → ℝ≥0∞} {Q : Kernel X X} [IsSFiniteKernel Q]
    (hQ : ∀ x, Q x = lam.withDensity (q x)) (hp : Measurable p)
    (hq : Measurable (Function.uncurry q)) (hpq : ∀ x y, p x * q x y ≠ ∞) :
    (Q.metropolisHastings (metropolisHastingsAcceptance p q)).IsReversible
      (lam.withDensity p) := by
  have hq' : Measurable fun z : X × X ↦ q z.2 z.1 := hq.comp measurable_swap
  rw [isReversible_metropolisHastings_iff]
  intro A B hA hB
  rw [setLIntegral_withDensity_metropolisHastingsAcceptance hQ hp hq hpq hA hB,
    setLIntegral_withDensity_metropolisHastingsAcceptance hQ hp hq hpq hB hA,
    lintegral_lintegral_swap]
  · -- After Tonelli's theorem the two sides differ by the order of the arguments of `min`.
    simp only [min_comm]
  · exact (((hp.comp measurable_fst).mul hq).min ((hp.comp measurable_snd).mul hq')).aemeasurable

end ProbabilityTheory.Kernel

namespace TauCeti

/-! ### Finite state spaces -/

variable {ι : Type*}

/-- On a finite state space, for positive weights `π` and a nonnegative proposal matrix `q`, the
accepted flux of the acceptance probability for the densities `ofReal ∘ π` and `ofReal ∘ q`
against the counting measure is the accepted flux of the finite Metropolis acceptance
`TauCeti.metropolisAcceptance π q`. The two acceptances differ only where `q x y = 0`. -/
private theorem ofReal_mul_metropolisHastingsAcceptance {π : ι → ℝ} {q : Matrix ι ι ℝ}
    (hπ : ∀ x, 0 < π x) (hq : ∀ x y, 0 ≤ q x y) (x y : ι) :
    ENNReal.ofReal (q x y) * metropolisHastingsAcceptance (fun x ↦ ENNReal.ofReal (π x))
        (fun x y ↦ ENNReal.ofReal (q x y)) x y =
      ENNReal.ofReal (q x y * metropolisAcceptance π q x y) := by
  rcases (hq x y).eq_or_lt with h0 | hpos
  · simp [← h0]
  have hπq : 0 < π x * q x y := mul_pos (hπ x) hpos
  rw [metropolisAcceptance_of_mul_ne_zero hπq.ne', ENNReal.ofReal_mul (hq x y),
    metropolisHastingsAcceptance_def, ENNReal.ofReal_min, ENNReal.ofReal_one,
    ENNReal.ofReal_div_of_pos hπq, ENNReal.ofReal_mul (hπ y).le, ENNReal.ofReal_mul (hπ x).le]

variable [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- **The finite Metropolis–Hastings kernel.** On a finite state space, let `π` be positive weights
and `q` a nonnegative proposal matrix whose rows sum to at most `1`, and let `Q` be a kernel with
`Q x = count.withDensity (fun y ↦ ofReal (q x y))`. Then the Metropolis–Hastings kernel of `Q`
with the acceptance `metropolisHastingsAcceptance` of the densities `ofReal ∘ π` and `ofReal ∘ q`
is the finite Metropolis–Hastings kernel `TauCeti.metropolisHastingsKernel π q`. -/
theorem metropolisHastings_metropolisHastingsAcceptance_eq_metropolisHastingsKernel
    {π : ι → ℝ} {q : Matrix ι ι ℝ} {Q : Kernel ι ι} [IsSFiniteKernel Q]
    (hQ : ∀ x, Q x = Measure.count.withDensity fun y ↦ ENNReal.ofReal (q x y))
    (hπ : ∀ x, 0 < π x) (hq : ∀ x y, 0 ≤ q x y) (hq₁ : ∀ x, ∑ y, q x y ≤ 1) :
    Q.metropolisHastings (metropolisHastingsAcceptance (fun x ↦ ENNReal.ofReal (π x))
        (fun x y ↦ ENNReal.ofReal (q x y))) =
      metropolisHastingsKernel π q := by
  set a := metropolisHastingsAcceptance (fun x ↦ ENNReal.ofReal (π x))
    (fun x y ↦ ENNReal.ofReal (q x y))
  -- The accepted part puts the mass `ofReal (q x y * metropolisAcceptance π q x y)` at `y`.
  have hacc (x : ι) : Q.withDensity a x =
      Measure.count.withDensity fun y ↦ ENNReal.ofReal (q x y * metropolisAcceptance π q x y) := by
    rw [Kernel.withDensity_apply _ (measurable_of_countable _), hQ,
      ← withDensity_mul _ (measurable_of_countable _) (measurable_of_countable _)]
    congr 1
    funext y
    exact ofReal_mul_metropolisHastingsAcceptance hπ hq x y
  have hA (x z : ι) : 0 ≤ q x z * metropolisAcceptance π q x z :=
    mul_nonneg (hq x z) (metropolisAcceptance_nonneg (hπ x).le (hπ z).le (hq x z) (hq z x))
  -- The accepted mass is at most `1`, so the rejection probability is the same in `ℝ` and `ℝ≥0∞`.
  have hS (x : ι) : ∑ z, q x z * metropolisAcceptance π q x z ≤ 1 :=
    (Finset.sum_le_sum fun z _ ↦
      mul_le_of_le_one_right (hq x z) (metropolisAcceptance_le_one π q x z)).trans (hq₁ x)
  ext1 x
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Kernel.metropolisHastings_apply, acceptRejectKernel_apply_singleton, hacc]
  simp only [add_apply, smul_apply, withDensity_apply _ (measurableSet_singleton _),
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
    lintegral_singleton, Measure.count_singleton, mul_one, smul_eq_mul,
    tsum_fintype, acceptRejectMatrix_apply]
  rcases eq_or_ne x y with rfl | hxy
  · simp only [Measure.dirac_apply_of_mem (mem_singleton x), mul_one, ↓reduceIte]
    rw [ENNReal.ofReal_add (hA x x) (sub_nonneg.mpr (hS x)),
      ENNReal.ofReal_sub _ (Finset.sum_nonneg fun z _ ↦ hA x z), ENNReal.ofReal_one,
      ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hA x z]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton y), hxy]

end TauCeti
