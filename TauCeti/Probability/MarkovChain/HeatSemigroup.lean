/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.DirichletForm
public import TauCeti.LinearAlgebra.Matrix.DetailedBalance
public import TauCeti.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Matrix.Exponential.DetailedBalance
import TauCeti.Analysis.Matrix.Exponential.Metzler
import TauCeti.Analysis.Matrix.Exponential.Uniformization
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Moments.Variance

/-!
# The heat semigroup of a finite Markov chain

For a kernel `κ` on a finite state space with real transition matrix `P`, the heat semigroup is
the family of matrices `H_t = exp (t (P - 1))`, `t ∈ ℝ`. For a Markov kernel and `t ≥ 0` it is the
transition matrix at time `t` of the continuous-time chain that jumps at the times of a Poisson
process of rate `1` and moves by `κ` at each jump, and `H_t f` is the expected value of `f` at
time `t`. The generator
`P - 1` is Metzler for every kernel, and a Q-matrix for a Markov kernel.

Since `H_t = e^(-t) exp (t P)`, the entries of `H_t` are nonnegative for `t ≥ 0`, and since
`(P - 1) 1 = 0`, the rows of `H_t` sum to `1` for a Markov kernel. An invariant mass
vector of `P` is invariant under `H_t`, and detailed balance passes from `P` to `H_t`, so that
`H_t` is self-adjoint for the weighted pairing `⟨f, g⟩_π = Σ_x f x g x π {x}` of a reversible
measure.

The function `t ↦ H_t f` solves the backward equation `d/dt H_t f = (P - 1) H_t f`. For a Markov
kernel with a finite invariant measure `π`, this and `E(g) = ⟨g, g⟩_π - ⟨g, P g⟩_π` give
`d/dt ‖H_t f‖₂² = -2 E(H_t f)`, where `‖g‖₂² = Σ_x π {x} g x ^ 2` and `E` is the Dirichlet form.
The `L²(π)` norm of `H_t f` therefore does not increase with `t`. These are the inputs of the
semigroup proof of Gross's equivalence between the logarithmic Sobolev inequality and
hypercontractivity of `H_t`.

For the chain that redraws from a probability `π` at every step, `P` is the idempotent matrix
`Π` all of whose rows are `π`, and `H_t = e^(-t) 1 + (1 - e^(-t)) Π`. On a single state the heat
semigroup of a Markov kernel is the identity.

## Main declarations

* `ProbabilityTheory.Kernel.heatSemigroup`: the matrix `H_t = exp (t (P - 1))`.
* `ProbabilityTheory.Kernel.heatSemigroup_add`: the semigroup law `H_(s+t) = H_s H_t`.
* `ProbabilityTheory.Kernel.heatSemigroup_eq_smul_exp`: `H_t = e^(-t) exp (t P)`.
* `ProbabilityTheory.Kernel.heatSemigroup_apply_nonneg`,
  `ProbabilityTheory.Kernel.heatSemigroup_mem_rowStochastic`: for `t ≥ 0`, `H_t` has nonnegative
  entries, and it is row-stochastic for a Markov kernel.
* `ProbabilityTheory.Kernel.heatSemigroup_apply_self_pos`,
  `ProbabilityTheory.Kernel.heatSemigroup_mulVec_pos`: for `t ≥ 0`, the diagonal entries of `H_t`
  are positive, and `H_t f` is positive wherever a nonnegative `f` is.
* `ProbabilityTheory.Kernel.abs_heatSemigroup_mulVec_le`: `|H_t f| ≤ H_t |f|` for `t ≥ 0`.
* `ProbabilityTheory.Kernel.Invariant.vecMul_heatSemigroup`: an invariant finite measure is
  invariant under `H_t`.
* `ProbabilityTheory.Kernel.IsReversible.sum_heatSemigroup_mulVec_mul`: for a reversible
  measure, `⟨H_t f, g⟩_π = ⟨f, H_t g⟩_π`.
* `ProbabilityTheory.Kernel.IsReversible.sum_abs_heatSemigroup_sub_sq_le`: for a reversible
  measure, the squared `ℓ¹` distance from a row of `H_t` to `π` is at most the total mass of `π`
  times the chi-squared distance.
* `ProbabilityTheory.Kernel.hasDerivAt_heatSemigroup_mulVec`: the backward equation.
* `ProbabilityTheory.Kernel.Invariant.hasDerivAt_sum_measureReal_mul_heatSemigroup_mulVec_sq`:
  `d/dt ‖H_t f‖₂² = -2 E(H_t f)`.
* `ProbabilityTheory.Kernel.Invariant.sum_measureReal_mul_heatSemigroup_mulVec_sq_le`:
  `‖H_t f‖₂ ≤ ‖f‖₂` for `t ≥ 0`.
* `ProbabilityTheory.Kernel.Invariant.variance_heatSemigroup_mulVec_le`:
  `Var_π (H_t f) ≤ e ^ (-2 γ t) Var_π f` for `t ≥ 0`, where `γ` is the spectral gap.
* `ProbabilityTheory.Kernel.IsReversible.sum_measureReal_mul_heatSemigroup_div_sub_one_sq_eq`: for
  a reversible measure, the chi-squared distance from a row of `H_t` to `π` as a variance.
* `ProbabilityTheory.Kernel.heatSemigroup_const`: the heat semigroup of the redrawing chain.
* `ProbabilityTheory.Kernel.sum_abs_heatSemigroup_const_sub_div_two`: the redrawing chain started
  at `x` is at total variation distance `e^(-t) (1 - π {x})` from `π`.

## References

* D. Aldous and J. A. Fill, *Reversible Markov chains and random walks on graphs*, Chapter 8,
  Section 4, for the continuous-time chain `exp (t (P - 1))` in the logarithmic Sobolev theory.
* P. Diaconis and L. Saloff-Coste, *Logarithmic Sobolev inequalities for finite Markov chains*,
  Annals of Applied Probability 6 (1996), 695–750.
-/

public section

noncomputable section

open MeasureTheory Matrix NormedSpace
open scoped Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]

/-- The heat semigroup `H_t = exp (t (P - 1))` of a kernel on a finite state space, where `P` is
the real transition matrix `κ.transitionMatrix`. For a Markov kernel and `t ≥ 0` it is the
transition matrix at time `t` of the continuous-time chain that moves by `κ` at the jump times of
a Poisson process of rate `1`. -/
def heatSemigroup (κ : Kernel S S) (t : ℝ) : Matrix S S ℝ :=
  exp (t • (κ.transitionMatrix - 1))

/-- The heat semigroup is the matrix exponential of `t (P - 1)`. -/
theorem heatSemigroup_def (κ : Kernel S S) (t : ℝ) :
    κ.heatSemigroup t = exp (t • (κ.transitionMatrix - 1)) := (rfl)

variable (κ : Kernel S S)

/-- At time `0` the heat semigroup is the identity matrix. -/
@[simp]
theorem heatSemigroup_zero : κ.heatSemigroup 0 = 1 := by
  rw [heatSemigroup_def, zero_smul, exp_zero]

open scoped Matrix.Norms.Operator in
/-- The semigroup law `H_(s+t) = H_s H_t`. -/
theorem heatSemigroup_add (s t : ℝ) :
    κ.heatSemigroup (s + t) = κ.heatSemigroup s * κ.heatSemigroup t := by
  simp only [heatSemigroup_def]
  exact exp_add_smul (κ.transitionMatrix - 1) s t

/-- The heat semigroup commutes with the transition matrix: `P H_t = H_t P`. -/
theorem commute_transitionMatrix_heatSemigroup (t : ℝ) :
    Commute κ.transitionMatrix (κ.heatSemigroup t) := by
  have h : (κ.transitionMatrix - 1) * κ.transitionMatrix =
      κ.transitionMatrix * (κ.transitionMatrix - 1) := by
    rw [sub_mul, mul_sub, one_mul, mul_one]
  exact (exp_smul_mul_eq_mul_exp_smul_of_mul_eq_mul h t).symm

/-- **Uniformization of the heat semigroup.** `H_t = e^(-t) exp (t P)`: the continuous-time chain
makes a Poisson number of steps of the chain `P`. -/
theorem heatSemigroup_eq_smul_exp (t : ℝ) :
    κ.heatSemigroup t = Real.exp (-t) • exp (t • κ.transitionMatrix) := by
  have h := exp_smul_eq_smul_exp_smul_uniformized (κ.transitionMatrix - 1) one_ne_zero t
  rwa [one_mul, uniformized_sub_one_one] at h

omit [Fintype S] in
/-- The generator `P - 1` of the heat semigroup is a Metzler matrix: its off-diagonal entries are
transition probabilities. -/
theorem isMetzler_transitionMatrix_sub_one : (κ.transitionMatrix - 1).IsMetzler :=
  isMetzler_iff.mpr fun x y hxy => by
    rw [Matrix.sub_apply, one_apply_ne hxy, sub_zero]
    exact κ.transitionMatrix_nonneg x y

/-- For `t ≥ 0` the entries of the heat semigroup are nonnegative, for every kernel. -/
theorem heatSemigroup_apply_nonneg {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    0 ≤ κ.heatSemigroup t x y :=
  (κ.isMetzler_transitionMatrix_sub_one.smul ht).exp_apply_nonneg x y

/-- For `t ≥ 0` the diagonal entries of the heat semigroup are positive, for every kernel. -/
theorem heatSemigroup_apply_self_pos {t : ℝ} (ht : 0 ≤ t) (x : S) :
    0 < κ.heatSemigroup t x x :=
  (κ.isMetzler_transitionMatrix_sub_one.smul ht).exp_apply_self_pos x

/-- For every kernel and `t ≥ 0`, if `f` is nonnegative and `f x > 0`, then `H_t f x > 0`. In
particular `H_t f` is positive when `f` is. -/
theorem heatSemigroup_mulVec_pos {t : ℝ} (ht : 0 ≤ t) {f : S → ℝ} (hf : 0 ≤ f) {x : S}
    (hx : 0 < f x) : 0 < (κ.heatSemigroup t *ᵥ f) x := by
  rw [mulVec, dotProduct]
  exact Finset.sum_pos' (fun y _ => mul_nonneg (κ.heatSemigroup_apply_nonneg ht x y) (hf y))
    ⟨x, Finset.mem_univ x, mul_pos (κ.heatSemigroup_apply_self_pos ht x) hx⟩

/-- For `t ≥ 0` the heat semigroup does not increase absolute values: `|H_t f| ≤ H_t |f|`. -/
theorem abs_heatSemigroup_mulVec_le {t : ℝ} (ht : 0 ≤ t) (f : S → ℝ) :
    |κ.heatSemigroup t *ᵥ f| ≤ κ.heatSemigroup t *ᵥ |f| := by
  have h : (κ.heatSemigroup t).map abs = κ.heatSemigroup t := by
    ext x y
    exact abs_of_nonneg (κ.heatSemigroup_apply_nonneg ht x y)
  simpa only [h] using abs_mulVec_le (κ.heatSemigroup t) f

section Markov

variable [MeasurableSingletonClass S] [IsMarkovKernel κ]

/-- The generator `P - 1` of the heat semigroup of a Markov kernel is a Q-matrix. -/
theorem isQMatrix_transitionMatrix_sub_one : (κ.transitionMatrix - 1).IsQMatrix := by
  refine ((uniformized_mem_rowStochastic_iff one_pos).mp ?_).1
  rw [uniformized_sub_one_one]
  exact κ.transitionMatrix_mem_rowStochastic

/-- For a Markov kernel and `t ≥ 0`, the heat semigroup is a row-stochastic matrix. -/
theorem heatSemigroup_mem_rowStochastic {t : ℝ} (ht : 0 ≤ t) :
    κ.heatSemigroup t ∈ rowStochastic ℝ S :=
  κ.isQMatrix_transitionMatrix_sub_one.exp_smul_mem_rowStochastic ht

/-- The heat semigroup of a Markov kernel fixes the constant functions, at every real time. -/
@[simp]
theorem heatSemigroup_mulVec_const (t c : ℝ) :
    κ.heatSemigroup t *ᵥ (fun _ => c) = fun _ => c :=
  exp_mulVec_eq_self_of_mulVec_eq_zero (by
    rw [smul_mulVec, sub_mulVec, transitionMatrix_mulVec_const, one_mulVec, sub_self, smul_zero])

/-- The rows of the heat semigroup of a Markov kernel sum to `1`, at every real time. -/
theorem sum_heatSemigroup_apply (t : ℝ) (x : S) : ∑ y, κ.heatSemigroup t x y = 1 := by
  simpa [mulVec, dotProduct] using congrFun (κ.heatSemigroup_mulVec_const t 1) x

/-- On a state space with at most one state, the heat semigroup of a Markov kernel is the
identity at every time. -/
theorem heatSemigroup_of_subsingleton [Subsingleton S] (t : ℝ) : κ.heatSemigroup t = 1 := by
  rw [heatSemigroup_def, κ.isQMatrix_transitionMatrix_sub_one.eq_zero, smul_zero, exp_zero]

end Markov

section Invariant

variable [MeasurableSingletonClass S] {κ} {π : Measure S}

/-- A finite measure invariant for `κ` is invariant for the heat semigroup: `π H_t = π`. -/
theorem Invariant.vecMul_heatSemigroup [IsFiniteMeasure π] (hπ : κ.Invariant π) (t : ℝ) :
    (fun x => π.real {x}) ᵥ* κ.heatSemigroup t = fun x => π.real {x} :=
  vecMul_exp_smul_eq_self_of_vecMul_eq_zero
    (by rw [vecMul_sub, vecMul_one, hπ.vecMul_transitionMatrix, sub_self]) t

/-- The heat semigroup preserves the integral against a finite invariant measure:
`∫ H_t f dπ = ∫ f dπ`. -/
theorem Invariant.integral_heatSemigroup_mulVec [IsFiniteMeasure π] (hπ : κ.Invariant π) (t : ℝ)
    (f : S → ℝ) : ∫ x, (κ.heatSemigroup t *ᵥ f) x ∂π = ∫ x, f x ∂π := by
  have h := dotProduct_mulVec (fun x => π.real {x}) (κ.heatSemigroup t) f
  rw [hπ.vecMul_heatSemigroup] at h
  simpa only [integral_fintype Integrable.of_finite, smul_eq_mul, dotProduct] using h

/-- If `κ` is reversible for `π`, then so is the heat semigroup at every time: the matrix `H_t`
satisfies the detailed balance equations `π {x} H_t x y = π {y} H_t y x`. -/
theorem IsReversible.hasDetailedBalance_heatSemigroup (h : κ.IsReversible π) (t : ℝ) :
    (κ.heatSemigroup t).HasDetailedBalance fun x => π.real {x} :=
  (hasDetailedBalance_iff.mpr h.measureReal_mul_transitionMatrix).sub_one.exp_smul t

/-- If `κ` is reversible for `π`, the heat semigroup is self-adjoint for the weighted pairing
`⟨f, g⟩_π = Σ_x f x g x π {x}`: `⟨H_t f, g⟩_π = ⟨f, H_t g⟩_π`. -/
theorem IsReversible.sum_heatSemigroup_mulVec_mul (h : κ.IsReversible π) (t : ℝ) (f g : S → ℝ) :
    ∑ x, (κ.heatSemigroup t *ᵥ f) x * g x * π.real {x} =
      ∑ x, f x * (κ.heatSemigroup t *ᵥ g) x * π.real {x} :=
  (h.hasDetailedBalance_heatSemigroup t).sum_mulVec_mul_mul f g

/-- For a kernel reversible for a finite measure `π` and a state `x` with `π {x} ≠ 0`, the square
of `Σ_y |H_t(x, y) - π {y}|` is at most the total mass of `π` times the chi-squared distance
`Σ_y π {y} (H_t(x, y) / π {y} - 1)²`. -/
theorem IsReversible.sum_abs_heatSemigroup_sub_sq_le [IsFiniteMeasure π] (h : κ.IsReversible π)
    {x : S} (hx : π.real {x} ≠ 0) (t : ℝ) :
    (∑ y, |κ.heatSemigroup t x y - π.real {y}|) ^ 2 ≤
      π.real Set.univ * ∑ y, π.real {y} * (κ.heatSemigroup t x y / π.real {y} - 1) ^ 2 :=
  sum_abs_sub_measureReal_sq_le π fun y hy => by
    have hxy := hasDetailedBalance_iff.1 (h.hasDetailedBalance_heatSemigroup t) x y
    rw [hy, zero_mul] at hxy
    exact (mul_eq_zero.1 hxy).resolve_left hx

end Invariant

/-- **The backward equation.** For every kernel, `t ↦ H_t f` has derivative
`(P - 1) H_t f = P H_t f - H_t f` at every real time. -/
theorem hasDerivAt_heatSemigroup_mulVec (f : S → ℝ) (t : ℝ) :
    HasDerivAt (fun s => κ.heatSemigroup s *ᵥ f)
      (κ.transitionMatrix *ᵥ (κ.heatSemigroup t *ᵥ f) - κ.heatSemigroup t *ᵥ f) t := by
  refine hasDerivAt_pi.2 fun x => ?_
  have hd : HasDerivAt (fun s => (κ.heatSemigroup s *ᵥ f) x)
      (((κ.heatSemigroup t * (κ.transitionMatrix - 1)) *ᵥ f) x) t := by
    simp only [mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun y _ => (hasDerivAt_exp_smul_apply _ x y t).mul_const (f y)
  have hQ : κ.heatSemigroup t * (κ.transitionMatrix - 1) =
      (κ.transitionMatrix - 1) * κ.heatSemigroup t := by
    rw [mul_sub, sub_mul, mul_one, one_mul, (κ.commute_transitionMatrix_heatSemigroup t).eq]
  rwa [hQ, ← mulVec_mulVec, sub_mulVec, one_mulVec] at hd

section Energy

variable [MeasurableSingletonClass S] [IsMarkovKernel κ] {κ} {π : Measure S} [IsFiniteMeasure π]

/-- **Decay of the energy.** For a Markov kernel with a finite invariant measure `π`, the squared
norm `‖H_t f‖₂² = Σ_x π {x} (H_t f x)²` has derivative `-2 E(H_t f)`, where `E` is the Dirichlet
form of `κ` and `π`. -/
theorem Invariant.hasDerivAt_sum_measureReal_mul_heatSemigroup_mulVec_sq (hπ : κ.Invariant π)
    (f : S → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∑ x, π.real {x} * (κ.heatSemigroup s *ᵥ f) x ^ 2)
      (-2 * κ.dirichletForm π (κ.heatSemigroup t *ᵥ f)) t := by
  set g := κ.heatSemigroup t *ᵥ f
  have hd : HasDerivAt (fun s => ∑ x, π.real {x} * (κ.heatSemigroup s *ᵥ f) x ^ 2)
      (∑ x, π.real {x} * (2 * g x ^ 1 * ((κ.transitionMatrix *ᵥ g) x - g x))) t :=
    HasDerivAt.fun_sum fun x _ =>
      ((hasDerivAt_pi.1 (κ.hasDerivAt_heatSemigroup_mulVec f t) x).pow 2).const_mul _
  convert hd using 1
  rw [hπ.dirichletForm_eq_sum_sub_sum_mulVec, mul_sub, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- For a Markov kernel with a finite invariant measure `π`, the squared `L²(π)` norm of `H_t f`
does not increase with `t`. -/
theorem Invariant.antitone_sum_measureReal_mul_heatSemigroup_mulVec_sq (hπ : κ.Invariant π)
    (f : S → ℝ) :
    Antitone fun t => ∑ x, π.real {x} * (κ.heatSemigroup t *ᵥ f) x ^ 2 :=
  antitone_of_hasDerivAt_nonpos (hπ.hasDerivAt_sum_measureReal_mul_heatSemigroup_mulVec_sq f)
    fun t => by
      rw [Pi.zero_apply]
      nlinarith [κ.dirichletForm_nonneg π (κ.heatSemigroup t *ᵥ f)]

/-- **Contraction in `L²`.** For a Markov kernel with a finite invariant measure `π` and `t ≥ 0`,
`‖H_t f‖₂² ≤ ‖f‖₂²`. -/
theorem Invariant.sum_measureReal_mul_heatSemigroup_mulVec_sq_le (hπ : κ.Invariant π)
    (f : S → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ x, π.real {x} * (κ.heatSemigroup t *ᵥ f) x ^ 2 ≤ ∑ x, π.real {x} * f x ^ 2 := by
  simpa using hπ.antitone_sum_measureReal_mul_heatSemigroup_mulVec_sq f ht

/-- The variance `Var_π (H_t f)` has derivative `-2 E(H_t f)`, for a Markov kernel with a finite
invariant measure `π`. -/
theorem Invariant.hasDerivAt_variance_heatSemigroup_mulVec (hπ : κ.Invariant π) (f : S → ℝ)
    (t : ℝ) :
    HasDerivAt (fun s => Var[κ.heatSemigroup s *ᵥ f; π])
      (-2 * κ.dirichletForm π (κ.heatSemigroup t *ᵥ f)) t := by
  -- `H_s` fixes constants and preserves the integral `m` of `f`, so `Var_π (H_s f)` is the squared
  -- norm of `H_s (f - m)`.
  set m := ∫ x, f x ∂π
  have hsub (s : ℝ) : κ.heatSemigroup s *ᵥ (f - fun _ => m) =
      fun x => (κ.heatSemigroup s *ᵥ f) x - m := by
    funext x
    rw [mulVec_sub, heatSemigroup_mulVec_const, Pi.sub_apply]
  have h := hπ.hasDerivAt_sum_measureReal_mul_heatSemigroup_mulVec_sq (f - fun _ => m) t
  simp only [hsub, dirichletForm_sub_const] at h
  simpa only [TauCeti.variance_fintype, hπ.integral_heatSemigroup_mulVec] using h

/-- **Decay of the variance.** For a Markov kernel with a finite invariant measure `π` and spectral
gap `γ`, `Var_π (H_t f) ≤ e ^ (-2 γ t) Var_π f` for `t ≥ 0`. -/
theorem Invariant.variance_heatSemigroup_mulVec_le (hπ : κ.Invariant π) (f : S → ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    Var[κ.heatSemigroup t *ᵥ f; π] ≤ Real.exp (-2 * κ.spectralGap π * t) * Var[f; π] := by
  have hd := hπ.hasDerivAt_variance_heatSemigroup_mulVec f
  -- By the Poincaré inequality, the derivative is at most `-2 γ Var_π (H_s f)`.
  have h := TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 2 * κ.spectralGap π)
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).hasDerivWithinAt)
    (fun s _ => by
      linarith [κ.spectralGap_mul_variance_le_dirichletForm (π := π) (κ.heatSemigroup s *ᵥ f)]) ht
  rw [mul_comm (Real.exp _), neg_mul, neg_mul]
  simpa only [heatSemigroup_zero, one_mulVec, sub_zero] using h

/-- **The chi-squared distance as a variance.** For a Markov kernel reversible for a finite measure
`π` and a state `x` with `π {x} ≠ 0`, the chi-squared distance
`Σ_y π {y} (H_t(x, y) / π {y} - 1)²` from the row `H_t(x, ·)` to `π` is the variance under `π` of
`H_t h`, where `h = 1_{x} / π {x}`. -/
theorem IsReversible.sum_measureReal_mul_heatSemigroup_div_sub_one_sq_eq (hrev : κ.IsReversible π)
    {x : S} (hx : π.real {x} ≠ 0) (t : ℝ) :
    ∑ y, π.real {y} * (κ.heatSemigroup t x y / π.real {y} - 1) ^ 2 =
      Var[κ.heatSemigroup t *ᵥ Pi.single x (π.real {x})⁻¹; π] := by
  have hmean : ∫ y, (Pi.single x (π.real {x})⁻¹ : S → ℝ) y ∂π = 1 := by
    simp [integral_fintype Integrable.of_finite, Pi.single_apply, hx]
  rw [TauCeti.variance_fintype, hrev.invariant.integral_heatSemigroup_mulVec, hmean]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases eq_or_ne (π.real {y}) 0 with hy | hy
  · rw [hy, zero_mul, zero_mul]
  · have h := hasDetailedBalance_iff.1 (hrev.hasDetailedBalance_heatSemigroup t) x y
    rw [mulVec_single, op_smul_eq_smul, Pi.smul_apply, col_apply,
      smul_eq_mul, ← div_eq_inv_mul, (div_eq_div_iff hy hx).2 (by linarith)]

end Energy

open scoped Matrix.Norms.Operator in
/-- **The redrawing chain.** For a probability measure `π`, the kernel that moves to a point
drawn from `π` has heat semigroup `H_t = e^(-t) 1 + (1 - e^(-t)) Π`, where `Π` is the matrix all
of whose rows are `π`. -/
theorem heatSemigroup_const [MeasurableSingletonClass S] (π : Measure S) [IsProbabilityMeasure π]
    (t : ℝ) :
    (Kernel.const S π).heatSemigroup t =
      Real.exp (-t) • (1 : Matrix S S ℝ) + (1 - Real.exp (-t)) • π.stationaryMatrix := by
  have hP : (Kernel.const S π).transitionMatrix = π.stationaryMatrix := by
    ext x y
    simp [transitionMatrix_apply, Measure.stationaryMatrix_apply]
  have hidem : IsIdempotentElem π.stationaryMatrix := π.stationaryMatrix_mul_self
  have hexp : exp (t • π.stationaryMatrix) =
      Real.exp t • π.stationaryMatrix + (1 - π.stationaryMatrix) := by
    rw [Real.exp_eq_exp_ℝ]
    exact hidem.exp_smul (𝔸 := Matrix S S ℝ) t
  have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [heatSemigroup_eq_smul_exp, hP, hexp]
  linear_combination (norm := module) he • π.stationaryMatrix

/-- The continuous-time chain that redraws from a probability measure `π`, started at `x`, is at
total variation distance `½ Σ_y |H_t(x, y) - π {y}| = e^(-t) (1 - π {x})` from `π` at every time
`t`. -/
theorem sum_abs_heatSemigroup_const_sub_div_two [MeasurableSingletonClass S] (π : Measure S)
    [IsProbabilityMeasure π] (x : S) (t : ℝ) :
    (∑ y, |(Kernel.const S π).heatSemigroup t x y - π.real {y}|) / 2 =
      Real.exp (-t) * (1 - π.real {x}) := by
  have h (y : S) : |(Kernel.const S π).heatSemigroup t x y - π.real {y}| =
      Real.exp (-t) * |(Measure.dirac x).real {y} - π.real {y}| := by
    have hsub : (Kernel.const S π).heatSemigroup t x y - π.real {y} =
        Real.exp (-t) * ((Measure.dirac x).real {y} - π.real {y}) := by
      rw [heatSemigroup_const, Measure.dirac_real_apply]
      by_cases hxy : x = y <;> simp [hxy, Measure.stationaryMatrix_apply] <;> ring
    rw [hsub, abs_mul, Real.abs_exp]
  rw [Finset.sum_congr rfl fun y _ => h y, ← Finset.mul_sum, ← tsum_fintype (L := .unconditional _),
    ← tvDist_eq_tsum_abs_singleton, tvDist_dirac_left]
  ring

end ProbabilityTheory.Kernel
