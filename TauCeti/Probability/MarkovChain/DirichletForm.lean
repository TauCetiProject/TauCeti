/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Lazy
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Basic.Real.Pointwise
import Mathlib.Topology.Order.Compact
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.Matrix.Spectral
import TauCeti.MeasureTheory.Integral.Bochner.Fintype
import TauCeti.Probability.Moments.Variance
import TauCeti.Algebra.Order.Field.Picone
import TauCeti.Analysis.SpecialFunctions.Pow.StroockVaropoulos

/-!
# The Dirichlet form and the spectral gap of a finite Markov chain

For a kernel `κ` on a finite state space `S` and a measure `π`, the Dirichlet form of a function
`f : S → ℝ` is its energy along the transitions of the chain,
`E(f) = ½ Σ_{x,y} (f x - f y)² π {x} κ x {y}`. The spectral gap `γ = Kernel.spectralGap κ π` is
the infimum of the Rayleigh quotients `E(f) / Var_π f` over the functions of nonzero variance; it
is the junk value `0` when every function has variance `0`, as happens when `π` is a point mass. It
is also `0` for a finite measure `π` whose total mass is not `1`: then `π = 0` or the constant `1`,
of energy `0`, has nonzero variance.

The bilinear Dirichlet form `E(f, g) = ½ Σ_{x,y} (f x - f y) (g x - g y) π {x} κ x {y}` is the
symmetric bilinear form whose diagonal is `E(f)`. For a nonnegative `g` and `q ≥ 1` it satisfies
the Stroock–Varopoulos inequality `E(g, g ^ (q - 1)) ≥ 4 (q - 1) / q² · E(g ^ (q / 2))`, which
compares the energy produced by differentiating `Σ_x π {x} g x ^ q` along a Markov semigroup with
the energy of `g ^ (q / 2)`; this is how a logarithmic Sobolev inequality, applied to
`g ^ (q / 2)`, controls `L^q` norms.

By definition every function satisfies the Poincaré inequality `γ Var_π f ≤ E(f)`. If equality holds
for `f` and `π` is finite, then `E(g, f) = γ Cov_π(g, f)` for every `g`. For a probability measure
`π` the infimum is attained as soon as some function has nonzero variance.
A function `f` vanishing on `B` has variance at least `π(B) ∫ f² dπ`, so it satisfies
`γ · π(B) · ∫ f² dπ ≤ E(f)`.
For a Markov kernel with an invariant finite measure `π`, the Dirichlet form is
`⟨f, f⟩_π - ⟨f, P f⟩_π`, where `⟨f, g⟩_π = Σ_x f x g x π {x}`, and it is at most `2 Var_π f`, so
`γ ≤ 2`. Passing to the lazy kernel halves both the Dirichlet form and the spectral gap. The
comparison theorem bounds the spectral gap of one chain by that of another whose Dirichlet form
dominates it.

For a Markov kernel with an invariant finite measure `π`, let `g` solve the Poisson equation
`g - P g = f - E_π f`, where `E_π f = ∫ f dπ`. Then `E(g)` is the `π`-covariance
`Σ_x π {x} (g x - E_π g) (f x - E_π f)` of `g` and `f`, and `E(g)² ≤ Var_π g · Var_π f`.

Let `π` be a stationary probability and `Π` the matrix all of whose rows are `π`. When
`1 - P + Π` is invertible, as for an irreducible chain, the functions of Dirichlet form `0` have
`π`-variance `0`, so the spectral gap is positive unless every function has variance `0`.

The Dirichlet form and the spectral gap enter the variational description of the eigenvalues of a
reversible chain and Cheeger's inequality.

## Main declarations

* `ProbabilityTheory.Kernel.dirichletForm`: the Dirichlet form `E(f)`.
* `ProbabilityTheory.Kernel.spectralGap`: the spectral gap `γ`.
* `ProbabilityTheory.Kernel.dirichletBilinForm`: the bilinear Dirichlet form `E(f, g)`.
* `ProbabilityTheory.Kernel.mul_dirichletForm_rpow_div_two_le_dirichletBilinForm`: the
  Stroock–Varopoulos inequality `4 (q - 1) / q² · E(g ^ (q / 2)) ≤ E(g, g ^ (q - 1))`.
* `ProbabilityTheory.Kernel.dirichletBilinForm_sq_div_le_dirichletForm`: Picone's inequality
  `E(f² / u, u) ≤ E(f)` for a nonnegative `u` and an `f` vanishing wherever `u` does.
* `ProbabilityTheory.Kernel.Invariant.dirichletForm_eq_sum_sub_sum_mulVec`: for an invariant `π`,
  `E(f) = ⟨f, f⟩_π - ⟨f, P f⟩_π`.
* `ProbabilityTheory.Kernel.IsReversible.dirichletBilinForm_eq_sum_sub_sum_mulVec`: for a
  reversible `π`, `E(f, g) = ⟨f, g⟩_π - ⟨f, P g⟩_π`.
* `ProbabilityTheory.Kernel.IsReversible.sum_mul_sq_div_le_dirichletForm`: for a reversible `π`,
  if `u ≥ 0`, `f` vanishes wherever `u` does, and `w + P u ≤ u` where `f ≠ 0`, then
  `Σ_x π {x} w x f x ² / u x ≤ E(f)`.
* `ProbabilityTheory.Kernel.IsReversible.dirichletForm_sub`: for a reversible `π`,
  `E(g - u) = E(g) - 2 ⟨u - P u, g⟩_π + E(u)`.
* `ProbabilityTheory.Kernel.Invariant.dirichletForm_eq_zero_of_ae_eq_const`: an observable
  that is almost everywhere constant under an invariant measure has zero Dirichlet form.
* `ProbabilityTheory.Kernel.spectralGap_eq_zero_of_measureReal_univ_ne_one`: `γ = 0` for a finite
  measure `π` of total mass different from `1`.
* `ProbabilityTheory.Kernel.spectralGap_mul_variance_le_dirichletForm`: the Poincaré inequality
  `γ Var_π f ≤ E(f)`.
* `ProbabilityTheory.Kernel.dirichletBilinForm_eq_spectralGap_mul_covariance_of_dirichletForm_eq`:
  if `E(f) = γ Var_π f`, then `E(g, f) = γ Cov_π(g, f)` for every `g`.
* `ProbabilityTheory.Kernel.spectralGap_mul_measureReal_mul_integral_sq_le_dirichletForm`:
  `γ · π(B) · ∫ f² dπ ≤ E(f)` for `f` vanishing on `B`.
* `ProbabilityTheory.Kernel.exists_dirichletForm_div_variance_eq_spectralGap`: the infimum
  defining `γ` is attained.
* `ProbabilityTheory.Kernel.dirichletForm_le_of_conductance_le`: a bound `Q'(x, y) ≤ β Q(x, y)`
  between the conductances of distinct states gives `E' ≤ β E`.
* `ProbabilityTheory.Kernel.dirichletForm_le_of_offDiag_le`: a kernel that moves between distinct
  states at least as often as another has the larger Dirichlet form.
* `ProbabilityTheory.Kernel.dirichletForm_comp_le`: a `1`-Lipschitz map does not increase the
  Dirichlet form.
* `ProbabilityTheory.Kernel.dirichletForm_posPart_add_dirichletForm_negPart_le`: splitting `f`
  into its positive and negative parts does not increase the Dirichlet form.
* `ProbabilityTheory.Kernel.dirichletForm_indicator_one` and
  `ProbabilityTheory.Kernel.Invariant.dirichletForm_indicator_one`: the Dirichlet form of the
  indicator of `A` is the average `(Q(A, Aᶜ) + Q(Aᶜ, A)) / 2` of the edge masses across the
  boundary of `A`, where `Q = π ⊗ₘ κ`, and it is `Q(A, Aᶜ)` for an invariant `π`.
* `ProbabilityTheory.Kernel.Invariant.spectralGap_le_two`: `γ ≤ 2` for an invariant `π`.
* `ProbabilityTheory.Kernel.Invariant.dirichletForm_eq_sum_of_poisson`: for an invariant `π` and a
  solution `g` of the Poisson equation `g - P g = f - E_π f`, `E(g)` is the `π`-covariance of `g`
  and `f`.
* `ProbabilityTheory.Kernel.Invariant.dirichletForm_sq_le_variance_mul_variance_of_poisson`: for
  such `g`, `E(g)² ≤ Var_π g · Var_π f`.
* `ProbabilityTheory.Kernel.dirichletForm_const_kernel`: the Dirichlet form of the kernel all of
  whose rows are `π` is the variance under `π`.
* `ProbabilityTheory.Kernel.spectralGap_const`: the kernel all of whose rows are `π` has spectral
  gap `1` unless `π` is a point mass.
* `ProbabilityTheory.Kernel.dirichletForm_bool`: the Dirichlet form of a kernel on `Bool`.
* `ProbabilityTheory.Kernel.spectralGap_lazyKernel`: the lazy chain has spectral gap `γ / 2`.
* `ProbabilityTheory.Kernel.spectralGap_eq_of_dirichletForm_eq_mul_variance`: a Dirichlet form
  equal to `c` times the variance gives the spectral gap `c`.
* `ProbabilityTheory.Kernel.spectralGap_bool`: the spectral gap of a kernel on `Bool`.
* `ProbabilityTheory.Kernel.spectralGap_le_of_dirichletForm_le`: the comparison theorem.
* `ProbabilityTheory.Kernel.Invariant.variance_eq_zero_of_dirichletForm_eq_zero` and
  `ProbabilityTheory.Kernel.Invariant.spectralGap_pos`: for a stationary probability `π` with
  `1 - P + Π` invertible, a function of Dirichlet form `0` has variance `0`, and the spectral gap
  is positive as soon as some function has nonzero variance.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 13.2 (Lemma 13.6), Lemma 13.18
  and Exercise 12.3.
* D. Aldous and J. A. Fill, *Reversible Markov chains and random walks on graphs*, Chapter 8,
  Section 4, where the Stroock–Varopoulos inequality enters the proof that a logarithmic Sobolev
  inequality implies hypercontractivity.
* N. Th. Varopoulos, *Hardy–Littlewood theory for semigroups*, Journal of Functional Analysis
  63 (1985), 240–260.
* J. Barta, *Sur la vibration fondamentale d'une membrane*, Comptes Rendus de l'Académie des
  Sciences 204 (1937), 472–473, for the supersolution argument.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Matrix NNReal Pointwise

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [MeasurableSpace S]

section DirichletForm

/-- The Dirichlet form `E(f) = ½ Σ_{x,y} (f x - f y)² π {x} κ x {y}` of a function `f` for a
kernel `κ` and a measure `π` on a finite state space. -/
def dirichletForm (κ : Kernel S S) (π : Measure S) (f : S → ℝ) : ℝ :=
  (∑ x, ∑ y, (f x - f y) ^ 2 * π.real {x} * (κ x).real {y}) / 2

/-- The defining formula of the Dirichlet form. -/
theorem dirichletForm_def (κ : Kernel S S) (π : Measure S) (f : S → ℝ) :
    κ.dirichletForm π f = (∑ x, ∑ y, (f x - f y) ^ 2 * π.real {x} * (κ x).real {y}) / 2 := (rfl)

/-- The conductance-weighted sum of squared increments is twice the Dirichlet form. -/
theorem sum_sum_mul_sub_sq_eq_two_mul_dirichletForm
    (κ : Kernel S S) (π : Measure S) (f : S → ℝ) :
    ∑ x, ∑ y, π.real {x} * (κ x).real {y} * (f x - f y) ^ 2 =
      2 * κ.dirichletForm π f := by
  rw [dirichletForm_def, mul_div_cancel₀ _ two_ne_zero]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

variable (κ : Kernel S S) (π : Measure S) (f : S → ℝ)

/-- The Dirichlet form is nonnegative. -/
theorem dirichletForm_nonneg : 0 ≤ κ.dirichletForm π f := by
  rw [dirichletForm_def]
  exact div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by positivity)
    zero_le_two

/-- Domination by a multiple of an identically zero Dirichlet form forces zero energy. -/
theorem dirichletForm_eq_zero_of_forall_eq_zero_of_le_mul
    {κ κ' : Kernel S S} {μ ν : Measure S} {a : ℝ}
    (hE : ∀ f, κ'.dirichletForm ν f ≤ a * κ.dirichletForm μ f)
    (hform : ∀ f, κ.dirichletForm μ f = 0) :
    ∀ f, κ'.dirichletForm ν f = 0 := by
  intro f
  exact le_antisymm (by simpa [hform f] using hE f) (κ'.dirichletForm_nonneg ν f)

/-- A negative domination coefficient forces both Dirichlet forms to vanish identically. -/
theorem dirichletForms_eq_zero_of_neg {κ κ' : Kernel S S} {μ ν : Measure S}
    {a : ℝ} (ha : a < 0)
    (hE : ∀ f, κ'.dirichletForm ν f ≤ a * κ.dirichletForm μ f) :
    (∀ f, κ.dirichletForm μ f = 0) ∧ (∀ f, κ'.dirichletForm ν f = 0) := by
  have hform (f : S → ℝ) : κ.dirichletForm μ f = 0 := by
    apply le_antisymm _ (κ.dirichletForm_nonneg μ f)
    by_contra h
    have hneg := mul_neg_of_neg_of_pos ha (lt_of_not_ge h)
    exact (not_lt_of_ge (κ'.dirichletForm_nonneg ν f)) ((hE f).trans_lt hneg)
  exact ⟨hform, dirichletForm_eq_zero_of_forall_eq_zero_of_le_mul hE hform⟩

/-- The Dirichlet form vanishes exactly when each of its terms `(f x - f y)² π {x} κ x {y}`
does. -/
theorem dirichletForm_eq_zero_iff :
    κ.dirichletForm π f = 0 ↔ ∀ x y, (f x - f y) ^ 2 * π.real {x} * (κ x).real {y} = 0 := by
  rw [dirichletForm_def, div_eq_zero_iff, or_iff_left two_ne_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun x _ => Finset.sum_nonneg fun y _ => by positivity]
  refine forall_congr' fun x => ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun y _ => by positivity]
  simp

/-- The Dirichlet form is quadratic: scaling `f` by `c` scales `E(f)` by `c ^ 2`. -/
@[simp]
theorem dirichletForm_smul (c : ℝ) : κ.dirichletForm π (c • f) = c ^ 2 * κ.dirichletForm π f := by
  simp only [dirichletForm_def, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_pow, mul_assoc,
    ← Finset.mul_sum, mul_div_assoc]

/-- Adding a constant to `f` does not change its Dirichlet form. -/
@[simp]
theorem dirichletForm_add_const (c : ℝ) :
    κ.dirichletForm π (fun x => f x + c) = κ.dirichletForm π f := by
  simp [dirichletForm_def]

/-- Subtracting a constant from `f` does not change its Dirichlet form. -/
@[simp]
theorem dirichletForm_sub_const (c : ℝ) :
    κ.dirichletForm π (fun x => f x - c) = κ.dirichletForm π f := by
  simp [dirichletForm_def]

/-- A constant function has Dirichlet form `0`. -/
@[simp]
theorem dirichletForm_const (c : ℝ) : κ.dirichletForm π (fun _ => c) = 0 := by
  simp [dirichletForm_def]

/-- The Dirichlet form of a finite nonnegative combination of finite kernels is the same
combination of their Dirichlet forms. -/
theorem dirichletForm_of_apply_eq_sum_smul {ι : Type*}
    (s : Finset ι) (w : ι → ℝ≥0) (η : ι → Kernel S S) [∀ i, IsFiniteKernel (η i)]
    (hκ : ∀ x, κ x = ∑ i ∈ s, (w i : ℝ≥0∞) • η i x) :
    κ.dirichletForm π f = ∑ i ∈ s, (w i : ℝ) * (η i).dirichletForm π f := by
  have hrow (x y : S) : (κ x).real {y} = ∑ i ∈ s, (w i : ℝ) * (η i x).real {y} := by
    rw [measureReal_def, hκ]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    rw [ENNReal.toReal_sum]
    · simp [measureReal_def, ENNReal.toReal_mul]
    · intro i _
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  simp only [dirichletForm_def, hrow, Finset.mul_sum, Finset.sum_div, ← mul_div_assoc]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset S)) (t := s)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  exact Finset.sum_congr rfl fun y _ => by ring

/-- Negating `f` does not change its Dirichlet form. -/
@[simp]
theorem dirichletForm_neg : κ.dirichletForm π (-f) = κ.dirichletForm π f := by
  simpa using dirichletForm_smul κ π f (-1)

/-- **Comparison of conductances.** If `Q'(x, y) ≤ β Q(x, y)` for all distinct `x` and `y`, where
`Q(x, y) = π {x} κ(x, y)` and `Q'(x, y) = π' {x} κ'(x, y)`, then `E'(f) ≤ β E(f)` for every `f`.
For one measure and `β = 1` this generalizes `dirichletForm_le_of_offDiag_le`, whose hypothesis
bounds the kernels themselves rather than the conductances. -/
theorem dirichletForm_le_of_conductance_le {κ κ' : Kernel S S} {π π' : Measure S} {β : ℝ}
    (h : ∀ x y, x ≠ y → π'.real {x} * (κ' x).real {y} ≤ β * (π.real {x} * (κ x).real {y}))
    (f : S → ℝ) : κ'.dirichletForm π' f ≤ β * κ.dirichletForm π f := by
  rw [dirichletForm_def, dirichletForm_def, mul_div_assoc', Finset.mul_sum]
  refine div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun x _ => ?_) zero_le_two
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · calc (f x - f y) ^ 2 * π'.real {x} * (κ' x).real {y}
        = (f x - f y) ^ 2 * (π'.real {x} * (κ' x).real {y}) := by ring
      _ ≤ (f x - f y) ^ 2 * (β * (π.real {x} * (κ x).real {y})) :=
        mul_le_mul_of_nonneg_left (h x y hxy) (sq_nonneg _)
      _ = β * ((f x - f y) ^ 2 * π.real {x} * (κ x).real {y}) := by ring

/-- The Dirichlet form only sees the moves between distinct states: if `κ₂` moves from `x` to `y`
at most as often as `κ₁` whenever `x ≠ y`, then `E₂(f) ≤ E₁(f)` for every `f`, where `E₁` and `E₂`
are the Dirichlet forms of `κ₁` and `κ₂` with respect to the same measure. -/
theorem dirichletForm_le_of_offDiag_le {κ₁ κ₂ : Kernel S S}
    (h : ∀ x y, x ≠ y → (κ₂ x).real {y} ≤ (κ₁ x).real {y}) :
    κ₂.dirichletForm π f ≤ κ₁.dirichletForm π f := by
  refine (dirichletForm_le_of_conductance_le (β := 1) (fun x y hxy => ?_) f).trans_eq
    (one_mul _)
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (h x y hxy) measureReal_nonneg

/-- A `1`-Lipschitz map `φ` does not increase the Dirichlet form: `E(φ ∘ f) ≤ E(f)`. -/
theorem dirichletForm_comp_le {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) :
    κ.dirichletForm π (φ ∘ f) ≤ κ.dirichletForm π f := by
  simp only [dirichletForm_def, Function.comp_apply]
  refine div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_) zero_le_two
  have h := hφ.dist_le_mul (f x) (f y)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sq_le_sq.2 h) measureReal_nonneg)
    measureReal_nonneg

/-- Splitting a function into its positive and negative parts does not increase the Dirichlet
form: `E(f⁺) + E(f⁻) ≤ E(f)`. -/
theorem dirichletForm_posPart_add_dirichletForm_negPart_le :
    κ.dirichletForm π f⁺ + κ.dirichletForm π f⁻ ≤ κ.dirichletForm π f := by
  simp only [dirichletForm_def, ← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_) zero_le_two
  rw [← add_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
    measureReal_nonneg
  simp only [Pi.posPart_apply, Pi.negPart_apply]
  rcases le_total (f x) 0 with hx | hx <;> rcases le_total (f y) 0 with hy | hy <;>
    simp only [posPart_of_nonpos, posPart_of_nonneg, negPart_of_nonpos, negPart_of_nonneg, hx,
      hy] <;>
    nlinarith

/-- The Dirichlet form is continuous in the function. -/
@[fun_prop]
theorem continuous_dirichletForm : Continuous (κ.dirichletForm π) := by
  simp only [funext (dirichletForm_def κ π)]
  fun_prop

/-- The lazy chain has half the Dirichlet form of `κ`, for every measure `π`. -/
@[simp]
theorem dirichletForm_lazyKernel [MeasurableSingletonClass S] :
    (lazyKernel κ).dirichletForm π f = κ.dirichletForm π f / 2 := by
  simp only [dirichletForm_def, div_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : x = y
  · simp [hxy]
  · rw [lazyKernel_real_apply_of_notMem κ (measurableSet_singleton y)
      (Set.notMem_singleton_iff.2 hxy)]
    ring

end DirichletForm

section BilinForm

/-- The bilinear Dirichlet form `E(f, g) = ½ Σ_{x,y} (f x - f y) (g x - g y) π {x} κ x {y}` of a
kernel `κ` and a measure `π` on a finite state space. Its diagonal is the Dirichlet form
`E(f) = E(f, f)`. -/
def dirichletBilinForm (κ : Kernel S S) (π : Measure S) : LinearMap.BilinForm ℝ (S → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun f g => (∑ x, ∑ y, (f x - f y) * (g x - g y) * π.real {x} * (κ x).real {y}) / 2)
    (fun _ _ _ => by
      simp only [Pi.add_apply, Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    (fun _ _ _ => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    (fun _ _ _ => by
      simp only [Pi.add_apply, Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    (fun _ _ _ => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

variable (κ : Kernel S S) (π : Measure S) (f g : S → ℝ)

/-- The defining formula of the bilinear Dirichlet form. -/
theorem dirichletBilinForm_apply :
    κ.dirichletBilinForm π f g =
      (∑ x, ∑ y, (f x - f y) * (g x - g y) * π.real {x} * (κ x).real {y}) / 2 := (rfl)

/-- The diagonal of the bilinear Dirichlet form is the Dirichlet form. -/
@[simp]
theorem dirichletBilinForm_self : κ.dirichletBilinForm π f f = κ.dirichletForm π f := by
  simp only [dirichletBilinForm_apply, dirichletForm_def, sq]

/-- The bilinear Dirichlet form is symmetric. -/
theorem dirichletBilinForm_comm : κ.dirichletBilinForm π f g = κ.dirichletBilinForm π g f := by
  simp only [dirichletBilinForm_apply, mul_comm (f _ - f _) (g _ - g _)]

/-- The bilinear Dirichlet form is a symmetric bilinear form. -/
theorem isSymm_dirichletBilinForm : (κ.dirichletBilinForm π).IsSymm :=
  LinearMap.BilinForm.isSymm_def.2 (dirichletBilinForm_comm κ π)

/-- The bilinear Dirichlet form vanishes when its second argument is constant. -/
@[simp]
theorem dirichletBilinForm_const_right (c : ℝ) : κ.dirichletBilinForm π f (fun _ => c) = 0 := by
  simp [dirichletBilinForm_apply]

/-- The bilinear Dirichlet form vanishes when its first argument is constant. -/
@[simp]
theorem dirichletBilinForm_const_left (c : ℝ) : κ.dirichletBilinForm π (fun _ => c) f = 0 := by
  simp [dirichletBilinForm_apply]

/-- Polarization: `E(f + g) = E(f) + 2 E(f, g) + E(g)`. -/
theorem dirichletForm_add :
    κ.dirichletForm π (f + g) =
      κ.dirichletForm π f + 2 * κ.dirichletBilinForm π f g + κ.dirichletForm π g := by
  simp only [← dirichletBilinForm_self, map_add, LinearMap.add_apply,
    dirichletBilinForm_comm κ π g f]
  ring

/-- Polarization: `E(f - g) = E(f) - 2 E(f, g) + E(g)`. -/
theorem dirichletForm_sub :
    κ.dirichletForm π (f - g) =
      κ.dirichletForm π f - 2 * κ.dirichletBilinForm π f g + κ.dirichletForm π g := by
  rw [sub_eq_add_neg, dirichletForm_add, map_neg, dirichletForm_neg]
  ring

/-- **The Stroock–Varopoulos inequality.** For a nonnegative function `g` and `1 ≤ q`,
`4 (q - 1) / q² · E(g ^ (q / 2)) ≤ E(g, g ^ (q - 1))`, for every kernel and every measure. -/
theorem mul_dirichletForm_rpow_div_two_le_dirichletBilinForm {g : S → ℝ} (hg : 0 ≤ g) {q : ℝ}
    (hq : 1 ≤ q) :
    4 * (q - 1) / q ^ 2 * κ.dirichletForm π (fun x => g x ^ (q / 2)) ≤
      κ.dirichletBilinForm π g (fun x => g x ^ (q - 1)) := by
  rw [dirichletForm_def, dirichletBilinForm_apply, mul_div_assoc']
  simp only [Finset.mul_sum, ← mul_assoc]
  gcongr (∑ x, ∑ y, ?_ * _ * _) / _ with x _ y _
  rw [mul_comm (g x - g y)]
  exact Real.mul_sq_rpow_div_two_sub_rpow_div_two_le (hg y) (hg x) hq

/-- **Picone's inequality.** For a nonnegative function `u` and a function `f` vanishing wherever
`u` does, `E(f² / u, u) ≤ E(f)`, for every kernel and every measure. -/
theorem dirichletBilinForm_sq_div_le_dirichletForm {f u : S → ℝ} (hu : 0 ≤ u)
    (hfu : ∀ x, u x = 0 → f x = 0) :
    κ.dirichletBilinForm π (fun x => f x ^ 2 / u x) u ≤ κ.dirichletForm π f := by
  rw [dirichletForm_def, dirichletBilinForm_apply]
  gcongr (∑ x, ∑ y, ?_ * _ * _) / _ with x _ y _
  exact TauCeti.sq_div_sub_sq_div_mul_sub_le_sub_sq (hu x) (hu y) (hfu x) (hfu y)

end BilinForm

/-- The Dirichlet form of a kernel on `Bool` is
`(π₀ κ(false, true) + π₁ κ(true, false)) (f(false) - f(true))² / 2`, where `π₀ = π {false}` and
`π₁ = π {true}`. -/
theorem dirichletForm_bool (κ : Kernel Bool Bool) (π : Measure Bool) (f : Bool → ℝ) :
    κ.dirichletForm π f =
      (π.real {false} * (κ false).real {true} + π.real {true} * (κ true).real {false}) *
        (f false - f true) ^ 2 / 2 := by
  rw [dirichletForm_def]
  simp only [Fintype.sum_bool, sub_self]
  ring

section Invariant

/-- An observable that is almost everywhere constant under an invariant measure has zero
Dirichlet form. No normalization or Markov property is needed. -/
theorem Invariant.dirichletForm_eq_zero_of_ae_eq_const
    {κ : Kernel S S} {π : Measure S} (hπ : κ.Invariant π) {f : S → ℝ} {c : ℝ}
    (hf : f =ᵐ[π] fun _ => c) : κ.dirichletForm π f = 0 := by
  have hconst := ae_iff_of_countable.mp hf
  have htargets : ∀ᵐ x ∂π, ∀ᵐ y ∂κ x, f y = c :=
    Measure.ae_ae_of_ae_comp (by rw [hπ.def]; exact hf)
  have htarget := ae_iff_of_countable.mp htargets
  rw [dirichletForm_eq_zero_iff]
  intro x y
  by_cases hx : π {x} = 0
  · simp [measureReal_def, hx]
  by_cases hy : κ x {y} = 0
  · simp [measureReal_def, hy]
  · have hfy : f y = c := ae_iff_of_countable.mp (htarget x hx) y hy
    simp [hconst x hx, hfy]

variable [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}
  [IsFiniteMeasure π]

/-- For a Markov kernel with invariant measure `π`, the bilinear Dirichlet form is
`E(f, g) = ⟨f, g⟩_π - (⟨f, P g⟩_π + ⟨P f, g⟩_π) / 2`, where `⟨f, g⟩_π = Σ_x f x g x π {x}` and
`P` is the real transition matrix. -/
theorem Invariant.dirichletBilinForm_eq_sum_sub_sum_mulVec (hπ : κ.Invariant π) (f g : S → ℝ) :
    κ.dirichletBilinForm π f g = ∑ x, f x * g x * π.real {x} -
      (∑ x, f x * (κ.transitionMatrix *ᵥ g) x * π.real {x} +
        ∑ x, (κ.transitionMatrix *ᵥ f) x * g x * π.real {x}) / 2 := by
  -- Expand the product and sum the four terms using the row sums and the invariance of `π`.
  have hfg : ∑ x, ∑ y, f x * g y * π.real {x} * (κ x).real {y} =
      ∑ x, f x * (κ.transitionMatrix *ᵥ g) x * π.real {x} := by
    simp only [Matrix.mulVec, dotProduct, transitionMatrix_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hgf : ∑ x, ∑ y, f y * g x * π.real {x} * (κ x).real {y} =
      ∑ x, (κ.transitionMatrix *ᵥ f) x * g x * π.real {x} := by
    simp only [Matrix.mulVec, dotProduct, transitionMatrix_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hexp : ∑ x, ∑ y, (f x - f y) * (g x - g y) * π.real {x} * (κ x).real {y} =
      ∑ x, ∑ y, f x * g x * π.real {x} * (κ x).real {y} -
        ∑ x, ∑ y, f x * g y * π.real {x} * (κ x).real {y} -
          ∑ x, ∑ y, f y * g x * π.real {x} * (κ x).real {y} +
            ∑ x, ∑ y, f y * g y * π.real {x} * (κ x).real {y} := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [dirichletBilinForm_apply, hexp, sum_sum_mul_measureReal_left,
    hπ.sum_sum_mul_measureReal_right (fun y => f y * g y), hfg, hgf]
  ring

/-- For a Markov kernel with invariant measure `π`, the Dirichlet form is
`E(f) = ⟨f, f⟩_π - ⟨f, P f⟩_π`, where `⟨f, g⟩_π = Σ_x f x g x π {x}` and `P` is the real
transition matrix. -/
theorem Invariant.dirichletForm_eq_sum_sub_sum_mulVec (hπ : κ.Invariant π) (f : S → ℝ) :
    κ.dirichletForm π f =
      ∑ x, f x * f x * π.real {x} - ∑ x, f x * (κ.transitionMatrix *ᵥ f) x * π.real {x} := by
  rw [← dirichletBilinForm_self, hπ.dirichletBilinForm_eq_sum_sub_sum_mulVec]
  simp only [mul_comm ((κ.transitionMatrix *ᵥ f) _) (f _)]
  ring

/-- For a Markov kernel reversible with respect to `π`, the bilinear Dirichlet form is the form of
the self-adjoint operator `1 - P` on `ℓ²(π)`: `E(f, g) = ⟨f, g⟩_π - ⟨f, P g⟩_π`. -/
theorem IsReversible.dirichletBilinForm_eq_sum_sub_sum_mulVec (hrev : κ.IsReversible π)
    (f g : S → ℝ) :
    κ.dirichletBilinForm π f g =
      ∑ x, f x * g x * π.real {x} - ∑ x, f x * (κ.transitionMatrix *ᵥ g) x * π.real {x} := by
  rw [hrev.invariant.dirichletBilinForm_eq_sum_sub_sum_mulVec,
    hrev.sum_transitionMatrix_mulVec_mul f g]
  ring

/-- **A weighted `L²` bound from a supersolution.** Let `κ` be reversible with respect to `π`, let
`u ≥ 0`, and let `f` vanish wherever `u` does. If `w x + (P u) x ≤ u x` at every state `x` with
`f x ≠ 0`, then `Σ_x π {x} w x f x ² / u x ≤ E(f)`. -/
theorem IsReversible.sum_mul_sq_div_le_dirichletForm (hrev : κ.IsReversible π)
    {f u w : S → ℝ} (hu : 0 ≤ u) (hfu : ∀ x, u x = 0 → f x = 0)
    (hw : ∀ x, f x ≠ 0 → w x + (κ.transitionMatrix *ᵥ u) x ≤ u x) :
    ∑ x, π.real {x} * (w x * f x ^ 2 / u x) ≤ κ.dirichletForm π f := by
  refine le_trans ?_ (dirichletBilinForm_sq_div_le_dirichletForm κ π hu hfu)
  rw [hrev.dirichletBilinForm_eq_sum_sub_sum_mulVec, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases eq_or_ne (f x) 0 with hx | hx
  · simp [hx]
  calc π.real {x} * (w x * f x ^ 2 / u x) = π.real {x} * (f x ^ 2 / u x) * w x := by ring
    _ ≤ π.real {x} * (f x ^ 2 / u x) * (u x - (κ.transitionMatrix *ᵥ u) x) := by
        have := hu x
        gcongr
        · exact mul_nonneg measureReal_nonneg (div_nonneg (sq_nonneg _) this)
        · linarith [hw x hx]
    _ = _ := by ring

/-- For a Markov kernel reversible with respect to `π`, the Dirichlet form is the quadratic form
of the self-adjoint operator `1 - P` on `ℓ²(π)`, so
`E(g - u) = E(g) - 2 ⟨u - P u, g⟩_π + E(u)`. -/
theorem IsReversible.dirichletForm_sub (hrev : κ.IsReversible π) (g u : S → ℝ) :
    κ.dirichletForm π (g - u) = κ.dirichletForm π g -
      2 * ∑ x, π.real {x} * (u x - (κ.transitionMatrix *ᵥ u) x) * g x +
        κ.dirichletForm π u := by
  rw [Kernel.dirichletForm_sub, hrev.dirichletBilinForm_eq_sum_sub_sum_mulVec,
    ← Finset.sum_sub_distrib]
  congr 3
  exact Finset.sum_congr rfl fun x _ => by ring

/-- For a Markov kernel with invariant finite measure `π`, the Dirichlet form is at most twice
the variance: `E(f) ≤ 2 Var_π f`. -/
theorem Invariant.dirichletForm_le_two_mul_variance (hπ : κ.Invariant π) (f : S → ℝ) :
    κ.dirichletForm π f ≤ 2 * Var[f; π] := by
  rw [TauCeti.variance_fintype, dirichletForm_def]
  set m := ∫ x, f x ∂π
  set g : S → ℝ := fun x => (f x - m) ^ 2
  -- Bound `(f x - f y) ^ 2 ≤ 2 g x + 2 g y` and sum using the row sums and invariance of `π`.
  calc (∑ x, ∑ y, (f x - f y) ^ 2 * π.real {x} * (κ x).real {y}) / 2
      ≤ (∑ x, ∑ y, (2 * g x + 2 * g y) * π.real {x} * (κ x).real {y}) / 2 := by
        gcongr (∑ x, ∑ y, ?_ * _ * _) / _ with x _ y _
        nlinarith [sq_nonneg (f x - m + (f y - m))]
    _ = ∑ x, ∑ y, g x * π.real {x} * (κ x).real {y} +
          ∑ x, ∑ y, g y * π.real {x} * (κ x).real {y} := by
        simp only [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ = 2 * ∑ x, π.real {x} * g x := by
        rw [sum_sum_mul_measureReal_left, hπ.sum_sum_mul_measureReal_right, ← two_mul]
        simp only [mul_comm (g _)]

end Invariant

section Poisson

open Finset

variable [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}
  [IsFiniteMeasure π]

/-- For an invariant finite measure `π` of a Markov kernel and a solution `g` of the Poisson
equation `g - P g = f - E_π f`, where `E_π f = ∫ f dπ`, the Dirichlet form of `g` is the covariance
`Σ_x π {x} (g x - E_π g) (f x - E_π f)` of `g` and `f` under `π`. -/
theorem Invariant.dirichletForm_eq_sum_of_poisson (hπ : κ.Invariant π) {f g : S → ℝ}
    (hg : ∀ x, g x - (κ.transitionMatrix *ᵥ g) x = f x - ∫ y, f y ∂π) :
    κ.dirichletForm π g =
      ∑ x, π.real {x} * (g x - ∫ y, g y ∂π) * (f x - ∫ y, f y ∂π) := by
  -- By invariance `g` and `P g` have the same integral, so `f - E_π f = g - P g` has integral `0`.
  have h0 : ∑ x, π.real {x} * (f x - ∫ y, f y ∂π) = 0 := by
    have h := hπ.integral_transitionMatrix_mulVec g
    simp only [integral_fintype Integrable.of_finite, smul_eq_mul] at h
    simp only [← hg, mul_sub, sum_sub_distrib, h, sub_self]
  rw [hπ.dirichletForm_eq_sum_sub_sum_mulVec, ← sum_sub_distrib]
  calc ∑ x, (g x * g x * π.real {x} - g x * (κ.transitionMatrix *ᵥ g) x * π.real {x})
      = ∑ x, π.real {x} * g x * (f x - ∫ y, f y ∂π) := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [← hg x]
        ring
    _ = ∑ x, π.real {x} * (g x - ∫ y, g y ∂π) * (f x - ∫ y, f y ∂π) +
          (∫ y, g y ∂π) * ∑ x, π.real {x} * (f x - ∫ y, f y ∂π) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun x _ ↦ by ring
    _ = _ := by rw [h0, mul_zero, add_zero]

/-- For an invariant finite measure `π` of a Markov kernel and a solution `g` of the Poisson
equation `g - P g = f - E_π f`, Cauchy–Schwarz bounds the squared Dirichlet form of `g` by the
product of the variances of `g` and `f`. -/
theorem Invariant.dirichletForm_sq_le_variance_mul_variance_of_poisson (hπ : κ.Invariant π)
    {f g : S → ℝ} (hg : ∀ x, g x - (κ.transitionMatrix *ᵥ g) x = f x - ∫ y, f y ∂π) :
    κ.dirichletForm π g ^ 2 ≤ Var[g; π] * Var[f; π] := by
  rw [hπ.dirichletForm_eq_sum_of_poisson hg, TauCeti.variance_fintype,
    TauCeti.variance_fintype]
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ ↦ by positivity)
    (fun x _ ↦ by positivity) fun x _ ↦ le_of_eq (by ring)

end Poisson

section Const

variable [MeasurableSingletonClass S] (π : Measure S) [IsProbabilityMeasure π]

/-- The Dirichlet form of the kernel all of whose rows are `π`, the chain of independent draws
from `π`, is the variance under `π`. -/
@[simp]
theorem dirichletForm_const_kernel (f : S → ℝ) :
    (Kernel.const S π).dirichletForm π f = Var[f; π] := by
  -- Both sides are `E_π[f ^ 2] - (E_π f) ^ 2`.
  rw [(invariant_const π).dirichletForm_eq_sum_sub_sum_mulVec, transitionMatrix_mulVec,
    variance_eq_sub MemLp.of_discrete]
  simp only [const_apply, integral_fintype Integrable.of_finite, smul_eq_mul, Pi.pow_apply, sq,
    Finset.sum_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun x _ => by ring

end Const

section Indicator

variable [MeasurableSingletonClass S] {κ : Kernel S S} {π : Measure S}

/-- The Dirichlet form of the indicator of `A` is the average `(Q(A, Aᶜ) + Q(Aᶜ, A)) / 2` of the
edge masses of the transitions across the boundary of `A`, where `Q = π ⊗ₘ κ`. -/
theorem dirichletForm_indicator_one [IsFiniteKernel κ] [IsFiniteMeasure π] (A : Set S) :
    κ.dirichletForm π (A.indicator 1) =
      ((π ⊗ₘ κ).real (A ×ˢ Aᶜ) + (π ⊗ₘ κ).real (Aᶜ ×ˢ A)) / 2 := by
  rw [dirichletForm_def, Measure.measureReal_compProd_prod, Measure.measureReal_compProd_prod,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy]

/-- For an invariant finite measure `π` of a Markov kernel, the Dirichlet form of the indicator of
`A` is the edge mass `Q(A, Aᶜ)` of the transitions out of `A`. -/
theorem Invariant.dirichletForm_indicator_one [IsMarkovKernel κ] [IsFiniteMeasure π]
    (hπ : κ.Invariant π) (A : Set S) :
    κ.dirichletForm π (A.indicator 1) = (π ⊗ₘ κ).real (A ×ˢ Aᶜ) := by
  rw [Kernel.dirichletForm_indicator_one, measureReal_def, measureReal_def,
    ← hπ.compProd_prod_compl_comm A.toFinite.measurableSet]
  ring

end Indicator

section SpectralGap

/-- The spectral gap `γ` of a kernel `κ` for a measure `π` on a finite state space: the infimum of
the Rayleigh quotients `E(f) / Var_π f` over the functions `f` with `Var_π f ≠ 0`. It is the junk
value `0` when every function has variance `0`, as happens when `π` is a point mass. -/
def spectralGap (κ : Kernel S S) (π : Measure S) : ℝ :=
  sInf ((fun f => κ.dirichletForm π f / Var[f; π]) '' {f | Var[f; π] ≠ 0})

/-- The defining formula of the spectral gap. -/
theorem spectralGap_def (κ : Kernel S S) (π : Measure S) :
    κ.spectralGap π = sInf ((fun f => κ.dirichletForm π f / Var[f; π]) '' {f | Var[f; π] ≠ 0}) :=
  (rfl)

variable {κ : Kernel S S} {π : Measure S}

/-- The Rayleigh quotients defining the spectral gap are bounded below by `0`. -/
private theorem bddBelow_dirichletForm_div_variance :
    BddBelow ((fun f => κ.dirichletForm π f / Var[f; π]) '' {f | Var[f; π] ≠ 0}) :=
  ⟨0, by
    rintro _ ⟨f, -, rfl⟩
    exact div_nonneg (dirichletForm_nonneg κ π f) (variance_nonneg f π)⟩

/-- The spectral gap is nonnegative. -/
theorem spectralGap_nonneg : 0 ≤ κ.spectralGap π :=
  Real.sInf_nonneg fun _ ⟨f, _, hf⟩ => hf ▸ div_nonneg (dirichletForm_nonneg κ π f)
    (variance_nonneg f π)

/-- The spectral gap is at most the Rayleigh quotient of every function of nonzero variance. -/
theorem spectralGap_le_dirichletForm_div_variance {f : S → ℝ} (hf : Var[f; π] ≠ 0) :
    κ.spectralGap π ≤ κ.dirichletForm π f / Var[f; π] :=
  csInf_le bddBelow_dirichletForm_div_variance ⟨f, hf, rfl⟩

/-- A lower bound for all Rayleigh quotients is a lower bound for the spectral gap, provided some
function has nonzero variance. -/
theorem le_spectralGap {c : ℝ} (h : ∃ f : S → ℝ, Var[f; π] ≠ 0)
    (hc : ∀ f : S → ℝ, Var[f; π] ≠ 0 → c ≤ κ.dirichletForm π f / Var[f; π]) :
    c ≤ κ.spectralGap π := by
  obtain ⟨f, hf⟩ := h
  exact le_csInf ⟨_, f, hf, rfl⟩ fun _ ⟨g, hg, hgc⟩ => hgc ▸ hc g hg

/-- If every function has variance `0`, the spectral gap is the junk value `0`. -/
theorem spectralGap_eq_zero_of_forall_variance_eq_zero (h : ∀ f : S → ℝ, Var[f; π] = 0) :
    κ.spectralGap π = 0 := by
  have hempty : {f : S → ℝ | Var[f; π] ≠ 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun f hf => hf (h f)
  rw [spectralGap_def, hempty, Set.image_empty, Real.sInf_empty]

/-- The spectral gap of a subsingleton probability space is zero. -/
@[simp]
theorem spectralGap_eq_zero_of_subsingleton [Subsingleton S] [IsProbabilityMeasure π] :
    κ.spectralGap π = 0 :=
  spectralGap_eq_zero_of_forall_variance_eq_zero fun f => by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure π
    rw [show f = fun _ => f x from funext fun y => congrArg f (Subsingleton.elim y x)]
    simp [variance_eq_sub (memLp_const _)]

/-- If the Dirichlet form vanishes identically, so does the spectral gap. -/
theorem spectralGap_eq_zero_of_forall_dirichletForm_eq_zero
    (h : ∀ f : S → ℝ, κ.dirichletForm π f = 0) : κ.spectralGap π = 0 := by
  by_cases h' : ∃ f : S → ℝ, Var[f; π] ≠ 0
  · obtain ⟨f, hf⟩ := h'
    exact le_antisymm (by simpa [h f] using spectralGap_le_dirichletForm_div_variance (κ := κ) hf)
      spectralGap_nonneg
  · push Not at h'
    exact spectralGap_eq_zero_of_forall_variance_eq_zero h'

/-- The spectral gap for a finite measure of total mass different from `1` is `0`: either the
measure is zero, or the constant `1` has nonzero variance and Dirichlet form `0`. -/
theorem spectralGap_eq_zero_of_measureReal_univ_ne_one [IsFiniteMeasure π]
    (hπ : π.real Set.univ ≠ 1) : κ.spectralGap π = 0 := by
  rcases eq_or_ne π 0 with rfl | h0
  · exact spectralGap_eq_zero_of_forall_variance_eq_zero fun f => by simp
  · have h1 : Var[fun _ : S => (1 : ℝ); π] ≠ 0 := by
      have := NeZero.mk h0
      rw [Measure.variance_const, one_pow, one_mul]
      exact mul_ne_zero measureReal_univ_ne_zero (pow_ne_zero 2 (sub_ne_zero.2 hπ.symm))
    exact le_antisymm (by simpa using spectralGap_le_dirichletForm_div_variance (κ := κ) h1)
      spectralGap_nonneg

/-- **Poincaré inequality**: every function satisfies `γ Var_π f ≤ E(f)`. -/
theorem spectralGap_mul_variance_le_dirichletForm (f : S → ℝ) :
    κ.spectralGap π * Var[f; π] ≤ κ.dirichletForm π f := by
  rcases eq_or_ne Var[f; π] 0 with hf | hf
  · rw [hf, mul_zero]
    exact dirichletForm_nonneg κ π f
  · exact (le_div_iff₀ ((variance_nonneg f π).lt_of_ne' hf)).1
      (spectralGap_le_dirichletForm_div_variance hf)

/-- **The equality case of the Poincaré inequality.** For every kernel `κ` and every finite measure
`π`, if `E(f) = γ Var_π f`, then `E(g, f) = γ Cov_π(g, f)` for every `g`. -/
theorem dirichletBilinForm_eq_spectralGap_mul_covariance_of_dirichletForm_eq
    [MeasurableSingletonClass S] [IsFiniteMeasure π] {f : S → ℝ}
    (hf : κ.dirichletForm π f = κ.spectralGap π * Var[f; π]) (g : S → ℝ) :
    κ.dirichletBilinForm π g f = κ.spectralGap π * cov[g, f; π] := by
  -- `E - γ Var` is nonnegative along `f + t g` and `0` at `t = 0`.
  have hquad (t : ℝ) : 0 ≤ (κ.dirichletForm π g - κ.spectralGap π * Var[g; π]) * (t * t) +
      2 * (κ.dirichletBilinForm π g f - κ.spectralGap π * cov[g, f; π]) * t + 0 := by
    have h := spectralGap_mul_variance_le_dirichletForm (κ := κ) (π := π) (f + t • g)
    simp only [variance_add MemLp.of_discrete MemLp.of_discrete, dirichletForm_add, variance_smul,
      covariance_smul_right, dirichletForm_smul, map_smul, smul_eq_mul] at h
    have hB := κ.dirichletBilinForm_comm π f g
    have hC := covariance_comm (μ := π) f g
    simp only [hB, hC, hf] at h
    linarith
  have hd := discrim_le_zero hquad
  rw [discrim, mul_zero, sub_zero] at hd
  linarith [pow_eq_zero_iff two_ne_zero |>.1 (hd.antisymm (sq_nonneg _))]

/-- **An `L²` bound from the spectral gap.** For every kernel `κ`, every probability measure `π`
and every function `f` vanishing on `B`, `γ · π(B) · ∫ f² dπ ≤ E(f)`. -/
theorem spectralGap_mul_measureReal_mul_integral_sq_le_dirichletForm [MeasurableSingletonClass S]
    [IsProbabilityMeasure π] {B : Set S} {f : S → ℝ} (hf : ∀ x ∈ B, f x = 0) :
    κ.spectralGap π * π.real B * ∫ x, f x ^ 2 ∂π ≤ κ.dirichletForm π f := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    (TauCeti.measureReal_mul_integral_sq_le_variance B.toFinite.measurableSet
      Measurable.of_discrete.aestronglyMeasurable hf)
    spectralGap_nonneg).trans (spectralGap_mul_variance_le_dirichletForm f)

/-- Every Rayleigh quotient is matched or beaten by a function of variance `1` whose values lie in
`[-R, R]` for `R = 1 + Σ_x (π {x})⁻¹`: center and normalize, then clamp to `[-R, R]`. -/
private theorem exists_variance_eq_one_dirichletForm_le [MeasurableSingletonClass S]
    [IsProbabilityMeasure π] {g : S → ℝ} (hg : Var[g; π] ≠ 0) :
    ∃ u : S → ℝ, Var[u; π] = 1 ∧ (∀ x, |u x| ≤ 1 + ∑ y, (π.real {y})⁻¹) ∧
      κ.dirichletForm π u ≤ κ.dirichletForm π g / Var[g; π] := by
  set R : ℝ := 1 + ∑ y, (π.real {y})⁻¹
  have hR₁ : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => by positivity)
  have hgpos : 0 < Var[g; π] := (variance_nonneg g π).lt_of_ne' hg
  set m := ∫ x, g x ∂π
  set u : S → ℝ := (√(Var[g; π]))⁻¹ • fun x => g x - m with hu
  have hvaru : Var[u; π] = 1 := by
    rw [hu, variance_smul, variance_sub_const Measurable.of_discrete.aestronglyMeasurable,
      inv_pow, Real.sq_sqrt hgpos.le, inv_mul_cancel₀ hg]
  -- On an atom `x`, `π {x} u x ^ 2 ≤ Var_π u = 1`, so `|u x| ≤ 1 + u x ^ 2 ≤ R`.
  have hu_le (x : S) (hx : π {x} ≠ 0) : |u x| ≤ R := by
    have hxpos : 0 < π.real {x} := ENNReal.toReal_pos hx (measure_ne_top _ _)
    have hux : u x ^ 2 = (g x - m) ^ 2 / Var[g; π] := by
      simp [hu, mul_pow, Real.sq_sqrt hgpos.le, div_eq_inv_mul]
    have hsq : π.real {x} * u x ^ 2 ≤ 1 := by
      rw [hux, mul_div_assoc', div_le_one hgpos, TauCeti.variance_fintype]
      exact Finset.single_le_sum (f := fun y => π.real {y} * (g y - m) ^ 2)
        (fun y _ => by positivity) (Finset.mem_univ x)
    have hinv : u x ^ 2 ≤ (π.real {x})⁻¹ := by
      rw [← one_div, le_div_iff₀ hxpos]
      linarith
    have hsum := Finset.single_le_sum (f := fun y => (π.real {y})⁻¹) (fun y _ => by positivity)
      (Finset.mem_univ x)
    nlinarith [sq_abs (u x), abs_nonneg (u x)]
  set clamp : ℝ → ℝ := fun a => max (-R) (min R a)
  have hclamp : LipschitzWith 1 clamp := (LipschitzWith.id.const_min R).const_max (-R)
  refine ⟨clamp ∘ u, ?_, fun x => abs_le.2 ⟨le_max_left _ _, max_le (by linarith)
    (min_le_left _ _)⟩, ?_⟩
  · -- Clamping does not move `u` on the atoms of `π`, so it keeps the variance.
    rw [← hvaru]
    refine variance_congr (ae_iff_of_countable.2 fun x hx => ?_)
    have := abs_le.1 (hu_le x hx)
    simp only [Function.comp_apply, clamp, min_eq_right this.2, max_eq_right this.1]
  · calc κ.dirichletForm π (clamp ∘ u) ≤ κ.dirichletForm π u :=
          dirichletForm_comp_le κ π u hclamp
      _ = κ.dirichletForm π g / Var[g; π] := by
          rw [hu, dirichletForm_smul, dirichletForm_sub_const, inv_pow,
            Real.sq_sqrt hgpos.le, inv_mul_eq_div]

/-- For a probability measure `π`, the infimum defining the spectral gap is attained as soon as
some function has nonzero variance. -/
theorem exists_dirichletForm_div_variance_eq_spectralGap [MeasurableSingletonClass S]
    [IsProbabilityMeasure π] (h : ∃ f : S → ℝ, Var[f; π] ≠ 0) :
    ∃ f, Var[f; π] ≠ 0 ∧ κ.dirichletForm π f / Var[f; π] = κ.spectralGap π := by
  -- Minimize `E` over the compact set `K` of functions of variance `1` with values in `[-R, R]`.
  set R : ℝ := 1 + ∑ x, (π.real {x})⁻¹
  set K : Set (S → ℝ) := {f | Var[f; π] = 1} ∩ Set.Icc (fun _ => -R) (fun _ => R)
  have hK : IsCompact K := by
    refine isCompact_Icc.inter_left (isClosed_eq ?_ continuous_const)
    simp only [TauCeti.variance_fintype, integral_fintype Integrable.of_finite, smul_eq_mul]
    fun_prop
  have key (g : S → ℝ) (hg : Var[g; π] ≠ 0) :
      ∃ u ∈ K, κ.dirichletForm π u ≤ κ.dirichletForm π g / Var[g; π] := by
    obtain ⟨u, hvar, hbd, hle⟩ := exists_variance_eq_one_dirichletForm_le (κ := κ) hg
    exact ⟨u, ⟨hvar, fun x => (abs_le.1 (hbd x)).1, fun x => (abs_le.1 (hbd x)).2⟩, hle⟩
  obtain ⟨g, hg⟩ := h
  obtain ⟨u, huK, -⟩ := key g hg
  obtain ⟨f, hfK, hmin⟩ := hK.exists_isMinOn ⟨u, huK⟩ (continuous_dirichletForm κ π).continuousOn
  have hf : Var[f; π] = 1 := hfK.1
  refine ⟨f, by simp [hf], le_antisymm ?_ ?_⟩
  · refine le_spectralGap ⟨g, hg⟩ fun g hg => ?_
    obtain ⟨u, huK, hle⟩ := key g hg
    rw [hf, div_one]
    exact (hmin huK).trans hle
  · exact spectralGap_le_dirichletForm_div_variance (by simp [hf])

/-- If the probability measure `π` is not a point mass, the kernel all of whose rows are `π`, the
chain of independent draws from `π`, has spectral gap `1`. -/
theorem spectralGap_const [MeasurableSingletonClass S] (π : Measure S) [IsProbabilityMeasure π]
    (hπ : ∀ x, π.real {x} < 1) : (Kernel.const S π).spectralGap π = 1 := by
  obtain ⟨f, hf, hγ⟩ := exists_dirichletForm_div_variance_eq_spectralGap (κ := Kernel.const S π)
    (TauCeti.exists_variance_ne_zero_of_forall_measureReal_singleton_lt_one π hπ)
  rw [← hγ, dirichletForm_const_kernel, div_self hf]

/-- For a Markov kernel with invariant finite measure `π`, the spectral gap is at most `2`. -/
theorem Invariant.spectralGap_le_two [MeasurableSingletonClass S] [IsMarkovKernel κ]
    [IsFiniteMeasure π] (hπ : κ.Invariant π) : κ.spectralGap π ≤ 2 := by
  by_cases h : ∃ f : S → ℝ, Var[f; π] ≠ 0
  · obtain ⟨f, hf⟩ := h
    have hpos : 0 < Var[f; π] := (variance_nonneg f π).lt_of_ne' hf
    exact (spectralGap_le_dirichletForm_div_variance hf).trans
      ((div_le_iff₀ hpos).2 (hπ.dirichletForm_le_two_mul_variance f))
  · push Not at h
    rw [spectralGap_eq_zero_of_forall_variance_eq_zero h]
    norm_num

/-- The lazy chain has half the spectral gap of `κ`. -/
@[simp]
theorem spectralGap_lazyKernel [MeasurableSingletonClass S] :
    (lazyKernel κ).spectralGap π = κ.spectralGap π / 2 := by
  have himage : (fun f => (lazyKernel κ).dirichletForm π f / Var[f; π]) '' {f | Var[f; π] ≠ 0} =
      (2⁻¹ : ℝ) • ((fun f => κ.dirichletForm π f / Var[f; π]) '' {f | Var[f; π] ≠ 0}) := by
    rw [← Set.image_smul, Set.image_image]
    refine Set.image_congr fun f _ => ?_
    rw [dirichletForm_lazyKernel, smul_eq_mul]
    ring
  rw [spectralGap_def, himage, Real.sInf_smul_of_nonneg (by norm_num), smul_eq_mul,
    ← spectralGap_def, inv_mul_eq_div]

/-- If the Dirichlet form is `c` times the variance for every function, and some function has
nonzero variance, then the spectral gap is `c`. -/
theorem spectralGap_eq_of_dirichletForm_eq_mul_variance {c : ℝ}
    (h : ∃ f : S → ℝ, Var[f; π] ≠ 0) (hE : ∀ f, κ.dirichletForm π f = c * Var[f; π]) :
    κ.spectralGap π = c := by
  obtain ⟨f, hf⟩ := h
  refine le_antisymm ?_ (le_spectralGap ⟨f, hf⟩ fun g hg => ?_)
  · simpa [hE f, hf] using spectralGap_le_dirichletForm_div_variance (κ := κ) hf
  · rw [hE, mul_div_cancel_right₀ _ hg]

/-- The spectral gap of a kernel on `Bool` under a probability measure `π` is
`(π₀ κ(false, true) + π₁ κ(true, false)) / (2 π₀ π₁)`, where `π₀ = π {false}` and
`π₁ = π {true}`. When `π` is a point mass, both sides are the junk value `0`. -/
theorem spectralGap_bool (κ : Kernel Bool Bool) (π : Measure Bool) [IsProbabilityMeasure π] :
    κ.spectralGap π =
      (π.real {false} * (κ false).real {true} + π.real {true} * (κ true).real {false}) /
        (2 * (π.real {false} * π.real {true})) := by
  rcases eq_or_ne (π.real {false} * π.real {true}) 0 with hp | hp
  · rw [hp, mul_zero, div_zero]
    exact spectralGap_eq_zero_of_forall_variance_eq_zero fun f => by
      rw [Measure.variance_bool, hp, zero_mul]
  · refine spectralGap_eq_of_dirichletForm_eq_mul_variance
      ⟨fun b => if b then 1 else 0, by simpa [Measure.variance_bool] using hp⟩ fun f => ?_
    rw [dirichletForm_bool, Measure.variance_bool, div_mul_eq_mul_div,
      div_eq_div_iff two_ne_zero (mul_ne_zero two_ne_zero hp)]
    ring

/-- **Comparison of spectral gaps.** Let `π` be invariant for the Markov kernel `κ`, and let `π'`
be a probability measure with `π` absolutely continuous with respect to `π'`.
If `E'(f) ≤ a E(f)` for every `f`, where `E` and
`E'` are the Dirichlet forms of `(κ, π)` and `(κ', π')`, then
`γ' ≤ (max_x π {x} / π' {x}) · a · γ`. -/
theorem spectralGap_le_of_dirichletForm_le [MeasurableSingletonClass S] [IsMarkovKernel κ]
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) {κ' : Kernel S S} {π' : Measure S}
    [IsProbabilityMeasure π'] (hππ' : π ≪ π') {a : ℝ}
    (hE : ∀ f, κ'.dirichletForm π' f ≤ a * κ.dirichletForm π f) :
    κ'.spectralGap π' ≤ (⨆ x, π.real {x} / π'.real {x}) * a * κ.spectralGap π := by
  rcases le_or_gt 0 a with ha | ha
  swap
  · obtain ⟨hform, hform'⟩ := dirichletForms_eq_zero_of_neg ha hE
    rw [spectralGap_eq_zero_of_forall_dirichletForm_eq_zero hform,
      spectralGap_eq_zero_of_forall_dirichletForm_eq_zero hform', mul_zero]
  set M := ⨆ x, π.real {x} / π'.real {x}
  have hVar (f : S → ℝ) : Var[f; π] ≤ M * Var[f; π'] :=
    TauCeti.variance_le_mul_variance_of_measureReal_le
      (π.measureReal_singleton_le_iSup_div_mul π' hππ') f
  by_cases h : ∃ f : S → ℝ, Var[f; π] ≠ 0
  · -- Test `γ'` on a function `f` attaining `γ`.
    obtain ⟨f, hf, hγ⟩ := exists_dirichletForm_div_variance_eq_spectralGap (κ := κ) h
    have hV : 0 < Var[f; π] := (variance_nonneg f π).lt_of_ne' hf
    have hV' : 0 < Var[f; π'] := (variance_nonneg f π').lt_of_ne' fun h0 => by
      simpa [h0] using hV.trans_le (hVar f)
    refine (spectralGap_le_dirichletForm_div_variance hV'.ne').trans ?_
    rw [← hγ, div_le_iff₀ hV']
    have hE₀ := dirichletForm_nonneg κ π f
    calc κ'.dirichletForm π' f ≤ a * κ.dirichletForm π f := hE f
      _ ≤ a * κ.dirichletForm π f * (M * Var[f; π'] / Var[f; π]) :=
          le_mul_of_one_le_right (mul_nonneg ha hE₀) ((one_le_div hV).2 (hVar f))
      _ = M * a * (κ.dirichletForm π f / Var[f; π]) * Var[f; π'] := by ring
  · -- If every function has `π`-variance `0`, then `E ≤ 2 Var_π = 0`, so `E' = 0` and `γ' = 0`.
    push Not at h
    rw [spectralGap_eq_zero_of_forall_variance_eq_zero h, mul_zero]
    have h₀ (f : S → ℝ) : κ.dirichletForm π f = 0 := le_antisymm
      (by simpa [h f] using hπ.dirichletForm_le_two_mul_variance f) (dirichletForm_nonneg κ π f)
    exact (spectralGap_eq_zero_of_forall_dirichletForm_eq_zero
      (dirichletForm_eq_zero_of_forall_eq_zero_of_le_mul hE h₀)).le

end SpectralGap

section Positivity

variable [MeasurableSingletonClass S] [DecidableEq S] {κ : Kernel S S} {π : Measure S}
  [IsProbabilityMeasure π]

/-- Let `π` be a stationary probability of a kernel such that `1 - P + Π` is invertible (for
instance an irreducible Markov kernel). Then a function of Dirichlet form `0` has `π`-variance
`0`. -/
theorem Invariant.variance_eq_zero_of_dirichletForm_eq_zero (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) {g : S → ℝ}
    (hg : κ.dirichletForm π g = 0) : Var[g; π] = 0 := by
  -- The row vector `μ = π (g - E_π g)` is killed by `1 - P + Π` from the left, so it vanishes.
  set c := ∫ y, g y ∂π
  set μ : S → ℝ := fun x => π.real {x} * (g x - c)
  have hterm := (dirichletForm_eq_zero_iff κ π g).1 hg
  have hμP : μ ᵥ* κ.transitionMatrix = μ := by
    funext y
    have hy := congrFun hπ.vecMul_transitionMatrix y
    simp only [Matrix.vecMul, dotProduct, transitionMatrix_apply] at hy ⊢
    -- Along every transition `x → y` charged by `π`, `g x = g y`.
    have hxy (x : S) : π.real {x} * (g x - c) * (κ x).real {y} =
        π.real {x} * (κ x).real {y} * (g y - c) := by
      rcases mul_eq_zero.1 (hterm x y) with h | h
      · rcases mul_eq_zero.1 h with h | h
        · rw [sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)]
          ring
        · simp [h]
      · simp [h]
    simp only [μ, hxy, ← Finset.sum_mul, hy]
  have hμ : μ ᵥ* (1 - κ.transitionMatrix + π.stationaryMatrix) = 0 ᵥ*
      (1 - κ.transitionMatrix + π.stationaryMatrix) := by
    simp [Matrix.vecMul_add, Matrix.vecMul_sub, hμP, Measure.vecMul_stationaryMatrix, μ, c,
      TauCeti.sum_measureReal_mul_sub_integral]
  have hμ0 := Matrix.vecMul_injective_iff_isUnit.2 hA hμ
  rw [TauCeti.variance_fintype]
  refine Finset.sum_eq_zero fun x _ => ?_
  have := congrFun hμ0 x
  simp only [μ, Pi.zero_apply] at this
  rw [sq, ← mul_assoc, this, zero_mul]

/-- Let `π` be a stationary probability of a kernel such that `1 - P + Π` is invertible (for
instance an irreducible Markov kernel). If some function has nonzero `π`-variance, the spectral
gap is positive. -/
theorem Invariant.spectralGap_pos (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix))
    (h : ∃ f : S → ℝ, Var[f; π] ≠ 0) : 0 < κ.spectralGap π := by
  obtain ⟨g, hg, hγ⟩ := exists_dirichletForm_div_variance_eq_spectralGap (κ := κ) h
  refine spectralGap_nonneg.lt_of_ne fun h0 => hg ?_
  rw [← h0, div_eq_zero_iff, or_iff_left hg] at hγ
  exact hπ.variance_eq_zero_of_dirichletForm_eq_zero hA hγ

end Positivity

end ProbabilityTheory.Kernel
