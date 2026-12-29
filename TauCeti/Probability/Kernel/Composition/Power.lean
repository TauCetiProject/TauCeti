/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.CompMap
public import Mathlib.Probability.Kernel.Invariance
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Measure.GiryMonad

/-!
# Powers of s-finite, finite and Markov kernels

Iterating an s-finite kernel remains s-finite; iterating a uniformly finite kernel remains
uniformly finite. The latter permits taking finite transition masses, and thus nonnegative real
transition matrices, for every iterate.
Iterating a Markov kernel also preserves the probability normalization of every row.
A setwise limit of the powers pushed forward from an initial measure (in particular from a single
state) is invariant if the one-step probabilities also converge in integral. An invariant measure
`π` equals `π Set.univ • μ` if the total masses `(κ ^ n) x Set.univ` are uniformly dominated
`π`-almost everywhere by a `π`-integrable function and the transition probabilities converge to
`μ` on each measurable set `π`-almost everywhere.
In coupling from the past (`TauCeti.Probability.MarkovChain.CouplingFromThePast.Coalescence`)
and the Lindley recursion (`TauCeti.Probability.Queueing.Lindley.Stationary`), these criteria
identify the limiting law as the unique invariant probability measure.

Every power of a kernel preserves each of its invariant measures and keeps each subinvariant
measure (`κ ∘ₘ ν ≤ ν`) below itself. Consequently, for a subinvariant measure `π` and a
measurable set `A` with `κ x Aᶜ ≤ 1` for `π`-almost every `x ∈ Aᶜ`, the chain started from `π`
restricted to `A` has mass at most `t` times the one-step flow out of `A` outside `A` after `t`
steps. If the law of a measurable map `f` under each transition `η s` is `κ (f s)`, the same
holds for all powers of `η` and `κ`.

A space–time harmonic family `Λ : ℕ → α → E` into a real normed space,
`Λ n y = ∫ Λ (n + 1) dκ(y)`, satisfies `Λ n y = ∫ Λ (n + m) dκᵐ(y)` whenever `Λ (n + m)` is
integrable for `(κ ^ m) y` (`ProbabilityTheory.Kernel.eq_integral_pow_of_eq_integral_succ`).

The powers of a deterministic kernel are the deterministic kernels of the iterates, and a state
that one step keeps fixed is kept fixed by every power. Restricting
the Chapman–Kolmogorov integral to one intermediate state bounds `(κ ^ (m + n)) x s` below by
`(κ ^ m) x {y} * (κ ^ n) y s`; this is how positivity of multi-step transition masses propagates
along paths of states. On a countable space with measurable singletons, the discrete
Chapman–Kolmogorov identities `pow_add_apply_eq_sum` and `pow_add_apply_eq_tsum` expand
`(κ ^ (m + n)) a` as a weighted sum over the intermediate state.
-/

public section

namespace ProbabilityTheory

open MeasureTheory
open scoped ENNReal

section Monoid

variable {α : Type*} [MeasurableSpace α]

namespace Kernel

/-- The unit of the monoid of kernels `Kernel α α` is the identity kernel. -/
theorem one_def : (1 : Kernel α α) = Kernel.id := (rfl)

/-- The unit kernel returns the Dirac measure at the starting state. -/
@[simp] theorem one_apply (x : α) : (1 : Kernel α α) x = Measure.dirac x := by
  rw [one_def, id_apply]

/-- Multiplication in the monoid of kernels `Kernel α α` is composition. -/
theorem mul_def (κ η : Kernel α α) : κ * η = κ ∘ₖ η := (rfl)

variable (α) in
/-- Markov kernels form a submonoid of the monoid `Kernel α α`, whose multiplication is
composition. -/
def markovSubmonoid : Submonoid (Kernel α α) where
  carrier := {κ | IsMarkovKernel κ}
  mul_mem' {κ η} (_ : IsMarkovKernel κ) (_ : IsMarkovKernel η) := by
    rw [Set.mem_ofPred_eq, mul_def]
    infer_instance
  one_mem' := by
    rw [Set.mem_ofPred_eq, one_def]
    infer_instance

/-- Membership in `markovSubmonoid` is being a Markov kernel. -/
@[simp]
theorem mem_markovSubmonoid {κ : Kernel α α} : κ ∈ markovSubmonoid α ↔ IsMarkovKernel κ :=
  Iff.rfl

/-- An element of `markovSubmonoid` is a Markov kernel. -/
instance (κ : markovSubmonoid α) : IsMarkovKernel (κ : Kernel α α) := κ.property

end Kernel

/-- Every natural power of an s-finite kernel is s-finite. -/
instance IsSFiniteKernel.pow (κ : Kernel α α) [IsSFiniteKernel κ] (n : ℕ) :
    IsSFiniteKernel (κ ^ n) := by
  induction n with
  | zero => rw [pow_zero, Kernel.one_def]; infer_instance
  | succ n ih => rw [pow_succ, Kernel.mul_def]; infer_instance

/-- Every natural power of a finite kernel is finite. -/
instance IsFiniteKernel.pow (κ : Kernel α α) [IsFiniteKernel κ] (n : ℕ) :
    IsFiniteKernel (κ ^ n) := by
  induction n with
  | zero => rw [pow_zero, Kernel.one_def]; infer_instance
  | succ n ih => rw [pow_succ, Kernel.mul_def]; infer_instance

/-- Every natural power of a Markov kernel is a Markov kernel. -/
instance IsMarkovKernel.pow (κ : Kernel α α) [IsMarkovKernel κ] (n : ℕ) :
    IsMarkovKernel (κ ^ n) :=
  Kernel.mem_markovSubmonoid.mp <|
    Submonoid.pow_mem (Kernel.markovSubmonoid α) (Kernel.mem_markovSubmonoid.mpr ‹_›) n

end Monoid

namespace Kernel

variable {α : Type*} [MeasurableSpace α]

section Invariance

/-- Every power of a kernel preserves each of its invariant measures. -/
@[simp]
theorem Invariant.pow_comp {κ : Kernel α α} {ν : Measure α} (hν : κ.Invariant ν)
    (n : ℕ) : (κ ^ n : Kernel α α) ∘ₘ ν = ν := by
  induction n with
  | zero => simp [one_def]
  | succ n ih => rw [pow_succ', mul_def, ← Measure.comp_assoc, ih, hν.def]

/-- Every power of a kernel keeps each of its subinvariant measures below itself. -/
theorem pow_comp_le_of_comp_le {κ : Kernel α α} {ν : Measure α} (hν : κ ∘ₘ ν ≤ ν) (n : ℕ) :
    (κ ^ n) ∘ₘ ν ≤ ν := by
  induction n with
  | zero => simp [one_def]
  | succ n ih =>
    rw [pow_succ', mul_def, ← Measure.comp_assoc]
    exact (Measure.bind_mono_left κ.aemeasurable ih).trans hν

/-- For a subinvariant measure `π` (`κ ∘ₘ π ≤ π`), a measurable set `A`, and a kernel `κ` with
`κ x Aᶜ ≤ 1` for `π`-almost every `x ∈ Aᶜ`, the chain started from `π` restricted to `A` carries
mass at most `t` times the one-step flow `∫⁻ x in A, κ x Aᶜ ∂π` outside `A` after `t` steps. -/
theorem pow_comp_restrict_apply_compl_le {κ : Kernel α α} {π : Measure α}
    (hπ : κ ∘ₘ π ≤ π) {A : Set α} (hA : MeasurableSet A)
    (hκ : ∀ᵐ x ∂π.restrict Aᶜ, κ x Aᶜ ≤ 1) (t : ℕ) :
    ((κ ^ t) ∘ₘ π.restrict A) Aᶜ ≤ t * ∫⁻ x in A, κ x Aᶜ ∂π := by
  induction t with
  | zero => simp [one_def, hA.compl]
  | succ t ih =>
    set ν := (κ ^ t) ∘ₘ π.restrict A
    -- The law at time `t` of the chain started from `π` restricted to `A` is at most `π`.
    have hν : ν ≤ π :=
      (Measure.bind_mono_left (κ ^ t).aemeasurable Measure.restrict_le_self).trans
        (pow_comp_le_of_comp_le hπ t)
    rw [pow_succ', mul_def, ← Measure.comp_assoc,
      Measure.bind_apply hA.compl κ.aemeasurable, ← lintegral_add_compl _ hA]
    calc ∫⁻ x in A, κ x Aᶜ ∂ν + ∫⁻ x in Aᶜ, κ x Aᶜ ∂ν
        ≤ ∫⁻ x in A, κ x Aᶜ ∂π + ∫⁻ _ in Aᶜ, 1 ∂ν :=
          add_le_add (lintegral_mono' (Measure.restrict_mono le_rfl hν) le_rfl)
            (lintegral_mono_ae (ae_mono (Measure.restrict_mono le_rfl hν) hκ))
      _ ≤ ∫⁻ x in A, κ x Aᶜ ∂π + t * ∫⁻ x in A, κ x Aᶜ ∂π := by
          rw [setLIntegral_one]
          exact add_le_add le_rfl ih
      _ = ((t + 1 : ℕ) : ℝ≥0∞) * ∫⁻ x in A, κ x Aᶜ ∂π := by
          push_cast
          ring

/-- An absorbing state stays put: if one step of `κ` keeps `a` fixed, so does every power. -/
theorem pow_apply_eq_dirac_of_apply_eq_dirac {κ : Kernel α α} {a : α}
    (ha : κ a = Measure.dirac a) (n : ℕ) : (κ ^ n) a = Measure.dirac a := by
  have hinv : κ.Invariant (Measure.dirac a) := by
    rw [Invariant, Measure.dirac_bind κ.measurable, ha]
  simpa only [Measure.dirac_bind (κ ^ n).measurable] using hinv.pow_comp n

end Invariance

/-- Iterating a space–time harmonic family: for a kernel `κ` and a family `Λ : ℕ → α → E` into
a real normed space satisfying `Λ n y = ∫ Λ (n + 1) dκ(y)` for all `n` and `y`, if `Λ (n + m)`
is integrable for `(κ ^ m) y`, then `Λ n y = ∫ Λ (n + m) dκᵐ(y)`. -/
theorem eq_integral_pow_of_eq_integral_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Kernel α α} {Λ : ℕ → α → E} (hΛ : ∀ n y, Λ n y = ∫ z, Λ (n + 1) z ∂κ y)
    {m n : ℕ} {y : α} (hint : Integrable (Λ (n + m)) ((κ ^ m) y)) :
    Λ n y = ∫ z, Λ (n + m) z ∂(κ ^ m) y := by
  by_cases hE : CompleteSpace E; swap
  · rw [hΛ n y, integral_of_not_completeSpace hE, integral_of_not_completeSpace hE]
  induction m with
  | zero =>
    rw [pow_zero, one_apply, add_zero] at hint ⊢
    have hmk : Λ n y = hint.1.mk (Λ n) y := by
      by_contra hne
      exact one_ne_zero ((Measure.dirac_apply_of_mem hne).symm.trans (ae_iff.1 hint.1.ae_eq_mk))
    rw [integral_congr_ae hint.1.ae_eq_mk, integral_dirac' _ _ hint.1.stronglyMeasurable_mk, hmk]
  | succ m ih =>
    rw [pow_succ', mul_def] at hint ⊢
    rw [integral_comp hint]
    simp_rw [← add_assoc, ← hΛ (n + m)]
    exact ih (by simpa only [← add_assoc, ← hΛ (n + m)] using hint.integral_comp)

section Limits

open Filter Topology

/-- A setwise limit of the powers pushed forward from an initial measure `ν` is invariant if the
integrals of the one-step transition probabilities also converge to their integrals under the
limit. -/
theorem invariant_of_tendsto_pow_comp (κ : Kernel α α) {ν μ : Measure α}
    (hlim : ∀ s, MeasurableSet s → Tendsto (fun n : ℕ ↦ ((κ ^ n) ∘ₘ ν) s) atTop (𝓝 (μ s)))
    (hstep : ∀ s, MeasurableSet s →
      Tendsto (fun n : ℕ ↦ ∫⁻ y, κ y s ∂((κ ^ n) ∘ₘ ν)) atTop (𝓝 (∫⁻ y, κ y s ∂μ))) :
    κ.Invariant μ := by
  rw [Invariant]
  ext s hs
  rw [Measure.bind_apply hs κ.aemeasurable]
  refine tendsto_nhds_unique ((hstep s hs).congr fun n ↦ ?_)
    ((tendsto_add_atTop_iff_nat (f := fun n ↦ ((κ ^ n) ∘ₘ ν) s) 1).2 (hlim s hs))
  rw [pow_succ', mul_def, ← Measure.comp_assoc, Measure.bind_apply hs κ.aemeasurable]

/-- A setwise limit of the powers from one state is invariant if the integrals of the
one-step transition probabilities also converge to their integrals under the limit. -/
theorem invariant_of_tendsto_pow_apply (κ : Kernel α α) {x : α} {μ : Measure α}
    (hlim : ∀ s, MeasurableSet s → Tendsto (fun n : ℕ ↦ (κ ^ n) x s) atTop (𝓝 (μ s)))
    (hstep : ∀ s, MeasurableSet s →
      Tendsto (fun n : ℕ ↦ ∫⁻ y, κ y s ∂(κ ^ n) x) atTop (𝓝 (∫⁻ y, κ y s ∂μ))) :
    κ.Invariant μ :=
  κ.invariant_of_tendsto_pow_comp (ν := Measure.dirac x)
    (fun s hs ↦ by simpa only [Measure.dirac_bind (κ ^ _).measurable] using hlim s hs)
    (fun s hs ↦ by simpa only [Measure.dirac_bind (κ ^ _).measurable] using hstep s hs)

/-- An invariant measure `π` equals `π Set.univ • μ` if the total masses `(κ ^ n) x Set.univ`
are uniformly dominated `π`-almost everywhere by a `π`-integrable function `bound` and, for
each measurable set, the transition probabilities converge to its `μ`-mass from `π`-almost
every state. In particular, when `π` is a probability measure, `π = μ`. -/
theorem Invariant.eq_smul_of_tendsto_pow_apply {κ : Kernel α α} {π μ : Measure α}
    (hπ : κ.Invariant π) {bound : α → ℝ≥0∞}
    (hle : ∀ n : ℕ, ∀ᵐ x ∂π, (κ ^ n) x Set.univ ≤ bound x)
    (hbound : ∫⁻ x, bound x ∂π ≠ ∞)
    (hlim : ∀ s, MeasurableSet s → ∀ᵐ x ∂π,
      Tendsto (fun n : ℕ ↦ (κ ^ n) x s) atTop (𝓝 (μ s))) :
    π = π Set.univ • μ := by
  ext s hs
  have hstat (n : ℕ) : ∫⁻ x, (κ ^ n) x s ∂π = π s := by
    rw [← Measure.bind_apply hs (κ ^ n).aemeasurable, hπ.pow_comp n]
  have hconv := tendsto_lintegral_of_dominated_convergence (μ := π) bound
    (fun n ↦ (κ ^ n).measurable_coe hs)
    (fun n ↦ (hle n).mono fun _ hx ↦ (measure_mono (Set.subset_univ s)).trans hx)
    hbound (hlim s hs)
  simp only [hstat, MeasureTheory.lintegral_const] at hconv
  rw [smul_apply, smul_eq_mul, mul_comm]
  exact tendsto_nhds_unique tendsto_const_nhds hconv

end Limits

section Intertwining

/-- A kernel intertwining two one-step kernels also intertwines all their powers. -/
theorem comp_pow_eq_pow_comp_of_comp_eq {β : Type*} [MeasurableSpace β]
    {e : Kernel β α} {η : Kernel β β} {κ : Kernel α α}
    (h : e ∘ₖ η = κ ∘ₖ e) (n : ℕ) : e ∘ₖ (η ^ n) = (κ ^ n) ∘ₖ e := by
  induction n with
  | zero => simp [one_def]
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_def, mul_def, ← comp_assoc, ih, comp_assoc, h, comp_assoc]

/-- If the law of `f` under every transition `η s` is `κ (f s)`, then the law of `f` under every
`n`-step transition `(η ^ n) s` is `(κ ^ n) (f s)`: the map `f` intertwines `η` with `κ`, hence
also their powers. -/
theorem map_pow_apply_of_map_apply {β : Type*} [MeasurableSpace β] {η : Kernel β β}
    {κ : Kernel α α} {f : β → α} (hf : Measurable f) (h : ∀ s, (η s).map f = κ (f s)) (n : ℕ)
    (s : β) : ((η ^ n) s).map f = (κ ^ n) (f s) := by
  have hiff (θ : Kernel β β) (ρ : Kernel α α) :
      deterministic f hf ∘ₖ θ = ρ ∘ₖ deterministic f hf ↔ ∀ s, (θ s).map f = ρ (f s) := by
    simp only [Kernel.ext_iff, deterministic_comp_eq_map, comp_deterministic_eq_comap,
      map_apply _ hf, comap_apply]
  exact (hiff _ _).1 (comp_pow_eq_pow_comp_of_comp_eq ((hiff η κ).2 h) n) s

/-- The `n`-th power of the deterministic kernel of `f` is the deterministic kernel of the
`n`-th iterate of `f`. -/
@[simp]
theorem deterministic_pow {f : α → α} (hf : Measurable f) (n : ℕ) :
    deterministic f hf ^ n = deterministic f^[n] (hf.iterate n) := by
  induction n with
  | zero =>
    ext
    simp [one_def, id_apply, deterministic_apply]
  | succ n ih =>
    rw [pow_succ, mul_def, ih, deterministic_comp_deterministic]
    simp_rw [Function.iterate_succ]

/-- The constant kernel sending every state to `Measure.dirac b` is the deterministic kernel of
the constant map `fun _ => b`. -/
theorem const_dirac_eq_deterministic {β : Type*} [MeasurableSpace β] (b : β) :
    const α (Measure.dirac b) = deterministic (fun _ : α => b) measurable_const := by
  ext1 _
  simp [deterministic_apply]

end Intertwining

section ChapmanKolmogorov

/-- **Chapman–Kolmogorov lower bound.** The `m + n`-step mass of a set `s` is at least the mass of
the paths that sit at the intermediate state `y` at time `m`. -/
theorem pow_apply_singleton_mul_le_pow_add_apply (κ : Kernel α α) (m n : ℕ) (x y : α)
    {s : Set α} :
    (κ ^ m) x {y} * (κ ^ n) y s ≤ (κ ^ (m + n)) x s := by
  rw [add_comm, pow_add, comp_apply]
  exact Measure.singleton_mul_apply_le_bind_apply _ (κ ^ n).measurable.aemeasurable y

/-- Positive multi-step masses compose: if `x` reaches `y` with positive probability in `m` steps
and `y` reaches `s` with positive probability in `n` steps, then `x` reaches `s` with positive
probability in `m + n` steps. -/
theorem pow_add_apply_pos {κ : Kernel α α} {m n : ℕ} {x y : α} {s : Set α}
    (hxy : 0 < (κ ^ m) x {y}) (hy : 0 < (κ ^ n) y s) :
    0 < (κ ^ (m + n)) x s :=
  (ENNReal.mul_pos hxy.ne' hy.ne').trans_le
    (pow_apply_singleton_mul_le_pow_add_apply κ m n x y)

/-- **Discrete Chapman–Kolmogorov equation.** On a countable space with measurable singletons,
the `(m + n)`-step transition measure is the sum of the `n`-step rows weighted by the `m`-step
singleton masses. -/
theorem pow_add_apply_eq_sum [Countable α] [MeasurableSingletonClass α]
    (κ : Kernel α α) (m n : ℕ) (a : α) :
    (κ ^ (m + n)) a = Measure.sum fun c => (κ ^ m) a {c} • (κ ^ n) c := by
  rw [add_comm, pow_add, comp_apply, Measure.comp_eq_sum_of_countable]

/-- **Discrete Chapman–Kolmogorov equation**, set evaluation form: sum over the intermediate
state. -/
theorem pow_add_apply_eq_tsum [Countable α] [MeasurableSingletonClass α]
    (κ : Kernel α α) (m n : ℕ) (a : α) (s : Set α) :
    (κ ^ (m + n)) a s = ∑' c, (κ ^ m) a {c} * (κ ^ n) c s := by
  rw [pow_add_apply_eq_sum, Measure.sum_apply _ .of_discrete]
  simp only [smul_apply, smul_eq_mul]

end ChapmanKolmogorov

end Kernel

end ProbabilityTheory
