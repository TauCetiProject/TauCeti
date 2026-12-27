/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.RandomWalk
public import TauCeti.Probability.Process.Tail.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Random walks whose steps lie in one coset

Let `φ : M → N` be a measurable multiplicative map and let the step law `μ` of a random walk on `M`
be carried by one fibre `{g | φ g = c}` of `φ`; when `M` and `N` are groups, a nonempty fibre is a
coset of the kernel. The standard example is the simple random walk on `ℤ`, whose steps are odd:
there `φ` is the parity.

The image of such a walk under `φ` has the law of a sequence determined by its first term: if `X 0`
has law `ν`, then `(φ (X n))ₙ` has the same law as `(φ x * c ^ n)ₙ` with `x` drawn from `ν`. This is
an equality of laws, not an almost sure equality of paths, because the diagonal of `N` is not
assumed to be measurable.

When `N` is a group, it follows that, for every measurable set `B`, the tail event that
`φ (X n) * (c ^ n)⁻¹` is eventually in `B` has the probability that `φ (X 0)` is in `B`. So a tail
σ-algebra that is trivial for the walk started at any point, for instance because the Avez entropy
of `μ` vanishes, need not be trivial for a random start: if it is trivial for the initial law `ν`,
then `ν` gives probability `0` or `1` to the preimage under `φ` of every measurable set.

## Main results

All declarations are in the namespace `MeasureTheory.Measure`, and have additive forms.

* `markovChainLaw_multiplicativeWalk_map_mulHom_of_ae_eq`: the law of `(φ (X n))ₙ` is the image of
  the initial law under `x ↦ (φ x * c ^ n)ₙ`.
* `markovChainLaw_multiplicativeWalk_setOf_eventually_map_mul_inv_mem`: for measurable `B`, the tail
  event that `φ (X n) * (c ^ n)⁻¹` is eventually in `B` has probability `ν (φ ⁻¹' B)`.
* `measure_preimage_eq_zero_or_one_of_forall_pathTail_multiplicativeWalk`: if the tail σ-algebra is
  trivial for the walk with initial law `ν`, then `ν (φ ⁻¹' B)` is `0` or `1` for measurable `B`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §14.1: Theorem 14.7 is the entropy criterion for the tail of a walk started at a point.
-/

public section

open Filter ProbabilityTheory TauCeti.Probability

namespace MeasureTheory.Measure

variable {M N F : Type*} [MeasurableSpace M] [Mul M] [MeasurableMul₂ M] [MeasurableSpace N]
  [FunLike F M N] {μ : Measure M} [IsProbabilityMeasure μ] {φ : F} {c : N}

/-- **The law of the image of a random walk with steps in one fibre.** If the measurable
multiplicative map `φ` takes the value `c` at almost every step, then for the walk `X` with initial
law `ν` the law of `(φ (X n))ₙ` is the image of `ν` under `x ↦ (φ x * c ^ n)ₙ`. -/
@[to_additive markovChainLaw_additiveWalk_map_addHom_of_ae_eq
  /-- **The law of the image of a random walk with steps in one fibre.** If the measurable
  additive map `φ` takes the value `c` at almost every step, then for the walk `X` with initial law
  `ν` the law of `(φ (X n))ₙ` is the image of `ν` under `x ↦ (φ x + n • c)ₙ`. -/]
theorem markovChainLaw_multiplicativeWalk_map_mulHom_of_ae_eq [Monoid N] [MeasurableMul N]
    [MulHomClass F M N] (ν : Measure M) (hφ : Measurable φ) (hc : ∀ᵐ g ∂μ, φ g = c) :
    (markovChainLaw ν μ.multiplicativeWalk).map (fun ω n ↦ φ (ω n)) =
      ν.map fun x n ↦ φ x * c ^ n := by
  rw [ν.markovChainLaw_map_comp _ (Kernel.deterministic (· * c) (measurable_mul_const c)) hφ
      fun x ↦ ?_, markovChainLaw_deterministic, map_map (by fun_prop) hφ]
  · simp [Function.comp_def, mul_right_iterate]
  · rw [multiplicativeWalk_apply, map_map hφ (measurable_const_mul x), Kernel.deterministic_apply,
      map_congr (g := fun _ ↦ φ x * c) (hc.mono fun g hg ↦ by simp [hg])]
    simp

variable [Group N] [MeasurableMul N] [MulHomClass F M N] {B : Set N}

/-- **The tail remembers the coset of the start.** If the measurable multiplicative map `φ` takes
the value `c` at almost every step, then for the walk `X` with initial law `ν` and every measurable
set `B`, the event that `φ (X n) * (c ^ n)⁻¹` is eventually in `B` has probability
`ν (φ ⁻¹' B)`. -/
@[to_additive markovChainLaw_additiveWalk_setOf_eventually_map_add_neg_mem
  /-- **The tail remembers the coset of the start.** If the measurable additive map `φ` takes the
  value `c` at almost every step, then for the walk `X` with initial law `ν` and every measurable
  set `B`, the event that `φ (X n) + -(n • c)` is eventually in `B` has probability
  `ν (φ ⁻¹' B)`. -/]
theorem markovChainLaw_multiplicativeWalk_setOf_eventually_map_mul_inv_mem (ν : Measure M)
    (hφ : Measurable φ) (hc : ∀ᵐ g ∂μ, φ g = c) (hB : MeasurableSet B) :
    markovChainLaw ν μ.multiplicativeWalk {ω | ∀ᶠ n in atTop, φ (ω n) * (c ^ n)⁻¹ ∈ B} =
      ν (φ ⁻¹' B) := by
  have hE : MeasurableSet {y : ℕ → N | ∀ᶠ n in atTop, y n * (c ^ n)⁻¹ ∈ B} :=
    tailProcess_le_ambient (X := fun k (y : ℕ → N) ↦ y k) 0 (fun k _ ↦ measurable_pi_apply k) _
      (measurableSet_tailProcess_setOf_eventually_mem _ fun n ↦ measurable_mul_const (c ^ n)⁻¹ hB)
  have h := congrArg (fun m : Measure (ℕ → N) ↦ m {y | ∀ᶠ n in atTop, y n * (c ^ n)⁻¹ ∈ B})
    (markovChainLaw_multiplicativeWalk_map_mulHom_of_ae_eq ν hφ hc)
  rw [map_apply (by fun_prop) hE, map_apply (by fun_prop) hE] at h
  simpa only [Set.preimage, Set.mem_ofPred_eq, mul_inv_cancel_right, eventually_const] using h

/-- **A trivial tail gives a zero-one law for the coset of the start.** Let the
measurable multiplicative map `φ` take a constant value at almost every step. If every tail event of
the walk with initial law `ν` has probability `0` or `1`, then `ν` gives probability `0` or `1` to
the preimage under `φ` of every measurable set. -/
@[to_additive measure_preimage_eq_zero_or_one_of_forall_pathTail_additiveWalk
  /-- **A trivial tail gives a zero-one law for the coset of the start.** Let the
  measurable additive map `φ` take a constant value at almost every step. If every tail event of the
  walk with initial law `ν` has probability `0` or `1`, then `ν` gives probability `0` or `1` to the
  preimage under `φ` of every measurable set. -/]
theorem measure_preimage_eq_zero_or_one_of_forall_pathTail_multiplicativeWalk {ν : Measure M}
    (hν : ∀ A, MeasurableSet[pathTail M] A → markovChainLaw ν μ.multiplicativeWalk A = 0 ∨
      markovChainLaw ν μ.multiplicativeWalk A = 1)
    (hφ : Measurable φ) (hc : ∀ᵐ g ∂μ, φ g = c) (hB : MeasurableSet B) :
    ν (φ ⁻¹' B) = 0 ∨ ν (φ ⁻¹' B) = 1 := by
  rw [← markovChainLaw_multiplicativeWalk_setOf_eventually_map_mul_inv_mem ν hφ hc hB]
  exact hν _ (measurableSet_tailProcess_setOf_eventually_mem _
    fun n ↦ (hφ.mul_const (c ^ n)⁻¹) hB)

end MeasureTheory.Measure
