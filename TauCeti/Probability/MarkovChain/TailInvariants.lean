/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Lazy
public import TauCeti.Probability.MarkovChain.Harmonic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import Mathlib.MeasureTheory.Function.SpecialFunctions.Arctan
import TauCeti.Probability.MarkovChain.Lazy

/-!
# Tail events of a lazy Markov chain are invariant events

Let `κ` be a Markov kernel on a measurable space `α`, and let `X` be the coordinate process on path
space `ℕ → α` under the law `markovChainLaw ν κ` of the chain with initial law `ν`. Every event
invariant under the shift is a tail event (`TauCeti.Probability.invariants_shift_le_pathTail`), but
a tail event may refer to the time at which a state is visited: when a chain alternates between two
states `a` and `b`, starting from either with probability `1 / 2`, the tail event
`{X (2 n) = a for infinitely many n}` has probability `1 / 2`, while every invariant event has
probability `0` or `1`. This file shows that nothing of this kind happens when the laws of the chain
after `n` and `n + 1` steps merge in total variation from every start, as they do when `κ` is lazy
(`κ x {x} ≥ 1 / 2` for every `x`): each tail event then agrees almost surely with an invariant
event, and the same invariant event serves for every initial law.

A bounded tail function `f` is, for every `n`, a function `F n` of the path seen from time `n`. By
the Markov property `Λ n y = 𝔼_y (F n)` satisfies `Λ n = ∫ Λ (n + 1) dκ`, so it does not depend on
`n` when consecutive laws merge
(`ProbabilityTheory.Kernel.eq_of_tendsto_tvDist_of_eq_integral_succ`), and its common value `u`
satisfies `u (X n) → f` almost surely by Lévy's upward theorem. So `f` agrees almost surely with
the invariant function `limsup u (X n)`.

The lazy version `lazyKernel κ` of a kernel has the same harmonic functions as `κ`, so it has the
Liouville property exactly when `κ` does. For an irreducible `κ` the Liouville property of `κ` is
therefore read off from the tail σ-algebra of the lazy chain, whereas the tail σ-algebra of `κ`
itself need not be trivial.

## Main results

All declarations are in the namespace `ProbabilityTheory.Kernel`.

* `exists_measurable_invariants_ae_eq_of_tendsto_tvDist` and
  `exists_measurableSet_invariants_ae_eq_of_tendsto_tvDist`: if consecutive laws merge, every
  tail-measurable function agrees almost surely with an invariant one, and every tail event with an
  invariant event.
* `exists_measurableSet_invariants_ae_eq_of_lazy`: the case of a lazy kernel.
* `pathTail_trivial_iff_invariants_trivial_of_tendsto_tvDist`: then the tail σ-algebra is trivial
  exactly when the invariant σ-algebra is.
* `hasLiouvilleProperty_iff_pathTail_trivial_of_tendsto_tvDist`: for an irreducible kernel whose
  consecutive laws merge, the Liouville property holds exactly when the tail σ-algebra is trivial.
* `isHarmonic_lazyKernel_iff`, `hasLiouvilleProperty_lazyKernel_iff`: `κ` and its lazy version have
  the same measurable harmonic functions, and one has the Liouville property exactly when the other
  does.
* `hasLiouvilleProperty_iff_pathTail_lazyKernel_trivial`: an irreducible kernel has the Liouville
  property exactly when the tail σ-algebra of its lazy version is trivial.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §14.2: Lemma 14.16, Proposition 14.17 and Theorem 14.18 with their proofs, pp. 479–480. Example
  14.15 there gives a chain whose invariant σ-algebra is trivial from a point while its tail
  σ-algebra is not.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α] {κ : Kernel α α}

section Tail

variable [IsMarkovKernel κ]

/-- The bounded real case of `exists_measurable_invariants_ae_eq_of_tendsto_tvDist`. -/
private theorem exists_measurable_invariants_ae_eq_of_tendsto_tvDist_of_bounded
    (hκ : ∀ y, Tendsto (fun m => tvDist ((κ ^ m) y) ((κ ^ (m + 1)) y)) atTop (𝓝 0))
    {f : (ℕ → α) → ℝ} (hf : Measurable[pathTail α] f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    ∃ g : (ℕ → α) → ℝ, Measurable[MeasurableSpace.invariants (shift α)] g ∧
      ∀ ν : Measure α, f =ᵐ[markovChainLaw ν κ] g := by
  -- `f` is a function `F n` of the path seen from time `n`, and `F n = F (n + 1) ∘ shift`.
  obtain ⟨F, hF, hFf⟩ := measurable_pathTail_iff_exists_comp_shift_iterate_eq.1 hf
  have hFC (n : ℕ) (ω : ℕ → α) : |F n ω| ≤ C := by
    obtain ⟨ω', rfl⟩ := shift_iterate_surjective n ω
    exact (congrArg abs (congrFun (hFf n) ω')).trans_le (hC ω')
  have hFs (n : ℕ) : F (n + 1) ∘ shift α = F n := by
    refine (shift_iterate_surjective n).injective_comp_right ?_
    dsimp only
    rw [hFf n, Function.comp_assoc, ← Function.iterate_succ', hFf (n + 1)]
  have hfm : Measurable f :=
    hf.mono (tailProcess_le_ambient 0 fun k _ => measurable_pi_apply k) le_rfl
  -- The expectations `Λ n y = 𝔼_y (F n)` form a bounded space–time harmonic family.
  let Λ (n : ℕ) (y : α) : ℝ := ∫ ω, F n ω ∂markovChainLaw (Measure.dirac y) κ
  have hΛm (n : ℕ) : Measurable (Λ n) := by
    simp only [Λ, ← markovChainKernel_apply]
    exact (hF n).stronglyMeasurable.integral_kernel.measurable
  have hΛC (n : ℕ) (y : α) : |Λ n y| ≤ C := by
    simpa using norm_integral_le_of_norm_le_const (μ := markovChainLaw (Measure.dirac y) κ)
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hFC n ω))
  have hΛ (n : ℕ) (y : α) : Λ n y = ∫ z, Λ (n + 1) z ∂κ y := by
    have h := integral_markovChainLaw_dirac_comp_shift_iterate κ 1 y (f := F (n + 1))
      (.of_mem_Icc _ _ (hF (n + 1)).aemeasurable (ae_of_all _ fun ω => abs_le.1 (hFC _ ω)))
    simp only [Function.iterate_one, pow_one] at h
    rw [← h]
    exact congrArg (∫ ω, · ω ∂_) (hFs n).symm
  -- So `Λ n` does not depend on `n`, and `Λ 0 (X n) → f` almost surely.
  have hg := measurable_invariants_shift_limsup (hΛm 0)
  refine ⟨_, hg, fun ν => ?_⟩
  -- The path law is the mixture over `ν` of the laws started at fixed states.
  rw [Measure.markovChainLaw_eq_comp]
  refine Measure.ae_comp_of_ae_ae
    (measurableSet_eq_fun hfm (hg.mono (MeasurableSpace.invariants_le _) le_rfl))
    (ae_of_all _ fun x => ?_)
  rw [markovChainKernel_apply]
  filter_upwards [ae_tendsto_integral_markovChainLaw_of_comp_shift_iterate_eq (κ := κ) hF hFf _
    (.of_mem_Icc _ _ hfm.aemeasurable (ae_of_all _ fun ω => abs_le.1 (hC ω)))]
    with ω hω
  refine (Tendsto.limsup_eq (hω.congr fun n => ?_)).symm
  exact congrFun (eq_of_tendsto_tvDist_of_eq_integral_succ hκ hΛm hΛC hΛ n) (ω n)

/-- **Tail functions are invariant functions when consecutive laws merge.** Let `κ` be a Markov
kernel whose laws after `m` and `m + 1` steps merge in total variation from every start. Then every
function on path space with values in a standard Borel space that is measurable for the tail
σ-algebra agrees almost surely with one that is measurable for the shift-invariant σ-algebra. The
invariant function does not depend on the initial law of the chain. -/
theorem exists_measurable_invariants_ae_eq_of_tendsto_tvDist
    (hκ : ∀ y, Tendsto (fun m => tvDist ((κ ^ m) y) ((κ ^ (m + 1)) y)) atTop (𝓝 0))
    {β : Type*} [MeasurableSpace β] [StandardBorelSpace β] {f : (ℕ → α) → β}
    (hf : Measurable[pathTail α] f) :
    ∃ g : (ℕ → α) → β, Measurable[MeasurableSpace.invariants (shift α)] g ∧
      ∀ ν : Measure α, f =ᵐ[markovChainLaw ν κ] g := by
  rcases isEmpty_or_nonempty (ℕ → α) with _ | ⟨⟨ω₀⟩⟩
  · refine ⟨f, fun s _ => ?_, fun ν => .rfl⟩
    rw [Set.eq_empty_of_isEmpty (f ⁻¹' s)]
    exact @MeasurableSet.empty _ (MeasurableSpace.invariants (shift α))
  have : Nonempty β := ⟨f ω₀⟩
  -- Embed `β` measurably into a bounded interval, and pull the invariant function back.
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real β
  have hφ : MeasurableEmbedding (Real.arctan ∘ e) :=
    (Real.continuous_arctan.measurableEmbedding Real.arctan_injective).comp he
  obtain ⟨g, hg, hfg⟩ := exists_measurable_invariants_ae_eq_of_tendsto_tvDist_of_bounded hκ
    (hφ.measurable.comp hf) (C := Real.pi / 2) fun ω =>
      abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  refine ⟨hφ.invFun ∘ g, fun _ hs => hg (hφ.measurable_invFun hs), fun ν => ?_⟩
  filter_upwards [hfg ν] with ω hω
  rw [Function.comp_apply, ← hω, Function.comp_apply, hφ.leftInverse_invFun]

/-- **Tail events are invariant events when consecutive laws merge.** Let `κ` be a Markov kernel
whose laws after `m` and `m + 1` steps merge in total variation from every start. Then every tail
event of path space agrees up to a null set with a shift-invariant event, which does not depend on
the initial law of the chain. -/
theorem exists_measurableSet_invariants_ae_eq_of_tendsto_tvDist
    (hκ : ∀ y, Tendsto (fun m => tvDist ((κ ^ m) y) ((κ ^ (m + 1)) y)) atTop (𝓝 0))
    {A : Set (ℕ → α)} (hA : MeasurableSet[pathTail α] A) :
    ∃ B : Set (ℕ → α), MeasurableSet[MeasurableSpace.invariants (shift α)] B ∧
      ∀ ν : Measure α, A =ᵐ[markovChainLaw ν κ] B := by
  obtain ⟨g, hg, hAg⟩ := exists_measurable_invariants_ae_eq_of_tendsto_tvDist hκ
    (f := A.indicator (1 : (ℕ → α) → ℝ)) (measurable_const.indicator hA)
  refine ⟨g ⁻¹' {1}, hg (measurableSet_singleton 1), fun ν => eventuallyEqSet_iff.2 ?_⟩
  filter_upwards [hAg ν] with ω hω
  rw [Set.mem_preimage, ← hω, Set.mem_singleton_iff]
  by_cases h : ω ∈ A <;> simp [h]

/-- **Tail and invariant events of a lazy chain.** For a Markov kernel `κ` holding every state with
probability at least `1 / 2`, every tail event of path space agrees up to a null set with a
shift-invariant event, which does not depend on the initial law of the chain. -/
theorem exists_measurableSet_invariants_ae_eq_of_lazy (hκ : ∀ x, 2⁻¹ ≤ κ x {x})
    {A : Set (ℕ → α)} (hA : MeasurableSet[pathTail α] A) :
    ∃ B : Set (ℕ → α), MeasurableSet[MeasurableSpace.invariants (shift α)] B ∧
      ∀ ν : Measure α, A =ᵐ[markovChainLaw ν κ] B :=
  exists_measurableSet_invariants_ae_eq_of_tendsto_tvDist
    (tendsto_tvDist_pow_apply_pow_succ_apply_of_lazy hκ) hA

/-- **The tail σ-algebra is trivial exactly when the invariant σ-algebra is**, for a Markov kernel
whose laws after `m` and `m + 1` steps merge in total variation from every start, such as a lazy
one, and for every initial measure. -/
theorem pathTail_trivial_iff_invariants_trivial_of_tendsto_tvDist
    (hκ : ∀ y, Tendsto (fun m => tvDist ((κ ^ m) y) ((κ ^ (m + 1)) y)) atTop (𝓝 0))
    (ν : Measure α) :
    (∀ A, MeasurableSet[pathTail α] A → markovChainLaw ν κ A = 0 ∨ markovChainLaw ν κ A = 1) ↔
      ∀ A, MeasurableSet[MeasurableSpace.invariants (shift α)] A →
        markovChainLaw ν κ A = 0 ∨ markovChainLaw ν κ A = 1 := by
  refine ⟨fun h A hA => h A (invariants_shift_le_pathTail A hA), fun h A hA => ?_⟩
  obtain ⟨B, hB, hAB⟩ := exists_measurableSet_invariants_ae_eq_of_tendsto_tvDist hκ hA
  rw [measure_congr (hAB ν)]
  exact h B hB

/-- **Liouville property and the tail σ-algebra.** Let `κ` be a Markov kernel, irreducible with
respect to the counting measure, whose laws after `m` and `m + 1` steps merge in total variation
from every start, and let `o` be any state. Then `κ` has the Liouville property exactly when every
tail event has probability `0` or `1` for the chain started at `o`. -/
theorem hasLiouvilleProperty_iff_pathTail_trivial_of_tendsto_tvDist
    [IsIrreducible Measure.count κ]
    (hκ : ∀ y, Tendsto (fun m => tvDist ((κ ^ m) y) ((κ ^ (m + 1)) y)) atTop (𝓝 0)) (o : α) :
    κ.HasLiouvilleProperty ↔ ∀ A, MeasurableSet[pathTail α] A →
      markovChainLaw (Measure.dirac o) κ A = 0 ∨ markovChainLaw (Measure.dirac o) κ A = 1 :=
  (hasLiouvilleProperty_iff_invariants_trivial o).trans
    (pathTail_trivial_iff_invariants_trivial_of_tendsto_tvDist hκ _).symm

end Tail

section LazyKernel

/-- **A kernel and its lazy version have the same measurable harmonic functions**: averaging `u`
with its one-step mean gives `u` back exactly when the one-step mean is `u`. -/
@[simp]
theorem isHarmonic_lazyKernel_iff {u : α → ℝ} (hu : Measurable u) :
    (lazyKernel κ).IsHarmonic u ↔ κ.IsHarmonic u := by
  simp only [isHarmonic_iff]
  refine forall_congr' fun x => ?_
  have hd : Integrable u (Measure.dirac x) := integrable_dirac' hu.stronglyMeasurable (by simp)
  rw [lazyKernel_apply, integral_smul_measure]
  by_cases hi : Integrable u (κ x)
  · rw [integral_add_measure hd hi, integral_dirac' _ _ hu.stronglyMeasurable]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    constructor <;> intro h <;> linarith
  · -- Where `u` is not integrable, both conditions read `u x = 0`.
    rw [integral_undef hi, integral_undef fun h => hi (integrable_add_measure.1 h).2, smul_zero]

/-- A kernel has the Liouville property exactly when its lazy version does. -/
@[simp]
theorem hasLiouvilleProperty_lazyKernel_iff :
    (lazyKernel κ).HasLiouvilleProperty ↔ κ.HasLiouvilleProperty := by
  simp only [hasLiouvilleProperty_iff]
  exact forall₃_congr fun _ hu _ => by rw [isHarmonic_lazyKernel_iff hu]

/-- **The Liouville property is triviality of the lazy tail.** If the Markov kernel `κ` is
irreducible with respect to the counting measure and `o` is any state, then `κ` has the Liouville
property exactly when every tail event has probability `0` or `1` for the lazy version of the chain
started at `o`. -/
theorem hasLiouvilleProperty_iff_pathTail_lazyKernel_trivial [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] (o : α) :
    κ.HasLiouvilleProperty ↔ ∀ A, MeasurableSet[pathTail α] A →
      markovChainLaw (Measure.dirac o) (lazyKernel κ) A = 0 ∨
        markovChainLaw (Measure.dirac o) (lazyKernel κ) A = 1 :=
  hasLiouvilleProperty_lazyKernel_iff.symm.trans
    (hasLiouvilleProperty_iff_pathTail_trivial_of_tendsto_tvDist
      (tendsto_tvDist_pow_apply_pow_succ_apply_of_lazy fun _ =>
        inv_two_le_lazyKernel_apply_of_mem κ rfl) o)

end LazyKernel

end ProbabilityTheory.Kernel
