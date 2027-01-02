/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import TauCeti.LinearAlgebra.Charpoly.Quotient
public import TauCeti.Probability.Kernel.ClosedClass.Basic
public import TauCeti.Probability.Kernel.Matrix.Transition
public import TauCeti.Probability.MarkovChain.DirichletForm
public import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Strong lumpability of Markov chains

A measurable map `f : S → T` lumps a Markov kernel `κ : Kernel S S` along a kernel
`κ' : Kernel T T` when every state `x` steps into each block `f ⁻¹' {t}` with probability
`κ' (f x) {t}` (`ProbabilityTheory.Kernel.IsLumping`). Strong lumpability
(`ProbabilityTheory.Kernel.IsStronglyLumpable`) asks for a single Markov kernel `κ'` on `T` such
that, for every initial probability measure `ν`, the image path `n ↦ f (X n)` of the chain of
`κ` started from `ν` has the path law of `κ'` started from `ν.map f`.

## Main definitions

* `ProbabilityTheory.Kernel.IsLumping`: the block-transition condition
  `∀ x t, κ x (f ⁻¹' {t}) = κ' (f x) {t}`.
* `ProbabilityTheory.Kernel.IsStronglyLumpable`: strong lumpability in the sense of Kemeny and
  Snell.

## Main results

* `ProbabilityTheory.Kernel.isLumping_def` and `ProbabilityTheory.Kernel.isStronglyLumpable_def`:
  characterizations of `IsLumping` and `IsStronglyLumpable` by their defining conditions.
* `ProbabilityTheory.Kernel.IsLumping.map_markovChainLaw`: on a countable target space with
  measurable singletons, a Markov lumping along a measurable map `f` intertwines the path laws for
  every initial measure.
* `ProbabilityTheory.Kernel.isStronglyLumpable_iff`: on a countable target space with measurable
  singletons, the Kemeny–Snell criterion characterizing strong lumpability along a measurable map
  `f` by constancy of block transition probabilities on each fibre of `f`.
* `ProbabilityTheory.Kernel.IsLumping.isMarkovKernel`: along a surjective measurable map `f`, a
  lumping of a Markov kernel is a Markov kernel.
* `ProbabilityTheory.Kernel.IsLumping.invariant_map`,
  `ProbabilityTheory.Kernel.IsLumping.isReversible_map`,
  `ProbabilityTheory.Kernel.IsLumping.isIrreducible_map`,
  `ProbabilityTheory.Kernel.IsLumping.isIrreducible`: on a countable target space with measurable
  singletons, a lumping along a measurable map `f` preserves invariance, reversibility, and (when
  `f` is surjective) irreducibility.
* `ProbabilityTheory.Kernel.IsLumping.isClosedSet_range`,
  `ProbabilityTheory.Kernel.IsLumping.surjective_of_isIrreducible`: on a countable target space the
  lumped chain does not leave the range of `f`. So if the source space is nonempty, the target has
  measurable singletons, and the lumped chain is irreducible with respect to counting measure, then
  `f` is surjective.
* `ProbabilityTheory.Kernel.IsLumping.dirichletForm_comp`: on finite spaces, a lumping of a finite
  kernel along `g` preserves the Dirichlet form of the functions `f ∘ g`.
* `ProbabilityTheory.Kernel.IsLumping.charpoly_dvd`: for a finite kernel lumped along a surjective
  map between finite spaces, the characteristic polynomial of the lumped transition matrix divides
  that of the original transition matrix.
* `ProbabilityTheory.Kernel.IsLumping.aroots_charpoly_le`: hence the characteristic roots of the
  lumped transition matrix are among those of the original one, with at most their multiplicities.

## References

* J. G. Kemeny and J. L. Snell, *Finite Markov Chains*, Van Nostrand, 1960, §6.3.
* D. A. Levin, Y. Peres, and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed., AMS, 2017,
  Lemma 2.5 and Lemma 12.9.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix

namespace ProbabilityTheory.Kernel

section Basic

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- A kernel `κ'` on `T` is a lumping of `κ` along `f : S → T` if from every state `x`, the
probability `κ x (f ⁻¹' {t})` of stepping into the block `f ⁻¹' {t}` equals
`κ' (f x) {t}`. -/
def IsLumping (κ : Kernel S S) (f : S → T) (κ' : Kernel T T) : Prop :=
  ∀ x t, κ x (f ⁻¹' {t}) = κ' (f x) {t}

/-- Characterization of `IsLumping` by its defining block-transition identity. -/
theorem isLumping_def {κ : Kernel S S} {f : S → T} {κ' : Kernel T T} :
    κ.IsLumping f κ' ↔ ∀ x t, κ x (f ⁻¹' {t}) = κ' (f x) {t} := (Iff.rfl)

/-- Strong lumpability in the sense of Kemeny and Snell: there exists a single Markov kernel `κ'`
on `T` such that for every initial probability measure `ν`, the image path `n ↦ f (X n)` of the
chain of `κ` started from `ν` is the chain of `κ'` started from `ν.map f`. -/
def IsStronglyLumpable (κ : Kernel S S) [IsMarkovKernel κ] (f : S → T) : Prop :=
  ∃ (κ' : Kernel T T) (_ : IsMarkovKernel κ'), ∀ ν : Measure S, IsProbabilityMeasure ν →
    (markovChainLaw ν κ).map (fun ω n ↦ f (ω n)) = markovChainLaw (ν.map f) κ'

/-- Characterization of `IsStronglyLumpable` by its defining path-law identity. -/
theorem isStronglyLumpable_def {κ : Kernel S S} [IsMarkovKernel κ] {f : S → T} :
    κ.IsStronglyLumpable f ↔
      ∃ (κ' : Kernel T T) (_ : IsMarkovKernel κ'), ∀ ν : Measure S, IsProbabilityMeasure ν →
        (markovChainLaw ν κ).map (fun ω n ↦ f (ω n)) = markovChainLaw (ν.map f) κ' := (Iff.rfl)

/-- On a countable target space with measurable singletons, a lumping along a measurable map `f`
satisfies the row-intertwining identity `(κ x).map f = κ' (f x)` for every `x`. -/
theorem IsLumping.map_apply [Countable T] [MeasurableSingletonClass T]
    {κ : Kernel S S} {f : S → T} {κ' : Kernel T T}
    (h : κ.IsLumping f κ') (hf : Measurable f) (x : S) :
    (κ x).map f = κ' (f x) :=
  Measure.ext_iff_singleton.2 fun t ↦ by
    rw [Measure.map_apply hf (measurableSet_singleton t), h x t]

/-- **The lumped path law.** On a countable target space with measurable singletons, if `κ'` is a
Markov lumping of `κ` along a measurable map `f`, then for every initial measure `ν` on `S`, the
image path of the chain of `κ` started from `ν` is the chain of `κ'` started from `ν.map f`. -/
theorem IsLumping.map_markovChainLaw [Countable T] [MeasurableSingletonClass T]
    {κ : Kernel S S} [IsMarkovKernel κ] {f : S → T} {κ' : Kernel T T} [IsMarkovKernel κ']
    (h : κ.IsLumping f κ') (hf : Measurable f) (ν : Measure S) :
    (markovChainLaw ν κ).map (fun ω n ↦ f (ω n)) = markovChainLaw (ν.map f) κ' :=
  ν.markovChainLaw_map_comp κ κ' hf (h.map_apply hf)

/-- **The Kemeny–Snell criterion.** A Markov kernel `κ` is strongly lumpable along a measurable
map `f : S → T` (with `T` countable and having measurable singletons) if and only if any two
states in the same fibre of `f` have the same probability of stepping into every fibre of `f`. -/
theorem isStronglyLumpable_iff [Countable T] [MeasurableSingletonClass T]
    (κ : Kernel S S) [IsMarkovKernel κ] {f : S → T} (hf : Measurable f) :
    κ.IsStronglyLumpable f ↔
      ∀ x x', f x = f x' → ∀ t, κ x (f ⁻¹' {t}) = κ x' (f ⁻¹' {t}) := by
  classical
  constructor
  · rintro ⟨κ', _, hκ'⟩ x x' hfx t
    have hstep (y : S) : (κ y).map f = κ' (f y) := by
      have hlaw := hκ' (Measure.dirac y) inferInstance
      have heval := congrArg (Measure.map fun ω : ℕ → T ↦ ω 1) hlaw
      have hcomp : ((fun ω : ℕ → T ↦ ω 1) ∘ fun ω n ↦ f (ω n)) =
          f ∘ (fun ω : ℕ → S ↦ ω 1) := rfl
      rw [Measure.map_map (measurable_pi_apply 1) (by fun_prop), hcomp,
        ← Measure.map_map hf (measurable_pi_apply 1),
        markovChainLaw_dirac_map_eval_one, Measure.map_dirac' hf,
        markovChainLaw_dirac_map_eval_one] at heval
      exact heval
    have h1 := congrArg (fun μ : Measure T ↦ μ {t}) (hstep x)
    have h2 := congrArg (fun μ : Measure T ↦ μ {t}) (hstep x')
    rw [Measure.map_apply hf (measurableSet_singleton t)] at h1 h2
    rw [h1, hfx, ← h2]
  · intro hblock
    have hfac : Function.FactorsThrough (fun x ↦ (κ x).map f) f := fun x x' hfx ↦ by
      refine Measure.ext_of_singleton fun t ↦ ?_
      rw [Measure.map_apply hf (measurableSet_singleton t),
        Measure.map_apply hf (measurableSet_singleton t)]
      exact hblock x x' hfx t
    let κ' : Kernel T T :=
      Kernel.ofFunOfCountable (Function.extend f (fun x ↦ (κ x).map f) Measure.dirac)
    have hκ'_apply (t : T) :
        κ' t = Function.extend f (fun x ↦ (κ x).map f) Measure.dirac t := by
      simp [κ', Kernel.ofFunOfCountable]
    have : IsMarkovKernel κ' := ⟨fun t ↦ by
      rw [hκ'_apply]
      by_cases h : ∃ x, f x = t
      · obtain ⟨x, rfl⟩ := h
        rw [hfac.extend_apply]
        infer_instance
      · rw [Function.extend_apply' _ _ _ h]
        infer_instance⟩
    have hlump : κ.IsLumping f κ' := fun x t ↦ by
      rw [hκ'_apply, hfac.extend_apply, Measure.map_apply hf (measurableSet_singleton t)]
    exact ⟨κ', inferInstance, fun ν _ ↦ hlump.map_markovChainLaw hf ν⟩

end Basic

section Inheritance

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  [Countable T] [MeasurableSingletonClass T]

/-- On a countable target space with measurable singletons, a lumping of a Markov kernel along a
surjective measurable map `f` is a Markov kernel. -/
theorem IsLumping.isMarkovKernel {κ : Kernel S S} [IsMarkovKernel κ] {f : S → T}
    {κ' : Kernel T T} (h : κ.IsLumping f κ') (hf : Measurable f)
    (hsurj : Function.Surjective f) : IsMarkovKernel κ' :=
  ⟨hsurj.forall.2 fun x ↦ by
    rw [← h.map_apply hf x]
    infer_instance⟩

/-- On a countable target space with measurable singletons, a lumping along a measurable map `f`
sends every `κ`-invariant measure to a `κ'`-invariant measure. -/
theorem IsLumping.invariant_map {κ : Kernel S S} {f : S → T} {κ' : Kernel T T}
    (h : κ.IsLumping f κ') (hf : Measurable f) {π : Measure S} (hπ : κ.Invariant π) :
    κ'.Invariant (π.map f) :=
  hπ.map_of_map_apply hf (h.map_apply hf)

/-- On a countable target space with measurable singletons, a lumping along a measurable map `f`
sends every measure with respect to which `κ` is reversible to one with respect to which `κ'` is
reversible. -/
theorem IsLumping.isReversible_map {κ : Kernel S S} {f : S → T} {κ' : Kernel T T}
    (h : κ.IsLumping f κ') (hf : Measurable f) {π : Measure S} (hrev : κ.IsReversible π) :
    κ'.IsReversible (π.map f) :=
  hrev.map_of_map_apply hf (h.map_apply hf)

/-- On a countable target space with measurable singletons, a lumping along a surjective measurable
map `f` transports `φ`-irreducibility to `(φ.map f)`-irreducibility. -/
theorem IsLumping.isIrreducible_map {κ : Kernel S S} {f : S → T} {κ' : Kernel T T}
    (h : κ.IsLumping f κ') (hf : Measurable f) {φ : Measure S}
    (hirr : κ.IsIrreducible φ) (hsurj : Function.Surjective f) :
    κ'.IsIrreducible (φ.map f) :=
  hirr.map_of_map_apply hf (h.map_apply hf) hsurj

/-- On a countable target space with measurable singletons, a lumping along a surjective measurable
map `f` preserves irreducibility with respect to the counting measure. -/
theorem IsLumping.isIrreducible {κ : Kernel S S} {f : S → T} {κ' : Kernel T T}
    (h : κ.IsLumping f κ') (hf : Measurable f)
    (hirr : κ.IsIrreducible Measure.count) (hsurj : Function.Surjective f) :
    κ'.IsIrreducible Measure.count :=
  hirr.count_map_of_map_apply hf (h.map_apply hf) hsurj

end Inheritance

section Range

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] [Countable T]
  {κ : Kernel S S} {f : S → T} {κ' : Kernel T T}

/-- On a countable target space, the range of a map `f` along which a chain lumps is closed for the
lumped chain: no mass leaves it in one step. -/
theorem IsLumping.isClosedSet_range (h : κ.IsLumping f κ') : κ'.IsClosedSet (Set.range f) := by
  rw [isClosedSet_def, Set.forall_mem_range]
  intro x
  refine (measure_null_iff_singleton (Set.to_countable _)).2 fun t ht ↦ ?_
  rw [← h x t, Set.preimage_singleton_eq_empty.2 ht, measure_empty]

/-- If a chain on a nonempty state space lumps along `f` onto a chain on a countable space with
measurable singletons, and the lumped chain is irreducible with respect to counting measure, then
`f` is surjective. So, under these assumptions on the two spaces, the surjectivity in
`ProbabilityTheory.Kernel.IsLumping.isIrreducible` is necessary as well as sufficient. -/
theorem IsLumping.surjective_of_isIrreducible [Nonempty S] [MeasurableSingletonClass T]
    (h : κ.IsLumping f κ') (hirr : κ'.IsIrreducible Measure.count) : Function.Surjective f :=
  fun t ↦ h.isClosedSet_range.mem_of_reaches (Set.to_countable _).measurableSet
    (Set.mem_range_self (Classical.arbitrary S)) (isIrreducible_count_iff_forall_reaches.1 hirr _ t)

end Range

/-- On finite spaces with measurable singletons, if `κ'` is a lumping of a finite kernel `κ` along
`g`, the Dirichlet form of `f ∘ g` for `κ` and a finite measure `π` is that of `f` for `κ'` and the
image of `π` under `g`. -/
theorem IsLumping.dirichletForm_comp {S T : Type*} [Fintype S] [Fintype T] [MeasurableSpace S]
    [MeasurableSpace T] [MeasurableSingletonClass S] [MeasurableSingletonClass T]
    {κ : Kernel S S} [IsFiniteKernel κ] {g : S → T} {κ' : Kernel T T} (h : κ.IsLumping g κ')
    (π : Measure S) [IsFiniteMeasure π] (f : T → ℝ) :
    κ.dirichletForm π (fun x ↦ f (g x)) = κ'.dirichletForm (π.map g) f := by
  have hg : Measurable g := .of_discrete
  have hsum (μ : Measure S) [IsFiniteMeasure μ] (F : T → ℝ) :
      ∑ x, μ.real {x} * F (g x) = ∑ t, (μ.map g).real {t} * F t := by
    have hF := integral_map (μ := μ) hg.aemeasurable (f := F) .of_discrete
    simpa only [integral_fintype Integrable.of_finite, smul_eq_mul] using hF.symm
  have hrow (x : S) : ∑ y, (κ x).real {y} * (f (g x) - f (g y)) ^ 2 =
      ∑ t, (κ' (g x)).real {t} * (f (g x) - f t) ^ 2 := by
    rw [hsum (κ x) fun t ↦ (f (g x) - f t) ^ 2, h.map_apply hg]
  refine mul_left_cancel₀ (two_ne_zero' ℝ) ?_
  simp only [← sum_sum_mul_sub_sq_eq_two_mul_dirichletForm, mul_assoc, ← Finset.mul_sum, hrow]
  exact hsum π fun s ↦ ∑ t, (κ' s).real {t} * (f s - f t) ^ 2

section Spectrum

variable {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T]
  [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace T]

/-- For a finite kernel `κ` lumped along `f : S → T`, the transition matrices intertwine via the
block-membership indicator matrix `U x t = if f x = t then 1 else 0`: `P * U = U * P̂`. -/
theorem IsLumping.transitionMatrix_mul_indicator {κ : Kernel S S} [IsFiniteKernel κ]
    {f : S → T} {κ' : Kernel T T} (h : κ.IsLumping f κ') :
    κ.transitionMatrix * Matrix.of (fun x t ↦ if f x = t then (1 : ℝ) else 0) =
      Matrix.of (fun x t ↦ if f x = t then (1 : ℝ) else 0) * κ'.transitionMatrix := by
  ext x t
  simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_filter,
    transitionMatrix_apply]
  have hfib : (↑(Finset.univ.filter fun y : S ↦ f y = t) : Set S) = f ⁻¹' {t} := by
    ext y
    simp
  rw [sum_measureReal_singleton, hfib, measureReal_def, measureReal_def, h x t]

/-- **The spectrum of a lumped chain.** If a finite kernel `κ` on a finite state space lumps along
a surjective map `f : S → T`, then the characteristic polynomial of the lumped transition matrix
divides that of the original transition matrix. -/
theorem IsLumping.charpoly_dvd [DecidableEq S] {κ : Kernel S S} [IsFiniteKernel κ]
    {f : S → T} {κ' : Kernel T T} (h : κ.IsLumping f κ') (hsurj : Function.Surjective f) :
    κ'.transitionMatrix.charpoly ∣ κ.transitionMatrix.charpoly := by
  let U : Matrix S T ℝ := Matrix.of fun x t ↦ if f x = t then 1 else 0
  have hU_mulVec (v : T → ℝ) (x : S) : U.mulVec v x = v (f x) := by
    simp [U, Matrix.mulVec, dotProduct]
  have hU_eq : U.mulVecLin = LinearMap.funLeft ℝ ℝ f := by
    ext v x
    simp [hU_mulVec]
  have hU_inj : Function.Injective U.mulVecLin :=
    hU_eq ▸ LinearMap.funLeft_injective_of_surjective ℝ ℝ f hsurj
  have hcomp : U.mulVecLin.comp κ'.transitionMatrix.mulVecLin =
      κ.transitionMatrix.mulVecLin.comp U.mulVecLin := by
    rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, h.transitionMatrix_mul_indicator]
  simpa only [Matrix.charpoly_mulVecLin] using
    LinearMap.charpoly_dvd_of_injective_of_comp_eq_comp
      κ'.transitionMatrix.mulVecLin κ.transitionMatrix.mulVecLin U.mulVecLin hU_inj hcomp

/-- **The eigenvalues of a lumped chain.** If a finite kernel `κ` on a finite state space lumps
along a surjective map, then the characteristic roots of the lumped transition matrix in a domain
`K` over `ℝ` are characteristic roots of the original transition matrix, with at most their
multiplicities. -/
theorem IsLumping.aroots_charpoly_le [DecidableEq S] {κ : Kernel S S} [IsFiniteKernel κ]
    {f : S → T} {κ' : Kernel T T} (h : κ.IsLumping f κ') (hsurj : Function.Surjective f)
    (K : Type*) [CommRing K] [IsDomain K] [Algebra ℝ K] :
    κ'.transitionMatrix.charpoly.aroots K ≤ κ.transitionMatrix.charpoly.aroots K := by
  rw [Polynomial.aroots_def, Polynomial.aroots_def]
  exact Polynomial.roots.le_of_dvd ((Matrix.charpoly_monic _).map _).ne_zero
    (Polynomial.map_dvd _ (h.charpoly_dvd hsurj))

end Spectrum

end ProbabilityTheory.Kernel
