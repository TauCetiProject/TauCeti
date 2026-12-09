/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Immigration
public import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.Prod
import TauCeti.Probability.MarkovChain.Simulation

/-!
# The Galton–Watson recursion with immigration

A Galton–Watson process with immigration is usually described through family sizes: individual
`i` of generation `n` has `L n i` children, and `y n` immigrants join these children, so that the
generation sizes satisfy

`Z 0 = a`, `Z (n + 1) = L n 0 + ⋯ + L n (Z n - 1) + y n`.

This file defines that sequence, `TauCeti.Probability.gwRecursion L y a`, as a function of the
array `L` of offspring counts, the sequence `y` of immigration counts and the initial size `a`,
and proves that it realizes the Markov chain of
`MeasureTheory.Measure.IsGaltonWatsonImmigration`: if all the counts are independent random
variables, the offspring counts with law `ν` and the immigration counts with law `ρ`, then the
path of the recursion has the law of the chain with kernel `ν.immigrationKernel ρ` started at `a`.

The immigrants of a generation are counted after the reproduction of that generation, as in
`MeasureTheory.Measure.immigrationKernel`: the `y n` immigrants are added to the children of
generation `n` and first reproduce in the following generation.

The recursion keeps the offspring counts and the immigration counts as separate arguments. On the
product of the space of offspring arrays and the space of immigration sequences, each with its
product law, one may therefore fix the immigration sequence and study the recursion as a function
of the offspring array alone, which is how limit theorems for the process with immigration are
proved by conditioning on the immigration. Without immigration and from one individual, the
recursion realizes the Galton–Watson process itself.

## Main definitions

* `TauCeti.Probability.gwRecursion L y a`: the generation sizes obtained from the offspring counts
  `L`, the immigration counts `y` and `a` initial individuals.

## Main results

* `TauCeti.Probability.gwRecursion_congr`: generation `n` depends only on the immigration counts
  of the generations before `n` and on the offspring counts of their individuals.
* `TauCeti.Probability.le_gwRecursion_succ`: generation `n + 1` contains the `y n` immigrants.
* `TauCeti.Probability.gwRecursion_const`: with `c` children per individual and `b` immigrants
  per generation, generation `n` has `a c ^ n + b (1 + c + ⋯ + c ^ (n - 1))` individuals.
* `TauCeti.Probability.hasLaw_gwRecursion`: for independent counts with laws `ν` and `ρ`, the
  path of the recursion has the law of the chain with kernel `ν.immigrationKernel ρ` started at
  `a`.
* `TauCeti.Probability.isGaltonWatsonImmigration_gwRecursion`,
  `TauCeti.Probability.isGaltonWatson_gwRecursion`: started from no individuals the recursion is a
  Galton–Watson process with immigration, and without immigration, started from one individual, it
  is a Galton–Watson process.
* `TauCeti.Probability.hasLaw_gwRecursion_prod_infinitePi`: the realization on the product of the
  space of offspring arrays and the space of immigration sequences.

## Implementation notes

The recursion is defined directly rather than through `TauCeti.Probability.randomizedChain`,
which reads its initial state off the noise at time `0` and makes its `n`-th step with the noise
at time `n + 1`: here the initial size is a parameter and step `n` uses `L n` and `y n`. The path
law is nevertheless deduced from `TauCeti.Probability.hasLaw_randomizedChain`, since a sequence of
independent identically distributed noises and its shift have the same law.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  Section 12.1 and the proof of Theorem 12.3.
* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press
  (2019), Section 4.3.4, for the recursion without immigration.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace TauCeti.Probability

/-! ### The recursion -/

/-- The **Galton–Watson recursion with immigration**: the sizes of the successive generations of a
population started from `a` individuals, in which individual `i` of generation `n` has `L n i`
children and `y n` immigrants join the children of generation `n`. Thus generation `0` has `a`
individuals and generation `n + 1` has `L n 0 + ⋯ + L n (z - 1) + y n` individuals, where `z` is
the size of generation `n`. The immigrants are counted after reproduction: they first reproduce in
the following generation. -/
def gwRecursion (L : ℕ → ℕ → ℕ) (y : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => a
  | n + 1 => ∑ i ∈ range (gwRecursion L y a n), L n i + y n

/-- Generation `0` consists of the initial individuals. -/
@[simp]
theorem gwRecursion_zero (L : ℕ → ℕ → ℕ) (y : ℕ → ℕ) (a : ℕ) : gwRecursion L y a 0 = a := (rfl)

/-- Generation `n + 1` consists of the children of the individuals of generation `n` and of the
immigrants `y n`. -/
@[simp]
theorem gwRecursion_succ (L : ℕ → ℕ → ℕ) (y : ℕ → ℕ) (a n : ℕ) :
    gwRecursion L y a (n + 1) = ∑ i ∈ range (gwRecursion L y a n), L n i + y n := (rfl)

/-- Generation `n` depends only on the immigration counts of the generations before `n` and on
the offspring counts of the individuals of those generations. -/
theorem gwRecursion_congr {L L' : ℕ → ℕ → ℕ} {y y' : ℕ → ℕ} {a n : ℕ}
    (hL : ∀ k < n, ∀ i < gwRecursion L y a k, L k i = L' k i) (hy : ∀ k < n, y k = y' k) :
    gwRecursion L y a n = gwRecursion L' y' a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [gwRecursion_succ, gwRecursion_succ, hy n n.lt_succ_self,
      ← ih (fun k hk => hL k (hk.trans n.lt_succ_self)) fun k hk => hy k (hk.trans n.lt_succ_self)]
    exact congrArg (· + y' n) (sum_congr rfl fun i hi => hL n n.lt_succ_self i (mem_range.1 hi))

/-- Generation `n + 1` contains the immigrants `y n`. -/
theorem le_gwRecursion_succ (L : ℕ → ℕ → ℕ) (y : ℕ → ℕ) (a n : ℕ) :
    y n ≤ gwRecursion L y a (n + 1) :=
  Nat.le_add_left _ _

/-- If every individual has exactly `c` children and exactly `b` immigrants arrive in every
generation, then generation `n` has `a c ^ n + b (1 + c + ⋯ + c ^ (n - 1))` individuals. -/
theorem gwRecursion_const (a b c n : ℕ) :
    gwRecursion (fun _ _ => c) (fun _ => b) a n = a * c ^ n + b * ∑ i ∈ range n, c ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [gwRecursion_succ, ih, sum_const, card_range, smul_eq_mul, geom_sum_succ]
    ring

/-- The generation sizes of the recursion driven by measurable offspring and immigration counts
are measurable. -/
theorem measurable_gwRecursion {Ω : Type*} [MeasurableSpace Ω] {L : ℕ → ℕ → Ω → ℕ}
    {Y : ℕ → Ω → ℕ} (hL : ∀ n i, Measurable (L n i)) (hY : ∀ n, Measurable (Y n)) (a n : ℕ) :
    Measurable fun ω => gwRecursion (fun k i => L k i ω) (fun k => Y k ω) a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [gwRecursion_succ]
    have hsum : Measurable fun q : ℕ × Ω => ∑ i ∈ range q.1, L n i q.2 :=
      measurable_from_prod_countable_right fun k =>
        Finset.measurable_fun_sum (range k) fun i _ => hL n i
    exact (hsum.comp (ih.prodMk measurable_id)).add (hY n)

/-! ### The path law -/

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν ρ : Measure ℕ}
  [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

/-- One generation of the recursion: from `x` individuals whose offspring counts are independent
with law `ν`, together with an independent number of immigrants with law `ρ`, the next generation
has law `ν.immigrationKernel ρ x`. -/
private theorem hasLaw_sum_range_add_infinitePi_prod (ν ρ : Measure ℕ) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] (x : ℕ) :
    HasLaw (fun u : (ℕ → ℕ) × ℕ => ∑ i ∈ range x, u.1 i + u.2) (ν.immigrationKernel ρ x)
      ((Measure.infinitePi fun _ : ℕ => ν).prod ρ) := by
  have hrow : HasLaw (fun v : ℕ → ℕ => ∑ i ∈ range x, v i) (ν.convolutionPower x)
      (Measure.infinitePi fun _ : ℕ => ν) := by
    simpa only [card_range, sum_fn, id_eq] using
      (iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ => (id : ℕ → ℕ))
        fun _ => measurable_id).hasLaw_finset_sum_convolutionPower
        (fun i => (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).hasLaw) (range x)
  have hmeas : Measurable fun v : ℕ → ℕ => ∑ i ∈ range x, v i := by fun_prop
  rw [Measure.immigrationKernel_apply]
  exact IndepFun.hasLaw_add (hrow.comp measurePreserving_fst.hasLaw) measurePreserving_snd.hasLaw
    (indepFun_prod hmeas measurable_id)

/-- The path law of the recursion when the pairs formed by the offspring counts and the
immigration count of each generation are independent, each with the law of an independent
sequence with law `ν` paired with an independent count with law `ρ`. -/
private theorem hasLaw_gwRecursion_of_iIndepFun_prodMk {V : ℕ → Ω → (ℕ → ℕ) × ℕ}
    (hV : ∀ n, Measurable (V n)) (hindep : iIndepFun V μ)
    (hlaw : ∀ n, HasLaw (V n) ((Measure.infinitePi fun _ : ℕ => ν).prod ρ) μ) (a : ℕ) :
    HasLaw (fun ω => gwRecursion (fun n => (V n ω).1) (fun n => (V n ω).2) a)
      (markovChainLaw (Measure.dirac a) (ν.immigrationKernel ρ)) μ := by
  have := hindep.isProbabilityMeasure
  set β : Measure ((ℕ → ℕ) × ℕ) := (Measure.infinitePi fun _ : ℕ => ν).prod ρ
  -- The recursion as a function `Ψ` of the sequence of generation noises.
  let Ψ (v : ℕ → (ℕ → ℕ) × ℕ) : ℕ → ℕ := gwRecursion (fun n => (v n).1) (fun n => (v n).2) a
  have hΨ : Measurable Ψ := measurable_pi_iff.2 fun n =>
    measurable_gwRecursion (L := fun k i (v : ℕ → (ℕ → ℕ) × ℕ) => (v k).1 i)
      (Y := fun k v => (v k).2)
      (by fun_prop) (by fun_prop) a n
  -- `randomizedChain` reads its initial state off the noise at time `0` and makes its `n`-th
  -- step with the noise at time `n + 1`, so it is `Ψ` of the shifted noise sequence.
  let f (z : ℕ) (u : (ℕ → ℕ) × ℕ) : ℕ := ∑ i ∈ range z, u.1 i + u.2
  have hf : Measurable (Function.uncurry f) :=
    measurable_from_prod_countable_right fun z =>
      (Finset.measurable_fun_sum (range z) fun i _ =>
        (measurable_pi_apply i).comp measurable_fst).add measurable_snd
  have hchain (u : ℕ → (ℕ → ℕ) × ℕ) :
      randomizedChain (fun _ => a) f u = Ψ fun n => u (n + 1) := by
    funext n
    induction n with
    | zero => simp [Ψ]
    | succ n ih => simp [Ψ, f, ← ih]
  have hshift : HasLaw (fun ω => Ψ fun n => V (n + 1) ω)
      (markovChainLaw (Measure.dirac a) (ν.immigrationKernel ρ)) μ := by
    simpa only [hchain] using hasLaw_randomizedChain (g := fun _ => a) measurable_const hf hV
      hindep hlaw (Measure.dirac a) (ν.immigrationKernel ρ) (by simp [β])
      fun x => (hasLaw_sum_range_add_infinitePi_prod ν ρ x).map_eq
  -- The noise sequence and its shift have the same law, so `Ψ` of either has the same law.
  have hseq : HasLaw (fun ω n => V n ω) (Measure.infinitePi fun _ : ℕ => β) μ :=
    hindep.hasLaw_infinitePi hlaw (measurable_pi_iff.2 hV).aemeasurable
  have hseq' : HasLaw (fun ω n => V (n + 1) ω) (Measure.infinitePi fun _ : ℕ => β) μ :=
    (hindep.precomp Nat.succ_injective).hasLaw_infinitePi (fun n => hlaw (n + 1))
      (measurable_pi_iff.2 fun n => hV (n + 1)).aemeasurable
  have hΨlaw : HasLaw Ψ ((Measure.infinitePi fun _ : ℕ => β).map Ψ)
      (Measure.infinitePi fun _ : ℕ => β) := hasLaw_map hΨ.aemeasurable
  have hmap : markovChainLaw (Measure.dirac a) (ν.immigrationKernel ρ) =
      (Measure.infinitePi fun _ : ℕ => β).map Ψ :=
    hshift.map_eq.symm.trans (hΨlaw.comp hseq').map_eq
  exact hmap ▸ hΨlaw.comp hseq

/-- The path law of the recursion driven by measurable independent counts. -/
private theorem hasLaw_gwRecursion_of_measurable {L : ℕ → ℕ → Ω → ℕ} {Y : ℕ → Ω → ℕ}
    (hLm : ∀ n i, Measurable (L n i)) (hYm : ∀ n, Measurable (Y n))
    (hindep : iIndepFun (Sum.elim (fun p : ℕ × ℕ => L p.1 p.2) Y) μ)
    (hL : ∀ n i, HasLaw (L n i) ν μ) (hY : ∀ n, HasLaw (Y n) ρ μ) (a : ℕ) :
    HasLaw (fun ω => gwRecursion (fun n i => L n i ω) (fun n => Y n ω) a)
      (markovChainLaw (Measure.dirac a) (ν.immigrationKernel ρ)) μ := by
  have := hindep.isProbabilityMeasure
  set Z : (ℕ × ℕ) ⊕ ℕ → Ω → ℕ := Sum.elim (fun p : ℕ × ℕ => L p.1 p.2) Y
  have hZm : ∀ s, Measurable (Z s) := Sum.rec (fun p => hLm p.1 p.2) hYm
  -- The noise of generation `n` is read off the block of counts carrying the index `n`.
  let gen : (ℕ × ℕ) ⊕ ℕ → ℕ := Sum.elim Prod.fst id
  let V (n : ℕ) (ω : Ω) : (ℕ → ℕ) × ℕ := (fun i => L n i ω, Y n ω)
  -- Measurability is for the block σ-algebra on `Ω`, so it is passed to `measurable_pi_iff`.
  have hVblock (n : ℕ) : Measurable[blockSigma Z (gen ⁻¹' {n})] (V n) :=
    Measurable.prodMk
      ((@measurable_pi_iff Ω ℕ (fun _ => ℕ) (blockSigma Z (gen ⁻¹' {n})) _ _).2 fun i =>
        measurable_blockSigma_of_mem (Z := Z) (i := .inl (n, i)) rfl)
      (measurable_blockSigma_of_mem (Z := Z) (i := .inr n) rfl)
  have hVindep : iIndepFun V μ :=
    iIndep_of_iIndep_of_le
      (hindep.iIndep_blockSigma (fun _ s _ => hZm s) (pairwise_disjoint_fiber gen))
      fun n => (hVblock n).comap_le
  have hVlaw (n : ℕ) : HasLaw (V n) ((Measure.infinitePi fun _ : ℕ => ν).prod ρ) μ := by
    have hrow : HasLaw (fun ω i => L n i ω) (Measure.infinitePi fun _ : ℕ => ν) μ :=
      iIndepFun.hasLaw_infinitePi (hL n)
        (hindep.precomp (g := fun i => Sum.inl (n, i)) fun i j hij => by simpa using hij)
        (measurable_pi_iff.2 (hLm n)).aemeasurable
    have hrowY : IndepFun (fun ω i => L n i ω) (Y n) μ :=
      (hindep.indepFun_fun_sumElim (fun p => hLm p.1 p.2) hYm).comp
        (φ := fun (z : ℕ × ℕ → ℕ) i => z (n, i)) (ψ := fun z : ℕ → ℕ => z n)
        (by fun_prop) (by fun_prop)
    exact hrowY.hasLaw_prod hrow (hY n)
  exact hasLaw_gwRecursion_of_iIndepFun_prodMk
    (fun n => (measurable_pi_iff.2 (hLm n)).prodMk (hYm n)) hVindep hVlaw a

/-- **The Galton–Watson recursion realizes the Markov chain.** Let the offspring counts `L n i`
and the immigration counts `Y n` be random variables that are all mutually independent, the
offspring counts with law `ν` and the immigration counts with law `ρ`. Then the path of the
recursion started from `a` individuals has the law of the Markov chain with kernel
`ν.immigrationKernel ρ` started at `a`. -/
theorem hasLaw_gwRecursion {L : ℕ → ℕ → Ω → ℕ} {Y : ℕ → Ω → ℕ}
    (hindep : iIndepFun (Sum.elim (fun p : ℕ × ℕ => L p.1 p.2) Y) μ)
    (hL : ∀ n i, HasLaw (L n i) ν μ) (hY : ∀ n, HasLaw (Y n) ρ μ) (a : ℕ) :
    HasLaw (fun ω => gwRecursion (fun n i => L n i ω) (fun n => Y n ω) a)
      (markovChainLaw (Measure.dirac a) (ν.immigrationKernel ρ)) μ := by
  -- Replace the counts by measurable versions; almost surely none of them changes.
  let L' (n i : ℕ) : Ω → ℕ := (hL n i).aemeasurable.mk (L n i)
  let Y' (n : ℕ) : Ω → ℕ := (hY n).aemeasurable.mk (Y n)
  have hLL' (n i : ℕ) : L n i =ᵐ[μ] L' n i := (hL n i).aemeasurable.ae_eq_mk
  have hYY' (n : ℕ) : Y n =ᵐ[μ] Y' n := (hY n).aemeasurable.ae_eq_mk
  have hindep' : iIndepFun (Sum.elim (fun p : ℕ × ℕ => L' p.1 p.2) Y') μ :=
    hindep.congr (Sum.rec (fun p => hLL' p.1 p.2) hYY')
  refine (hasLaw_gwRecursion_of_measurable (fun n i => (hL n i).aemeasurable.measurable_mk)
    (fun n => (hY n).aemeasurable.measurable_mk) hindep'
    (fun n i => (hL n i).congr (hLL' n i).symm) (fun n => (hY n).congr (hYY' n).symm) a).congr ?_
  filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 (hLL' n), ae_all_iff.2 hYY'] with ω hLω hYω
  exact congrArg₂ (gwRecursion · · a) (funext₂ hLω) (funext hYω)

/-- The recursion started from no individuals, driven by independent offspring counts with law
`ν` and independent immigration counts with law `ρ`, is a Galton–Watson process with
immigration. -/
theorem isGaltonWatsonImmigration_gwRecursion {L : ℕ → ℕ → Ω → ℕ} {Y : ℕ → Ω → ℕ}
    (hindep : iIndepFun (Sum.elim (fun p : ℕ × ℕ => L p.1 p.2) Y) μ)
    (hL : ∀ n i, HasLaw (L n i) ν μ) (hY : ∀ n, HasLaw (Y n) ρ μ) :
    ν.IsGaltonWatsonImmigration ρ
      (fun n ω => gwRecursion (fun k i => L k i ω) (fun k => Y k ω) 0 n) μ :=
  Measure.isGaltonWatsonImmigration_iff.2 (hasLaw_gwRecursion hindep hL hY 0)

/-- The recursion without immigration started from one individual, driven by independent
offspring counts with law `ν`, is a Galton–Watson process. -/
theorem isGaltonWatson_gwRecursion {L : ℕ → ℕ → Ω → ℕ}
    (hindep : iIndepFun (fun p : ℕ × ℕ => L p.1 p.2) μ) (hL : ∀ n i, HasLaw (L n i) ν μ) :
    ν.IsGaltonWatson (fun n ω => gwRecursion (fun k i => L k i ω) 0 1 n) μ := by
  have := hindep.isProbabilityMeasure
  -- Adjoining the constant immigration counts `0` keeps the family independent.
  have hindep' : iIndepFun (Sum.elim (fun p : ℕ × ℕ => L p.1 p.2) fun (_ : ℕ) (_ : Ω) => 0) μ := by
    refine iIndepFun.of_subtype_of_ae_eq_const_outside (s := Set.range Sum.inl) ?_ ?_
    · exact hindep.of_precomp (g := fun p => ⟨Sum.inl p, p, rfl⟩)
        fun ⟨_, p, hp⟩ => ⟨p, by simp [hp]⟩
    · rintro (p | n) hs
      · exact absurd ⟨p, rfl⟩ hs
      · exact ⟨0, .rfl⟩
  have h := hasLaw_gwRecursion (ρ := Measure.dirac 0) hindep' hL
    (fun _ => hasLaw_dirac_of_ae_eq .rfl) 1
  simp only [Measure.immigrationKernel_dirac_zero] at h
  exact Measure.isGaltonWatson_iff.2 h

/-- **The realization on a product space.** On the product of the space of offspring arrays, with
the product law of `ν`, and the space of immigration sequences, with the product law of `ρ`, the
path of the recursion started from `a` individuals has the law of the Markov chain with kernel
`ν.immigrationKernel ρ` started at `a`. -/
theorem hasLaw_gwRecursion_prod_infinitePi (ν ρ : Measure ℕ) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] (a : ℕ) :
    HasLaw (fun p : (ℕ → ℕ → ℕ) × (ℕ → ℕ) => gwRecursion p.1 p.2 a)
      (markovChainLaw (Measure.dirac a) (ν.immigrationKernel ρ))
      ((Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => ν).prod
        (Measure.infinitePi fun _ : ℕ => ρ)) := by
  refine hasLaw_gwRecursion (L := fun n i (p : (ℕ → ℕ → ℕ) × (ℕ → ℕ)) => p.1 n i)
    (Y := fun n p => p.2 n) ?_ ?_ ?_ a
  · exact iIndepFun_sumElim_prod
      (iIndepFun_uncurry_infinitePi' (X := fun _ _ => (id : ℕ → ℕ)) (fun _ _ : ℕ => ν)
        fun _ _ => measurable_id)
      (iIndepFun_infinitePi (P := fun _ : ℕ => ρ) (X := fun _ => (id : ℕ → ℕ))
        fun _ => measurable_id)
  · exact fun n i => ((measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).comp
      ((measurePreserving_eval_infinitePi (fun _ : ℕ => Measure.infinitePi fun _ : ℕ => ν) n).comp
        measurePreserving_fst)).hasLaw
  · exact fun n => ((measurePreserving_eval_infinitePi (fun _ : ℕ => ρ) n).comp
      measurePreserving_snd).hasLaw

end Law

end TauCeti.Probability
