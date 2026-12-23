/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Immigration
public import TauCeti.Probability.Process.Filtration.Draw
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.CondExp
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
* `TauCeti.Probability.setLIntegral_gwRecursion_succ`: with fixed immigration, the expected
  population on any event determined by past offspring rows satisfies a one-step recursion.
* `ProbabilityTheory.iIndepFun.hasLaw_gwRecursion`: for independent counts with laws `ν` and
  `ρ`, the path of the recursion has the law of the chain with kernel `ν.immigrationKernel ρ`
  started at `a`.
* `ProbabilityTheory.iIndepFun.isGaltonWatsonImmigration_gwRecursion`,
  `ProbabilityTheory.iIndepFun.isGaltonWatson_gwRecursion`: started from no individuals the
  recursion is a Galton–Watson process with immigration, and without immigration, started from
  one individual, it is a Galton–Watson process.
* `MeasureTheory.Measure.hasLaw_gwRecursion_prod_infinitePi`: the realization on the product of the
  space of offspring arrays and the space of immigration sequences.
* `MeasureTheory.Measure.IsGaltonWatsonImmigration.ae_iff_gwRecursion` transfers almost sure
  results from the recursion to a process specified by its path law.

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

/-! ### Fixed immigration -/

section FixedImmigration

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure ℕ}
  {L : ℕ → Ω → ℕ → ℕ} (hL : ∀ n, Measurable (L n)) (y : ℕ → ℕ) (a : ℕ)

/-- With fixed immigration, generation `n` is measurable given the first `n` offspring rows. -/
theorem measurable_gwRecursion_drawFiltration (n : ℕ) :
    Measurable[drawFiltration L hL n] fun ω => gwRecursion (fun k => L k ω) y a n := by
  -- Zeroing all later rows leaves generation `n` unchanged.
  let R (k i : ℕ) (ω : Ω) := if k < n then L k ω i else 0
  have hR (k i : ℕ) : Measurable[drawFiltration L hL n] (R k i) := by
    by_cases hk : k < n
    · simp only [R, hk, ↓reduceIte]
      exact (measurable_pi_apply i).comp (measurable_drawFiltration hL hk)
    · simp [R, hk]
  have he (ω : Ω) : gwRecursion (fun k => L k ω) y a n =
      gwRecursion (fun k i => R k i ω) y a n :=
    gwRecursion_congr (fun k hk i _ => by simp [R, hk]) (fun _ _ => rfl)
  simp_rw [he]
  exact @measurable_gwRecursion Ω (drawFiltration L hL n) R (fun k _ => y k) hR
    (fun _ => measurable_const) a n

variable [IsProbabilityMeasure ν]

/-- If the current offspring row has product law and is independent of the previous rows,
the expected size of the next generation on any past event is obtained by multiplying by the
offspring mean and adding the immigrants. This holds even when the offspring mean is infinite. -/
theorem setLIntegral_gwRecursion_succ (n : ℕ)
    (hind : IndepFun (fun ω (i : Fin n) => L i ω) (L n) μ)
    (hlaw : HasLaw (L n) (Measure.infinitePi fun _ : ℕ => ν) μ) {s : Set Ω}
    (hs : MeasurableSet[drawFiltration L hL n] s) :
    ∫⁻ ω in s, (gwRecursion (fun k => L k ω) y a (n + 1) : ℝ≥0∞) ∂μ =
      (∫⁻ ω in s, (gwRecursion (fun k => L k ω) y a n : ℝ≥0∞) ∂μ) * ν.offspringMean +
        y n * μ s := by
  have := hlaw.isProbabilityMeasure
  let Z (ω : Ω) := gwRecursion (fun k => L k ω) y a n
  have hZ : Measurable[drawFiltration L hL n] Z := measurable_gwRecursion_drawFiltration hL y a n
  have hZm := hZ.mono ((drawFiltration L hL).le n) le_rfl
  have hi : Indep (MeasurableSpace.pi.comap (L n)) (drawFiltration L hL n) μ := by
    rw [drawFiltration_eq_comap]
    exact (IndepFun_iff_Indep _ _ μ).mp hind.symm
  let f (p : ℕ × (ℕ → ℕ)) : ℝ≥0∞ := ↑((∑ i ∈ range p.1, p.2 i) + y n)
  have hf : Measurable f := measurable_from_prod_countable_right fun j => by
    dsimp [f]
    fun_prop
  have hrow (j : ℕ) : (∫⁻ v, f (j, v) ∂Measure.infinitePi fun _ : ℕ => ν) =
      j * ν.offspringMean + y n := by
    have h := (Measure.hasLaw_immigrationKernel_apply ν (Measure.dirac (y n)) j).lintegral_comp
      (f := Nat.cast) (measurable_of_countable _).aemeasurable
    rw [Measure.lintegral_immigrationKernel_apply, lintegral_dirac, Measure.prod_dirac,
      lintegral_map (by fun_prop) measurable_prodMk_right] at h
    exact h
  calc
    _ = ∫⁻ p, f p ∂(μ.restrict s).map (fun ω => (Z ω, L n ω)) := by
      rw [lintegral_map hf (hZm.prodMk (hL n))]
      simp [f, Z]
    _ = _ := by
      rw [map_restrict_prodMk_eq_prod_of_indep ((drawFiltration L hL).le n) hZ (hL n) hi hs,
        hlaw.map_eq, lintegral_prod _ hf.aemeasurable]
      simp_rw [hrow]
      rw [lintegral_map (by fun_prop) hZm, lintegral_add_right _ measurable_const,
        lintegral_mul_const _ (by fun_prop), setLIntegral_const]

/-- With fixed immigration and finite offspring mean, each generation is integrable. -/
theorem integrable_gwRecursion (hind : iIndepFun L μ)
    (hlaw : ∀ n, HasLaw (L n) (Measure.infinitePi fun _ : ℕ => ν) μ)
    (hm : ν.offspringMean ≠ ∞) (n : ℕ) :
    Integrable (fun ω => (gwRecursion (fun k => L k ω) y a n : ℝ)) μ := by
  have := hind.isProbabilityMeasure
  obtain ⟨L', hL', he, hind', -, -⟩ := hind.exists_measurable_ae_eq_of_identDistrib
    (fun k => (hlaw k).identDistrib (hlaw 0))
  suffices h : Integrable (fun ω => (gwRecursion (fun k => L' k ω) y a n : ℝ)) μ by
    refine h.congr ?_
    filter_upwards [ae_all_iff.mpr he] with ω hω
    rw [funext hω]
  have hZ := (measurable_gwRecursion_drawFiltration hL' y a n).mono
    ((drawFiltration L' hL').le n) le_rfl
  refine (lintegral_ofReal_ne_top_iff_integrable
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hZ).aestronglyMeasurable
    (.of_forall fun _ => Nat.cast_nonneg _)).mp ?_
  simp only [Function.comp_apply, ENNReal.ofReal_natCast]
  clear hZ
  induction n with
  | zero => simp
  | succ n ih =>
    have h := setLIntegral_gwRecursion_succ hL' y a n (hind'.indepFun_prefix hL' n)
      ((hlaw n).congr (he n).symm) MeasurableSet.univ
    rw [Measure.restrict_univ, measure_univ] at h
    rw [h]
    finiteness

end FixedImmigration

/-! ### The path law -/

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν ρ : Measure ℕ}
  [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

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
      fun x => (Measure.hasLaw_immigrationKernel_apply ν ρ x).map_eq
  -- The noise sequence and its shift have the same law, so `Ψ` of either has the same law.
  have hseq : HasLaw (fun ω n => V n ω) (Measure.infinitePi fun _ : ℕ => β) μ :=
    hindep.hasLaw_infinitePi hlaw (measurable_pi_iff.2 hV).aemeasurable
  have hseq' : HasLaw (fun ω n => V (n + 1) ω) (Measure.infinitePi fun _ : ℕ => β) μ :=
    (hindep.precomp Nat.succ_injective).hasLaw_infinitePi (fun n => hlaw (n + 1))
      (measurable_pi_iff.2 fun n => hV (n + 1)).aemeasurable
  exact HasLaw.comp_of_hasLaw_comp hΨ.aemeasurable hseq' hseq hshift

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
theorem _root_.ProbabilityTheory.iIndepFun.hasLaw_gwRecursion
    {L : ℕ → ℕ → Ω → ℕ} {Y : ℕ → Ω → ℕ}
    (hindep : iIndepFun (Sum.elim (fun p : ℕ × ℕ => L p.1 p.2) Y) μ)
    (hL : ∀ n i, HasLaw (L n i) ν μ) (hY : ∀ n, HasLaw (Y n) ρ μ) (a : ℕ) :
    HasLaw (fun ω => gwRecursion (fun n i => L n i ω) (fun n => Y n ω) a)
      (markovChainLaw (Measure.dirac a) (ν.immigrationKernel ρ)) μ := by
  -- Replace the counts by measurable versions; almost surely none of them changes.
  obtain ⟨Z, hZm, hZ, -, hindep'⟩ := hindep.exists_measurable_ae_eq (s := Set.univ)
    (by rintro (p | n) -; exacts [(hL p.1 p.2).aemeasurable, (hY n).aemeasurable]) 0
  have hLL' (n i : ℕ) : L n i =ᵐ[μ] Z (.inl (n, i)) := hZ (.inl (n, i)) trivial
  have hYY' (n : ℕ) : Y n =ᵐ[μ] Z (.inr n) := hZ (.inr n) trivial
  have hel : Sum.elim (fun p : ℕ × ℕ => Z (.inl p)) (fun n => Z (.inr n)) = Z :=
    Sum.elim_comp_inl_inr Z
  refine (hasLaw_gwRecursion_of_measurable (L := fun n i => Z (.inl (n, i)))
    (Y := fun n => Z (.inr n)) (fun n i => hZm _) (fun n => hZm _) (hel ▸ hindep')
    (fun n i => (hL n i).congr (hLL' n i).symm) (fun n => (hY n).congr (hYY' n).symm) a).congr ?_
  filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 (hLL' n), ae_all_iff.2 hYY'] with ω hLω hYω
  exact congrArg₂ (gwRecursion · · a) (funext₂ hLω) (funext hYω)

/-- The recursion started from no individuals, driven by independent offspring counts with law
`ν` and independent immigration counts with law `ρ`, is a Galton–Watson process with
immigration. -/
theorem _root_.ProbabilityTheory.iIndepFun.isGaltonWatsonImmigration_gwRecursion
    {L : ℕ → ℕ → Ω → ℕ} {Y : ℕ → Ω → ℕ}
    (hindep : iIndepFun (Sum.elim (fun p : ℕ × ℕ => L p.1 p.2) Y) μ)
    (hL : ∀ n i, HasLaw (L n i) ν μ) (hY : ∀ n, HasLaw (Y n) ρ μ) :
    ν.IsGaltonWatsonImmigration ρ
      (fun n ω => gwRecursion (fun k i => L k i ω) (fun k => Y k ω) 0 n) μ :=
  Measure.isGaltonWatsonImmigration_iff.2 (hindep.hasLaw_gwRecursion hL hY 0)

/-- The recursion without immigration started from one individual, driven by independent
offspring counts with law `ν`, is a Galton–Watson process. -/
theorem _root_.ProbabilityTheory.iIndepFun.isGaltonWatson_gwRecursion {L : ℕ → ℕ → Ω → ℕ}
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
  have h := hindep'.hasLaw_gwRecursion (ρ := Measure.dirac 0) hL
    (fun _ => hasLaw_dirac_of_ae_eq .rfl) 1
  simp only [Measure.immigrationKernel_dirac_zero] at h
  exact Measure.isGaltonWatson_iff.2 h

/-- **The realization on a product space.** On the product of the space of offspring arrays, with
the product law of `ν`, and the space of immigration sequences, with the product law of `ρ`, the
path of the recursion started from `a` individuals has the law of the Markov chain with kernel
`ν.immigrationKernel ρ` started at `a`. -/
theorem _root_.MeasureTheory.Measure.hasLaw_gwRecursion_prod_infinitePi (ν ρ : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] (a : ℕ) :
    HasLaw (fun p : (ℕ → ℕ → ℕ) × (ℕ → ℕ) => gwRecursion p.1 p.2 a)
      (markovChainLaw (Measure.dirac a) (ν.immigrationKernel ρ))
      ((Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => ν).prod
        (Measure.infinitePi fun _ : ℕ => ρ)) := by
  refine iIndepFun.hasLaw_gwRecursion (L := fun n i (p : (ℕ → ℕ → ℕ) × (ℕ → ℕ)) => p.1 n i)
    (Y := fun n p => p.2 n) ?_ ?_ ?_ a
  · exact iIndepFun.sumElim_prod
      (iIndepFun_uncurry_infinitePi' (X := fun _ _ => (id : ℕ → ℕ)) (fun _ _ : ℕ => ν)
        fun _ _ => measurable_id)
      (iIndepFun_infinitePi (P := fun _ : ℕ => ρ) (X := fun _ => (id : ℕ → ℕ))
        fun _ => measurable_id)
  · exact fun n i => ((measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).comp
      ((measurePreserving_eval_infinitePi (fun _ : ℕ => Measure.infinitePi fun _ : ℕ => ν) n).comp
        measurePreserving_fst)).hasLaw
  · exact fun n => ((measurePreserving_eval_infinitePi (fun _ : ℕ => ρ) n).comp
      measurePreserving_snd).hasLaw

/-- A measurable path property holds almost surely for the process with immigration exactly
when, for almost every immigration sequence, it holds for almost every offspring array. -/
theorem _root_.MeasureTheory.Measure.IsGaltonWatsonImmigration.ae_iff_gwRecursion
    {Z : ℕ → Ω → ℕ} (h : ν.IsGaltonWatsonImmigration ρ Z μ) {p : (ℕ → ℕ) → Prop}
    (hp : MeasurableSet {z | p z}) :
    (∀ᵐ ω ∂μ, p (fun n => Z n ω)) ↔
      ∀ᵐ y ∂Measure.infinitePi (fun _ : ℕ => ρ),
        ∀ᵐ L ∂Measure.infinitePi (fun _ : ℕ => Measure.infinitePi fun _ : ℕ => ν),
          p (gwRecursion L y 0) := by
  have hrec : Measurable fun q : (ℕ → ℕ → ℕ) × (ℕ → ℕ) => gwRecursion q.1 q.2 0 :=
    measurable_pi_iff.mpr fun n => measurable_gwRecursion
      (L := fun k i (q : (ℕ → ℕ → ℕ) × (ℕ → ℕ)) => q.1 k i) (Y := fun k q => q.2 k)
      (by fun_prop) (by fun_prop) 0 n
  have hid := (Measure.isGaltonWatsonImmigration_iff.mp h).identDistrib
    (Measure.hasLaw_gwRecursion_prod_infinitePi ν ρ 0)
  have he : MeasurableSet {q : (ℕ → ℕ → ℕ) × (ℕ → ℕ) | p (gwRecursion q.1 q.2 0)} := hrec hp
  exact Iff.trans ⟨hid.ae_snd hp, hid.symm.ae_snd hp⟩
    ((Measure.ae_prod_iff_ae_ae he).trans
      (Measure.ae_ae_comm (p := fun L y => p (gwRecursion L y 0)) he))

end Law

end TauCeti.Probability
