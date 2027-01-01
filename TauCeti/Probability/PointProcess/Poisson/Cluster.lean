/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.PointMeasure.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.RandomMeasure.LaplaceFunctional
import TauCeti.MeasureTheory.Integral.Lebesgue.ExpNeg
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Superposition.Countable
import TauCeti.Probability.RandomMeasure.AeEq

/-!
# Poisson cluster processes

A Poisson cluster process `N` superposes the clusters of a Poisson random measure `M` on
`T × PointMeasure S` with intensity `Λ ⊗ₘ K`. Thus `N = ∑_{(c, ξ) ∈ M} ξ`, the bind of `M ω`
with the map `(c, ξ) ↦ ξ`. When `Λ` is s-finite and `K` is a Markov kernel, the centres form
a Poisson process of intensity `Λ` and each centre `c` carries a cluster with law `K c`.

For s-finite `Λ` and `K` and a measurable test `f ≥ 0`, the Laplace functional is
`𝔼 exp(-∫ f dN) = exp(-∫∫ (1 - exp(-∫ f dξ)) K(c, dξ) Λ(dc))`, and for a Markov kernel `K` this is
`exp(-∫ (1 - L_K(c, f)) Λ(dc))` with the cluster Laplace functional
`L_K(c, f) = ∫ exp(-∫ f dξ) K(c, dξ)`. Both follow from the Laplace functional of `M` applied to
the test `(c, ξ) ↦ ∫ f dξ`.

Let `S` be a weakly locally compact σ-compact R₁ space with a countably generated σ-algebra
containing the open sets. The superposition of the clusters of `M` is almost surely a point
measure if the centres whose clusters charge a window have finite intensity, that is `∫ K(c, {ξ
| ξ(A) ≠ 0}) Λ(dc) < ∞` for every measurable set `A` with compact closure: almost surely only
finitely many clusters then charge a compact set. Under
this condition a Poisson cluster process with centre measure `Λ` and cluster kernel `K` exists.

## Main definitions

* `TauCeti.Probability.IsPoissonClusterProcess P N Λ K`: `N` is a Poisson cluster process with
  pair intensity `Λ ⊗ₘ K`.

## Main results

* `TauCeti.Probability.IsPoissonClusterProcess.measurable`: a Poisson cluster process is a
  measurable family of point measures.
* `TauCeti.Probability.IsPoissonClusterProcess.laplaceFunctional_eq_expNeg`: the Laplace
  functional for an s-finite cluster kernel.
* `TauCeti.Probability.laplaceFunctional_of_isPoissonClusterProcess`: the Laplace functional
  `exp(-∫ (1 - L_K(c, f)) Λ(dc))` for a Markov cluster kernel.
* `TauCeti.Probability.IsPoissonRandomMeasure.exists_isPoissonClusterProcess`: a Poisson random
  measure of pairs whose clusters charge each window with finite intensity superposes, almost
  surely, to a Poisson cluster process.
* `TauCeti.Probability.exists_isPoissonClusterProcess`: the existence of Poisson cluster processes.

## References

* D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes, Volume I*,
  2nd ed., Springer, 2003, Definition 6.3.I, p. 176, and Proposition 6.3.III(i)–(ii),
  (6.3.8)–(6.3.9), p. 179.
* S. N. Chiu, D. Stoyan, W. S. Kendall and J. Mecke, *Stochastic Geometry and its
  Applications*, 3rd ed., Wiley, 2013, (5.13), p. 164, and (5.15)–(5.16), p. 164.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω S T : Type*} [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace T] {P : Measure Ω} {N : Ω → PointMeasure S} {Λ : Measure T}
  {K : Kernel T (PointMeasure S)}

/-- `N` is a **Poisson cluster process** if some
Poisson random measure `M` on pairs (centre, cluster) with intensity `Λ ⊗ₘ K` superposes its
clusters to `N`, that is, `N = ∑_{(c, ξ) ∈ M} ξ`, the bind of `M ω` with `(c, ξ) ↦ ξ`. -/
def IsPoissonClusterProcess (P : Measure Ω) (N : Ω → PointMeasure S) (Λ : Measure T)
    (K : Kernel T (PointMeasure S)) : Prop :=
  ∃ M : Ω → Measure (T × PointMeasure S), IsPoissonRandomMeasure P M (Λ ⊗ₘ K) ∧
    ∀ ω, (N ω : Measure S) = (M ω).bind fun p ↦ (p.2 : Measure S)

/-- Unfolding `IsPoissonClusterProcess`. -/
theorem isPoissonClusterProcess_iff :
    IsPoissonClusterProcess P N Λ K ↔
      ∃ M : Ω → Measure (T × PointMeasure S), IsPoissonRandomMeasure P M (Λ ⊗ₘ K) ∧
        ∀ ω, (N ω : Measure S) = (M ω).bind fun p ↦ (p.2 : Measure S) := Iff.rfl

/-- Forgetting the centre of a pair and the point-measure structure of its cluster is measurable. -/
private theorem measurable_snd_toMeasure :
    Measurable fun p : T × PointMeasure S ↦ (p.2 : Measure S) :=
  PointMeasure.measurable_toMeasure.comp measurable_snd

namespace IsPoissonClusterProcess

/-- A Poisson cluster process is a measurable family of point measures. -/
@[fun_prop]
theorem measurable (h : IsPoissonClusterProcess P N Λ K) : Measurable N := by
  obtain ⟨M, hM, hN⟩ := h
  rw [PointMeasure.measurable_iff, funext hN]
  exact (Measure.measurable_bind' measurable_snd_toMeasure).comp
    hM.measurable

/-- **Laplace functional of a Poisson cluster process.** For an s-finite base measure `Λ`,
an s-finite cluster kernel `K` and a measurable test `f ≥ 0`,
`𝔼 exp(-∫ f dN) = exp(-∫∫ (1 - exp(-∫ f dξ)) K(c, dξ) Λ(dc))`. -/
theorem laplaceFunctional_eq_expNeg [SFinite Λ] [IsSFiniteKernel K]
    (h : IsPoissonClusterProcess P N Λ K) {f : S → ℝ≥0∞} (hf : Measurable f) :
    Measure.laplaceFunctional P (fun ω ↦ (N ω : Measure S)) f =
      (ENNReal.expNeg (∫⁻ c, ∫⁻ ξ, (1 - (ENNReal.expNeg (∫⁻ x, f x ∂(ξ : Measure S)) : ℝ≥0∞))
        ∂K c ∂Λ) : ℝ≥0∞) := by
  obtain ⟨M, hM, hN⟩ := h
  -- `∫ f dN` is the integral against `M` of the test `(c, ξ) ↦ ∫ f dξ`.
  have hg : Measurable fun p : T × PointMeasure S ↦ ∫⁻ x, f x ∂(p.2 : Measure S) :=
    (Measure.measurable_lintegral hf).comp measurable_snd_toMeasure
  simp only [hN, Measure.laplaceFunctional_def,
    Measure.lintegral_bind measurable_snd_toMeasure.aemeasurable hf.aemeasurable]
  rw [← Measure.laplaceFunctional_def, hM.laplaceFunctional_eq_expNeg hg,
    Measure.lintegral_compProd (by fun_prop)]

end IsPoissonClusterProcess

/-- **Laplace functional of a Poisson cluster process with a Markov cluster kernel.** For an
s-finite centre intensity `Λ`, a Markov kernel `K` and a measurable test `f ≥ 0`,
`𝔼 exp(-∫ f dN) = exp(-∫ (1 - L_K(c, f)) Λ(dc))`, where
`L_K(c, f) = ∫ exp(-∫ f dξ) K(c, dξ)` is the Laplace functional of the cluster at `c`. -/
theorem laplaceFunctional_of_isPoissonClusterProcess [SFinite Λ] [IsMarkovKernel K]
    (h : IsPoissonClusterProcess P N Λ K) {f : S → ℝ≥0∞} (hf : Measurable f) :
    Measure.laplaceFunctional P (fun ω ↦ (N ω : Measure S)) f =
      (ENNReal.expNeg (∫⁻ c, (1 - ∫⁻ ξ, (ENNReal.expNeg (∫⁻ x, f x ∂(ξ : Measure S)) : ℝ≥0∞)
        ∂K c) ∂Λ) : ℝ≥0∞) := by
  rw [h.laplaceFunctional_eq_expNeg hf]
  congr 2
  refine lintegral_congr fun c ↦ ?_
  rw [lintegral_sub (Measure.measurable_expNeg_lintegral PointMeasure.measurable_toMeasure hf)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (lintegral_coe_expNeg_le_one _))
      (ae_of_all _ fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)),
    lintegral_one, measure_univ]

/-! ### Existence -/

section Existence

/-- If `∫ K(c, {ξ | ξ(A) ≠ 0}) Λ(dc) < ∞`, then the pairs (centre, cluster) whose cluster charges
`A` have finite intensity. -/
private theorem compProd_charges_ne_top {A : Set S} (hA : MeasurableSet A)
    (hK : ∫⁻ c, K c {ξ | (ξ : Measure S) A ≠ 0} ∂Λ < ∞) :
    (Λ ⊗ₘ K) {p | (p.2 : Measure S) A ≠ 0} ≠ ∞ := by
  by_cases hΛ : SFinite Λ
  swap; · simp [Measure.compProd_of_not_sfinite _ _ hΛ]
  by_cases hKs : IsSFiniteKernel K
  swap; · simp [Measure.compProd_of_not_isSFiniteKernel _ _ hKs]
  have hm : MeasurableSet {p : T × PointMeasure S | (p.2 : Measure S) A ≠ 0} :=
    ((Measure.measurable_coe hA).comp measurable_snd_toMeasure) (measurableSet_singleton 0).compl
  rw [Measure.compProd_apply hm]
  exact hK.ne

variable [R1Space S] [WeaklyLocallyCompactSpace S] [SigmaCompactSpace S]
  [OpensMeasurableSpace S] [MeasurableSpace.CountablyGenerated S]

/-- **Superposition of the clusters of a Poisson random measure.** Let `M` be a Poisson random
measure of pairs (centre, cluster) with intensity `Λ ⊗ₘ K` on a weakly locally compact σ-compact
R₁ space `S` with a countably generated σ-algebra containing the open sets. If `∫ K(c, {ξ | ξ(A)
≠ 0}) Λ(dc) < ∞` for every measurable `A` with compact closure, then the superposition `∑_{(c,
ξ) ∈ M} ξ` is almost surely equal to a Poisson cluster process with centre measure `Λ` and
cluster kernel `K`. If `Λ` or `K` is not s-finite, then `Λ ⊗ₘ K` is `0` by convention and the
process is almost surely empty. -/
theorem IsPoissonRandomMeasure.exists_isPoissonClusterProcess
    {M : Ω → Measure (T × PointMeasure S)} (hM : IsPoissonRandomMeasure P M (Λ ⊗ₘ K))
    (hK : ∀ A : Set S, MeasurableSet A → IsCompact (closure A) →
      ∫⁻ c, K c {ξ | (ξ : Measure S) A ≠ 0} ∂Λ < ∞) :
    ∃ N : Ω → PointMeasure S, IsPoissonClusterProcess P N Λ K ∧
      ∀ᵐ ω ∂P, (N ω : Measure S) = (M ω).bind fun p ↦ (p.2 : Measure S) := by
  classical
  -- The windows `W n`: the closures of the sets of a compact exhaustion.
  let E := CompactExhaustion.choice S
  let W (n : ℕ) : Set S := closure (E n)
  have hWm (n : ℕ) : MeasurableSet (W n) := isClosed_closure.measurableSet
  have hWc (n : ℕ) : IsCompact (W n) := (E.isCompact n).closure
  -- The superposition has almost surely a natural mass on each measurable subset of a window.
  have hnat (n : ℕ) (B : Set S) (hB : MeasurableSet B) :
      ∀ᵐ ω ∂P, ∃ k : ℕ, (M ω).bind (fun p ↦ (p.2 : Measure S)) (B ∩ W n) = k := by
    have hA := hB.inter (hWm n)
    have hfin (ξ : PointMeasure S) : (ξ : Measure S) (B ∩ W n) < ∞ :=
      (measure_mono inter_subset_right).trans_lt (hWc n).measure_lt_top
    simp only [Measure.bind_apply hA measurable_snd_toMeasure.aemeasurable]
    exact hM.ae_exists_lintegral_eq_natCast
      ((Measure.measurable_coe hA).comp measurable_snd_toMeasure).aemeasurable
      (ae_of_all _ fun p ↦ p.2.isIntegerValued.exists_eq_natCast hA (hfin p.2))
      (compProd_charges_ne_top hA (hK _ hA
        ((hWc n).closure.of_isClosed_subset isClosed_closure (closure_mono inter_subset_right))))
  have hint : ∀ᵐ ω ∂P, ((M ω).bind fun p ↦ (p.2 : Measure S)).IsIntegerValued := by
    filter_upwards [ae_all_iff.2 fun n ↦ Measure.ae_isIntegerValued_restrict_of_forall (hnat n)]
      with ω hω using Measure.isIntegerValued_of_restrict
        (iUnion_eq_univ_iff.2 fun x ↦ (E.exists_mem x).imp fun _ h ↦ subset_closure h) hω
  have hcpt : ∀ᵐ ω ∂P, IsFiniteMeasureOnCompacts ((M ω).bind fun p ↦ (p.2 : Measure S)) := by
    filter_upwards [ae_all_iff.2 fun n ↦ hnat n univ .univ] with ω hω
    refine ⟨fun C hC ↦ ?_⟩
    obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact hC
    obtain ⟨k, hk⟩ := hω n
    exact (measure_mono (subset_inter (subset_univ C) (hn.trans subset_closure))).trans_lt
      (hk ▸ ENNReal.natCast_lt_top k)
  obtain ⟨N, -, hNM⟩ := PointMeasure.exists_measurable_ae_eq
    ((Measure.measurable_bind' measurable_snd_toMeasure).comp hM.measurable).aemeasurable hint hcpt
  -- Replace `M` and `N` by `0` on a measurable null set that contains the exceptional event.
  obtain ⟨G, hGN, hG, hG0⟩ := exists_measurable_superset_of_null (ae_iff.1 hNM)
  have hGae : ∀ᵐ ω ∂P, ω ∉ G := measure_eq_zero_iff_ae_notMem.1 hG0
  refine ⟨fun ω ↦ if ω ∈ G then 0 else N ω, isPoissonClusterProcess_iff.2
    ⟨fun ω ↦ if ω ∈ G then 0 else M ω, hM.congr (.ite hG measurable_const hM.measurable) ?_,
      fun ω ↦ ?_⟩, ?_⟩
  · filter_upwards [hGae] with ω hω using by simp [hω]
  · by_cases hω : ω ∈ G
    · simp [hω]
    · simpa [hω] using not_not.1 fun h ↦ hω (hGN h)
  · filter_upwards [hGae, hNM] with ω hω hNω using by simpa [hω] using hNω

/-- **Existence of Poisson cluster processes.** Let `S` be a weakly locally compact σ-compact R₁
space with a countably generated σ-algebra containing the open sets. If the clusters charge
every measurable set `A` with compact closure from centres of finite measure, `∫ K(c, {ξ | ξ(A)
≠ 0}) Λ(dc) < ∞`, then there is a probability
measure on the pairs (configuration of centres and clusters, point measure on `S`) under which the
first component is a Poisson random measure with intensity `Λ ⊗ₘ K`, the second is almost surely the
superposition of its clusters, and the second is a Poisson cluster process with centre measure `Λ`
and cluster kernel `K`. The centres may lie in any measurable space `T`, nonempty unless `S` is
empty. If `Λ` or `K` is not s-finite, then `Λ ⊗ₘ K` is `0` by convention and the process is almost
surely empty. -/
theorem exists_isPoissonClusterProcess (hT : Nonempty S → Nonempty T)
    (hK : ∀ A : Set S, MeasurableSet A → IsCompact (closure A) →
      ∫⁻ c, K c {ξ | (ξ : Measure S) A ≠ 0} ∂Λ < ∞) :
    ∃ Q : Measure (Measure (T × PointMeasure S) × PointMeasure S), IsProbabilityMeasure Q ∧
      IsPoissonRandomMeasure Q Prod.fst (Λ ⊗ₘ K) ∧
      (∀ᵐ q ∂Q, (q.2 : Measure S) = q.1.bind fun p ↦ (p.2 : Measure S)) ∧
      IsPoissonClusterProcess Q Prod.snd Λ K := by
  classical
  -- A Poisson random measure of pairs, its superposition and the joint law of the two.
  have hM := isPoissonRandomMeasure_sum_infinitePi_poissonLaw (sfiniteSeq (Λ ⊗ₘ K))
  rw [sum_sfiniteSeq] at hM
  obtain ⟨N, hN, hNM⟩ := hM.exists_isPoissonClusterProcess hK
  have hMN := hM.measurable.prodMk hN.measurable
  have hbind : Measurable fun q : Measure (T × PointMeasure S) × PointMeasure S ↦
      q.1.bind fun p ↦ (p.2 : Measure S) :=
    (Measure.measurable_bind' measurable_snd_toMeasure).comp measurable_fst
  let E := CompactExhaustion.choice S
  have hG : MeasurableSet {q : Measure (T × PointMeasure S) × PointMeasure S |
      (q.2 : Measure S) = q.1.bind fun p ↦ (p.2 : Measure S)} :=
    Measure.measurableSet_eq_of_cover measurable_snd_toMeasure hbind
      (fun n ↦ (isClosed_closure (s := E n)).measurableSet)
      (iUnion_eq_univ_iff.2 fun x ↦ (E.exists_mem x).imp fun _ h ↦ subset_closure h)
      fun q n ↦ (E.isCompact n).closure.measure_lt_top.ne
  have hfst := hM.of_identDistrib measurable_fst
    (P' := (Measure.infinitePi fun i ↦ (sfiniteSeq (Λ ⊗ₘ K) i).poissonLaw).map
      fun ω ↦ (Measure.sum ω, N ω))
    ⟨hM.measurable.aemeasurable, measurable_fst.aemeasurable,
      (Measure.map_map measurable_fst hMN).symm⟩
  have hsnd := (ae_map_iff hMN.aemeasurable hG).2 hNM
  refine ⟨_, hfst.isProbabilityMeasure, hfst, hsnd, isPoissonClusterProcess_iff.2 ?_⟩
  -- Off the measurable event where the second component is the superposition of the first,
  -- replace the first component by a single cluster.
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨Prod.fst, hfst, fun q ↦ Subsingleton.elim _ _⟩
  obtain ⟨c⟩ := hT hS
  refine ⟨fun q ↦ if (q.2 : Measure S) = q.1.bind fun p ↦ (p.2 : Measure S) then q.1 else
    Measure.dirac (c, q.2), hfst.congr (.ite hG measurable_fst
      (Measure.measurable_dirac.comp (measurable_const.prodMk measurable_snd))) ?_, fun q ↦ ?_⟩
  · filter_upwards [hsnd] with q hq using (ite_eq_left hq).symm
  · dsimp only
    split_ifs with hq
    · exact hq
    · rw [Measure.dirac_bind measurable_snd_toMeasure]

end Existence

end TauCeti.Probability
