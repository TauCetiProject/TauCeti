/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Exchangeability.Arrays.DovbyshSudakov
import TauCeti.Analysis.Matrix.Elliptope
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.Tight.Basic
import TauCeti.Probability.Process.Array.Gram
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Weak limits of exchangeable positive semidefinite arrays

Let `ρ n` be laws of random infinite matrices that are jointly exchangeable and almost surely
positive semidefinite, such as the laws of the overlaps of infinitely many replicas in a spin glass
with `n` spins. If the laws of one diagonal entry are tight, then the laws `ρ n` are tight: the
diagonal entries all have the same law, and they bound the others by the Cauchy–Schwarz inequality.
So a subsequence converges weakly. The limit is again jointly exchangeable and positive
semidefinite, hence by the Dovbysh–Sudakov theorem it is described by a random probability measure
on `ℓ²(ℕ, ℝ)`. If the diagonal entries are at most `C`, this random measure is carried by the ball
`‖x‖ ^ 2 ≤ C`. For the overlaps of a spin glass, where `C = 1`, it is called an *asymptotic Gibbs
measure*.

The random measure describes the entries off the diagonal only. For example, if `ρ n` is the point
mass at the identity matrix, then the random measure is the point mass at `0`, although the diagonal
entries are `1`.

## Main results

* `TauCeti.Probability.isTightMeasureSet_of_ae_posSemidef`: a set of laws of almost surely positive
  semidefinite arrays with a countable index set is tight if the laws of each diagonal entry are
  tight.
* `TauCeti.Probability.isClosed_setOf_jointlyExchangeable`: for entries in a second countable
  pseudometrizable space with its Borel σ-algebra, the jointly exchangeable probability laws form a
  closed set for weak convergence.
* `TauCeti.Probability.exists_strictMono_tendsto_of_ae_posSemidef`: jointly exchangeable laws of
  almost surely positive semidefinite arrays have a convergent subsequence if the laws of one
  diagonal entry are tight, and the limit has the same two properties.
* `TauCeti.Probability.exists_isMarkovKernel_map_offDiag_eq`: if the diagonal entries are at most
  `C`, the entries off the diagonal are the inner products of a sample from a random probability
  measure on the ball `‖x‖ ^ 2 ≤ C` of `ℓ²(ℕ, ℝ)`.
* `TauCeti.Probability.exists_strictMono_tendsto_isMarkovKernel`: the two previous statements
  together, which is the existence of asymptotic Gibbs measures.

## References

* D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer, 2013, Sections 1.3 and 2.4.

Part of this is formalized, for diagonal entries in a compact set, in LML
(<https://github.com/anhhuyalex/LML> at commit e53b891fbbcdc4b0a217e18a3deafb513f0358eb, Apache
2.0), files `GramArrayLaw.lean` and `AsymptoticGibbsMeasure.lean` of
`LeanMachineLearning/ForMathlib/Probability/Exchangeable`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.MeasureTheory TopologicalSpace unitInterval
open scoped InnerProductSpace NNReal Topology lp

namespace TauCeti.Probability

/-- **Tightness from the diagonal.** A set of laws of arrays with a countable index set, each of
them almost surely positive semidefinite, is tight if for every `i` the laws of the diagonal entry
at `(i, i)` are tight. -/
theorem isTightMeasureSet_of_ae_posSemidef {ι : Type*} [Countable ι]
    {S : Set (Measure (ι × ι → ℝ))}
    (hpsd : ∀ ρ ∈ S, ∀ᵐ r ∂ρ, (Matrix.of fun i j ↦ r (i, j)).PosSemidef)
    (hS : ∀ i, IsTightMeasureSet (Measure.map (fun r ↦ r (i, i)) '' S)) :
    IsTightMeasureSet S := by
  refine isTightMeasureSet_of_forall_exists_isCompact (ι := Option ι) fun ε hε ↦ ?_
  choose K hK hKS using fun i ↦ isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (hS i)
    (ε (some i)) (hε _)
  refine ⟨fun o ↦ o.elim {r | ¬ (Matrix.of fun i j ↦ r (i, j)).PosSemidef}
      fun i ↦ (fun r ↦ r (i, i)) ⁻¹' (K i)ᶜ, fun ρ hρ o ↦ ?_,
    (fun (M : Matrix ι ι ℝ) p ↦ M p.1 p.2) '' {M | M.PosSemidef ∧ ∀ i, M i i ∈ K i},
    (Matrix.isCompact_setOf_posSemidef_diag_mem hK).image (by fun_prop), fun r hr ↦ ?_⟩
  · cases o with
    | none => simpa only [Option.elim_none] using (ae_iff.1 (hpsd ρ hρ)).trans_le zero_le
    | some i =>
      exact (Measure.le_map_apply (measurable_pi_apply (i, i)).aemeasurable _).trans
        (hKS i _ (mem_image_of_mem _ hρ))
  · simp only [compl_iUnion, Option.forall, mem_iInter, mem_compl_iff, Option.elim_none,
      mem_ofPred_eq, Option.elim_some, mem_preimage, not_not] at hr
    exact ⟨Matrix.of fun i j ↦ r (i, j), hr, rfl⟩

/-- **Joint exchangeability passes to weak limits**: for a second countable pseudometrizable space
`E` with its Borel σ-algebra, the jointly exchangeable probability laws on `ℕ × ℕ → E` form a closed
set. -/
theorem isClosed_setOf_jointlyExchangeable {E : Type*} [TopologicalSpace E]
    [SecondCountableTopology E] [PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E] :
    IsClosed {ρ : ProbabilityMeasure (ℕ × ℕ → E) |
      JointlyExchangeable (ρ : Measure (ℕ × ℕ → E)) fun p r ↦ r p} := by
  simp only [jointlyExchangeable_iff, ofPred_forall, Measure.map_id']
  refine isClosed_iInter fun τ ↦ ?_
  have h := isClosed_eq (ProbabilityMeasure.continuous_map (Ω := ℕ × ℕ → E)
    (f := fun r p ↦ r (τ p.1, τ p.2)) (by fun_prop)) continuous_id
  convert h using 3 with ρ
  rw [← ProbabilityMeasure.toMeasure_injective.eq_iff, ProbabilityMeasure.toMeasure_map, id]

/-- **Subsequential limits of exchangeable positive semidefinite arrays.** Let `ρ n` be jointly
exchangeable laws of almost surely positive semidefinite arrays. If the laws of the entry at
`(0, 0)` are tight, then a subsequence of `ρ` converges weakly, and its limit is jointly
exchangeable and almost surely positive semidefinite. -/
theorem exists_strictMono_tendsto_of_ae_posSemidef {ρ : ℕ → ProbabilityMeasure (ℕ × ℕ → ℝ)}
    (hexch : ∀ n, JointlyExchangeable (ρ n : Measure (ℕ × ℕ → ℝ)) fun p r ↦ r p)
    (hpsd : ∀ n, ∀ᵐ r ∂(ρ n : Measure (ℕ × ℕ → ℝ)), (Matrix.of fun i j ↦ r (i, j)).PosSemidef)
    (htight : IsTightMeasureSet
      (range fun n ↦ (ρ n : Measure (ℕ × ℕ → ℝ)).map fun r ↦ r (0, 0))) :
    ∃ (φ : ℕ → ℕ) (ν : ProbabilityMeasure (ℕ × ℕ → ℝ)), StrictMono φ ∧
      Tendsto (ρ ∘ φ) atTop (𝓝 ν) ∧
      JointlyExchangeable (ν : Measure (ℕ × ℕ → ℝ)) (fun p r ↦ r p) ∧
      ∀ᵐ r ∂(ν : Measure (ℕ × ℕ → ℝ)), (Matrix.of fun i j ↦ r (i, j)).PosSemidef := by
  have hdiag (n i : ℕ) : (ρ n : Measure (ℕ × ℕ → ℝ)).map (fun r ↦ r (i, i)) =
      (ρ n : Measure (ℕ × ℕ → ℝ)).map fun r ↦ r (0, 0) := by
    simpa using (hexch n).map_comp (fun p ↦ (measurable_pi_apply p).aemeasurable) (Equiv.swap 0 i)
      (F := fun r ↦ r (0, 0)) (by fun_prop)
  have hS : IsTightMeasureSet {(μ : Measure (ℕ × ℕ → ℝ)) | μ ∈ range ρ} := by
    refine isTightMeasureSet_of_ae_posSemidef ?_ fun i ↦ htight.subset ?_
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact hpsd n
    · rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact ⟨n, (hdiag n i).symm⟩
  obtain ⟨ν, -, φ, hφ, hν⟩ := (isCompact_closure_of_isTightMeasureSet hS).tendsto_subseq
    fun n ↦ subset_closure (mem_range_self n)
  have hA : IsClosed {r : ℕ × ℕ → ℝ | (Matrix.of fun i j ↦ r (i, j)).PosSemidef} :=
    isClosed_setOfPred_posSemidef.preimage (by fun_prop)
  exact ⟨φ, ν, hφ, hν, isClosed_setOf_jointlyExchangeable.mem_of_tendsto hν <|
      .of_forall fun n ↦ hexch (φ n),
    ae_iff.2 <| ProbabilityMeasure.measure_compl_eq_zero_of_tendsto hA
      (.of_forall fun n ↦ ae_iff.1 (hpsd (φ n))) hν⟩

/-- **The Dovbysh–Sudakov representation off the diagonal.** Let `ρ` be the jointly exchangeable law
of an almost surely positive semidefinite array whose entry at `(0, 0)` is almost surely at most
`C`. Then there is a Markov kernel `G` from the unit interval to `ℓ²(ℕ, ℝ)`, whose measures are
carried by the ball `‖x‖ ^ 2 ≤ C`, such that the entries off the diagonal have the following joint
law: draw `w` uniformly and, given `w`, an i.i.d. sequence `(x l)` with law `G w`; the entry at
`(i, j)` is `⟪x i, x j⟫`. -/
theorem exists_isMarkovKernel_map_offDiag_eq (ρ : Measure (ℕ × ℕ → ℝ)) [IsProbabilityMeasure ρ]
    (hexch : JointlyExchangeable ρ fun p r ↦ r p)
    (hpsd : ∀ᵐ r ∂ρ, (Matrix.of fun i j ↦ r (i, j)).PosSemidef) {C : ℝ}
    (hC : ∀ᵐ r ∂ρ, r (0, 0) ≤ C) :
    ∃ (G : Kernel I ℓ²(ℕ, ℝ)) (_ : IsMarkovKernel G), (∀ w, ∀ᵐ x ∂G w, ‖x‖ ^ 2 ≤ C) ∧
      ρ.map (fun r (p : {p : ℕ × ℕ // p.1 ≠ p.2}) ↦ r p.val) =
        (volume : Measure I).bind fun w ↦ (Measure.infinitePi fun _ : ℕ ↦ G w).map
          fun x p ↦ ⟪x p.val.1, x p.val.2⟫_ℝ := by
  have : SeparableSpace ℓ²(ℕ, ℝ) := lp.separableSpace (by norm_num)
  have : SecondCountableTopology ℓ²(ℕ, ℝ) := UniformSpace.secondCountable_of_separable _
  obtain ⟨η, _, hη⟩ := exists_isMarkovKernel_eq_bind_map_gram ρ hexch hpsd
  have hηm : Measurable fun w ↦ Measure.infinitePi fun _ : ℕ ↦ η w :=
    TauCeti.MeasureTheory.measurable_infinitePi_of_measurable fun _ ↦ η.measurable
  have hK : AEMeasurable (fun w ↦ (Measure.infinitePi fun _ : ℕ ↦ η w).map
      fun (s : ℕ → ℓ²(ℕ, ℝ) × ℝ≥0) (p : ℕ × ℕ) ↦
        ⟪(s p.1).1, (s p.2).1⟫_ℝ + if p.1 = p.2 then ((s p.1).2 : ℝ) else 0) volume :=
    ((Measure.measurable_map _ measurable_gram_add_diag).comp hηm).aemeasurable
  have hB : MeasurableSet {x : ℓ²(ℕ, ℝ) | ‖x‖ ^ 2 ≤ C} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  -- Given almost every `w`, the samples of `η w` have `‖x‖ ^ 2 ≤ C`.
  have hball : ∀ᵐ w, ∀ᵐ x ∂(η w).map Prod.fst, ‖x‖ ^ 2 ≤ C := by
    rw [hη] at hC
    filter_upwards [Measure.ae_ae_comp_of_ae_bind_map hK
      (.of_forall fun _ ↦ measurable_gram_add_diag.aemeasurable) hC] with w hw
    rw [← Measure.infinitePi_map_eval (fun _ : ℕ ↦ η w) 0,
      Measure.map_map measurable_fst (measurable_pi_apply 0),
      ae_map_iff (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable hB]
    filter_upwards [hw] with s hs
    simp only [ite_true, real_inner_self_eq_norm_sq] at hs
    exact (le_add_of_nonneg_right (NNReal.coe_nonneg _)).trans hs
  have : IsMarkovKernel (η.map Prod.fst) := Kernel.IsMarkovKernel.map _ measurable_fst
  have hmem : ∀ᵐ w, η.map Prod.fst w ∈
      {ν : Measure ℓ²(ℕ, ℝ) | IsProbabilityMeasure ν ∧ ∀ᵐ x ∂ν, ‖x‖ ^ 2 ≤ C} :=
    hball.mono fun w hw ↦ ⟨inferInstance, by rwa [Kernel.map_apply _ measurable_fst]⟩
  obtain ⟨G, hG, hGr, hηG⟩ :=
    (η.map Prod.fst).measurable.aemeasurable.exists_ae_eq_range_subset hmem
      (hmem.exists.imp' _ fun _ ↦ id)
  refine ⟨⟨G, hG⟩, ⟨fun w ↦ (hGr (mem_range_self w)).1⟩, fun w ↦ (hGr (mem_range_self w)).2, ?_⟩
  rw [hη, Measure.map_bind hK (Measurable.of_eval fun _ ↦ measurable_pi_apply _).aemeasurable]
  refine Measure.bind_congr_right ?_
  filter_upwards [hηG] with w hw
  have hGw : (Measure.infinitePi fun _ : ℕ ↦ G w) =
      (Measure.infinitePi fun _ : ℕ ↦ η w).map fun s i ↦ (s i).1 := by
    rw [← hw, Kernel.map_apply _ measurable_fst,
      ← Measure.infinitePi_map_pi (fun _ : ℕ ↦ η w) fun _ ↦ measurable_fst]
  simp only [Kernel.coe_mk, hGw]
  rw [Measure.map_map (by fun_prop) measurable_gram_add_diag,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1 with s p
  simp [p.property]

/-- **Existence of asymptotic Gibbs measures.** Let `ρ n` be jointly exchangeable laws of almost
surely positive semidefinite arrays whose entry at `(0, 0)` is almost surely at most `C`. Then a
subsequence of `ρ` converges weakly to a law `ν`, and there is a Markov kernel `G` from the unit
interval to `ℓ²(ℕ, ℝ)`, whose measures are carried by the ball `‖x‖ ^ 2 ≤ C`, such that under `ν`
the entries off the diagonal have the following joint law: draw `w` uniformly and, given `w`, an
i.i.d. sequence `(x l)` with law `G w`; the entry at `(i, j)` is `⟪x i, x j⟫`. -/
theorem exists_strictMono_tendsto_isMarkovKernel {ρ : ℕ → ProbabilityMeasure (ℕ × ℕ → ℝ)}
    (hexch : ∀ n, JointlyExchangeable (ρ n : Measure (ℕ × ℕ → ℝ)) fun p r ↦ r p)
    (hpsd : ∀ n, ∀ᵐ r ∂(ρ n : Measure (ℕ × ℕ → ℝ)), (Matrix.of fun i j ↦ r (i, j)).PosSemidef)
    {C : ℝ} (hC : ∀ n, ∀ᵐ r ∂(ρ n : Measure (ℕ × ℕ → ℝ)), r (0, 0) ≤ C) :
    ∃ (φ : ℕ → ℕ) (ν : ProbabilityMeasure (ℕ × ℕ → ℝ)) (G : Kernel I ℓ²(ℕ, ℝ))
      (_ : IsMarkovKernel G), StrictMono φ ∧ Tendsto (ρ ∘ φ) atTop (𝓝 ν) ∧
      (∀ w, ∀ᵐ x ∂G w, ‖x‖ ^ 2 ≤ C) ∧
      (ν : Measure (ℕ × ℕ → ℝ)).map (fun r (p : {p : ℕ × ℕ // p.1 ≠ p.2}) ↦ r p.val) =
        (volume : Measure I).bind fun w ↦ (Measure.infinitePi fun _ : ℕ ↦ G w).map
          fun x p ↦ ⟪x p.val.1, x p.val.2⟫_ℝ := by
  have htight : IsTightMeasureSet
      (range fun n ↦ (ρ n : Measure (ℕ × ℕ → ℝ)).map fun r ↦ r (0, 0)) := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε _ ↦
      ⟨Set.Icc 0 C, isCompact_Icc, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h : ∀ᵐ x ∂(ρ n : Measure (ℕ × ℕ → ℝ)).map fun r ↦ r (0, 0), x ∈ Set.Icc 0 C := by
      refine (ae_map_iff (measurable_pi_apply _).aemeasurable measurableSet_Icc).2 ?_
      filter_upwards [hpsd n, hC n] with r hr hrC using ⟨hr.diag_nonneg (i := 0), hrC⟩
    exact (mem_ae_iff.1 h).trans_le zero_le
  obtain ⟨φ, ν, hφ, hν, hexch', hpsd'⟩ :=
    exists_strictMono_tendsto_of_ae_posSemidef hexch hpsd htight
  have hνC : ∀ᵐ r ∂(ν : Measure (ℕ × ℕ → ℝ)), r (0, 0) ≤ C :=
    ae_iff.2 <| ProbabilityMeasure.measure_compl_eq_zero_of_tendsto
      (isClosed_le (continuous_apply (0, 0)) continuous_const)
      (.of_forall fun n ↦ ae_iff.1 (hC (φ n))) hν
  obtain ⟨G, hG, hball, hlaw⟩ := exists_isMarkovKernel_map_offDiag_eq _ hexch' hpsd' hνC
  exact ⟨φ, ν, G, hG, hφ, hν, hball, hlaw⟩

end TauCeti.Probability
