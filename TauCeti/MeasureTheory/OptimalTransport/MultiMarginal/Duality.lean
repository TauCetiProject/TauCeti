/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Basic
public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Finite.Duality
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Integral.Bochner.Fintype
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.MeasurableSpace.Metric
import TauCeti.MeasureTheory.OptimalTransport.CTransform.Basic

/-!
# Multi-marginal Kantorovich duality

Let `μ i` be probability measures on finitely many spaces `X i` and let `c` be a real cost on the
product `∀ i, X i`. The multi-marginal transport problem minimizes `∫ c dγ` over the
multi-marginal couplings `γ` of the laws `μ i`; its dual maximizes `∑ i, ∫ φ i dμ i` over the
families of potentials `φ i : X i → ℝ` with `∑ i, φ i (x i) ≤ c x` for every configuration `x`.

* *Weak duality* holds for every multi-coupling and every family of integrable potentials
  satisfying the constraint almost everywhere: integrating the constraint against `γ` gives
  `∑ i, ∫ φ i dμ i ≤ ∫ c dγ`.
* *Strong duality* holds when the spaces are compact pseudometric spaces whose open sets are
  measurable and the cost is continuous: the infimum of the primal problem is the supremum of the
  dual values of the *continuous* feasible families, and also of the integrable ones. This is
  Kellerer's duality theorem in its compact continuous form.

The proof of strong duality is the finite approximation argument. Uniform continuity of `c` turns
a `δ`-net of each factor into a measurable map `q i : X i → Fin (n i)` moving no point by more than
`δ`. Pushing each marginal forward along `q i` gives a finite multi-marginal problem whose cost is
read at the marked points, and finite multi-marginal duality
(`TauCeti.exists_cost_eq_finiteMultiDualValue`) solves it exactly. Its optimal plan `P` lifts to a
multi-coupling of the laws `μ i` by placing, on each cell `∏ i, q i ⁻¹' {k i}`, the mass `P k`
spread as the product of the conditional laws of the `μ i` on the sides of the cell. Its optimal
potentials pull back to step potentials `f i ∘ q i`, which are feasible for `c`. Both estimates
lose only the oscillation of `c` over the cells. Finally the step potentials are replaced by
continuous ones that dominate them, by applying an infimal `c`-transform in one coordinate at a
time (`TauCeti.exists_continuous_feasible_family_dominating`).

## Main statements

* `TauCeti.Measure.IsMultiCoupling.sum_integral_le_integral` — multi-marginal weak duality;
* `TauCeti.exists_continuous_feasible_family_dominating` — on compact pseudometric spaces, every
  feasible family of potentials is dominated by a feasible family of continuous potentials;
* `TauCeti.exists_isMultiCoupling_integral_le_sum_integral_add` — approximate strong duality: a
  multi-coupling and a continuous feasible family whose values differ by at most `ε`;
* `TauCeti.exists_isGLB_integral_isLUB_sum_integral_continuous` and
  `TauCeti.exists_isGLB_integral_isLUB_sum_integral_integrable` — strong multi-marginal duality
  for continuous costs on compact spaces, with the continuous and with the integrable dual class.

## References

* H. G. Kellerer, *Duality theorems for marginal problems*, Z. Wahrsch. Verw. Gebiete 67 (1984),
  399--432, for multi-marginal duality.
* B. Pass, *Multi-marginal optimal transport: theory and applications*, ESAIM Math. Model. Numer.
  Anal. 49 (2015), 1771--1790, Section 2, for the multi-marginal problem and its dual.
* C. Villani, *Topics in Optimal Transportation*, Graduate Studies in Mathematics 58, 2003,
  Theorem 1.3 and §1.1, for the finite approximation argument in the two-marginal case, which
  `TauCeti.isLUB_kantorovichDualValue_continuous` formalizes and this file extends to finitely many
  marginals.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory

namespace TauCeti

universe u v

variable {ι : Type u} {X : ι → Type v}

/-! ### Weak duality -/

namespace Measure.IsMultiCoupling

variable [Fintype ι] [∀ i, MeasurableSpace (X i)] {γ : Measure (∀ i, X i)}
  {μ : ∀ i, Measure (X i)}

/-- **Multi-marginal weak duality.** Let `γ` be a multi-marginal coupling of the measures `μ i`,
and let `φ i` be integrable potentials whose sum `∑ i, φ i (x i)` is at most the integrable cost
`c x` for `γ`-almost every configuration `x`. Then the dual value `∑ i, ∫ φ i dμ i` is at most the
cost `∫ c dγ` of the coupling. -/
theorem sum_integral_le_integral (hγ : IsMultiCoupling γ μ) {φ : ∀ i, X i → ℝ}
    (hφ : ∀ i, Integrable (φ i) (μ i)) {c : (∀ i, X i) → ℝ} (hc : Integrable c γ)
    (hfeas : ∀ᵐ x ∂γ, ∑ i, φ i (x i) ≤ c x) :
    ∑ i, ∫ y, φ i y ∂μ i ≤ ∫ x, c x ∂γ := by
  have hφγ (i : ι) : Integrable (fun x : ∀ i, X i ↦ φ i (x i)) γ :=
    memLp_one_iff_integrable.1 (hγ.memLp_comp_eval i (memLp_one_iff_integrable.2 (hφ i)))
  calc ∑ i, ∫ y, φ i y ∂μ i = ∑ i, ∫ x, φ i (x i) ∂γ :=
        Finset.sum_congr rfl fun i _ ↦ (hγ.integral_comp_eval i (hφ i).aestronglyMeasurable).symm
    _ = ∫ x, ∑ i, φ i (x i) ∂γ := (integral_finsetSum _ fun i _ ↦ hφγ i).symm
    _ ≤ ∫ x, c x ∂γ := integral_mono_ae (integrable_finsetSum _ fun i _ ↦ hφγ i) hc hfeas

end Measure.IsMultiCoupling

/-! ### Continuous feasible potentials -/

section Smoothing

variable [Fintype ι]

/-- Evaluating a family of potentials at a configuration updated in the coordinate `j` splits off
the potential of that coordinate. -/
private theorem sum_apply_update [DecidableEq ι] (φ : ∀ i, X i → ℝ) (x : ∀ i, X i) (j : ι)
    (t : X j) :
    ∑ i, φ i (Function.update x j t i) = φ j t + ∑ i ∈ Finset.univ.erase j, φ i (x i) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
  exact congrArg _ (Finset.sum_congr rfl fun i hi ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])

/-- In a feasible family for a cost bounded above, every potential is bounded above. -/
private theorem exists_forall_le_of_forall_sum_le [∀ i, Nonempty (X i)] {c : (∀ i, X i) → ℝ}
    {K : ℝ} (hK : ∀ x, c x ≤ K) {φ : ∀ i, X i → ℝ} (hfeas : ∀ x, ∑ i, φ i (x i) ≤ c x)
    (j : ι) : ∃ B, ∀ t, φ j t ≤ B := by
  classical
  let x₀ : ∀ i, X i := fun i ↦ Classical.arbitrary (X i)
  refine ⟨K - ∑ i ∈ Finset.univ.erase j, φ i (x₀ i), fun t ↦ ?_⟩
  have h := (hfeas (Function.update x₀ j t)).trans (hK _)
  rw [sum_apply_update] at h
  linarith

variable [∀ i, PseudoMetricSpace (X i)] [∀ i, CompactSpace (X i)] {c : (∀ i, X i) → ℝ}

/-- One step of the smoothing: replacing the potential of the coordinate `a` by its infimal
`c`-transform against the other potentials keeps the family feasible, raises that potential, and
makes it continuous. -/
private theorem exists_continuous_update_dominating [∀ i, Nonempty (X i)] [DecidableEq ι]
    (hc : Continuous c) {ψ : ∀ i, X i → ℝ} (hfeas : ∀ x, ∑ i, ψ i (x i) ≤ c x) (a : ι) :
    ∃ g : X a → ℝ, Continuous g ∧ (∀ t, ψ a t ≤ g t) ∧
      ∀ x, ∑ i, Function.update ψ a g i (x i) ≤ c x := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hK' (x : ∀ i, X i) : |c x| ≤ K := by simpa using hK x (mem_univ x)
  choose B hB using exists_forall_le_of_forall_sum_le (fun x ↦ (le_abs_self _).trans (hK' x))
    hfeas
  -- The potentials of the other coordinates, and the cost with the coordinate `a` replaced.
  set S : (∀ i, X i) → ℝ := fun y ↦ ∑ i ∈ Finset.univ.erase a, ψ i (y i) with hS
  set c' : (∀ i, X i) × X a → ℝ := fun z ↦ c (Function.update z.1 a z.2) with hc'
  have hc'c : Continuous c' := hc.comp (continuous_fst.update a continuous_snd)
  have hbdd (t : X a) : BddBelow (range fun y ↦ c' (y, t) - S y) :=
    ⟨-K - ∑ i ∈ Finset.univ.erase a, B i, forall_mem_range.2 fun y ↦ by
      have h1 := neg_abs_le (c' (y, t))
      have h2 := hK' (Function.update y a t)
      have h3 : S y ≤ ∑ i ∈ Finset.univ.erase a, B i :=
        Finset.sum_le_sum fun i _ ↦ hB i (y i)
      simp only [hc'] at h1
      linarith⟩
  refine ⟨fun t ↦ ⨅ y, (c' (y, t) - S y),
    (uniformContinuous_iInf_sub_of_uniformContinuous
      (CompactSpace.uniformContinuous_of_continuous hc'c) hbdd).continuous,
    fun t ↦ le_ciInf fun y ↦ ?_, fun x ↦ ?_⟩
  · have h := hfeas (Function.update y a t)
    rw [sum_apply_update] at h
    simp only [hc', hS]
    linarith
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
    have h := ciInf_le (hbdd (x a)) x
    simp only [hc', Function.update_eq_self] at h
    have hsum : ∑ i ∈ Finset.univ.erase a, Function.update ψ a
        (fun t ↦ ⨅ y, (c' (y, t) - S y)) i (x i) = S x :=
      Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hsum]
    linarith

/-- **Smoothing a feasible family of potentials.** On finitely many nonempty compact pseudometric
spaces, with a continuous cost `c`, every family of potentials `φ i` with
`∑ i, φ i (x i) ≤ c x` for all `x` is dominated pointwise by a family of *continuous* potentials
satisfying the same constraint. Each improved potential is an infimal `c`-transform against the
others, so it inherits the modulus of continuity of the cost. -/
theorem exists_continuous_feasible_family_dominating [∀ i, Nonempty (X i)] (hc : Continuous c)
    {φ : ∀ i, X i → ℝ} (hfeas : ∀ x, ∑ i, φ i (x i) ≤ c x) :
    ∃ ψ : ∀ i, X i → ℝ, (∀ i, Continuous (ψ i)) ∧ (∀ x, ∑ i, ψ i (x i) ≤ c x) ∧
      ∀ i t, φ i t ≤ ψ i t := by
  classical
  -- Make the potentials continuous one coordinate at a time.
  suffices h : ∀ s : Finset ι, ∃ ψ : ∀ i, X i → ℝ, (∀ i ∈ s, Continuous (ψ i)) ∧
      (∀ x, ∑ i, ψ i (x i) ≤ c x) ∧ ∀ i t, φ i t ≤ ψ i t by
    obtain ⟨ψ, hψc, hψf, hψφ⟩ := h Finset.univ
    exact ⟨ψ, fun i ↦ hψc i (Finset.mem_univ i), hψf, hψφ⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨φ, by simp, hfeas, fun _ _ ↦ le_rfl⟩
  | insert a s _ ih =>
    obtain ⟨ψ, hψc, hψf, hψφ⟩ := ih
    obtain ⟨g, hg, hψg, hgf⟩ := exists_continuous_update_dominating hc hψf a
    refine ⟨Function.update ψ a g, fun i hi ↦ ?_, hgf, fun i t ↦ ?_⟩
    · rcases eq_or_ne i a with rfl | hia
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hia]
        exact hψc i ((Finset.mem_insert.1 hi).resolve_left hia)
    · rcases eq_or_ne i a with rfl | hia
      · rw [Function.update_self]
        exact (hψφ i t).trans (hψg t)
      · rw [Function.update_of_ne hia]
        exact hψφ i t

end Smoothing

/-! ### Lifting a finite multi-marginal plan -/

section Lift

variable [Fintype ι] [DecidableEq ι] [∀ i, MeasurableSpace (X i)] {n : ι → ℕ}
  {q : ∀ i, X i → Fin (n i)}
  {μ : ∀ i, Measure (X i)} {p : ∀ i, PMF (Fin (n i))}

/-- Regrouping a sum weighted by a probability mass function along a map `g`: the weights of the
groups are those of the pushforward of the mass function. -/
private theorem sum_smul_comp_eq_sum_map_smul {α β M : Type*} [Fintype α] [Fintype β]
    [AddCommMonoid M] [Module ℝ≥0∞ M] (P : PMF α) (g : α → β) (f : β → M) :
    ∑ a, P a • f (g a) = ∑ b, (P.map g) b • f b := by
  classical
  simp only [PMF.map_apply, tsum_fintype, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ by simp

omit [Fintype ι] [DecidableEq ι] in
/-- A configuration of cells carrying mass under a finite multi-coupling of the discretised
marginals has cells of positive measure in every coordinate. -/
private theorem measure_preimage_ne_zero (hp : ∀ i t, p i t = μ i (q i ⁻¹' {t}))
    (P : FiniteMultiCoupling p) {k : ∀ i, Fin (n i)} (hk : P.val k ≠ 0) (i : ι) :
    μ i (q i ⁻¹' {k i}) ≠ 0 := by
  rw [← hp, ← P.map_eval i]
  exact (PMF.mem_support_iff _ _).1
    ((PMF.mem_support_map_iff _ _ _).2 ⟨k, (PMF.mem_support_iff _ _).2 hk, rfl⟩)

/-- **Lifting a finite multi-marginal plan.** Let measurable maps `q i` with finite ranges
discretise the probability measures `μ i`, and let `P` be a finite multi-coupling of the
discretised laws. Placing on each cell `∏ i, q i ⁻¹' {k i}` the mass `P k`, spread as the product
of the conditional laws of the `μ i` on the sides of the cell, gives a multi-coupling of the
laws `μ i`. -/
private theorem isMultiCoupling_sum_smul_pi_cond (hq : ∀ i, Measurable (q i))
    [∀ i, IsProbabilityMeasure (μ i)] (hp : ∀ i t, p i t = μ i (q i ⁻¹' {t}))
    (P : FiniteMultiCoupling p) :
    Measure.IsMultiCoupling (∑ k, P.val k • Measure.pi fun i ↦ (μ i)[|q i ⁻¹' {k i}]) μ := by
  refine ⟨fun i ↦ ?_⟩
  rw [Measure.map_finset_sum' (measurable_pi_apply i).aemeasurable]
  have hterm (k : ∀ i, Fin (n i)) :
      (P.val k • Measure.pi fun j ↦ (μ j)[|q j ⁻¹' {k j}]).map (Function.eval i) =
        P.val k • (μ i)[|q i ⁻¹' {k i}] := by
    rcases eq_or_ne (P.val k) 0 with h | h
    · simp [h]
    · have (j : ι) : IsProbabilityMeasure ((μ j)[|q j ⁻¹' {k j}]) :=
        ProbabilityTheory.cond_isProbabilityMeasure (measure_preimage_ne_zero hp P h j)
      rw [Measure.map_smul _ (measurable_pi_apply i).aemeasurable,
        (measurePreserving_eval _ i).map_eq]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k,
    sum_smul_comp_eq_sum_map_smul P.val (Function.eval i) fun t ↦ (μ i)[|q i ⁻¹' {t}],
    P.map_eval i]
  simp_rw [hp i]
  exact ProbabilityTheory.sum_meas_smul_cond_fiber (hq i) (μ i)

/-- **The cost of a lifted plan.** If the cost `c` is bounded by `C (q x)` at every
configuration `x`, where `q x` is the configuration of cells containing `x`, then the cost of the
multi-coupling lifted from a finite plan `P` is at most the finite cost of `P`. -/
private theorem integral_sum_smul_pi_cond_le (hq : ∀ i, Measurable (q i))
    [∀ i, IsProbabilityMeasure (μ i)] (hp : ∀ i t, p i t = μ i (q i ⁻¹' {t}))
    (P : FiniteMultiCoupling p) {c : (∀ i, X i) → ℝ} (hcm : StronglyMeasurable c) {K : ℝ}
    (hK : ∀ x, ‖c x‖ ≤ K) {C : (∀ i, Fin (n i)) → ℝ} (hC : ∀ x, c x ≤ C fun i ↦ q i (x i)) :
    ∫ x, c x ∂(∑ k, P.val k • Measure.pi fun i ↦ (μ i)[|q i ⁻¹' {k i}]) ≤ P.cost C := by
  have hint (ν : Measure (∀ i, X i)) [IsFiniteMeasure ν] : Integrable c ν :=
    Integrable.of_bound hcm.aestronglyMeasurable K (ae_of_all _ hK)
  rw [integral_finsetSum_measure fun k _ ↦ (hint _).smul_measure (PMF.apply_ne_top _ _),
    FiniteMultiCoupling.cost_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [integral_smul_measure, smul_eq_mul, mul_comm]
  rcases eq_or_ne (P.val k) 0 with h | h
  · simp [h]
  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  have (j : ι) : IsProbabilityMeasure ((μ j)[|q j ⁻¹' {k j}]) :=
    ProbabilityTheory.cond_isProbabilityMeasure (measure_preimage_ne_zero hp P h j)
  -- Almost every point of the product of the conditional laws lies in the cell `k`.
  have hae : ∀ᵐ x ∂(Measure.pi fun i ↦ (μ i)[|q i ⁻¹' {k i}]), (fun i ↦ q i (x i)) = k := by
    filter_upwards [Filter.eventually_all.2 fun i ↦
      (Measure.quasiMeasurePreserving_eval _ i).ae
        (ProbabilityTheory.ae_cond_mem (hq i (measurableSet_singleton (k i))))] with x hx
    exact funext hx
  calc ∫ x, c x ∂(Measure.pi fun i ↦ (μ i)[|q i ⁻¹' {k i}])
      ≤ ∫ _, C k ∂(Measure.pi fun i ↦ (μ i)[|q i ⁻¹' {k i}]) :=
        integral_mono_ae (hint _) (integrable_const _) (hae.mono fun x hx ↦ hx ▸ hC x)
    _ = C k := by simp

end Lift

/-! ### Strong duality -/

section Duality

variable [Fintype ι] [∀ i, PseudoMetricSpace (X i)] [∀ i, CompactSpace (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
  [∀ i, IsProbabilityMeasure (μ i)] {c : (∀ i, X i) → ℝ}

/-- **Approximate multi-marginal duality on compact spaces.** For probability measures on finitely
many compact pseudometric spaces, a continuous cost `c`, and every `ε > 0`, there are a
multi-marginal coupling `γ` and a family of *continuous* potentials `φ i` with
`∑ i, φ i (x i) ≤ c x` for all `x`, whose values differ by at most `ε`:
`∫ c dγ ≤ ∑ i, ∫ φ i dμ i + ε`. -/
theorem exists_isMultiCoupling_integral_le_sum_integral_add [Nonempty ι] (hc : Continuous c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : Measure (∀ i, X i), Measure.IsMultiCoupling γ μ ∧ ∃ φ : ∀ i, X i → ℝ,
      (∀ i, Continuous (φ i)) ∧ (∀ x, ∑ i, φ i (x i) ≤ c x) ∧
      ∫ x, c x ∂γ ≤ ∑ i, ∫ y, φ i y ∂μ i + ε := by
  classical
  have (i : ι) : Nonempty (X i) := (μ i).nonempty_of_neZero
  -- Discretise every factor finely enough that the cost varies by less than `ε / 2` on a cell.
  obtain ⟨δ, hδ, hcδ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hc) (ε / 2) (half_pos hε)
  choose n v q hq hv using fun i ↦ exists_measurable_dist_lt (X i) isCompact_univ.totallyBounded hδ
  set p : ∀ i, PMF (Fin (n i)) := fun i ↦ ((μ i).map (q i)).toPMF
  have hp (i : ι) (t : Fin (n i)) : p i t = μ i (q i ⁻¹' {t}) :=
    (Measure.toPMF_apply _ t).trans (Measure.map_apply (hq i) (measurableSet_singleton t))
  have hosc (x : ∀ i, X i) : |c x - c fun i ↦ v i (q i (x i))| < ε / 2 := by
    simpa [Real.dist_eq] using hcδ ((dist_pi_lt_iff hδ).2 fun i ↦ hv i (x i))
  -- Solve the finite problem for the cost read at the marked points.
  set C : (∀ i, Fin (n i)) → ℝ := fun k ↦ c (fun i ↦ v i (k i)) - ε / 2
  obtain ⟨P, f, -, hf, hPf⟩ := exists_cost_eq_finiteMultiDualValue C p
  -- The step potentials are feasible for `c`, and are dominated by continuous feasible ones.
  have hstep (x : ∀ i, X i) : ∑ i, f i (q i (x i)) ≤ c x := by
    have := hf.sum_le fun i ↦ q i (x i)
    simp only [C] at this
    linarith [(abs_lt.1 (hosc x)).1]
  obtain ⟨φ, hφc, hφf, hφle⟩ := exists_continuous_feasible_family_dominating
    (φ := fun i t ↦ f i (q i t)) hc hstep
  refine ⟨_, isMultiCoupling_sum_smul_pi_cond hq hp P, φ, hφc, hφf, ?_⟩
  -- The value of the step potentials is the finite dual value.
  have hval : finiteMultiDualValue p f = ∑ i, ∫ y, f i (q i y) ∂μ i := by
    rw [finiteMultiDualValue_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_comp_eq_sum_measureReal_preimage_singleton (hq i).aemeasurable (f i)]
    simp only [hp, measureReal_def, smul_eq_mul]
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  calc ∫ x, c x ∂(∑ k, P.val k • Measure.pi fun i ↦ (μ i)[|q i ⁻¹' {k i}])
      ≤ P.cost fun k ↦ C k + ε :=
        integral_sum_smul_pi_cond_le hq hp P hc.stronglyMeasurable
          (fun x ↦ hK x (mem_univ x))
          fun x ↦ by simp only [C]; linarith [(abs_lt.1 (hosc x)).2]
    _ = ∑ i, ∫ y, f i (q i y) ∂μ i + ε := by
        rw [FiniteMultiCoupling.cost_add_const, hPf, hval]
    _ ≤ ∑ i, ∫ y, φ i y ∂μ i + ε := by
        refine add_le_add_left (Finset.sum_le_sum fun i _ ↦ integral_mono ?_
          (hφc i).integrable_of_compactSpace (hφle i)) _
        exact (Integrable.of_finite (μ := (μ i).map (q i))).comp_measurable (hq i)

/-- **Strong multi-marginal Kantorovich duality on compact spaces** (Kellerer). For probability
measures `μ i` on finitely many compact pseudometric spaces whose open sets are measurable, and
a continuous real cost `c` on their product, the infimum of the costs `∫ c dγ` of the
multi-marginal couplings `γ` is the least upper bound of the values `∑ i, ∫ φ i dμ i` of the
families of continuous potentials with `∑ i, φ i (x i) ≤ c x` for every configuration `x`.

The index type is nonempty: with no marginals the dual has no variables, and its value `0` misses
a positive cost on the one-point product. -/
theorem exists_isGLB_integral_isLUB_sum_integral_continuous [Nonempty ι] (hc : Continuous c) :
    ∃ V : ℝ, IsGLB {r | ∃ γ, Measure.IsMultiCoupling γ μ ∧ ∫ x, c x ∂γ = r} V ∧
      IsLUB {r | ∃ φ : ∀ i, X i → ℝ, (∀ i, Continuous (φ i)) ∧ (∀ x, ∑ i, φ i (x i) ≤ c x) ∧
        ∑ i, ∫ y, φ i y ∂μ i = r} V := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  set Pr := {r | ∃ γ, Measure.IsMultiCoupling γ μ ∧ ∫ x, c x ∂γ = r}
  have hne : Pr.Nonempty := ⟨_, Measure.pi μ, Measure.isMultiCoupling_pi μ, rfl⟩
  have hbdd : BddBelow Pr := ⟨-K, by
    rintro r ⟨γ, hγ, rfl⟩
    have := hγ.isProbabilityMeasure i₀
    calc -K = ∫ _, -K ∂γ := by simp
      _ ≤ ∫ x, c x ∂γ := integral_mono (integrable_const _) hc.integrable_of_compactSpace
          fun x ↦ neg_le_of_abs_le (by simpa using hK x (mem_univ x))⟩
  refine ⟨sInf Pr, isGLB_csInf hne hbdd, ?_, fun b hb ↦ ?_⟩
  · -- Weak duality: every dual value is a lower bound of the primal values.
    rintro r ⟨φ, hφc, hφf, rfl⟩
    refine le_csInf hne ?_
    rintro r ⟨γ, hγ, rfl⟩
    have := hγ.isProbabilityMeasure i₀
    exact hγ.sum_integral_le_integral (fun i ↦ (hφc i).integrable_of_compactSpace)
      hc.integrable_of_compactSpace (ae_of_all _ hφf)
  · -- Approximate duality closes the gap.
    refine _root_.le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨γ, hγ, φ, hφc, hφf, hle⟩ :=
      exists_isMultiCoupling_integral_le_sum_integral_add (μ := μ) hc hε
    exact (csInf_le hbdd ⟨γ, hγ, rfl⟩).trans (hle.trans (add_le_add_left (hb ⟨φ, hφc, hφf, rfl⟩) _))

/-- **Strong multi-marginal Kantorovich duality against the integrable dual class.** Under the
hypotheses of `TauCeti.exists_isGLB_integral_isLUB_sum_integral_continuous`, enlarging the dual
class from the continuous to the integrable potentials does not change the value of the dual
problem: it is still the infimum of the primal problem. -/
theorem exists_isGLB_integral_isLUB_sum_integral_integrable [Nonempty ι] (hc : Continuous c) :
    ∃ V : ℝ, IsGLB {r | ∃ γ, Measure.IsMultiCoupling γ μ ∧ ∫ x, c x ∂γ = r} V ∧
      IsLUB {r | ∃ φ : ∀ i, X i → ℝ, (∀ i, Integrable (φ i) (μ i)) ∧
        (∀ x, ∑ i, φ i (x i) ≤ c x) ∧ ∑ i, ∫ y, φ i y ∂μ i = r} V := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨V, hP, hD⟩ := exists_isGLB_integral_isLUB_sum_integral_continuous (μ := μ) hc
  refine ⟨V, hP, ?_, fun b hb ↦ hD.2 ?_⟩
  · rintro r ⟨φ, hφ, hφf, rfl⟩
    refine hP.2 ?_
    rintro r ⟨γ, hγ, rfl⟩
    have := hγ.isProbabilityMeasure i₀
    exact hγ.sum_integral_le_integral hφ hc.integrable_of_compactSpace (ae_of_all _ hφf)
  · rintro r ⟨φ, hφc, hφf, rfl⟩
    exact hb ⟨φ, fun i ↦ (hφc i).integrable_of_compactSpace, hφf, rfl⟩

end Duality

end TauCeti
