/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Algebra.Order.Ring.Ordering.QuadraticModule.MvPolynomial
import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.MeasureTheory.Integral.Bochner.Markov
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.Probability.Moments.CompactDeterminacy
import TauCeti.Topology.ContinuousMap.CompactConvergence.Polynomial

/-!
# Supports of measures from their moments

For a measure `μ` on `ℝ^ι` with every polynomial integrable, this file reads off sets carrying `μ`
from its moments. Where `μ` is finite and carried by a compact set, integrability is automatic.

## Main statements

* `TauCeti.measure_compl_eq_zero_iff_integral_pow_le`: **supports from moment growth**. The
  measure `μ` is carried by `{x | |gⱼ(x)| ≤ cⱼ for all j}` exactly when
  `∫ gⱼ^{2n} dμ ≤ Mⱼ cⱼ^{2n}` for all `n` and some `Mⱼ`.
* `TauCeti.Measure.ext_of_forall_integral_eval_eq_of_support`: a finite measure carried by a
  compact set is determined by its moments among all measures with finite moments.
* `TauCeti.integral_eq_zero_and_measure_compl_zeroLocus`: **support in a zero set**. For countable
  `ι`, if `∫ p dμ ≥ 0` for every `p` in an ideal `I`, then `∫ p dμ = 0` on `I` and `μ` is carried
  by the zero set of `I`.
* `TauCeti.measure_compl_basicClosedSet_eq_zero_iff`: **support in `K(g)`**. A finite measure
  carried by some compact set is carried by `K(g) = {x | g₁(x) ≥ 0, …, g_k(x) ≥ 0}` exactly when
  `∫ q dμ ≥ 0` for all `q` in the quadratic module `Q(g)`.

## Implementation notes

For moment growth, Markov's inequality gives `μ{|g| ≥ γ} ≤ M (c/γ)^{2n} → 0` for `γ > c`, and
`{|g| > c}` is the countable union of the sets `{|g| ≥ c + 1/(k + 1)}`. For the zero set,
`±p ∈ I` gives `∫ p dμ = 0`, `p² ∈ I` gives `p = 0` almost everywhere, and since `ℝ[X_i]` has
countable dimension for countable `ι`, the zero set of `I` is that of countably many elements of
`I`. Determinacy in infinitely many variables reduces to the marginals in finitely many variables.

For the support in `K(g)`, let `g⁻ = max (-g, 0)`. Polynomials `pₙ` that converge to `√(g⁻)`
uniformly on the compact set give `0 ≤ ∫ g pₙ² dμ → ∫ g g⁻ dμ = -∫ (g⁻)² dμ`, so `g⁻ = 0` almost
everywhere.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Propositions 12.15, 12.17, 12.18 and 12.19, pp. 291–292.
-/

public section

open Filter MeasureTheory MvPolynomial Set
open scoped Topology

namespace TauCeti

variable {ι : Type*}

/-- **Supports from moment growth.** A measure on `ℝ^ι` with every polynomial integrable is carried
by `{x | |gⱼ(x)| ≤ cⱼ for all j}` exactly when `∫ gⱼ^{2n} dμ ≤ Mⱼ cⱼ^{2n}` for all `n` and some
`Mⱼ`. -/
theorem measure_compl_eq_zero_iff_integral_pow_le {μ : Measure (ι → ℝ)} {m : ℕ}
    (g : Fin m → MvPolynomial ι ℝ) (c : Fin m → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hμ : ∀ p : MvPolynomial ι ℝ, Integrable (fun x ↦ eval x p) μ) :
    μ {x | ∀ j, |eval x (g j)| ≤ c j}ᶜ = 0 ↔
      ∃ M : Fin m → ℝ, ∀ j (n : ℕ), ∫ x, eval x (g j) ^ (2 * n) ∂μ ≤ M j * c j ^ (2 * n) := by
  have : IsFiniteMeasure μ :=
    (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).1 (by simpa using hμ 1)
  have hpow (j : Fin m) (n : ℕ) : Integrable (fun x ↦ eval x (g j) ^ (2 * n)) μ := by
    simpa using hμ (g j ^ (2 * n))
  have hcompl : {x | ∀ j, |eval x (g j)| ≤ c j}ᶜ = ⋃ j, {x | c j < |eval x (g j)|} := by
    ext x
    simp
  refine ⟨fun h ↦ ⟨fun _ ↦ μ.real univ, fun j n ↦ ?_⟩, fun ⟨M, hM⟩ ↦ ?_⟩
  · refine integral_pow_le_of_ae_abs_le (f := fun x ↦ eval x (g j)) ?_ (2 * n)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx
    exact (notMem_compl_iff.1 hx) j
  · rw [hcompl, measure_iUnion_null_iff]
    exact fun j ↦ measure_lt_abs_eq_zero_of_integral_pow_le (hc j) (hpow j) (hM j)

/-- **Support in a zero set**, in countably many variables. If every polynomial is integrable and
`∫ p dμ ≥ 0` for `p` in an ideal `I`, then `∫ p dμ = 0` on `I` and `μ` is carried by the zero set
of `I`. -/
theorem integral_eq_zero_and_measure_compl_zeroLocus [Countable ι] {μ : Measure (ι → ℝ)}
    (hμ : ∀ p : MvPolynomial ι ℝ, Integrable (fun x ↦ eval x p) μ)
    (I : Ideal (MvPolynomial ι ℝ)) (hI : ∀ p ∈ I, 0 ≤ ∫ x, eval x p ∂μ) :
    (∀ p ∈ I, ∫ x, eval x p ∂μ = 0) ∧ μ {x | ∀ p ∈ I, eval x p = 0}ᶜ = 0 := by
  have h0 (p : MvPolynomial ι ℝ) (hp : p ∈ I) : ∫ x, eval x p ∂μ = 0 := by
    have := hI (-p) (I.neg_mem hp)
    simp only [map_neg, integral_neg, neg_nonneg] at this
    exact le_antisymm this (hI p hp)
  refine ⟨h0, ?_⟩
  -- each `p ∈ I` vanishes almost everywhere, since `∫ p² dμ = 0`
  have hae (p : MvPolynomial ι ℝ) (hp : p ∈ I) : μ {x | eval x p ≠ 0} = 0 := by
    have h := h0 (p * p) (I.mul_mem_left p hp)
    simp only [map_mul] at h
    have := (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_self_nonneg (eval x p))
      (by simpa using hμ (p * p))).1 h
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [this] with x hx
    simpa using hx
  -- for countable `ι` the polynomial ring has countable dimension over `ℝ`, so `I` has a
  -- countable `ℝ`-basis `b`, and the zero set of `I` is that of the polynomials `b i`
  let b := Module.Free.chooseBasis ℝ (I.restrictScalars ℝ)
  have : Countable (Module.Free.ChooseBasisIndex ℝ (I.restrictScalars ℝ)) := by
    rw [← Cardinal.mk_le_aleph0_iff, ← Module.Free.rank_eq_card_chooseBasisIndex]
    refine (Submodule.rank_le _).trans ?_
    rw [← (basisMonomials ι ℝ).mk_eq_rank'']
    exact Cardinal.mk_le_aleph0
  have hz : {x | ∀ p ∈ I, eval x p = 0}ᶜ ⊆ ⋃ i, {x | eval x (b i : MvPolynomial ι ℝ) ≠ 0} := by
    refine compl_subset_comm.1 fun x hx ↦ ?_
    simp only [compl_iUnion, mem_iInter, mem_compl_iff, mem_ofPred_eq, not_not] at hx
    have h : (aeval x).toLinearMap ∘ₗ (I.restrictScalars ℝ).subtype = 0 :=
      b.ext fun i ↦ by simpa [aeval_eq_eval] using hx i
    exact fun p hp ↦ by simpa [aeval_eq_eval] using LinearMap.congr_fun h ⟨p, hp⟩
  exact measure_mono_null hz (measure_iUnion_null fun i ↦ hae _ (b i).property)

/-- Determinacy of compactly carried measures in finitely many variables. -/
private theorem ext_of_support_of_finite [Finite ι] {K : Set (ι → ℝ)}
    (hK : IsCompact K) {μ ν : Measure (ι → ℝ)} [IsFiniteMeasure μ] (hμ : μ Kᶜ = 0)
    (hν : ∀ p : MvPolynomial ι ℝ, Integrable (fun x ↦ eval x p) ν)
    (hmom : ∀ p : MvPolynomial ι ℝ, ∫ x, eval x p ∂μ = ∫ x, eval x p ∂ν) : μ = ν := by
  have := Fintype.ofFinite ι
  have : IsFiniteMeasure ν :=
    (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).1 (by simpa using hν 1)
  -- `K` lies in the cube `B = {‖x‖ ≤ R}`, which carries `μ`
  obtain ⟨R, hR0, hKR⟩ : ∃ R, 0 ≤ R ∧ K ⊆ Metric.closedBall 0 R := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    exact ⟨max R 0, le_max_right _ _, hR.trans (Metric.closedBall_subset_closedBall
      (le_max_left _ _))⟩
  have hμB : μ (Metric.closedBall 0 R)ᶜ = 0 := measure_mono_null (compl_subset_compl.2 hKR) hμ
  -- the even moments of each coordinate under `ν` grow at most like `R^{2n}`, so `ν` is carried
  -- by `B` as well
  have hνB : ν (Metric.closedBall 0 R)ᶜ = 0 := by
    have hsub : (Metric.closedBall (0 : ι → ℝ) R)ᶜ ⊆ ⋃ i, {x | R < |x i|} := by
      intro x hx
      simp only [mem_compl_iff, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR0,
        Real.norm_eq_abs, not_forall, not_le] at hx
      simpa using hx
    refine measure_mono_null hsub ((measure_iUnion_null_iff).2 fun i ↦ ?_)
    refine measure_lt_abs_eq_zero_of_integral_pow_le (M := μ.real univ) hR0
      (fun n ↦ by simpa using hν (X i ^ (2 * n))) fun n ↦ ?_
    have hae : ∀ᵐ x ∂μ, |x i| ≤ R := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμB] with x hx
      rw [notMem_compl_iff, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR0] at hx
      exact hx i
    calc ∫ x, x i ^ (2 * n) ∂ν = ∫ x, x i ^ (2 * n) ∂μ := by simpa using (hmom (X i ^ (2 * n))).symm
      _ ≤ μ.real univ * R ^ (2 * n) := integral_pow_le_of_ae_abs_le hae (2 * n)
  exact Measure.ext_of_forall_integral_monomial_eq_of_support (isCompact_closedBall 0 R) hμB hνB
    fun n ↦ by simpa using hmom (∏ i, X i ^ n i)

/-- **Determinacy of compactly carried measures.** A finite measure `μ` carried by a compact set
is determined by its moments among all measures with every polynomial integrable. The number of
variables need not be finite: the marginals in finitely many variables determine a finite
measure on the product. -/
theorem Measure.ext_of_forall_integral_eval_eq_of_support {K : Set (ι → ℝ)}
    (hK : IsCompact K) {μ ν : Measure (ι → ℝ)} [IsFiniteMeasure μ] (hμ : μ Kᶜ = 0)
    (hν : ∀ p : MvPolynomial ι ℝ, Integrable (fun x ↦ eval x p) ν)
    (hmom : ∀ p : MvPolynomial ι ℝ, ∫ x, eval x p ∂μ = ∫ x, eval x p ∂ν) : μ = ν := by
  refine IsProjectiveLimit.unique (P := fun s : Finset ι ↦ μ.map s.restrict) (fun _ ↦ rfl)
    fun s ↦ ?_
  have hs : Measurable (s.restrict (π := fun _ : ι ↦ ℝ)) := s.measurable_restrict
  -- a polynomial in the variables of `s` is a polynomial in all variables
  have heval (p : MvPolynomial s ℝ) (x : ι → ℝ) :
      eval (s.restrict x) p = eval x (rename (↑) p) := by
    rw [eval_rename]
    rfl -- `s.restrict x` is `x ∘ (↑)` by definition
  have hp (p : MvPolynomial s ℝ) : Measurable fun x : s → ℝ ↦ eval x p :=
    p.continuous_eval.measurable
  have hKs : IsCompact (s.restrict '' K) := hK.image s.continuous_restrict
  refine (ext_of_support_of_finite hKs ?_ (fun p ↦ ?_) fun p ↦ ?_).symm
  · rw [Measure.map_apply hs hKs.measurableSet.compl]
    exact measure_mono_null (compl_subset_compl.2 (subset_preimage_image _ K)) hμ
  · rw [integrable_map_measure (hp p).aestronglyMeasurable hs.aemeasurable]
    exact (hν _).congr (.of_forall fun x ↦ (heval p x).symm)
  · rw [integral_map hs.aemeasurable (hp p).aestronglyMeasurable,
      integral_map hs.aemeasurable (hp p).aestronglyMeasurable]
    simpa only [heval] using hmom (rename (↑) p)

/-- Let `μ` be a finite measure carried by a compact set and `g` a polynomial. If `∫ g p² dμ ≥ 0`
for every polynomial `p`, then `g ≥ 0` almost everywhere. -/
theorem measure_setOf_eval_neg_eq_zero {μ : Measure (ι → ℝ)} [IsFiniteMeasure μ]
    {C : Set (ι → ℝ)} (hC : IsCompact C) (hμC : μ Cᶜ = 0) {g : MvPolynomial ι ℝ}
    (hg : ∀ p : MvPolynomial ι ℝ, 0 ≤ ∫ x, eval x (g * p ^ 2) ∂μ) :
    μ {x | eval x g < 0} = 0 := by
  have hgc : Continuous fun x ↦ eval x g := g.continuous_eval
  have hgm : Measurable fun x ↦ eval x g := measurable_eval g
  have hCae : ∀ᵐ x ∂μ, x ∈ C := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμC] with x hx using not_not.1 hx
  -- `h = √(g⁻)` is continuous, and `g h² = -(g⁻)²`
  let h (x : ι → ℝ) : ℝ := √(max (-eval x g) 0)
  have hh : Continuous h := by fun_prop
  have hgh (x : ι → ℝ) : eval x g * h x ^ 2 = -(max (-eval x g) 0) ^ 2 := by
    simp only [h, Real.sq_sqrt (le_max_right _ _)]
    rcases le_total (-eval x g) 0 with h0 | h0
    · simp [max_eq_right h0]
    · rw [max_eq_left h0]; ring
  obtain ⟨p, hp⟩ := exists_seq_mvPolynomial_tendstoUniformlyOn hC hh.continuousOn
  obtain ⟨G, hG⟩ := hC.exists_bound_of_continuousOn hgc.continuousOn
  obtain ⟨H, hH⟩ := hC.exists_bound_of_continuousOn hh.continuousOn
  have hlim : Tendsto (fun n ↦ ∫ x, eval x (g * p n ^ 2) ∂μ) atTop
      (𝓝 (∫ x, eval x g * h x ^ 2 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ G * (1 + H) ^ 2)
      (.of_forall fun n ↦ (measurable_eval _).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [Metric.tendstoUniformlyOn_iff.1 hp 1 one_pos] with n hn
      filter_upwards [hCae] with x hx
      have h1 : ‖eval x (p n)‖ ≤ 1 + H :=
        (norm_le_norm_add_norm_sub (h x) _).trans
          (by linarith [hH x hx, (dist_eq_norm (h x) _).symm.trans_lt (hn x hx)])
      rw [map_mul, map_pow, norm_mul, norm_pow]
      have := (norm_nonneg _).trans (hG x hx)
      gcongr
      exact hG x hx
    · filter_upwards [hCae] with x hx
      simpa only [map_mul, map_pow] using ((hp.tendsto_at hx).pow 2).const_mul (eval x g)
  have hneg : ∫ x, (max (-eval x g) 0) ^ 2 ∂μ = 0 := by
    have := ge_of_tendsto' hlim fun n ↦ hg (p n)
    simp only [hgh, integral_neg, neg_nonneg] at this
    exact this.antisymm (integral_nonneg fun x ↦ sq_nonneg _)
  have hint : Integrable (fun x : ι → ℝ ↦ (max (-eval x g) 0) ^ 2) μ := by
    refine .of_bound (by fun_prop) (G ^ 2) ?_
    filter_upwards [hCae] with x hx
    have h1 : |eval x g| ≤ G := hG x hx
    rw [norm_pow, Real.norm_of_nonneg (le_max_right _ _)]
    exact pow_le_pow_left₀ (le_max_right _ _)
      (max_le ((neg_le_abs _).trans h1) ((abs_nonneg _).trans h1)) 2
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hint).1 hneg] with x hx
  simpa using hx

/-- **Support in `K(g)`** (Schmüdgen, Proposition 12.18). A finite measure carried by a compact set
whose moment functional is nonnegative on the quadratic module `Q(g)` is carried by `K(g)`. -/
theorem measure_compl_basicClosedSet_eq_zero {k : ℕ} (g : Fin k → MvPolynomial ι ℝ)
    {μ : Measure (ι → ℝ)} [IsFiniteMeasure μ] {C : Set (ι → ℝ)} (hC : IsCompact C)
    (hμC : μ Cᶜ = 0) (hpos : ∀ q ∈ quadraticModuleOf g, 0 ≤ ∫ x, eval x q ∂μ) :
    μ (basicClosedSet g)ᶜ = 0 := by
  have hcompl : (basicClosedSet g)ᶜ = ⋃ j, {x | eval x (g j) < 0} := by
    ext x
    simp
  rw [hcompl, measure_iUnion_null_iff]
  exact fun j ↦ measure_setOf_eval_neg_eq_zero hC hμC fun p ↦
    hpos _ (apply_mul_sq_mem_quadraticModuleOf j p)

/-- A finite measure carried by a compact set is carried by `K(g)` exactly when its moment
functional is nonnegative on the quadratic module `Q(g)`. -/
theorem measure_compl_basicClosedSet_eq_zero_iff {k : ℕ} (g : Fin k → MvPolynomial ι ℝ)
    {μ : Measure (ι → ℝ)} [IsFiniteMeasure μ] {C : Set (ι → ℝ)} (hC : IsCompact C)
    (hμC : μ Cᶜ = 0) :
    μ (basicClosedSet g)ᶜ = 0 ↔ ∀ q ∈ quadraticModuleOf g, 0 ≤ ∫ x, eval x q ∂μ := by
  refine ⟨fun h q hq ↦ integral_nonneg_of_ae ?_, measure_compl_basicClosedSet_eq_zero g hC hμC⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx
  exact eval_nonneg_of_mem_quadraticModuleOf (not_not.1 hx) hq

end TauCeti
