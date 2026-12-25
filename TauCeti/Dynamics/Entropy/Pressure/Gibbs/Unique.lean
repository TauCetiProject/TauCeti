/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Basic
public import TauCeti.Dynamics.Entropy.Pressure.Gibbs
public import TauCeti.Dynamics.Expansive
import Mathlib.Dynamics.Ergodic.Extreme
import Mathlib.Dynamics.Ergodic.RadonNikodym
import TauCeti.Dynamics.BirkhoffSum.Integrable
import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Convex
import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Expansive
import TauCeti.Dynamics.Entropy.Pressure.Perturbation
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Expansive
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Goodwyn
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Pressure.Basic
import TauCeti.Dynamics.Expansive.Entropy
import TauCeti.Dynamics.Expansive.FiniteWindow
import TauCeti.Dynamics.TopologicalEntropy.AdaptedLabel
import TauCeti.InformationTheory.LabelEntropy.Weighted
import TauCeti.InformationTheory.PartitionEntropy.Finite
import TauCeti.MeasureTheory.Integral.Bochner.Fintype
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# A Gibbs measure is the only equilibrium state

Let `T` be an expansive homeomorphism of a compact metric space and `μ` an invariant Gibbs
probability for a continuous potential `φ`. Bowen's argument shows that the free energy
`h_ν(T) + ∫ φ dν` of every invariant probability `ν` singular to `μ` is strictly less than the
pressure `P(φ)` (`TauCeti.IsGibbsMeasure.measureEntropy_add_integral_lt_of_mutuallySingular`).

The proof compares `ν` with `μ` along a partition adapted to Bowen balls of length `n`
(`TauCeti.exists_measurable_label_ball_dynEntourage`). By expansivity the entropy of such a
partition is at least `n h_ν(T)`, the Bowen property bounds the Birkhoff sums on each atom, and the
lower Gibbs bound bounds the weights `exp (S_n φ (x) - n P)` of the atoms by their `μ`-masses. A set
of full `ν`-mass and zero `μ`-mass is approximated by a union `C` of atoms, which gives
`n (h_ν(T) + ∫ φ dν - P) ≤ L + ν(C) log μ(C)` for a constant `L`. Since `ν(C)` stays away from `0`
while `μ(C)` can be made arbitrarily small, the free energy is below `P`.

Consequently every equilibrium state is absolutely continuous with respect to `μ`
(`TauCeti.IsGibbsMeasure.absolutelyContinuous_of_isEquilibriumState`): its singular part would be
an equilibrium state singular to `μ`. If `μ` is moreover ergodic, it is the unique equilibrium
state (`TauCeti.IsGibbsMeasure.isEquilibriumState_iff_eq`,
`TauCeti.IsGibbsMeasure.existsUnique_isEquilibriumState`).

## References

* R. Bowen, *Some systems with unique equilibrium states*, Math. Systems Theory 8 (1974),
  193–202, the proof of uniqueness in Theorem 1.
* R. Bowen, *Equilibrium states and the ergodic theory of Anosov diffeomorphisms*, Lecture Notes
  in Math. 470, Springer, 1975, Theorem 1.22.
* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms with
  non-uniform structure*, Adv. Math. 303 (2016), §6.
-/

public section

open Dynamics MeasureTheory Set Real
open scoped ENNReal

namespace TauCeti

/-- The weights `a i`, shifted by `-log μ(C)` on a union `C` of fibers of positive `μ`-mass, have
exponential sum at most `2 K` when `exp (a i) ≤ K μ(ℓ⁻¹{i})`. -/
private theorem sum_exp_add_ite_le {X ι : Type*} [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {μ : Measure X} [IsProbabilityMeasure μ]
    {ℓ : X → ι} (hℓ : Measurable ℓ) {a : ι → ℝ} {K : ℝ}
    (ha : ∀ i, exp (a i) ≤ K * μ.real (ℓ ⁻¹' {i})) (J : Finset ι) (hJ : 0 < μ.real (ℓ ⁻¹' J)) :
    ∑ i, exp (a i + if i ∈ J then -log (μ.real (ℓ ⁻¹' J)) else 0) ≤ 2 * K := by
  have hfib (i : ι) : MeasurableSet (ℓ ⁻¹' {i}) := hℓ (measurableSet_singleton i)
  set c := -log (μ.real (ℓ ⁻¹' J)) with hc
  have hexp : exp c = (μ.real (ℓ ⁻¹' J))⁻¹ := by rw [hc, exp_neg, exp_log hJ]
  have hK : 0 ≤ K := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
    have h₁ := (exp_pos (a (ℓ x))).trans_le (ha (ℓ x))
    have h₂ : 0 ≤ μ.real (ℓ ⁻¹' {ℓ x}) := measureReal_nonneg
    by_contra hneg
    nlinarith
  calc ∑ i, exp (a i + if i ∈ J then c else 0)
      ≤ ∑ i, K * μ.real (ℓ ⁻¹' {i}) * (if i ∈ J then exp c else 1) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [exp_add]
        split_ifs
        · exact mul_le_mul_of_nonneg_right (ha i) (exp_pos c).le
        · simpa using ha i
    _ = K * (exp c * μ.real (ℓ ⁻¹' J) + μ.real (ℓ ⁻¹' (↑Jᶜ : Set ι))) := by
        rw [← sum_measureReal_preimage_singleton J fun i _ ↦ hfib i,
          ← sum_measureReal_preimage_singleton Jᶜ fun i _ ↦ hfib i, mul_add, Finset.mul_sum,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_sum_compl J]
        congr 1 <;> refine Finset.sum_congr rfl fun i hi ↦ ?_
        · rw [ite_eq_left hi]; ring
        · rw [ite_eq_right (Finset.mem_compl.1 hi)]; ring
    _ ≤ K * (1 + 1) := by
        rw [hexp, inv_mul_cancel₀ hJ.ne']
        gcongr
        exact measureReal_le_one
    _ = 2 * K := by ring

/-- **The weighted counting estimate.** Let `ℓ` be a finite measurable label, `ν` and `μ`
probabilities, and `a i` weights with `exp (a i) ≤ K μ(ℓ⁻¹{i})`. For every union `C` of fibers of
positive `μ`-mass, the entropy of `ℓ` under `ν` plus the mean weight is at most
`log (2 K) + ν(C) log μ(C)`. -/
private theorem labelEntropy_add_integral_le_log_add_mul_log {X ι : Type*} [MeasurableSpace X]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {ℓ : X → ι} (hℓ : Measurable ℓ)
    {a : ι → ℝ} {K : ℝ} (ha : ∀ i, exp (a i) ≤ K * μ.real (ℓ ⁻¹' {i})) (J : Finset ι)
    (hJ : 0 < μ.real (ℓ ⁻¹' J)) :
    labelEntropy ν ℓ + ∫ x, a (ℓ x) ∂ν ≤
      log (2 * K) + ν.real (ℓ ⁻¹' J) * log (μ.real (ℓ ⁻¹' J)) := by
  classical
  have hfib (i : ι) : MeasurableSet (ℓ ⁻¹' {i}) := hℓ (measurableSet_singleton i)
  -- Shift the weights on `J` by `c = -log μ(C)`, and apply the finite Gibbs variational bound.
  set c := -log (μ.real (ℓ ⁻¹' J)) with hc
  have h := labelEntropy_add_integral_le_log_sum_exp (μ := ν) hℓ
    fun i ↦ a i + if i ∈ J then c else 0
  have hint : ∫ x, (a (ℓ x) + if ℓ x ∈ J then c else 0) ∂ν =
      ∫ x, a (ℓ x) ∂ν + c * ν.real (ℓ ⁻¹' J) := by
    rw [integral_comp_eq_sum_measureReal_preimage_singleton hℓ.aemeasurable
        (fun i ↦ a i + if i ∈ J then c else 0),
      integral_comp_eq_sum_measureReal_preimage_singleton hℓ.aemeasurable a,
      ← sum_measureReal_preimage_singleton J fun i _ ↦ hfib i]
    simp only [smul_eq_mul, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_mul, mul_comm c]
  have hlog : log (∑ i, exp (a i + if i ∈ J then c else 0)) ≤ log (2 * K) :=
    log_le_log (Finset.sum_pos (fun i _ ↦ exp_pos _)
      ⟨ℓ (nonempty_of_isProbabilityMeasure ν).some, Finset.mem_univ _⟩)
      (sum_exp_add_ite_le hℓ ha J hJ)
  rw [hint, hc] at h
  nlinarith [h.trans hlog]

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Membership in the Bowen ball `B_n(z, ρ)`. -/
private theorem mem_ball_dynEntourage_dist_lt {T : X → X} {n : ℕ} {ρ : ℝ} {z w : X} :
    w ∈ (dynEntourage T {p : X × X | dist p.1 p.2 < ρ} n).ball z ↔
      ∀ k < n, dist (T^[k] z) (T^[k] w) < ρ := by
  simp only [SetRel.mem_ball, mem_dynEntourage, mem_ofPred_eq]
  exact forall₂_congr fun k _ ↦ by rw [dist_comm]

/-- **Bowen's estimate along an adapted partition.** Let `T` be an expansive homeomorphism with
constant `δ`, `ν` an invariant probability, and `μ` a probability satisfying the lower Gibbs bound
at scale `r` with constant `K_G`, for a potential with the Bowen property at scale `2 r` with
constant `K_B`, where `4 r ≤ δ`. For a label `ℓ` whose fibers lie between the Bowen balls
`B_n(x i, r)` and `B_n(x i, 2 r)` and a union `C` of fibers of positive `μ`-mass,
`n (h_ν(T) + ∫ φ dν) ≤ n P + K_B + log (2 K_G) + ν(C) log μ(C)`. -/
private theorem natCast_mul_measureEntropy_add_integral_le {T : Equiv.Perm X} {δ : ℝ}
    (h : IsExpansive T δ) (hT : Continuous T) (φ : C(X, ℝ)) {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hνT : MeasurePreserving T ν ν)
    {r K_B K_G : ℝ} (hrδ : 4 * r ≤ δ) (hK_G : 0 < K_G)
    (hB : ∀ (n : ℕ) ⦃x y : X⦄, (∀ j < n, dist (T^[j] x) (T^[j] y) ≤ 2 * r) →
      |birkhoffSum T φ n x - birkhoffSum T φ n y| ≤ K_B)
    (hG : ∀ x, ∀ n : ℕ, 1 ≤ n →
      K_G⁻¹ * exp (-(n * (topologicalPressure T φ).toReal) + birkhoffSum T φ n x) ≤
        μ.real ((dynEntourage T {p | dist p.1 p.2 < r} n).ball x))
    {n : ℕ} (hn : 1 ≤ n) {N : ℕ} {x : Fin N → X} {ℓ : X → Fin N} (hℓ : Measurable ℓ)
    (hsub : ∀ i, (dynEntourage T {p | dist p.1 p.2 < r} n).ball (x i) ⊆ ℓ ⁻¹' {i})
    (hmem : ∀ y, y ∈ (dynEntourage T {p | dist p.1 p.2 < 2 * r} n).ball (x (ℓ y)))
    (J : Finset (Fin N)) (hJ : 0 < μ.real (ℓ ⁻¹' J)) :
    n * ((measureEntropy ν T).toReal + ∫ y, φ y ∂ν) ≤
      n * (topologicalPressure T φ).toReal + K_B + log (2 * K_G) +
        ν.real (ℓ ⁻¹' J) * log (μ.real (ℓ ⁻¹' J)) := by
  set P := (topologicalPressure T φ).toReal
  let e : X ≃ᵐ X := (hT.homeoOfEquivCompactToT2 (f := T)).toMeasurableEquiv
  have he : ⇑e = ⇑T := rfl
  -- Entropy: the fibers of `ℓ` stay `4 r`-close for `n` steps, so `n h_ν(T) ≤ H_ν(ℓ)`.
  have hH : n * measureEntropy ν T ≤ countablePartitionEntropy ν ℓ :=
    h.natCast_mul_measureEntropy_le_countablePartitionEntropy (e := e) hνT hℓ
      fun y z hyz k hk ↦ by
        rw [he]
        have hy := mem_ball_dynEntourage_dist_lt.1 (hmem y) k hk
        have hz := mem_ball_dynEntourage_dist_lt.1 (hmem z) k hk
        rw [hyz] at hy
        linarith [dist_triangle_left (T^[k] y) (T^[k] z) (T^[k] (x (ℓ z)))]
  have hHr : n * (measureEntropy ν T).toReal ≤ labelEntropy ν ℓ := by
    have := ENNReal.toReal_mono (countablePartitionEntropy_ne_top ν ℓ) hH
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, toReal_countablePartitionEntropy] at this
  -- Birkhoff sums: on the fiber of `i` they are at most `S_n φ (x i) + K_B`.
  set a : Fin N → ℝ := fun i ↦ birkhoffSum T φ n (x i) - n * P
  have hφi : Integrable φ ν := φ.integrable ν
  have haint : Integrable (fun y ↦ a (ℓ y)) ν :=
    Integrable.of_bound ((measurable_of_finite a).comp hℓ).aestronglyMeasurable
      (∑ i, ‖a i‖) (Filter.Eventually.of_forall fun y ↦
        Finset.single_le_sum (f := fun i ↦ ‖a i‖) (fun i _ ↦ norm_nonneg _) (Finset.mem_univ _))
  have hS : ∫ y, birkhoffSum T φ n y ∂ν ≤ ∫ y, a (ℓ y) ∂ν + n * P + K_B := by
    have hconst : ∫ y, (a (ℓ y) + n * P + K_B) ∂ν = ∫ y, a (ℓ y) ∂ν + n * P + K_B := by
      have h₁ : ∫ y, (a (ℓ y) + n * P + K_B) ∂ν = ∫ y, (a (ℓ y) + n * P) ∂ν + ∫ _, K_B ∂ν :=
        integral_add (haint.add (integrable_const _)) (integrable_const _)
      have h₂ : ∫ y, (a (ℓ y) + n * P) ∂ν = ∫ y, a (ℓ y) ∂ν + ∫ _, (n * P : ℝ) ∂ν :=
        integral_add haint (integrable_const _)
      rw [h₁, h₂]
      simp
    rw [← hconst]
    refine integral_mono (integrable_birkhoffSum hνT hφi)
      ((haint.add (integrable_const _)).add (integrable_const _)) fun y ↦ ?_
    have := hB n fun j hj ↦ (mem_ball_dynEntourage_dist_lt.1 (hmem y) j hj).le
    simp only [a]
    linarith [neg_abs_le (birkhoffSum T φ n (x (ℓ y)) - birkhoffSum T φ n y)]
  rw [hνT.integral_birkhoffSum hφi, nsmul_eq_mul] at hS
  -- Weights: the lower Gibbs bound gives `exp (a i) ≤ K_G μ(ℓ⁻¹{i})`.
  have ha (i : Fin N) : exp (a i) ≤ K_G * μ.real (ℓ ⁻¹' {i}) := by
    have := hG (x i) n hn
    rw [inv_mul_le_iff₀ hK_G] at this
    refine (le_of_eq_of_le (by simp only [a]; ring_nf) this).trans ?_
    exact mul_le_mul_of_nonneg_left (measureReal_mono (hsub i)) hK_G.le
  have hcount := labelEntropy_add_integral_le_log_add_mul_log (ν := ν) hℓ ha J hJ
  nlinarith

omit [MeasurableSpace X] [BorelSpace X] in
/-- **Unions of fibers inside an open set.** For an expansive homeomorphism with constant `δ`, a
compact set `K` inside an open set `U` and `4 r ≤ δ`, there is `m` such that for every label `ℓ`
whose fibers lie in Bowen balls `B_(2m+1)(x i, 2 r)`, a point sharing its label with a point of
`T^[m] ⁻¹' K` lies in `T^[m] ⁻¹' U`. Two such points stay `δ`-close at the times `-m, …, m` around
the time `m`, which by expansivity forces closeness at the time `m`. -/
private theorem exists_iterate_mem_of_label_eq {T : Equiv.Perm X} {δ : ℝ} (h : IsExpansive T δ)
    (hT : Continuous T) (hT' : Continuous T.symm) {K U : Set X} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {r : ℝ} (hrδ : 4 * r ≤ δ) :
    ∃ m : ℕ, ∀ {N : ℕ} {x : Fin N → X} {ℓ : X → Fin N},
      (∀ y, y ∈ (dynEntourage T {p | dist p.1 p.2 < 2 * r} (2 * m + 1)).ball (x (ℓ y))) →
        ∀ y z, ℓ y = ℓ z → T^[m] z ∈ K → T^[m] y ∈ U := by
  obtain ⟨ρ, hρ, hρU⟩ := hK.exists_thickening_subset_open hU hKU
  obtain ⟨m, hm⟩ := h.exists_window hT hT' hρ
  refine ⟨m, fun {N x ℓ} hmem y z hyz hz ↦
    hρU (Metric.mem_thickening_iff.2 ⟨_, hz, hm _ _ fun j hj ↦ ?_⟩)⟩
  obtain ⟨hj₁, hj₂⟩ := abs_le.1 hj
  have hit (w : X) : (T ^ j) (T^[m] w) = T^[(j + m).toNat] w := by
    rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add,
      ← Equiv.Perm.coe_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  have hk : (j + m).toNat < 2 * m + 1 := by omega
  have hy := mem_ball_dynEntourage_dist_lt.1 (hmem y) _ hk
  have hz' := mem_ball_dynEntourage_dist_lt.1 (hmem z) _ hk
  rw [hit, hit]
  rw [hyz] at hy
  linarith [dist_triangle_left (T^[(j + m).toNat] y) (T^[(j + m).toNat] z)
    (T^[(j + m).toNat] (x (ℓ z)))]

/-- **Separating singular measures.** If `ν ⟂ μ` are probabilities and `ε > 0`, there are a
compact `K` with `ν(K) ≥ 1/2` and an open `U ⊇ K` with `μ(U) ≤ ε`. -/
private theorem exists_isCompact_subset_isOpen_of_mutuallySingular {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hνμ : ν ⟂ₘ μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K U : Set X, IsCompact K ∧ IsOpen U ∧ K ⊆ U ∧ 2⁻¹ ≤ ν.real K ∧ μ.real U ≤ ε := by
  obtain ⟨s, hs, hνs, hμs⟩ := hνμ
  obtain ⟨K, hKs, hKc, hνK⟩ := hs.compl.exists_isCompact_lt_add (μ := ν) (measure_ne_top _ _)
    (ε := 2⁻¹) (by norm_num)
  have hνK' : 2⁻¹ ≤ ν.real K := by
    rw [prob_compl_eq_one_sub hs, hνs, tsub_zero] at hνK
    have := ENNReal.toReal_mono (by finiteness) (le_of_lt hνK)
    rw [ENNReal.toReal_add (measure_ne_top _ _) (by norm_num), ENNReal.toReal_one,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat] at this
    rw [measureReal_def]
    linarith
  obtain ⟨U, hKU, hUo, hμU⟩ := K.exists_isOpen_lt_of_lt (μ := μ) (ENNReal.ofReal ε) (by
    rw [measure_mono_null hKs hμs]
    exact ENNReal.ofReal_pos.2 hε)
  exact ⟨K, U, hKc, hUo, hKU, hνK', ENNReal.toReal_le_of_le_ofReal hε.le hμU.le⟩

/-- **Bowen's inequality for singular measures.** Let `T` be an expansive homeomorphism of a
compact metric space, given as a continuous permutation, and `μ` an invariant Gibbs probability
for a continuous potential `φ`. Every invariant probability `ν` singular to `μ` has free energy
`h_ν(T) + ∫ φ dν` strictly below the topological pressure of `φ`. In particular `ν` is not an
equilibrium state of `φ`. -/
theorem IsGibbsMeasure.measureEntropy_add_integral_lt_of_mutuallySingular {T : Equiv.Perm X}
    {φ : C(X, ℝ)} {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsGibbsMeasure T φ μ) {δ : ℝ} (h : IsExpansive T δ) (hδ : 0 < δ) (hT : Continuous T)
    (hμT : MeasurePreserving T μ μ) (hνT : MeasurePreserving T ν ν) (hνμ : ν ⟂ₘ μ) :
    (measureEntropy ν T : EReal) + ∫ x, φ x ∂ν < topologicalPressure T φ := by
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure ν
  have hT' : Continuous T.symm := hT.continuous_symm_of_equiv_compact_to_t2
  have hfin := h.coverEntropy_lt_top hT hT' hδ
  rw [← EReal.coe_ennreal_toReal (measureEntropy_ne_top_of_coverEntropy_lt_top hνT hfin),
    ← coe_toReal_topologicalPressure hfin φ, ← EReal.coe_add, EReal.coe_lt_coe_iff]
  refine lt_of_not_ge fun hle ↦ ?_
  -- The constants: the Bowen property at scale `2 r`, and the lower Gibbs bound at scale `r`.
  obtain ⟨εB, hεB, KB, hKB, hB⟩ := hasBowenProperty_iff.1 hμ.hasBowenProperty
  set r := min (δ / 4) (εB / 2)
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  have hrδ : 4 * r ≤ δ := by linarith [min_le_left (δ / 4) (εB / 2)]
  have hrB : 2 * r ≤ εB := by linarith [min_le_right (δ / 4) (εB / 2)]
  obtain ⟨KG, hKG, hG⟩ := hμ.exists_inv_mul_exp_le_measureReal_dynEntourage_ball hr
  set L := KB + log (2 * KG)
  have hL : 0 < L := by have := log_pos (by linarith : (1 : ℝ) < 2 * KG); linarith
  -- A compact `K` with `ν(K) ≥ 1/2` inside an open `U` with `μ(U) ≤ exp (-2 (L + 1))`.
  obtain ⟨K, U, hKc, hUo, hKU, hνK', hμU⟩ :=
    exists_isCompact_subset_isOpen_of_mutuallySingular hνμ (exp_pos (-(2 * (L + 1))))
  obtain ⟨m, hm⟩ := exists_iterate_mem_of_label_eq h hT hT' hKc hUo hKU hrδ
  -- The union `C` of the fibers meeting `T^[m] ⁻¹' K` of an adapted label of length `2 m + 1`.
  obtain ⟨N, x, ℓ, hℓ, hsub, hmem⟩ := exists_measurable_label_ball_dynEntourage hT hr (2 * m + 1)
  classical
  set J : Finset (Fin N) := Finset.univ.filter fun i ↦ ∃ z, T^[m] z ∈ K ∧ ℓ z = i
  have hKC : T^[m] ⁻¹' K ⊆ ℓ ⁻¹' J := fun z hz ↦ by simpa [J] using ⟨z, hz, rfl⟩
  have hCU : ℓ ⁻¹' J ⊆ T^[m] ⁻¹' U := fun y hy ↦ by
    obtain ⟨z, hz, hzy⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 (mem_preimage.1 hy))).2
    exact hm hmem y z hzy.symm hz
  have hνC : 2⁻¹ ≤ ν.real (ℓ ⁻¹' J) := by
    refine hνK'.trans ?_
    rw [← (hνT.iterate m).measureReal_preimage hKc.measurableSet.nullMeasurableSet]
    exact measureReal_mono hKC
  have hμC : μ.real (ℓ ⁻¹' J) ≤ exp (-(2 * (L + 1))) := by
    refine (measureReal_mono hCU).trans ?_
    rwa [(hμT.iterate m).measureReal_preimage hUo.measurableSet.nullMeasurableSet]
  have hμC₀ : 0 < μ.real (ℓ ⁻¹' J) := by
    obtain ⟨y, hy⟩ : (T^[m] ⁻¹' K).Nonempty := nonempty_of_measure_ne_zero fun h0 ↦ by
      have : ν.real (T^[m] ⁻¹' K) = 0 := by rw [measureReal_def, h0, ENNReal.toReal_zero]
      linarith [hνK'.trans (le_of_eq_of_le (((hνT.iterate m).measureReal_preimage
        hKc.measurableSet.nullMeasurableSet).symm) (le_of_eq this))]
    have hsubC : (dynEntourage T {p | dist p.1 p.2 < r} (2 * m + 1)).ball (x (ℓ y)) ⊆
        ℓ ⁻¹' J := (hsub _).trans (preimage_mono (singleton_subset_iff.2 (hKC hy)))
    exact ((mul_pos (inv_pos.2 (by linarith)) (exp_pos _)).trans_le
      (hG _ _ (by omega))).trans_le (measureReal_mono hsubC)
  have key := natCast_mul_measureEntropy_add_integral_le h hT φ hνT hrδ (by linarith)
    (fun n x y hxy ↦ hB n fun j hj ↦ (hxy j hj).trans hrB) hG (by omega) hℓ hsub hmem J hμC₀
  have hlog : log (μ.real (ℓ ⁻¹' J)) ≤ -(2 * (L + 1)) := by simpa using log_le_log hμC₀ hμC
  have hn : (0 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hle hn]

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
/-- The normalization of a nonzero finite measure `ν` is `(ν univ)⁻¹ • ν`. -/
private theorem toMeasure_normalize_mk [Nonempty X] (ν : Measure X) [IsFiniteMeasure ν]
    (hν : ν ≠ 0) :
    (FiniteMeasure.normalize (⟨ν, inferInstance⟩ : FiniteMeasure X) : Measure X) =
      (ν univ)⁻¹ • ν := by
  set νf : FiniteMeasure X := ⟨ν, inferInstance⟩
  have h0 : νf ≠ 0 := fun h0 ↦ hν (congrArg FiniteMeasure.toMeasure h0)
  have hm := (FiniteMeasure.mass_ne_zero_iff νf).2 h0
  ext s
  rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero νf h0, smul_apply, smul_apply,
    ENNReal.smul_def, smul_eq_mul, smul_eq_mul, ENNReal.coe_inv hm, FiniteMeasure.ennreal_mass]
  rfl

/-- The normalization of a nonzero invariant summand of an equilibrium state is an equilibrium
state, since the equilibrium states form a face of the invariant probabilities. -/
private theorem isEquilibriumState_normalize_of_eq_add [Nonempty X] {T : X → X}
    (hT : Continuous T) {φ : C(X, ℝ)} (hfin : coverEntropy T univ < ⊤)
    {ν : ProbabilityMeasure X} (hν : IsEquilibriumState T φ ν) {ν₁ ν₂ : Measure X}
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] (h₁T : MeasurePreserving T ν₁ ν₁)
    (h₂T : MeasurePreserving T ν₂ ν₂) (hdec : (ν : Measure X) = ν₁ + ν₂) (h₁ : ν₁ ≠ 0) :
    IsEquilibriumState T φ (FiniteMeasure.normalize (⟨ν₁, inferInstance⟩ : FiniteMeasure X)) := by
  set ρ := FiniteMeasure.normalize (⟨ν₁, inferInstance⟩ : FiniteMeasure X)
  have hρT : ρ ∈ invariantProbabilities T := mem_invariantProbabilities.2 <| by
    rw [toMeasure_normalize_mk _ h₁]; exact h₁T.smul_measure _
  have hcν : ν₁ univ + ν₂ univ = 1 := by rw [← add_apply, ← hdec, measure_univ]
  rcases eq_or_ne ν₂ 0 with h₂ | h₂
  · -- No second summand: `ρ = ν`.
    have hρν : ρ = ν := by
      rw [Measure.measure_univ_eq_zero.2 h₂, add_zero] at hcν
      refine ProbabilityMeasure.toMeasure_injective ?_
      rw [toMeasure_normalize_mk _ h₁, hcν, inv_one, one_smul, hdec, h₂, add_zero]
    exact hρν ▸ hν
  · -- Otherwise `ν` is a proper mixture of `ρ` and the normalized second summand.
    have h₂0 : ν₂ univ ≠ 0 := Measure.measure_univ_ne_zero.2 h₂
    have h₁0 : ν₁ univ ≠ 0 := Measure.measure_univ_ne_zero.2 h₁
    set ρ₂ := FiniteMeasure.normalize (⟨ν₂, inferInstance⟩ : FiniteMeasure X)
    have hρ₂T : ρ₂ ∈ invariantProbabilities T := mem_invariantProbabilities.2 <| by
      rw [toMeasure_normalize_mk _ h₂]; exact h₂T.smul_measure _
    have hmix : ν₁ univ • (ρ : Measure X) + ν₂ univ • (ρ₂ : Measure X) = ν := by
      rw [toMeasure_normalize_mk _ h₁, toMeasure_normalize_mk _ h₂, smul_smul, smul_smul,
        ENNReal.mul_inv_cancel h₁0 (measure_ne_top _ _),
        ENNReal.mul_inv_cancel h₂0 (measure_ne_top _ _), one_smul, one_smul, hdec]
    obtain ⟨ρ', hρ', hρ'ρ⟩ :=
      (isExtreme_setOf_isEquilibriumState hT φ hfin).left_mem_of_mem_openSegment
        (mem_image_of_mem _ hρT) (mem_image_of_mem _ hρ₂T) (mem_image_of_mem _ hν)
        ⟨_, _, pos_iff_ne_zero.2 h₁0, pos_iff_ne_zero.2 h₂0, hcν, hmix⟩
    exact ProbabilityMeasure.toMeasure_injective hρ'ρ ▸ hρ'

/-- **Equilibrium states are absolutely continuous with respect to a Gibbs measure.** Let `T` be an
expansive homeomorphism of a compact metric space, given as a continuous permutation, and `μ` an
invariant Gibbs probability for a continuous potential `φ`. Every equilibrium state of `φ` is
absolutely continuous with respect to `μ`. -/
theorem IsGibbsMeasure.absolutelyContinuous_of_isEquilibriumState {T : Equiv.Perm X}
    {φ : C(X, ℝ)} {μ : Measure X} [IsProbabilityMeasure μ] (hμ : IsGibbsMeasure T φ μ) {δ : ℝ}
    (h : IsExpansive T δ) (hδ : 0 < δ) (hT : Continuous T) (hμT : MeasurePreserving T μ μ)
    {ν : ProbabilityMeasure X} (hν : IsEquilibriumState T φ ν) : (ν : Measure X) ≪ μ := by
  have hνT := mem_invariantProbabilities.1 hν.mem_invariantProbabilities
  set νs := (ν : Measure X).singularPart μ
  have hdec : (ν : Measure X) = νs + μ.withDensity ((ν : Measure X).rnDeriv μ) :=
    Measure.haveLebesgueDecomposition_add _ _
  -- It suffices that the singular part `νs` vanishes.
  refine (eq_or_ne νs 0).elim (fun hs0 ↦ by
    rw [hdec, hs0, zero_add]
    exact withDensity_absolutelyContinuous _ _) fun hs0 ↦ ?_
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure (ν : Measure X)
  have hT' : Continuous T.symm := hT.continuous_symm_of_equiv_compact_to_t2
  -- The normalized singular part `ρ` is an equilibrium state singular to `μ`.
  have hρ := isEquilibriumState_normalize_of_eq_add hT (h.coverEntropy_lt_top hT hT' hδ) hν
    (hνT.singularPart hμT) (hνT.withDensity_rnDeriv hμT) hdec hs0
  have hsing : (FiniteMeasure.normalize (⟨νs, inferInstance⟩ : FiniteMeasure X) : Measure X) ⟂ₘ
      μ := by
    rw [toMeasure_normalize_mk _ hs0]
    exact (Measure.mutuallySingular_singularPart _ _).smul _
  exact ((hμ.measureEntropy_add_integral_lt_of_mutuallySingular h hδ hT hμT
    (mem_invariantProbabilities.1 hρ.mem_invariantProbabilities) hsing).ne
      hρ.pressure_eq.symm).elim

/-- **A Gibbs measure is the only equilibrium state.** Let `T` be an expansive homeomorphism of a
compact metric space, given as a continuous permutation, and `μ` an ergodic invariant Gibbs
probability for a continuous potential `φ`. Then the equilibrium states of `φ` are exactly `μ`. -/
theorem IsGibbsMeasure.isEquilibriumState_iff_eq {T : Equiv.Perm X} {φ : C(X, ℝ)}
    {μ : ProbabilityMeasure X} (hμ : IsGibbsMeasure T φ μ) {δ : ℝ} (h : IsExpansive T δ)
    (hδ : 0 < δ) (hT : Continuous T) (hμe : Ergodic T (μ : Measure X))
    {ν : ProbabilityMeasure X} : IsEquilibriumState T φ ν ↔ ν = μ := by
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure (μ : Measure X)
  -- An equilibrium state is absolutely continuous with respect to the ergodic `μ`, hence `μ`.
  have heq {ν : ProbabilityMeasure X} (hν : IsEquilibriumState T φ ν) : ν = μ :=
    ProbabilityMeasure.toMeasure_injective (hμe.eq_of_absolutelyContinuous
      (mem_invariantProbabilities.1 hν.mem_invariantProbabilities)
      (hμ.absolutelyContinuous_of_isEquilibriumState h hδ hT hμe.toMeasurePreserving hν))
  refine ⟨heq, fun hνμ ↦ ?_⟩
  obtain ⟨η, hη⟩ := h.exists_isEquilibriumState hδ hT φ
  rw [hνμ, ← heq hη]
  exact hη

/-- **Uniqueness of the equilibrium state.** For an expansive homeomorphism of a compact metric
space, given as a continuous permutation, a continuous potential with an ergodic invariant Gibbs
probability has exactly one equilibrium state. -/
theorem IsGibbsMeasure.existsUnique_isEquilibriumState {T : Equiv.Perm X} {φ : C(X, ℝ)}
    {μ : ProbabilityMeasure X} (hμ : IsGibbsMeasure T φ μ) {δ : ℝ} (h : IsExpansive T δ)
    (hδ : 0 < δ) (hT : Continuous T) (hμe : Ergodic T (μ : Measure X)) :
    ∃! ν, IsEquilibriumState T φ ν :=
  ⟨μ, (hμ.isEquilibriumState_iff_eq h hδ hT hμe).2 rfl,
    fun _ hν ↦ (hμ.isEquilibriumState_iff_eq h hδ hT hμe).1 hν⟩

end TauCeti
