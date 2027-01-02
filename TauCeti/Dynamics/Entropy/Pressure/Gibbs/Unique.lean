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
import TauCeti.Dynamics.BirkhoffSum.Integrable
import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Convex
import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Expansive
import TauCeti.Dynamics.Entropy.Pressure.Perturbation
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Expansive
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Goodwyn
import TauCeti.Dynamics.Expansive.Entropy
import TauCeti.Dynamics.Expansive.FiniteWindow
import TauCeti.Dynamics.TopologicalEntropy.AdaptedLabel
import TauCeti.Dynamics.TopologicalEntropy.DynamicalDistance
import TauCeti.InformationTheory.LabelEntropy.Weighted
import TauCeti.InformationTheory.PartitionEntropy.Finite
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Equilibrium states are absolutely continuous with respect to a Gibbs measure

Let `T` be an expansive homeomorphism, or a positively expansive continuous map, of a compact metric
space, and `μ` an invariant Gibbs probability for a continuous potential `φ`. Bowen's argument shows
that the free energy `h_ν(T) + ∫ φ dν` of every invariant probability `ν` singular to `μ` is
strictly less than the pressure `P(φ)`
(`TauCeti.IsGibbsMeasure.measureEntropy_add_integral_lt_topologicalPressure_of_mutuallySingular`).

The proof compares `ν` with `μ` along a partition adapted to Bowen balls of length `n`
(`TauCeti.exists_measurable_label_ball_dynEntourage`). By expansivity the entropy of such a
partition is at least `n h_ν(T)`, the Bowen property bounds the Birkhoff sums on each atom, and the
lower Gibbs bound bounds the weights `exp (S_n φ (x) - n P)` of the atoms by their `μ`-masses. A set
of full `ν`-mass and zero `μ`-mass is approximated by a union `C` of atoms, and the weighted
counting estimate (`TauCeti.labelEntropy_add_integral_le_log_add_mul_log`) gives
`n (h_ν(T) + ∫ φ dν - P) ≤ L + ν(C) log μ(C)` for a constant `L`. Since `ν(C)` stays away from `0`
while `μ(C)` can be made arbitrarily small, the free energy is below `P`. This step holds on a
compact pseudometric space as soon as such unions of atoms exist
(`TauCeti.measureEntropy_add_integral_lt_topologicalPressure_of_forall_exists_label`), which also
covers time-one maps of expansive flows.

Consequently every equilibrium state is absolutely continuous with respect to `μ`
(`TauCeti.IsGibbsMeasure.absolutelyContinuous_of_isEquilibriumState`): its singular part would be
an equilibrium state singular to `μ`. If `μ` is moreover ergodic, it is the unique equilibrium
state (`TauCeti.IsGibbsMeasure.isEquilibriumState_iff_eq`,
`TauCeti.IsGibbsMeasure.existsUnique_isEquilibriumState`).

The statements for positively expansive maps, such as one-sided subshifts, are in the namespace
`TauCeti.IsPositivelyExpansive`, for example
`TauCeti.IsPositivelyExpansive.isEquilibriumState_iff_eq`. The two cases share the proof: it uses
expansiveness only through finiteness of the topological entropy, the closeness of points away from
the ends of an orbit segment along which they stay `δ`-close, and the entropy bound for labels that
are small for `n` steps.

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

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Bowen's estimate along an adapted partition.** Let `ν` be an invariant probability, and `μ` a
probability satisfying the lower Gibbs bound at scale `r` with constant `K_G`, for a potential with
the Bowen property at scale `2 r` with constant `K_B`. For a label `ℓ` with `n h_ν(T) ≤ H_ν(ℓ)`
whose fibers lie between the Bowen balls `B_n(x i, r)` and `B_n(x i, 2 r)` and a union `C` of
fibers, `n (h_ν(T) + ∫ φ dν) ≤ n P + K_B + log (2 K_G) + ν(C) log μ(C)`. -/
private theorem natCast_mul_measureEntropy_add_integral_le {T : X → X} (φ : C(X, ℝ))
    {ν μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hνT : MeasurePreserving T ν ν) {r K_B K_G : ℝ} (hK_G : 0 < K_G)
    (hB : ∀ (n : ℕ) ⦃x y : X⦄, (∀ j < n, dist (T^[j] x) (T^[j] y) ≤ 2 * r) →
      |birkhoffSum T φ n x - birkhoffSum T φ n y| ≤ K_B)
    (hG : ∀ x, ∀ n : ℕ, 1 ≤ n →
      K_G⁻¹ * exp (-(n * (topologicalPressure T φ).toReal) + birkhoffSum T φ n x) ≤
        μ.real ((dynEntourage T {p | dist p.1 p.2 < r} n).ball x))
    {n : ℕ} (hn : 1 ≤ n) {N : ℕ} {x : Fin N → X} {ℓ : X → Fin N} (hℓ : Measurable ℓ)
    (hH : n * measureEntropy ν T ≤ countablePartitionEntropy ν ℓ)
    (hsub : ∀ i, (dynEntourage T {p | dist p.1 p.2 < r} n).ball (x i) ⊆ ℓ ⁻¹' {i})
    (hmem : ∀ y, y ∈ (dynEntourage T {p | dist p.1 p.2 < 2 * r} n).ball (x (ℓ y)))
    (J : Finset (Fin N)) :
    n * ((measureEntropy ν T).toReal + ∫ y, φ y ∂ν) ≤
      n * (topologicalPressure T φ).toReal + K_B + log (2 * K_G) +
        ν.real (ℓ ⁻¹' J) * log (μ.real (ℓ ⁻¹' J)) := by
  set P := (topologicalPressure T φ).toReal
  simp only [ball_dynEntourage_eq_setOf_forall_dist_lt, mem_ofPred_eq] at hmem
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
    have := hB n fun j hj ↦ (hmem y j hj).le
    simp only [a]
    linarith [neg_abs_le (birkhoffSum T φ n (x (ℓ y)) - birkhoffSum T φ n y)]
  rw [hνT.integral_birkhoffSum hφi, nsmul_eq_mul] at hS
  -- Weights: the lower Gibbs bound gives `exp (a i) ≤ K_G μ(ℓ⁻¹{i})`.
  have ha (i : Fin N) : exp (a i) ≤ K_G * μ.real (ℓ ⁻¹' {i}) := by
    have := hG (x i) n hn
    rw [inv_mul_le_iff₀ hK_G] at this
    refine (le_of_eq_of_le (by simp only [a]; congr 1; ring) this).trans ?_
    exact mul_le_mul_of_nonneg_left (measureReal_mono (hsub i)) hK_G.le
  have hcount := labelEntropy_add_integral_le_log_add_mul_log (ν := ν) hℓ ha J
  linarith [hHr, hS, hcount]

/-- **Bowen's inequality from adapted labels.** Let `ν` be an invariant probability of a map `T`
of finite topological entropy, and `μ` a probability satisfying the lower Gibbs bound at scale `r`
with constant `K_G`, for a potential `φ` with the Bowen property at scale `2 r` with constant `K_B`.
Suppose that for every `c > 0` there is a time `n ≥ 1` and a label `ℓ` with `n h_ν(T) ≤ H_ν(ℓ)`,
whose fibers lie between the Bowen balls `B_n(x i, r)` and `B_n(x i, 2 r)`, with a union of fibers
of `ν`-mass at least `1 / 2` and `μ`-mass at most `c`. Then the free energy `h_ν(T) + ∫ φ dν` is
strictly below the topological pressure of `φ`.

The labels exist when `ν` is singular to `μ` and `T` is expansive, and also for the time-one map of
an expansive flow when `μ` and `ν` are invariant under the flow. -/
theorem measureEntropy_add_integral_lt_topologicalPressure_of_forall_exists_label {T : X → X}
    (φ : C(X, ℝ)) {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hνT : MeasurePreserving T ν ν) (hfin : coverEntropy T univ < ⊤) {r K_B K_G : ℝ}
    (hK_G : 0 < K_G)
    (hB : ∀ (n : ℕ) ⦃x y : X⦄, (∀ j < n, dist (T^[j] x) (T^[j] y) ≤ 2 * r) →
      |birkhoffSum T φ n x - birkhoffSum T φ n y| ≤ K_B)
    (hG : ∀ x, ∀ n : ℕ, 1 ≤ n →
      K_G⁻¹ * exp (-(n * (topologicalPressure T φ).toReal) + birkhoffSum T φ n x) ≤
        μ.real ((dynEntourage T {p | dist p.1 p.2 < r} n).ball x))
    (hsep : ∀ c > 0, ∃ n : ℕ, 1 ≤ n ∧ ∃ (N : ℕ) (x : Fin N → X) (ℓ : X → Fin N), Measurable ℓ ∧
      n * measureEntropy ν T ≤ countablePartitionEntropy ν ℓ ∧
      (∀ i, (dynEntourage T {p | dist p.1 p.2 < r} n).ball (x i) ⊆ ℓ ⁻¹' {i}) ∧
      (∀ y, y ∈ (dynEntourage T {p | dist p.1 p.2 < 2 * r} n).ball (x (ℓ y))) ∧
      ∃ J : Finset (Fin N), 2⁻¹ ≤ ν.real (ℓ ⁻¹' J) ∧ μ.real (ℓ ⁻¹' J) ≤ c) :
    (measureEntropy ν T : EReal) + ∫ x, φ x ∂ν < topologicalPressure T φ := by
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure ν
  rw [← EReal.coe_ennreal_toReal (measureEntropy_ne_top_of_coverEntropy_lt_top hνT hfin),
    ← coe_toReal_topologicalPressure hfin φ, ← EReal.coe_add, EReal.coe_lt_coe_iff]
  refine lt_of_not_ge fun hle ↦ ?_
  set L := K_B + log (2 * K_G)
  obtain ⟨n, hn, N, x, ℓ, hℓ, hH, hsub, hmem, J, hνC, hμC⟩ :=
    hsep (exp (-(2 * (|L| + 1)))) (exp_pos _)
  -- The union `C` of fibers is nonempty, and contains a Bowen ball, so it has positive `μ`-mass.
  have hμC₀ : 0 < μ.real (ℓ ⁻¹' J) := by
    obtain ⟨y, hy⟩ : (ℓ ⁻¹' J).Nonempty := nonempty_of_measure_ne_zero fun h0 ↦ by
      rw [measureReal_def, h0, ENNReal.toReal_zero] at hνC
      norm_num at hνC
    exact ((mul_pos (inv_pos.2 hK_G) (exp_pos _)).trans_le (hG _ _ hn)).trans_le
      (measureReal_mono ((hsub _).trans (preimage_mono (singleton_subset_iff.2 hy))))
  have key := natCast_mul_measureEntropy_add_integral_le φ hνT hK_G hB hG hn hℓ hH hsub hmem J
  have hlog : log (μ.real (ℓ ⁻¹' J)) ≤ -(2 * (|L| + 1)) := by
    simpa using log_le_log hμC₀ hμC
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_le_mul_of_nonneg_left hle hn', le_abs_self L, abs_nonneg L]

end PseudoMetric

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Bowen's inequality for singular measures**, from the consequences of expansiveness that the
proof uses: finite topological entropy (`hfin`), closeness away from the ends of orbit segments
(`hw`) and the entropy bound for labels that are small for `n` steps (`hent`). -/
private theorem measureEntropy_add_integral_lt_of_mutuallySingular_aux {T : X → X} {φ : C(X, ℝ)}
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : IsGibbsMeasure T φ μ)
    {δ : ℝ} (hδ : 0 < δ) (hT : Continuous T) (hfin : coverEntropy T univ < ⊤)
    (hw : ∀ ε > 0, ∃ m : ℕ, ∀ (n : ℕ) (x y : X), (∀ i < n, dist (T^[i] x) (T^[i] y) ≤ δ) →
      ∀ i, m ≤ i → i + m < n → dist (T^[i] x) (T^[i] y) < ε)
    (hent : ∀ (n N : ℕ) (ℓ : X → Fin N), Measurable ℓ →
      (∀ y z, ℓ y = ℓ z → ∀ k < n, dist (T^[k] y) (T^[k] z) ≤ δ) →
      n * measureEntropy ν T ≤ countablePartitionEntropy ν ℓ)
    (hμT : MeasurePreserving T μ μ) (hνT : MeasurePreserving T ν ν) (hνμ : ν ⟂ₘ μ) :
    (measureEntropy ν T : EReal) + ∫ x, φ x ∂ν < topologicalPressure T φ := by
  -- The constants: the Bowen property at scale `2 r`, and the lower Gibbs bound at scale `r`.
  obtain ⟨εB, hεB, KB, -, hB⟩ := hasBowenProperty_iff.1 hμ.hasBowenProperty
  set r := min (δ / 4) (εB / 2)
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  have hrδ : 4 * r ≤ δ := by linarith [min_le_left (δ / 4) (εB / 2)]
  have hrB : 2 * r ≤ εB := by linarith [min_le_right (δ / 4) (εB / 2)]
  obtain ⟨KG, hKG, hG⟩ := hμ.exists_inv_mul_exp_le_measureReal_dynEntourage_ball hr
  refine measureEntropy_add_integral_lt_topologicalPressure_of_forall_exists_label φ hνT hfin
    (by linarith) (fun n x y hxy ↦ hB n fun j hj ↦ (hxy j hj).trans hrB) hG fun c hc ↦ ?_
  -- A compact `K` with `ν(K) > 1/2` inside an open `U` with `μ(U) < c`.
  obtain ⟨K, U, hKc, hUo, hKU, hνK, hμU⟩ := hνμ.exists_isCompact_subset_isOpen
    (ε₁ := 2⁻¹) (by norm_num) (ENNReal.ofReal_pos.2 hc).ne'
  obtain ⟨m, hm⟩ := exists_forall_exists_finset_preimage_subset hw hKc hUo hKU
  -- A union of fibers of an adapted label of length `2 m + 1`, between `T^[m] ⁻¹' K` and
  -- `T^[m] ⁻¹' U`.
  obtain ⟨N, x, ℓ, hℓ, hsub, hmem⟩ := exists_measurable_label_ball_dynEntourage hT hr (2 * m + 1)
  have hsmall (y z : X) (hyz : ℓ y = ℓ z) (k : ℕ) (hk : k < 2 * m + 1) :
      dist (T^[k] y) (T^[k] z) ≤ δ :=
    (dist_iterate_lt_of_label_eq hmem hyz hk).le.trans hrδ
  obtain ⟨J, hKC, hCU⟩ := hm m le_rfl (2 * m + 1) (by omega) ℓ hsmall
  refine ⟨2 * m + 1, by omega, N, x, ℓ, hℓ, hent _ _ ℓ hℓ hsmall, hsub, hmem, J, ?_, ?_⟩
  · refine le_trans ?_ (measureReal_mono hKC)
    rw [measure_univ, ← ENNReal.inv_two_add_inv_two, ENNReal.add_lt_add_iff_right (by simp)]
      at hνK
    rw [(hνT.iterate m).measureReal_preimage hKc.measurableSet.nullMeasurableSet]
    simpa [measureReal_def] using ENNReal.toReal_mono (measure_ne_top ν K) hνK.le
  · refine (measureReal_mono hCU).trans ?_
    rw [(hμT.iterate m).measureReal_preimage hUo.measurableSet.nullMeasurableSet]
    exact ENNReal.toReal_le_of_le_ofReal hc.le hμU.le

/-- **Bowen's inequality for singular measures.** Let `T` be an expansive homeomorphism of a
compact metric space, given as a continuous permutation, and `μ` an invariant Gibbs probability
for a continuous potential `φ`. Every invariant probability `ν` singular to `μ` has free energy
`h_ν(T) + ∫ φ dν` strictly below the topological pressure of `φ`. In particular `ν` is not an
equilibrium state of `φ`. -/
theorem IsGibbsMeasure.measureEntropy_add_integral_lt_topologicalPressure_of_mutuallySingular
    {T : Equiv.Perm X} {φ : C(X, ℝ)} {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : IsGibbsMeasure T φ μ) {δ : ℝ} (h : IsExpansive T δ)
    (hδ : 0 < δ) (hT : Continuous T) (hμT : MeasurePreserving T μ μ)
    (hνT : MeasurePreserving T ν ν) (hνμ : ν ⟂ₘ μ) :
    (measureEntropy ν T : EReal) + ∫ x, φ x ∂ν < topologicalPressure T φ := by
  have hT' : Continuous T.symm := hT.continuous_symm_of_equiv_compact_to_t2
  -- `T` as a measurable equivalence `e`, whose underlying equivalence is `T` by definition.
  let e : X ≃ᵐ X := ⟨T, hT.measurable, hT'.measurable⟩
  have he : e.toEquiv = T := rfl
  have hcoe : ⇑e = ⇑T := by rw [← MeasurableEquiv.coe_toEquiv, he]
  refine measureEntropy_add_integral_lt_of_mutuallySingular_aux hμ hδ hT
    (h.coverEntropy_lt_top hT hT' hδ) (fun _ hε ↦ h.exists_forall_dist_iterate_lt hT hT' hε)
    (fun n N ℓ hℓ hsmall ↦ ?_) hμT hνT hνμ
  have h' : IsExpansive e.toEquiv δ := by rwa [he]
  have hνe : MeasurePreserving e ν ν := by rwa [hcoe]
  rw [← hcoe]
  refine h'.natCast_mul_measureEntropy_le_countablePartitionEntropy hνe hℓ fun y z hyz k hk ↦ ?_
  rw [hcoe]
  exact hsmall y z hyz k hk

/-- **Bowen's inequality for singular measures.** Let `T` be a positively expansive
continuous map of a compact metric space, and `μ` an invariant Gibbs probability for a continuous
potential `φ`. Every invariant probability `ν` singular to `μ` has free energy
`h_ν(T) + ∫ φ dν` strictly below the topological pressure of `φ`. In particular `ν` is not an
equilibrium state of `φ`. -/
theorem IsPositivelyExpansive.measureEntropy_add_integral_lt_topologicalPressure_of_mutuallySingular
    {T : X → X} {φ : C(X, ℝ)} {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {δ : ℝ} (h : IsPositivelyExpansive T δ) (hμ : IsGibbsMeasure T φ μ) (hδ : 0 < δ)
    (hT : Continuous T) (hμT : MeasurePreserving T μ μ) (hνT : MeasurePreserving T ν ν)
    (hνμ : ν ⟂ₘ μ) :
    (measureEntropy ν T : EReal) + ∫ x, φ x ∂ν < topologicalPressure T φ := by
  refine measureEntropy_add_integral_lt_of_mutuallySingular_aux hμ hδ hT
    (h.coverEntropy_lt_top hT hδ) (fun ε hε ↦ ?_) (fun n N ℓ hℓ hsmall ↦
      h.natCast_mul_measureEntropy_le_countablePartitionEntropy hνT hℓ hsmall) hμT hνT hνμ
  obtain ⟨m, hm⟩ := h.exists_forall_dist_iterate_lt hT hε
  exact ⟨m, fun n x y hxy i _ hi ↦ hm n x y hxy i hi⟩

/-- **Equilibrium states are absolutely continuous with respect to a Gibbs measure.** Let `T` be an
expansive homeomorphism of a compact metric space, given as a continuous permutation, and `μ` an
invariant Gibbs probability for a continuous potential `φ`. Every equilibrium state of `φ` is
absolutely continuous with respect to `μ`. -/
theorem IsGibbsMeasure.absolutelyContinuous_of_isEquilibriumState {T : Equiv.Perm X}
    {φ : C(X, ℝ)} {μ : Measure X} [IsProbabilityMeasure μ] (hμ : IsGibbsMeasure T φ μ) {δ : ℝ}
    (h : IsExpansive T δ) (hδ : 0 < δ) (hT : Continuous T) (hμT : MeasurePreserving T μ μ)
    {ν : ProbabilityMeasure X} (hν : IsEquilibriumState T φ ν) : (ν : Measure X) ≪ μ :=
  hν.absolutelyContinuous_of_mutuallySingular_lt hT
    (h.coverEntropy_lt_top hT hT.continuous_symm_of_equiv_compact_to_t2 hδ) hμT
    (fun _ hρT hρμ ↦ hμ.measureEntropy_add_integral_lt_topologicalPressure_of_mutuallySingular h hδ
      hT hμT hρT hρμ)

/-- **Equilibrium states are absolutely continuous with respect to a Gibbs measure.** Let `T` be a
positively expansive continuous map of a compact metric space, and `μ` an invariant Gibbs
probability for a continuous potential `φ`. Every equilibrium state of `φ` is absolutely continuous
with respect to `μ`. -/
theorem IsPositivelyExpansive.absolutelyContinuous_of_isEquilibriumState {T : X → X}
    {φ : C(X, ℝ)} {μ : Measure X} [IsProbabilityMeasure μ] {δ : ℝ} (h : IsPositivelyExpansive T δ)
    (hμ : IsGibbsMeasure T φ μ) (hδ : 0 < δ) (hT : Continuous T) (hμT : MeasurePreserving T μ μ)
    {ν : ProbabilityMeasure X} (hν : IsEquilibriumState T φ ν) : (ν : Measure X) ≪ μ :=
  hν.absolutelyContinuous_of_mutuallySingular_lt hT (h.coverEntropy_lt_top hT hδ) hμT
    (fun _ hρT hρμ ↦ h.measureEntropy_add_integral_lt_topologicalPressure_of_mutuallySingular hμ hδ
      hT hμT hρT hρμ)

/-- **An ergodic Gibbs measure is the only equilibrium state.** Let `T` be an expansive
homeomorphism of a compact metric space, given as a continuous permutation, and `μ` an ergodic
invariant Gibbs probability for a continuous potential `φ`. Then the equilibrium states of `φ` are
exactly `μ`. -/
theorem IsGibbsMeasure.isEquilibriumState_iff_eq {T : Equiv.Perm X} {φ : C(X, ℝ)}
    {μ : ProbabilityMeasure X} (hμ : IsGibbsMeasure T φ μ) {δ : ℝ} (h : IsExpansive T δ)
    (hδ : 0 < δ) (hT : Continuous T) (hμe : Ergodic T (μ : Measure X))
    {ν : ProbabilityMeasure X} : IsEquilibriumState T φ ν ↔ ν = μ := by
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure (μ : Measure X)
  exact isEquilibriumState_iff_eq_of_ergodic hμe (h.exists_isEquilibriumState hδ hT φ) fun η hη ↦
    hμ.absolutelyContinuous_of_isEquilibriumState h hδ hT hμe.toMeasurePreserving hη

/-- **Uniqueness of the equilibrium state.** For an expansive homeomorphism of a compact metric
space, given as a continuous permutation, a continuous potential with an ergodic invariant Gibbs
probability has exactly one equilibrium state. -/
theorem IsGibbsMeasure.existsUnique_isEquilibriumState {T : Equiv.Perm X} {φ : C(X, ℝ)}
    {μ : ProbabilityMeasure X} (hμ : IsGibbsMeasure T φ μ) {δ : ℝ} (h : IsExpansive T δ)
    (hδ : 0 < δ) (hT : Continuous T) (hμe : Ergodic T (μ : Measure X)) :
    ∃! ν, IsEquilibriumState T φ ν :=
  ⟨μ, (hμ.isEquilibriumState_iff_eq h hδ hT hμe).2 rfl,
    fun _ hν ↦ (hμ.isEquilibriumState_iff_eq h hδ hT hμe).1 hν⟩

/-- **An ergodic Gibbs measure is the only equilibrium state.** Let `T` be a positively expansive
continuous map of a compact metric space, and `μ` an ergodic invariant Gibbs probability for a
continuous potential `φ`. Then the equilibrium states of `φ` are exactly `μ`. -/
theorem IsPositivelyExpansive.isEquilibriumState_iff_eq {T : X → X} {φ : C(X, ℝ)}
    {μ : ProbabilityMeasure X} {δ : ℝ} (h : IsPositivelyExpansive T δ) (hμ : IsGibbsMeasure T φ μ)
    (hδ : 0 < δ) (hT : Continuous T) (hμe : Ergodic T (μ : Measure X))
    {ν : ProbabilityMeasure X} : IsEquilibriumState T φ ν ↔ ν = μ := by
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure (μ : Measure X)
  exact isEquilibriumState_iff_eq_of_ergodic hμe (h.exists_isEquilibriumState hδ hT φ) fun η hη ↦
    h.absolutelyContinuous_of_isEquilibriumState hμ hδ hT hμe.toMeasurePreserving hη

/-- **Uniqueness of the equilibrium state.** For a positively expansive continuous map of a compact
metric space, a continuous potential with an ergodic invariant Gibbs probability has exactly one
equilibrium state. -/
theorem IsPositivelyExpansive.existsUnique_isEquilibriumState {T : X → X} {φ : C(X, ℝ)}
    {μ : ProbabilityMeasure X} {δ : ℝ} (h : IsPositivelyExpansive T δ) (hμ : IsGibbsMeasure T φ μ)
    (hδ : 0 < δ) (hT : Continuous T) (hμe : Ergodic T (μ : Measure X)) :
    ∃! ν, IsEquilibriumState T φ ν :=
  ⟨μ, (h.isEquilibriumState_iff_eq hμ hδ hT hμe).2 rfl,
    fun _ hν ↦ (h.isEquilibriumState_iff_eq hμ hδ hT hμe).1 hν⟩

end TauCeti
