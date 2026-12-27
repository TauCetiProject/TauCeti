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
while `μ(C)` can be made arbitrarily small, the free energy is below `P`.

Consequently every equilibrium state is absolutely continuous with respect to `μ`
(`TauCeti.IsGibbsMeasure.absolutelyContinuous_of_isEquilibriumState`): its singular part would be
an equilibrium state singular to `μ`. If `μ` is moreover ergodic, it is the unique equilibrium
state (`TauCeti.IsGibbsMeasure.isEquilibriumState_iff_eq`,
`TauCeti.IsGibbsMeasure.existsUnique_isEquilibriumState`).

The statements for positively expansive maps, such as one-sided subshifts, are in the namespace
`TauCeti.IsPositivelyExpansive`, for example
`TauCeti.IsPositivelyExpansive.isEquilibriumState_iff_eq`. The two cases share the proof: it uses
expansiveness only through finiteness of the topological entropy, the closeness of points in the
middle of an orbit segment along which they stay `δ`-close, and the entropy bound for labels that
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

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Two points with the same label, for a label whose fibers lie in the Bowen balls
`B_n(x i, 2 r)`, stay `4 r`-close during the times `0, …, n - 1`. -/
private theorem dist_iterate_lt_of_label_eq {T : X → X} {r : ℝ} {n N : ℕ} {x : Fin N → X}
    {ℓ : X → Fin N} (hmem : ∀ y, y ∈ (dynEntourage T {p | dist p.1 p.2 < 2 * r} n).ball (x (ℓ y)))
    {y z : X} (hyz : ℓ y = ℓ z) {k : ℕ} (hk : k < n) : dist (T^[k] y) (T^[k] z) < 4 * r := by
  simp only [ball_dynEntourage_eq_setOf_forall_dist_lt, mem_ofPred_eq] at hmem
  have hy := hmem y k hk
  have hz := hmem z k hk
  rw [hyz] at hy
  linarith [dist_triangle_left (T^[k] y) (T^[k] z) (T^[k] (x (ℓ z)))]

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

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- **Unions of fibers inside an open set.** Let `T` be a map for which points that stay `δ`-close
along an orbit segment are close in the middle of the segment (`hw`). For a compact set `K` inside
an open set `U` and `4 r ≤ δ`, there is `m` such that for every label `ℓ` whose fibers lie in Bowen
balls `B_(2m+1)(x i, 2 r)`, a point sharing its label with a point of `T^[m] ⁻¹' K` lies in
`T^[m] ⁻¹' U`. -/
private theorem exists_iterate_mem_of_label_eq {T : X → X} {δ : ℝ}
    (hw : ∀ ε > 0, ∃ m : ℕ, ∀ x y, (∀ i < 2 * m + 1, dist (T^[i] x) (T^[i] y) ≤ δ) →
      dist (T^[m] x) (T^[m] y) < ε)
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {r : ℝ} (hrδ : 4 * r ≤ δ) :
    ∃ m : ℕ, ∀ {N : ℕ} {x : Fin N → X} {ℓ : X → Fin N},
      (∀ y, y ∈ (dynEntourage T {p | dist p.1 p.2 < 2 * r} (2 * m + 1)).ball (x (ℓ y))) →
        ∀ y z, ℓ y = ℓ z → T^[m] z ∈ K → T^[m] y ∈ U := by
  obtain ⟨ρ, hρ, hρU⟩ := hK.exists_thickening_subset_open hU hKU
  obtain ⟨m, hm⟩ := hw ρ hρ
  exact ⟨m, fun hmem y z hyz hz ↦ hρU (Metric.mem_thickening_iff.2
    ⟨_, hz, hm _ _ fun _ hi ↦ (dist_iterate_lt_of_label_eq hmem hyz hi).le.trans hrδ⟩)⟩

/-- **Bowen's inequality for singular measures**, from the consequences of expansiveness that the
proof uses: finite topological entropy (`hfin`), closeness in the middle of orbit segments (`hw`)
and the entropy bound for labels that are small for `n` steps (`hent`). -/
private theorem measureEntropy_add_integral_lt_of_mutuallySingular_aux {T : X → X} {φ : C(X, ℝ)}
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : IsGibbsMeasure T φ μ)
    {δ : ℝ} (hδ : 0 < δ) (hT : Continuous T) (hfin : coverEntropy T univ < ⊤)
    (hw : ∀ ε > 0, ∃ m : ℕ, ∀ x y, (∀ i < 2 * m + 1, dist (T^[i] x) (T^[i] y) ≤ δ) →
      dist (T^[m] x) (T^[m] y) < ε)
    (hent : ∀ (n N : ℕ) (ℓ : X → Fin N), Measurable ℓ →
      (∀ y z, ℓ y = ℓ z → ∀ k < n, dist (T^[k] y) (T^[k] z) ≤ δ) →
      n * measureEntropy ν T ≤ countablePartitionEntropy ν ℓ)
    (hμT : MeasurePreserving T μ μ) (hνT : MeasurePreserving T ν ν) (hνμ : ν ⟂ₘ μ) :
    (measureEntropy ν T : EReal) + ∫ x, φ x ∂ν < topologicalPressure T φ := by
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure ν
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
  -- A compact `K` with `ν(K) > 1/2` inside an open `U` with `μ(U) < exp (-2 (L + 1))`.
  obtain ⟨K, U, hKc, hUo, hKU, hνK, hμU⟩ := hνμ.exists_isCompact_subset_isOpen
    (ε₁ := 2⁻¹) (by norm_num) (ENNReal.ofReal_pos.2 (exp_pos (-(2 * (L + 1))))).ne'
  obtain ⟨m, hm⟩ := exists_iterate_mem_of_label_eq hw hKc hUo hKU hrδ
  have hνKm : 2⁻¹ ≤ ν.real (T^[m] ⁻¹' K) := by
    rw [measure_univ, ← ENNReal.inv_two_add_inv_two, ENNReal.add_lt_add_iff_right (by simp)]
      at hνK
    rw [(hνT.iterate m).measureReal_preimage hKc.measurableSet.nullMeasurableSet]
    simpa [measureReal_def] using ENNReal.toReal_mono (measure_ne_top ν K) hνK.le
  -- The union `C` of the fibers meeting `T^[m] ⁻¹' K` of an adapted label of length `2 m + 1`.
  obtain ⟨N, x, ℓ, hℓ, hsub, hmem⟩ := exists_measurable_label_ball_dynEntourage hT hr (2 * m + 1)
  classical
  set J : Finset (Fin N) := Finset.univ.filter fun i ↦ ∃ z, T^[m] z ∈ K ∧ ℓ z = i
  have hKC : T^[m] ⁻¹' K ⊆ ℓ ⁻¹' J := fun z hz ↦ by simpa [J] using ⟨z, hz, rfl⟩
  have hCU : ℓ ⁻¹' J ⊆ T^[m] ⁻¹' U := fun y hy ↦ by
    obtain ⟨z, hz, hzy⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 (mem_preimage.1 hy))).2
    exact hm hmem y z hzy.symm hz
  have hνC : 2⁻¹ ≤ ν.real (ℓ ⁻¹' J) := hνKm.trans (measureReal_mono hKC)
  have hμC : μ.real (ℓ ⁻¹' J) ≤ exp (-(2 * (L + 1))) := by
    refine (measureReal_mono hCU).trans ?_
    rw [(hμT.iterate m).measureReal_preimage hUo.measurableSet.nullMeasurableSet]
    exact ENNReal.toReal_le_of_le_ofReal (exp_pos _).le hμU.le
  have hμC₀ : 0 < μ.real (ℓ ⁻¹' J) := by
    obtain ⟨y, hy⟩ : (T^[m] ⁻¹' K).Nonempty := nonempty_of_measure_ne_zero fun h0 ↦ by
      rw [measureReal_def, h0, ENNReal.toReal_zero] at hνKm
      norm_num at hνKm
    have hsubC : (dynEntourage T {p | dist p.1 p.2 < r} (2 * m + 1)).ball (x (ℓ y)) ⊆
        ℓ ⁻¹' J := (hsub _).trans (preimage_mono (singleton_subset_iff.2 (hKC hy)))
    exact ((mul_pos (inv_pos.2 (by linarith)) (exp_pos _)).trans_le
      (hG _ _ (by omega))).trans_le (measureReal_mono hsubC)
  have key := natCast_mul_measureEntropy_add_integral_le φ hνT (by linarith)
    (fun n x y hxy ↦ hB n fun j hj ↦ (hxy j hj).trans hrB) hG (by omega) hℓ
    (hent _ _ ℓ hℓ fun y z hyz k hk ↦ (dist_iterate_lt_of_label_eq hmem hyz hk).le.trans hrδ)
    hsub hmem J
  have hlog : log (μ.real (ℓ ⁻¹' J)) ≤ -(2 * (L + 1)) := by simpa using log_le_log hμC₀ hμC
  have hn : (0 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hle hn]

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
  let e : X ≃ᵐ X := ⟨T, hT.measurable, hT.continuous_symm_of_equiv_compact_to_t2.measurable⟩
  have hcoe : ⇑e = ⇑T := MeasurableEquiv.coe_mk T _ _
  have hT' : Continuous T.symm := hT.continuous_symm_of_equiv_compact_to_t2
  refine measureEntropy_add_integral_lt_of_mutuallySingular_aux hμ hδ hT
    (h.coverEntropy_lt_top hT hT' hδ) (fun ε hε ↦ ?_) (fun n N ℓ hℓ hsmall ↦ ?_) hμT hνT hνμ
  · obtain ⟨m, hm⟩ := h.exists_forall_dist_iterate_lt hT hT' hε
    exact ⟨m, fun x y hxy ↦ hm _ x y hxy m le_rfl (by omega)⟩
  · rw [← hcoe]
    exact IsExpansive.natCast_mul_measureEntropy_le_countablePartitionEntropy (e := e) h
      (hcoe ▸ hνT) hℓ hsmall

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
  exact ⟨m, fun x y hxy ↦ hm _ x y hxy m (by omega)⟩

/-- If invariant probabilities singular to `μ` have free energy below the pressure, then equilibrium
states are absolutely continuous with respect to `μ`. -/
private theorem absolutelyContinuous_of_isEquilibriumState_aux {T : X → X} {φ : C(X, ℝ)}
    {μ : Measure X} [IsProbabilityMeasure μ] (hT : Continuous T) (hfin : coverEntropy T univ < ⊤)
    (hμT : MeasurePreserving T μ μ)
    (hlt : ∀ ρ : ProbabilityMeasure X, MeasurePreserving T (ρ : Measure X) ρ →
      (ρ : Measure X) ⟂ₘ μ →
        (measureEntropy (ρ : Measure X) T : EReal) + ∫ x, φ x ∂(ρ : Measure X) <
          topologicalPressure T φ)
    {ν : ProbabilityMeasure X} (hν : IsEquilibriumState T φ ν) : (ν : Measure X) ≪ μ := by
  have hνT := mem_invariantProbabilities.1 hν.mem_invariantProbabilities
  set νs := (ν : Measure X).singularPart μ
  have hdec : (ν : Measure X) = νs + μ.withDensity ((ν : Measure X).rnDeriv μ) :=
    Measure.haveLebesgueDecomposition_add _ _
  -- It suffices that the singular part `νs` vanishes.
  refine (eq_or_ne νs 0).elim (fun hs0 ↦ by
    rw [hdec, hs0, zero_add]
    exact withDensity_absolutelyContinuous _ _) fun hs0 ↦ ?_
  -- The normalized singular part `ρ` is an equilibrium state singular to `μ`.
  have : NeZero νs := ⟨hs0⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ProbabilityMeasure X, (ρ : Measure X) = (νs univ)⁻¹ • νs :=
    ⟨⟨_, inferInstance⟩, rfl⟩
  have hρe := hν.of_eq_add hT hfin (hνT.singularPart hμT) hdec hρ
  have hsing : (ρ : Measure X) ⟂ₘ μ := hρ ▸ (Measure.mutuallySingular_singularPart _ _).smul _
  exact ((hlt ρ (mem_invariantProbabilities.1 hρe.mem_invariantProbabilities) hsing).ne
    hρe.pressure_eq.symm).elim

/-- **Equilibrium states are absolutely continuous with respect to a Gibbs measure.** Let `T` be an
expansive homeomorphism of a compact metric space, given as a continuous permutation, and `μ` an
invariant Gibbs probability for a continuous potential `φ`. Every equilibrium state of `φ` is
absolutely continuous with respect to `μ`. -/
theorem IsGibbsMeasure.absolutelyContinuous_of_isEquilibriumState {T : Equiv.Perm X}
    {φ : C(X, ℝ)} {μ : Measure X} [IsProbabilityMeasure μ] (hμ : IsGibbsMeasure T φ μ) {δ : ℝ}
    (h : IsExpansive T δ) (hδ : 0 < δ) (hT : Continuous T) (hμT : MeasurePreserving T μ μ)
    {ν : ProbabilityMeasure X} (hν : IsEquilibriumState T φ ν) : (ν : Measure X) ≪ μ :=
  absolutelyContinuous_of_isEquilibriumState_aux hT
    (h.coverEntropy_lt_top hT hT.continuous_symm_of_equiv_compact_to_t2 hδ) hμT
    (fun _ hρT hρμ ↦ hμ.measureEntropy_add_integral_lt_topologicalPressure_of_mutuallySingular h hδ
      hT hμT hρT hρμ) hν

/-- **Equilibrium states are absolutely continuous with respect to a Gibbs measure.** Let `T` be a
positively expansive continuous map of a compact metric space, and `μ` an invariant Gibbs
probability for a continuous potential `φ`. Every equilibrium state of `φ` is absolutely continuous
with respect to `μ`. -/
theorem IsPositivelyExpansive.absolutelyContinuous_of_isEquilibriumState {T : X → X}
    {φ : C(X, ℝ)} {μ : Measure X} [IsProbabilityMeasure μ] {δ : ℝ} (h : IsPositivelyExpansive T δ)
    (hμ : IsGibbsMeasure T φ μ) (hδ : 0 < δ) (hT : Continuous T) (hμT : MeasurePreserving T μ μ)
    {ν : ProbabilityMeasure X} (hν : IsEquilibriumState T φ ν) : (ν : Measure X) ≪ μ :=
  absolutelyContinuous_of_isEquilibriumState_aux hT (h.coverEntropy_lt_top hT hδ) hμT
    (fun _ hρT hρμ ↦ h.measureEntropy_add_integral_lt_topologicalPressure_of_mutuallySingular hμ hδ
      hT hμT hρT hρμ) hν

omit [CompactSpace X] [BorelSpace X] in
/-- If every equilibrium state is absolutely continuous with respect to the ergodic measure `μ` and
there is an equilibrium state, then the equilibrium states are exactly `μ`. -/
private theorem isEquilibriumState_iff_eq_aux {T : X → X} {φ : C(X, ℝ)} {μ : ProbabilityMeasure X}
    (hμe : Ergodic T (μ : Measure X)) (hex : ∃ η, IsEquilibriumState T φ η)
    (hac : ∀ η : ProbabilityMeasure X, IsEquilibriumState T φ η → (η : Measure X) ≪ μ)
    {ν : ProbabilityMeasure X} : IsEquilibriumState T φ ν ↔ ν = μ := by
  have heq {ν : ProbabilityMeasure X} (hν : IsEquilibriumState T φ ν) : ν = μ :=
    ProbabilityMeasure.toMeasure_injective (hμe.eq_of_absolutelyContinuous
      (mem_invariantProbabilities.1 hν.mem_invariantProbabilities) (hac ν hν))
  refine ⟨heq, fun hνμ ↦ ?_⟩
  obtain ⟨η, hη⟩ := hex
  rw [hνμ, ← heq hη]
  exact hη

/-- **An ergodic Gibbs measure is the only equilibrium state.** Let `T` be an expansive
homeomorphism of a compact metric space, given as a continuous permutation, and `μ` an ergodic
invariant Gibbs probability for a continuous potential `φ`. Then the equilibrium states of `φ` are
exactly `μ`. -/
theorem IsGibbsMeasure.isEquilibriumState_iff_eq {T : Equiv.Perm X} {φ : C(X, ℝ)}
    {μ : ProbabilityMeasure X} (hμ : IsGibbsMeasure T φ μ) {δ : ℝ} (h : IsExpansive T δ)
    (hδ : 0 < δ) (hT : Continuous T) (hμe : Ergodic T (μ : Measure X))
    {ν : ProbabilityMeasure X} : IsEquilibriumState T φ ν ↔ ν = μ := by
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure (μ : Measure X)
  exact isEquilibriumState_iff_eq_aux hμe (h.exists_isEquilibriumState hδ hT φ) fun η hη ↦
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
  exact isEquilibriumState_iff_eq_aux hμe (h.exists_isEquilibriumState hδ hT φ) fun η hη ↦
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
