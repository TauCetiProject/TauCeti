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
public import TauCeti.Dynamics.Specification.Basic
import TauCeti.Dynamics.BirkhoffSum.Basic
import TauCeti.Dynamics.Entropy.Pressure.Gibbs.EquilibriumState
import TauCeti.Dynamics.Entropy.Pressure.Gibbs.Specification
import TauCeti.Dynamics.Entropy.Pressure.Gibbs.Unique
import TauCeti.Dynamics.Expansive.FiniteWindow
import TauCeti.Dynamics.Specification.Entropy
import TauCeti.Dynamics.TopologicalEntropy.AdaptedLabel
import TauCeti.Dynamics.TopologicalEntropy.DynamicalDistance

/-!
# Bowen's uniqueness theorem

Let `T` be an expansive homeomorphism of a compact metric space with weak specification. Every
invariant Gibbs probability is ergodic, and every continuous potential with the Bowen property has
exactly one equilibrium state, which is an ergodic Gibbs measure of full support.

Ergodicity is proved by gluing. Let `μ` be an invariant Gibbs probability and `τ` the gap bound of
weak specification at a small scale `r / 2`. For all `x`, `y` and all lengths `a`, `b` some orbit
follows `x` for `a` steps and, after a gap `g ≤ τ`, `y` for `b` steps. Its Bowen ball lies in
`B_a(x, r) ∩ T^(-(a + g)) B_b(y, r)`, and the lower Gibbs bound for it and the upper bounds for the
Bowen balls about `x` and `y` give
`c μ(B_a(x, 2 r)) μ(B_b(y, 2 r)) ≤ ∑ g ≤ τ, μ(B_a(x, r) ∩ T^(-(a + g)) B_b(y, r))`.
By expansiveness, measurable sets `A` and `B` are approximated by unions of the atoms of a partition
adapted to Bowen balls (`TauCeti.exists_measurable_label_ball_dynEntourage`), after a shift in time.
Hence `c μ(A) μ(B) ≤ ∑ g ≤ τ, μ(A ∩ T^(-(n + g)) B)` for all large `n`: mixing up to a bounded gap.
For an invariant set `A` and its complement `B` the right-hand side vanishes, so `μ` is ergodic.

Mixing itself can fail: the swap of two points has weak specification.

## Main results

* `TauCeti.IsGibbsMeasure.exists_forall_mul_measureReal_ball_le`: the gluing estimate for two Bowen
  balls, under weak specification alone.
* `TauCeti.IsExpansive.exists_eventually_mul_measureReal_le_sum`: mixing up to a bounded gap.
* `TauCeti.IsExpansive.ergodic_of_isGibbsMeasure`: an invariant Gibbs probability is ergodic.
* `TauCeti.IsExpansive.exists_forall_isEquilibriumState_iff_eq`,
  `TauCeti.IsExpansive.existsUnique_isEquilibriumState`: **Bowen's theorem**, for a potential with
  the Bowen property.
* `TauCeti.IsExpansive.isEquilibriumState_iff_isGibbsMeasure`: the equilibrium states are the
  invariant Gibbs probabilities.
* `TauCeti.IsExpansive.existsUnique_isMeasureOfMaximalEntropy`: there is a unique measure of maximal
  entropy. On an infinite space its entropy is positive
  (`TauCeti.IsMeasureOfMaximalEntropy.measureEntropy_pos_of_isExpansive`).

Mixing up to a bounded gap and ergodicity hold also for positively expansive maps, with the same
names in the namespace `TauCeti.IsPositivelyExpansive`.

## References

* R. Bowen, *Some systems with unique equilibrium states*, Math. Systems Theory 8 (1974).
* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms with
  non-uniform structure*, Adv. Math. 303 (2016), Theorem 5.5 and Proposition 6.16.
-/

public section

open Dynamics Filter MeasureTheory Set

namespace TauCeti

namespace IsGibbsMeasure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {T : X → X} {φ : X → ℝ}
  {μ : Measure X}

omit [MeasurableSpace X] in
/-- If the orbit of `z` follows `x` for `a` steps and then, after a gap `g`, `y` for `b` steps, then
so do the orbits in a Bowen ball about `z`. -/
private theorem ball_dynEntourage_subset_inter {r : ℝ} {x y z : X} {a g b : ℕ}
    (hx : ∀ k < a, dist (T^[k] z) (T^[k] x) < r / 2)
    (hy : ∀ k < b, dist (T^[k] (T^[a + g] z)) (T^[k] y) < r / 2) :
    (dynEntourage T {p | dist p.1 p.2 < r / 2} (a + g + b)).ball z ⊆
      (dynEntourage T {p | dist p.1 p.2 < r} a).ball x ∩
        T^[a + g] ⁻¹' (dynEntourage T {p | dist p.1 p.2 < r} b).ball y := by
  simp only [ball_dynEntourage_eq_setOf_forall_dist_lt]
  refine fun w hw ↦ ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · linarith [dist_triangle_left (T^[k] x) (T^[k] w) (T^[k] z), hx k hk, hw k (by omega)]
  · have hwk := hw (k + (a + g)) (by omega)
    rw [Function.iterate_add_apply T k (a + g) z, Function.iterate_add_apply T k (a + g) w] at hwk
    linarith [dist_triangle_left (T^[k] y) (T^[k] (T^[a + g] w)) (T^[k] (T^[a + g] z)), hy k hk]

omit [PseudoMetricSpace X] [MeasurableSpace X] in
/-- The normalized Birkhoff sums of `x` and `y` are bounded by that of a point `z` following `x` for
`a` steps and then, after a gap `g ≤ τ`, `y` for `b` steps. -/
private theorem add_le_add_birkhoffSum {M P K : ℝ} (hM : ∀ x, M ≤ φ x) {x y z : X} {a g b τ : ℕ}
    (hg : g ≤ τ) (hx : -K ≤ birkhoffSum T φ a z - birkhoffSum T φ a x)
    (hy : -K ≤ birkhoffSum T φ b (T^[a + g] z) - birkhoffSum T φ b y) :
    (-(a * P) + birkhoffSum T φ a x) + (-(b * P) + birkhoffSum T φ b y) ≤
      2 * K + τ * (|P| + |M|) +
        (-((a + g + b : ℕ) * P) + birkhoffSum T φ (a + g + b) z) := by
  have hgM : -(τ * |M|) ≤ birkhoffSum T φ g (T^[a] z) := by
    have h₁ := nsmul_le_birkhoffSum (f := T) hM g (T^[a] z)
    have h₂ : (g : ℝ) * |M| ≤ τ * |M| := by gcongr
    rw [nsmul_eq_mul] at h₁
    nlinarith [neg_abs_le M, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hgP : (g : ℝ) * P ≤ τ * |P| :=
    (mul_le_mul_of_nonneg_left (le_abs_self P) (Nat.cast_nonneg g)).trans (by gcongr)
  rw [birkhoffSum_add_right_apply, birkhoffSum_add_right_apply]
  push_cast
  linarith

/-- **Gluing two Bowen balls.** Let `μ` be a Gibbs measure on a compact space, of a map with weak
specification. At every small scale `r` there are `c > 0` and `τ` such that for all `x`, `y` and all
lengths `a`, `b`, the points that follow `x` for `a` steps and then, after a gap `g ≤ τ`, `y` for
`b` steps have mass at least `c μ(B_a(x, 2 r)) μ(B_b(y, 2 r))`, summed over the gaps. -/
theorem exists_forall_mul_measureReal_ball_le [CompactSpace X]
    (h : IsGibbsMeasure T φ μ) (hspec : HasWeakSpecification T) :
    ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∃ c > 0, ∃ τ : ℕ, ∀ (x y : X) (a b : ℕ),
      c * (μ.real ((dynEntourage T {p | dist p.1 p.2 < 2 * r} a).ball x) *
          μ.real ((dynEntourage T {p | dist p.1 p.2 < 2 * r} b).ball y)) ≤
        ∑ g ∈ Finset.range (τ + 1), μ.real ((dynEntourage T {p | dist p.1 p.2 < r} a).ball x ∩
          T^[a + g] ⁻¹' (dynEntourage T {p | dist p.1 p.2 < r} b).ball y) := by
  have := h.isFiniteMeasure
  obtain ⟨M, hM⟩ := h.isBounded_range.bddBelow
  obtain ⟨εB, hεB, KB, -, hB⟩ := hasBowenProperty_iff.1 h.hasBowenProperty
  obtain ⟨ε₀, hε₀, hG⟩ := h.exists_forall_inv_mul_exp_le_and_le_mul_exp
  refine ⟨min (ε₀ / 2) εB, by positivity, fun r hr hle ↦ ?_⟩
  have hr₀ : 2 * r ≤ ε₀ := by linarith [min_le_left (ε₀ / 2) εB]
  have hrB : r ≤ εB := hle.trans (min_le_right _ _)
  obtain ⟨K₁, hK₁, hup⟩ := hG (2 * r) (by positivity) hr₀
  obtain ⟨K₂, hK₂, hlow⟩ := hG (r / 2) (half_pos hr) (by linarith)
  obtain ⟨τ, hτ⟩ := hspec.exists_shadow_three (half_pos hr)
  let P := (topologicalPressure T φ).toReal
  let L := 2 * KB + τ * (|P| + |M|)
  let D := K₁ * K₁ * Real.exp L * K₂
  have hD : 0 < D := by positivity
  refine ⟨D⁻¹, by positivity, τ, fun x y a b ↦ ?_⟩
  -- The orbit of `z` follows `x` for `a` steps and `y` for `b` steps, with a gap `g ≤ τ`.
  obtain ⟨z, g, -, hg, -, hx, hy, -⟩ := hτ x y y a b 0
  have hexp := add_le_add_birkhoffSum (P := P) (fun w ↦ hM (mem_range_self w)) hg
    (abs_le.1 (hB a fun k hk ↦ (hx k hk).le.trans (by linarith))).1
    (abs_le.1 (hB b fun k hk ↦ (hy k hk).le.trans (by linarith))).1
  rw [inv_mul_le_iff₀ hD]
  calc _ ≤ (K₁ * Real.exp (-(a * P) + birkhoffSum T φ a x)) *
        (K₁ * Real.exp (-(b * P) + birkhoffSum T φ b y)) :=
        mul_le_mul (hup x a).2 (hup y b).2 measureReal_nonneg (by positivity)
    _ = K₁ * K₁ * Real.exp
        ((-(a * P) + birkhoffSum T φ a x) + (-(b * P) + birkhoffSum T φ b y)) := by
        rw [Real.exp_add (-(a * P) + birkhoffSum T φ a x)]
        ring
    _ ≤ K₁ * K₁ *
        Real.exp (L + (-((a + g + b : ℕ) * P) + birkhoffSum T φ (a + g + b) z)) := by gcongr
    _ = D * (K₂⁻¹ * Real.exp (-((a + g + b : ℕ) * P) + birkhoffSum T φ (a + g + b) z)) := by
        rw [Real.exp_add L]
        simp only [D]
        field_simp
    _ ≤ D * μ.real ((dynEntourage T {p | dist p.1 p.2 < r / 2} (a + g + b)).ball z) := by
        gcongr
        exact (hlow z _).1
    _ ≤ _ := by
        gcongr
        exact (measureReal_mono (ball_dynEntourage_subset_inter hx hy)).trans
          (Finset.single_le_sum (f := fun g ↦ μ.real
            ((dynEntourage T {p | dist p.1 p.2 < r} a).ball x ∩
              T^[a + g] ⁻¹' (dynEntourage T {p | dist p.1 p.2 < r} b).ball y))
            (fun _ _ ↦ measureReal_nonneg) (Finset.mem_range.2 (Nat.lt_succ_of_le hg)))

omit [PseudoMetricSpace X] in
/-- Finite unions of the fibers of a label: an estimate for the fibers sums up. -/
private theorem mul_measureReal_preimage_le_sum {N : ℕ} {ℓ : X → Fin N} (hℓ : Measurable ℓ)
    [IsFiniteMeasure μ] {R : Finset ℕ} {S : ℕ → X → X} (hS : ∀ g, Measurable (S g)) {c : ℝ}
    (hc : ∀ i j, c * (μ.real (ℓ ⁻¹' {i}) * μ.real (ℓ ⁻¹' {j})) ≤
      ∑ g ∈ R, μ.real (ℓ ⁻¹' {i} ∩ S g ⁻¹' (ℓ ⁻¹' {j}))) (I J : Finset (Fin N)) :
    c * (μ.real (ℓ ⁻¹' I) * μ.real (ℓ ⁻¹' J)) ≤
      ∑ g ∈ R, μ.real (ℓ ⁻¹' I ∩ S g ⁻¹' (ℓ ⁻¹' J)) := by
  have hprod (g : ℕ) : ∑ q ∈ I ×ˢ J, μ.real (ℓ ⁻¹' {q.1} ∩ S g ⁻¹' (ℓ ⁻¹' {q.2})) =
      μ.real (ℓ ⁻¹' I ∩ S g ⁻¹' (ℓ ⁻¹' J)) := by
    have hF : Measurable fun x ↦ (ℓ x, ℓ (S g x)) := hℓ.prodMk (hℓ.comp (hS g))
    have h := sum_measureReal_preimage_singleton (μ := μ) (I ×ˢ J)
      (f := fun x ↦ (ℓ x, ℓ (S g x))) fun q _ ↦ hF (measurableSet_singleton q)
    convert h using 2
    · congr 1
      ext x
      simp [Prod.ext_iff]
    · ext x
      simp
  rw [← sum_measureReal_preimage_singleton I fun i _ ↦ hℓ (measurableSet_singleton i),
    ← sum_measureReal_preimage_singleton J fun i _ ↦ hℓ (measurableSet_singleton i),
    Finset.sum_mul_sum, ← Finset.sum_product', Finset.mul_sum]
  simp only [← hprod]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun q _ ↦ hc q.1 q.2

/-- A measurable set lies between a closed set and an open set of nearly the same mass. -/
private theorem exists_isClosed_isOpen_measureReal_sdiff_lt [BorelSpace X] [IsFiniteMeasure μ]
    {A : Set X} (hA : MeasurableSet A) {η : ℝ} (hη : 0 < η) :
    ∃ K U, IsClosed K ∧ IsOpen U ∧ K ⊆ A ∧ A ⊆ U ∧ μ.real (A \ K) < η ∧ μ.real (U \ A) < η := by
  have hη' : ENNReal.ofReal η ≠ 0 := (ENNReal.ofReal_pos.2 hη).ne'
  obtain ⟨K, hKA, hK, hAK⟩ := hA.exists_isClosed_sdiff_lt (measure_ne_top μ A) hη'
  obtain ⟨U, hAU, hU, -, hUA⟩ := hA.exists_isOpen_sdiff_lt (measure_ne_top μ A) hη'
  exact ⟨K, U, hK, hU, hKA, hAU,
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top μ _)).1 hAK,
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top μ _)).1 hUA⟩

omit [PseudoMetricSpace X] in
/-- A measure-preserving map which is mixing up to a bounded gap is ergodic. -/
private theorem ergodic_of_eventually_mul_le_sum [IsFiniteMeasure μ]
    (hμT : MeasurePreserving T μ μ)
    (hmix : ∃ c > 0, ∃ τ : ℕ, ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      ∀ᶠ n : ℕ in atTop, c * (μ.real A * μ.real B) ≤
        ∑ g ∈ Finset.range (τ + 1), μ.real (A ∩ T^[n + g] ⁻¹' B)) : Ergodic T μ := by
  refine ⟨hμT, .of_preimage_eq_of_measurable hμT.measurable hμT.quasiMeasurePreserving
    fun A hA hinv ↦ ?_⟩
  obtain ⟨c, hc, τ, hmix⟩ := hmix
  obtain ⟨n, hn⟩ := (hmix A Aᶜ hA hA.compl).exists
  have hzero (g : ℕ) : μ.real (A ∩ T^[n + g] ⁻¹' Aᶜ) = 0 := by
    have hit : T^[n + g] ⁻¹' A = A := by
      rw [preimage_iterate_eq]
      exact Function.iterate_fixed hinv _
    rw [preimage_compl, hit, inter_compl_self, measureReal_empty]
  simp only [hzero, Finset.sum_const_zero] at hn
  have h0 : μ.real A * μ.real Aᶜ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hn hc) (by positivity)
  rcases mul_eq_zero.1 h0 with h0 | h0
  · exact eventuallyEmptyOrUniv_iff'.2 (.inl (ae_eq_empty.2
      ((measureReal_eq_zero_iff (measure_ne_top μ _)).1 h0)))
  · exact eventuallyEmptyOrUniv_iff'.2 (.inr (ae_eq_univ.2
      ((measureReal_eq_zero_iff (measure_ne_top μ _)).1 h0)))

omit [PseudoMetricSpace X] in
/-- If `R` and `S` preserve `μ` and commute, and `I`, `J` lie in the preimages under `S` of sets
close to `A` and `B`, then `I ∩ R ⁻¹' J` has not much more mass than `A ∩ R ⁻¹' B`. -/
private theorem measureReal_inter_preimage_le_add [IsFiniteMeasure μ] {R S : X → X}
    (hR : MeasurePreserving R μ μ) (hS : MeasurePreserving S μ μ) (hRS : Function.Commute R S)
    {A B U V I J : Set X} (hB : MeasurableSet B) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hI : I ⊆ S ⁻¹' U) (hJ : J ⊆ S ⁻¹' V) :
    μ.real (I ∩ R ⁻¹' J) ≤ μ.real (A ∩ R ⁻¹' B) + (μ.real (U \ A) + μ.real (V \ B)) := by
  have hsub : I ∩ R ⁻¹' J ⊆ S ⁻¹' (U ∩ R ⁻¹' V) := fun y hy ↦ by
    refine ⟨hI hy.1, ?_⟩
    rw [mem_preimage, hRS y]
    exact hJ hy.2
  have hcov : U ∩ R ⁻¹' V ⊆ (A ∩ R ⁻¹' B) ∪ ((U \ A) ∪ R ⁻¹' (V \ B)) := fun y hy ↦ by
    by_cases hyA : y ∈ A
    · by_cases hyB : R y ∈ B
      · exact .inl ⟨hyA, hyB⟩
      · exact .inr (.inr ⟨hy.2, hyB⟩)
    · exact .inr (.inl ⟨hy.1, hyA⟩)
  calc _ ≤ μ.real (S ⁻¹' (U ∩ R ⁻¹' V)) := measureReal_mono hsub
    _ = μ.real (U ∩ R ⁻¹' V) :=
        hS.measureReal_preimage (hU.inter (hR.measurable hV)).nullMeasurableSet
    _ ≤ _ := (measureReal_mono hcov).trans (measureReal_union_le _ _)
    _ ≤ _ := by
        rw [← hR.measureReal_preimage (hV.diff hB).nullMeasurableSet]
        gcongr
        exact measureReal_union_le _ _

variable [CompactSpace X] {δ : ℝ}

/-- **Approximation by adapted labels.** Suppose that orbit segments that stay `δ`-close are very
close away from their ends. For a measurable set `A` and `η > 0` there is an open set `U` with
`μ (U \ A) < η` such that, for all large `m` and all `n > 2 m`, every label whose fibers stay
`δ`-close for `n` steps has a union of fibers which lies in `T^[m] ⁻¹' U` and has mass at least
`μ A - η`. -/
private theorem exists_isOpen_forall_label [BorelSpace X] [IsFiniteMeasure μ]
    (hμT : MeasurePreserving T μ μ)
    (hwin : ∀ η > 0, ∃ m : ℕ, ∀ (N : ℕ) (x y : X), (∀ i < N, dist (T^[i] x) (T^[i] y) ≤ δ) →
      ∀ i, m ≤ i → i + m < N → dist (T^[i] x) (T^[i] y) < η)
    {A : Set X} (hA : MeasurableSet A) {η : ℝ} (hη : 0 < η) :
    ∃ U, IsOpen U ∧ μ.real (U \ A) < η ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ n > 2 * m, ∀ (N : ℕ)
      (ℓ : X → Fin N), (∀ y z, ℓ y = ℓ z → ∀ i < n, dist (T^[i] y) (T^[i] z) ≤ δ) →
        ∃ J : Finset (Fin N), ℓ ⁻¹' J ⊆ T^[m] ⁻¹' U ∧ μ.real A - η ≤ μ.real (ℓ ⁻¹' J) := by
  classical
  obtain ⟨K, U, hK, hU, hKA, hAU, hAK, hUA⟩ :=
    exists_isClosed_isOpen_measureReal_sdiff_lt (μ := μ) hA hη
  obtain ⟨ρ, hρ, hρU⟩ := hK.isCompact.exists_thickening_subset_open hU (hKA.trans hAU)
  obtain ⟨m₀, hm₀⟩ := hwin ρ hρ
  refine ⟨U, hU, hUA, m₀, fun m hm n hn N ℓ hℓ ↦ ?_⟩
  -- Take the fibers that meet `T^[m] ⁻¹' K`.
  let J : Finset (Fin N) := Finset.univ.filter fun i ↦ ∃ z, T^[m] z ∈ K ∧ ℓ z = i
  have hKJ : T^[m] ⁻¹' K ⊆ ℓ ⁻¹' J := fun z hz ↦ by simpa [J] using ⟨z, hz, rfl⟩
  refine ⟨J, fun y hy ↦ ?_, ?_⟩
  · obtain ⟨z, hz, hzy⟩ : ∃ z, T^[m] z ∈ K ∧ ℓ z = ℓ y := by simpa [J] using hy
    exact hρU (Metric.mem_thickening_iff.2
      ⟨_, hz, hm₀ n y z (hℓ y z hzy.symm) m hm (by omega)⟩)
  · have h₁ := measureReal_sdiff (μ := μ) hKA hK.measurableSet
    have h₂ := (hμT.iterate m).measureReal_preimage hK.measurableSet.nullMeasurableSet
    linarith [measureReal_mono (μ := μ) hKJ]

/-- The error in a product of two numbers in `[0, m]`, each known up to `η`. -/
private theorem mul_sub_two_mul_le {a b i j m η : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) (hj : 0 ≤ j)
    (hjm : j ≤ m) (hη : 0 ≤ η) (hai : a - η ≤ i) (hbj : b - η ≤ j) :
    a * b - 2 * (m * η) ≤ i * j := by
  have h₁ : a * (b - j) ≤ m * η :=
    (mul_le_mul_of_nonneg_left (by linarith) ha).trans (mul_le_mul_of_nonneg_right ham hη)
  have h₂ : j * (a - i) ≤ m * η :=
    (mul_le_mul_of_nonneg_left (by linarith) hj).trans (mul_le_mul_of_nonneg_right hjm hη)
  linarith

/-- The common form of mixing up to a bounded gap for expansive homeomorphisms and positively
expansive maps, whose orbit segments that stay close are very close away from their ends. -/
private theorem exists_eventually_mul_measureReal_le_sum_of_window [BorelSpace X]
    (h : IsGibbsMeasure T φ μ)
    (hspec : HasWeakSpecification T) (hT : Continuous T) (hμT : MeasurePreserving T μ μ)
    (hδ : 0 < δ)
    (hwin : ∀ η > 0, ∃ m : ℕ, ∀ (N : ℕ) (x y : X), (∀ i < N, dist (T^[i] x) (T^[i] y) ≤ δ) →
      ∀ i, m ≤ i → i + m < N → dist (T^[i] x) (T^[i] y) < η) :
    ∃ c > 0, ∃ τ : ℕ, ∀ A B : Set X, MeasurableSet A → MeasurableSet B → ∀ᶠ n : ℕ in atTop,
      c * (μ.real A * μ.real B) ≤
        ∑ g ∈ Finset.range (τ + 1), μ.real (A ∩ T^[n + g] ⁻¹' B) := by
  have := h.isFiniteMeasure
  obtain ⟨r₀, hr₀, hglue⟩ := h.exists_forall_mul_measureReal_ball_le hspec
  obtain ⟨c, hc, τ, hglue⟩ := hglue (min r₀ (δ / 4)) (by positivity) (min_le_left _ _)
  set r := min r₀ (δ / 4)
  have hr : 0 < r := by positivity
  have hrδ : 4 * r ≤ δ := by linarith [min_le_right r₀ (δ / 4)]
  refine ⟨c / 2, half_pos hc, τ, fun A B hA hB ↦ ?_⟩
  rcases (mul_nonneg (measureReal_nonneg (μ := μ) (s := A))
    (measureReal_nonneg (μ := μ) (s := B))).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact .of_forall fun n ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  -- Approximate `A` and `B` up to an error `η`.
  let η := c * (μ.real A * μ.real B) / (4 * (c * μ.real univ + (τ + 1)))
  have hη : 0 < η := by positivity
  obtain ⟨U, hU, hUA, m₁, hm₁⟩ := exists_isOpen_forall_label hμT hwin hA hη
  obtain ⟨V, hV, hVB, m₂, hm₂⟩ := exists_isOpen_forall_label hμT hwin hB hη
  filter_upwards [eventually_gt_atTop (2 * max m₁ m₂)] with n hn
  obtain ⟨N, x, ℓ, hℓ, hsub, hmem⟩ := exists_measurable_label_ball_dynEntourage hT hr n
  have hclose (y z : X) (hyz : ℓ y = ℓ z) (i : ℕ) (hi : i < n) : dist (T^[i] y) (T^[i] z) ≤ δ :=
    (dist_iterate_lt_of_label_eq hmem hyz hi).le.trans hrδ
  obtain ⟨I, hIU, hI⟩ := hm₁ _ (le_max_left _ _) n hn N ℓ hclose
  obtain ⟨J, hJV, hJ⟩ := hm₂ _ (le_max_right _ _) n hn N ℓ hclose
  have hball (i : Fin N) : ℓ ⁻¹' {i} ⊆
      (dynEntourage T {p | dist p.1 p.2 < 2 * r} n).ball (x i) := by
    rintro y rfl
    exact hmem y
  -- Sum the gluing estimate over the fibers, and compare each term with the one for `A` and `B`.
  have hsum := (mul_measureReal_preimage_le_sum (μ := μ) hℓ (R := Finset.range (τ + 1))
    (S := fun g ↦ T^[n + g]) (fun g ↦ (hT.iterate _).measurable) (c := c) (fun i j ↦
      (mul_le_mul_of_nonneg_left (mul_le_mul (measureReal_mono (hball i))
        (measureReal_mono (hball j)) measureReal_nonneg measureReal_nonneg) hc.le).trans <|
      (hglue (x i) (x j) n n).trans <| Finset.sum_le_sum fun g _ ↦
        measureReal_mono (inter_subset_inter (hsub i) (preimage_mono (hsub j)))) I J).trans
    (Finset.sum_le_sum fun g _ ↦ (measureReal_inter_preimage_le_add (A := A)
      (hμT.iterate (n + g)) (hμT.iterate _) (Function.Commute.iterate_iterate_self T _ _) hB
        hU.measurableSet hV.measurableSet hIU hJV).trans
          (add_le_add_right (add_le_add hUA.le hVB.le) _))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  -- The errors add up to at most half of `c μ(A) μ(B)`.
  have hprod : μ.real A * μ.real B - 2 * (μ.real univ * η) ≤
      μ.real (ℓ ⁻¹' I) * μ.real (ℓ ⁻¹' J) :=
    mul_sub_two_mul_le measureReal_nonneg (measureReal_mono (subset_univ _)) measureReal_nonneg
      (measureReal_mono (subset_univ _)) hη.le hI hJ
  have hηeq : η * (4 * (c * μ.real univ + (τ + 1))) = c * (μ.real A * μ.real B) :=
    div_mul_cancel₀ _ (by positivity)
  push_cast at hsum
  nlinarith [mul_le_mul_of_nonneg_left hprod hc.le]

end IsGibbsMeasure

section Ergodic

variable {X : Type*} [MeasurableSpace X] {φ : X → ℝ} {μ : Measure X} {δ : ℝ}

/-- **Mixing up to a bounded gap.** Let `μ` be an invariant Gibbs measure of an expansive
homeomorphism `T` of a compact metric space with weak specification. There are `c > 0` and `τ` such
that for all measurable sets `A` and `B` and all large `n`,
`c μ(A) μ(B) ≤ ∑ g ≤ τ, μ(A ∩ T^(-(n + g)) B)`. -/
theorem IsExpansive.exists_eventually_mul_measureReal_le_sum [MetricSpace X] [CompactSpace X]
    [BorelSpace X] {T : Equiv.Perm X} (h : IsExpansive T δ) (hδ : 0 < δ) (hT : Continuous T)
    (hspec : HasWeakSpecification T) (hμ : IsGibbsMeasure T φ μ)
    (hμT : MeasurePreserving T μ μ) :
    ∃ c > 0, ∃ τ : ℕ, ∀ A B : Set X, MeasurableSet A → MeasurableSet B → ∀ᶠ n : ℕ in atTop,
      c * (μ.real A * μ.real B) ≤
        ∑ g ∈ Finset.range (τ + 1), μ.real (A ∩ T^[n + g] ⁻¹' B) :=
  hμ.exists_eventually_mul_measureReal_le_sum_of_window hspec hT hμT hδ
    fun _ hη ↦ h.exists_forall_dist_iterate_lt hT hT.continuous_symm_of_equiv_compact_to_t2 hη

/-- Mixing up to a bounded gap, `TauCeti.IsExpansive.exists_eventually_mul_measureReal_le_sum`, for
a positively expansive continuous map. -/
theorem IsPositivelyExpansive.exists_eventually_mul_measureReal_le_sum [PseudoMetricSpace X]
    [CompactSpace X] [BorelSpace X] {T : X → X} (h : IsPositivelyExpansive T δ) (hδ : 0 < δ)
    (hT : Continuous T) (hspec : HasWeakSpecification T) (hμ : IsGibbsMeasure T φ μ)
    (hμT : MeasurePreserving T μ μ) :
    ∃ c > 0, ∃ τ : ℕ, ∀ A B : Set X, MeasurableSet A → MeasurableSet B → ∀ᶠ n : ℕ in atTop,
      c * (μ.real A * μ.real B) ≤
        ∑ g ∈ Finset.range (τ + 1), μ.real (A ∩ T^[n + g] ⁻¹' B) :=
  hμ.exists_eventually_mul_measureReal_le_sum_of_window hspec hT hμT hδ fun _ hη ↦
    (h.exists_forall_dist_iterate_lt hT hη).imp fun _ hm N x y hxy i _ ↦ hm N x y hxy i

/-- **Invariant Gibbs measures are ergodic**, for an expansive homeomorphism of a compact metric
space with weak specification. -/
theorem IsExpansive.ergodic_of_isGibbsMeasure [MetricSpace X] [CompactSpace X] [BorelSpace X]
    {T : Equiv.Perm X} (h : IsExpansive T δ) (hδ : 0 < δ) (hT : Continuous T)
    (hspec : HasWeakSpecification T) (hμ : IsGibbsMeasure T φ μ)
    (hμT : MeasurePreserving T μ μ) : Ergodic T μ :=
  have := hμ.isFiniteMeasure
  IsGibbsMeasure.ergodic_of_eventually_mul_le_sum hμT
    (h.exists_eventually_mul_measureReal_le_sum hδ hT hspec hμ hμT)

/-- Invariant Gibbs measures are ergodic, for a positively expansive continuous map of a compact
space with weak specification. -/
theorem IsPositivelyExpansive.ergodic_of_isGibbsMeasure [PseudoMetricSpace X] [CompactSpace X]
    [BorelSpace X] {T : X → X} (h : IsPositivelyExpansive T δ) (hδ : 0 < δ) (hT : Continuous T)
    (hspec : HasWeakSpecification T) (hμ : IsGibbsMeasure T φ μ)
    (hμT : MeasurePreserving T μ μ) : Ergodic T μ :=
  have := hμ.isFiniteMeasure
  IsGibbsMeasure.ergodic_of_eventually_mul_le_sum hμT
    (h.exists_eventually_mul_measureReal_le_sum hδ hT hspec hμ hμT)

end Ergodic

section Uniqueness

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {T : Equiv.Perm X} {δ : ℝ}

/-- **Bowen's theorem.** Let `T` be an expansive homeomorphism of a compact metric space with weak
specification, and `φ` a continuous potential with the Bowen property. There is an ergodic Gibbs
measure `μ` for `φ`, of full support, and it is the only equilibrium state of `φ`. -/
theorem IsExpansive.exists_forall_isEquilibriumState_iff_eq (h : IsExpansive T δ) (hδ : 0 < δ)
    (hT : Continuous T) (hspec : HasWeakSpecification T) (φ : C(X, ℝ))
    (hφ : HasBowenProperty T φ) :
    ∃ μ : ProbabilityMeasure X, Ergodic T (μ : Measure X) ∧ IsGibbsMeasure T φ μ ∧
      (μ : Measure X).IsOpenPosMeasure ∧ ∀ ν, IsEquilibriumState T φ ν ↔ ν = μ := by
  have hT' : Continuous T.symm := hT.continuous_symm_of_equiv_compact_to_t2
  obtain ⟨μ, hμ, hμe⟩ := h.exists_isGibbsMeasure_isEquilibriumState hδ hT hT' hspec φ hφ
  have herg := h.ergodic_of_isGibbsMeasure hδ hT hspec hμ
    (mem_invariantProbabilities.1 hμe.mem_invariantProbabilities)
  exact ⟨μ, herg, hμ, hμ.isOpenPosMeasure, fun ν ↦ hμ.isEquilibriumState_iff_eq h hδ hT herg⟩

/-- **Uniqueness of the equilibrium state** (Bowen). For an expansive homeomorphism of a compact
metric space with weak specification, every continuous potential with the Bowen property has exactly
one equilibrium state. -/
theorem IsExpansive.existsUnique_isEquilibriumState (h : IsExpansive T δ) (hδ : 0 < δ)
    (hT : Continuous T) (hspec : HasWeakSpecification T) (φ : C(X, ℝ))
    (hφ : HasBowenProperty T φ) : ∃! μ, IsEquilibriumState T φ μ := by
  obtain ⟨μ, -, -, -, hμ⟩ := h.exists_forall_isEquilibriumState_iff_eq hδ hT hspec φ hφ
  exact ⟨μ, (hμ μ).2 rfl, fun ν ↦ (hμ ν).1⟩

/-- For an expansive homeomorphism of a compact metric space with weak specification and a
continuous potential with the Bowen property, the equilibrium states are the invariant Gibbs
probabilities. -/
theorem IsExpansive.isEquilibriumState_iff_isGibbsMeasure (h : IsExpansive T δ) (hδ : 0 < δ)
    (hT : Continuous T) (hspec : HasWeakSpecification T) (φ : C(X, ℝ))
    (hφ : HasBowenProperty T φ) {μ : ProbabilityMeasure X} :
    IsEquilibriumState T φ μ ↔ μ ∈ invariantProbabilities T ∧ IsGibbsMeasure T φ μ := by
  obtain ⟨μ₀, -, hG, -, hμ₀⟩ := h.exists_forall_isEquilibriumState_iff_eq hδ hT hspec φ hφ
  refine ⟨fun hμ ↦ ⟨hμ.mem_invariantProbabilities, (hμ₀ μ).1 hμ ▸ hG⟩, fun ⟨hinv, hμ⟩ ↦
    hμ.isEquilibriumState hinv hT φ.continuous⟩

/-- For an expansive homeomorphism of a compact metric space with weak specification, the
equilibrium state of a continuous potential with the Bowen property is ergodic. -/
theorem IsExpansive.ergodic_of_isEquilibriumState (h : IsExpansive T δ) (hδ : 0 < δ)
    (hT : Continuous T) (hspec : HasWeakSpecification T) {φ : C(X, ℝ)}
    (hφ : HasBowenProperty T φ) {μ : ProbabilityMeasure X} (hμ : IsEquilibriumState T φ μ) :
    Ergodic T (μ : Measure X) := by
  obtain ⟨μ₀, herg, -, -, hμ₀⟩ := h.exists_forall_isEquilibriumState_iff_eq hδ hT hspec φ hφ
  exact (hμ₀ μ).1 hμ ▸ herg

/-- **Uniqueness of the measure of maximal entropy** (Bowen), for an expansive homeomorphism of a
compact metric space with weak specification. -/
theorem IsExpansive.existsUnique_isMeasureOfMaximalEntropy (h : IsExpansive T δ) (hδ : 0 < δ)
    (hT : Continuous T) (hspec : HasWeakSpecification T) :
    ∃! μ, IsMeasureOfMaximalEntropy T μ := by
  simpa only [isMeasureOfMaximalEntropy_iff_isEquilibriumState_zero, FunLike.coe_zero] using
    h.existsUnique_isEquilibriumState hδ hT hspec 0 (hasBowenProperty_const T 0)

omit [CompactSpace X] [BorelSpace X] in
/-- For an expansive permutation of an infinite metric space with weak specification, every
measure of maximal entropy has positive entropy. -/
theorem IsMeasureOfMaximalEntropy.measureEntropy_pos_of_isExpansive [Infinite X]
    {μ : ProbabilityMeasure X} (hμ : IsMeasureOfMaximalEntropy T μ) (h : IsExpansive T δ)
    (hδ : 0 < δ) (hspec : HasWeakSpecification T) : 0 < measureEntropy (μ : Measure X) T := by
  have := hspec.coverEntropy_pos_of_isExpansive h hδ
  rw [← hμ.measureEntropy_eq] at this
  exact_mod_cast this

end Uniqueness

end TauCeti
