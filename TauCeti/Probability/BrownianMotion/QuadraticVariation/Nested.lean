/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.QuadraticVariation.Basic
public import TauCeti.Probability.Process.Tail.Basic
public import TauCeti.Topology.Instances.Real.DyadicGrid
import TauCeti.Probability.BrownianMotion.Basic
import TauCeti.Probability.IdentDistrib.Conditional
import TauCeti.Probability.Martingale.Convergence
import TauCeti.Probability.Process.FiniteDimensionalLaws

/-!
# Quadratic sums of Brownian motion along nested partitions

Let `π₀ ⊆ π₁ ⊆ ⋯` be nested finite partitions of an interval `[a, b]` whose meshes tend to `0`, and
let `Qₙ` be the sum of the squared increments of a Brownian motion `B` along `πₙ`. Lévy proved that
`Qₙ → b - a` almost surely. No rate is needed for the meshes, in contrast to partitions that are not
nested, for which the convergence holds in probability but can fail almost surely. The null set
may depend on the partitions.

The proof shows that `Q` is a martingale in reversed time: the conditional expectation of `Qₘ` given
`Qₙ, Qₙ₊₁, …` is `Qₙ` for `m ≤ n`. The difference `Qₘ - Qₙ` is twice a sum of products of two
increments over different cells of `πₙ`. Reflecting `B` after a point of `πₙ` between the two cells
changes the sign of such a product, but it does not change the law of `B` or any of the sums
`Qₙ, Qₙ₊₁, …`.

## Main results

* `ProbabilityTheory.IsPreBrownianReal.condExp_quadraticSum_of_nested`: for a pre-Brownian motion
  with measurable values, the quadratic sums along nested partitions of `[a, b]` form a martingale
  in reversed time.
* `ProbabilityTheory.IsPreBrownianReal.ae_tendsto_quadraticSum_of_nested`: Lévy's theorem, for a
  pre-Brownian motion and nested partitions of `[a, b]` whose meshes tend to `0`.
* `ProbabilityTheory.IsPreBrownianReal.ae_tendsto_quadraticSum_dyadicTime`: the case of the dyadic
  partitions of `[0, T]`.

## References

* P. Lévy, *Le mouvement brownien plan*, American Journal of Mathematics 62 (1940), 487–550.
* S. P. Lalley, *Introduction to Brownian Motion*, lecture notes, University of Chicago, Theorem 7.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal Topology

namespace ProbabilityTheory.IsPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Let `Φ` be a functional of paths which does not change when the path is reflected after the time
`u`. Given `Φ B`, the product of an increment of `B` before `u` and one after `u` has mean `0`. -/
private theorem condExp_mul_sub_eq_zero (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) {β : Type*} [MeasurableSpace β] {Φ : (ℝ≥0 → ℝ) → β}
    (hΦ : Measurable Φ) {s u v : ℝ≥0}
    (hinv : ∀ x : ℝ≥0 → ℝ, Φ (fun t ↦ 2 * x (min t u) - x t) = Φ x) (hsu : s ≤ u) (huv : u ≤ v) :
    P[fun ω ↦ (B u ω - B s ω) * (B v ω - B u ω) |
      MeasurableSpace.comap (fun ω ↦ Φ (B · ω)) inferInstance] =ᵐ[P] 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hR := hB.two_mul_min_sub u
  have hlaw : IdentDistrib (fun ω t ↦ B t ω) (fun ω t ↦ 2 * B (min t u) ω - B t ω) P P :=
    (identDistrib_iff_forall_finset_map_restrict_eq (Measurable.of_eval hBm).aemeasurable
      (Measurable.of_eval fun t ↦ ((hBm _).const_mul 2).sub (hBm t)).aemeasurable).2
      fun I ↦ (hB.hasLaw I).map_eq.trans (hR.hasLaw I).map_eq.symm
  have hg : Measurable fun x : ℝ≥0 → ℝ ↦ ((x u - x s) * (x v - x u), Φ x) := by fun_prop
  have h := hlaw.comp hg
  have e : ((fun x : ℝ≥0 → ℝ ↦ ((x u - x s) * (x v - x u), Φ x)) ∘
      fun ω t ↦ 2 * B (min t u) ω - B t ω) = fun ω ↦
      ((-fun ω ↦ (B u ω - B s ω) * (B v ω - B u ω)) ω, Φ (B · ω)) := by
    ext1 ω
    refine Prod.ext ?_ (hinv (B · ω))
    simp only [Function.comp_apply, Pi.neg_apply, min_self, min_eq_left hsu, min_eq_right huv]
    ring
  rw [e] at h
  exact h.condIdentDistrib_comap.condExp_eq_zero_of_neg

/-- Let `e` be a nondecreasing sequence of times, and `Φ` a functional of paths which does not
change when the path is reflected after any one of them. Given `Φ B`, the square of the increment
of `B` from `e i` to `e j` has the same mean as the sum of the squares of its steps. -/
private theorem condExp_sq_sub_sum_eq_zero (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) {β : Type*} [MeasurableSpace β] {Φ : (ℝ≥0 → ℝ) → β}
    (hΦ : Measurable Φ) {e : ℕ → ℝ≥0} (he : Monotone e)
    (hinv : ∀ (j : ℕ) (x : ℝ≥0 → ℝ), Φ (fun t ↦ 2 * x (min t (e j)) - x t) = Φ x) {i j : ℕ}
    (hij : i ≤ j) :
    P[fun ω ↦ (B (e j) ω - B (e i) ω) ^ 2 - ∑ k ∈ Ico i j, (B (e (k + 1)) ω - B (e k) ω) ^ 2 |
      MeasurableSpace.comap (fun ω ↦ Φ (B · ω)) inferInstance] =ᵐ[P] 0 := by
  have hL (s t : ℝ≥0) : MemLp (fun ω ↦ B t ω - B s ω) 2 P := by
    simpa using hB.memLp_pow_sub s t 1 (p := 2) ENNReal.ofNat_ne_top
  induction j, hij using Nat.le_induction with
  | base =>
    have e0 : (fun ω ↦ (B (e i) ω - B (e i) ω) ^ 2 -
        ∑ k ∈ Ico i i, (B (e (k + 1)) ω - B (e k) ω) ^ 2) = 0 := by
      ext ω
      simp
    rw [e0, condExp_zero]
  | succ j hij ih =>
    have e1 : (fun ω ↦ (B (e (j + 1)) ω - B (e i) ω) ^ 2 -
        ∑ k ∈ Ico i (j + 1), (B (e (k + 1)) ω - B (e k) ω) ^ 2) =
        (fun ω ↦ (B (e j) ω - B (e i) ω) ^ 2 -
          ∑ k ∈ Ico i j, (B (e (k + 1)) ω - B (e k) ω) ^ 2) +
        (2 : ℝ) • fun ω ↦ (B (e j) ω - B (e i) ω) * (B (e (j + 1)) ω - B (e j) ω) := by
      ext ω
      rw [Finset.sum_Ico_succ_top hij]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h1 : Integrable (fun ω ↦ (B (e j) ω - B (e i) ω) ^ 2 -
        ∑ k ∈ Ico i j, (B (e (k + 1)) ω - B (e k) ω) ^ 2) P :=
      (hL _ _).integrable_sq.sub (integrable_finsetSum _ fun k _ ↦ (hL _ _).integrable_sq)
    have h2 : Integrable (fun ω ↦ (B (e j) ω - B (e i) ω) * (B (e (j + 1)) ω - B (e j) ω)) P :=
      (hL _ _).integrable_mul (hL _ _)
    rw [e1]
    filter_upwards [condExp_add h1 (h2.smul (2 : ℝ)) _, ih,
      condExp_smul (2 : ℝ) (fun ω ↦ (B (e j) ω - B (e i) ω) * (B (e (j + 1)) ω - B (e j) ω))
        (MeasurableSpace.comap (fun ω ↦ Φ (B · ω)) inferInstance) (μ := P),
      hB.condExp_mul_sub_eq_zero hBm hΦ (hinv j) (he hij) (he j.le_succ)] with ω k1 k2 k3 k4
    rw [k1, Pi.add_apply, k2, k3, Pi.smul_apply, k4]
    simp

/-- Let the points of a grid `g₀` be points of a grid `g` with the same end points, and let `Φ` be a
functional of paths which does not change when the path is reflected after a point of `g`. Given
`Φ B`, the quadratic sums along the two grids have the same mean. -/
private theorem condExp_quadraticSum_ae_eq (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) {β : Type*} [MeasurableSpace β] {Φ : (ℝ≥0 → ℝ) → β}
    (hΦ : Measurable Φ) {m₀ m : ℕ} {g₀ : Fin (m₀ + 1) → ℝ≥0} {g : Fin (m + 1) → ℝ≥0}
    (hg₀ : Monotone g₀) (hg : Monotone g) (hsub : Set.range g₀ ⊆ Set.range g)
    (h0 : g₀ 0 = g 0) (hlast : g₀ (Fin.last m₀) = g (Fin.last m))
    (hinv : ∀ j (x : ℝ≥0 → ℝ), Φ (fun t ↦ 2 * x (min t (g j)) - x t) = Φ x) :
    P[quadraticSum B g₀ | MeasurableSpace.comap (fun ω ↦ Φ (B · ω)) inferInstance] =ᵐ[P]
      P[quadraticSum B g | MeasurableSpace.comap (fun ω ↦ Φ (B · ω)) inferInstance] := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨σ, hσ, hsum⟩ := exists_quadraticSum_eq_add_sum hg₀ hg hsub h0 hlast B
  have hL (s t : ℝ≥0) : Integrable (fun ω ↦ (B t ω - B s ω) ^ 2) P := hB.integrable_pow_sub s t 2
  have hD (k : ℕ) := hB.condExp_sq_sub_sum_eq_zero hBm hΦ (e := fun k ↦ g (Fin.clamp k m))
    (hg.comp Fin.clamp_monotone) (fun j ↦ hinv _) (hσ k.le_succ)
  have hDi (k : ℕ) : Integrable (fun ω ↦
      (B (g (Fin.clamp (σ (k + 1)) m)) ω - B (g (Fin.clamp (σ k) m)) ω) ^ 2 -
        ∑ i ∈ Ico (σ k) (σ (k + 1)),
          (B (g (Fin.clamp (i + 1) m)) ω - B (g (Fin.clamp i m)) ω) ^ 2) P :=
    (hL _ _).sub (integrable_finsetSum _ fun _ _ ↦ hL _ _)
  rw [hsum]
  filter_upwards [condExp_add ((hB.memLp_quadraticSum g).integrable one_le_two)
      (integrable_finsetSum' (range m₀) fun k _ ↦ hDi k) _,
    condExp_finsetSum (s := range m₀) (fun k _ ↦ hDi k)
      (MeasurableSpace.comap (fun ω ↦ Φ (B · ω)) inferInstance), ae_all_iff.2 hD] with ω h1 h2 h3
  rw [h1, Pi.add_apply, h2, Finset.sum_apply, sum_eq_zero fun k _ ↦ h3 k, add_zero]

/-- **Quadratic sums along nested partitions are a martingale in reversed time.** Let `B` be a
pre-Brownian motion with measurable values, and let `grid 0, grid 1, …` be nondecreasing finite
sequences of times from `a` to `b` such that every point of `grid n` is a point of `grid (n + 1)`.
For `m ≤ n`, the conditional expectation of the quadratic sum along `grid m`, given those along
`grid n` and all later grids, is the quadratic sum along `grid n`. -/
theorem condExp_quadraticSum_of_nested (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) {N : ℕ → ℕ} {grid : ∀ n, Fin (N n + 1) → ℝ≥0} {a b : ℝ≥0}
    (hgrid : ∀ n, Monotone (grid n)) (ha : ∀ n, grid n 0 = a)
    (hb : ∀ n, grid n (Fin.last (N n)) = b) (hnest : Monotone fun n ↦ Set.range (grid n))
    {m n : ℕ} (hmn : m ≤ n) :
    P[quadraticSum B (grid m) |
      tailFamily (fun k ↦ quadraticSum B (grid k)) n] =ᵐ[P] quadraticSum B (grid n) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let Φ : (ℝ≥0 → ℝ) → ℕ → ℝ := fun x k ↦ quadraticSum (fun t y ↦ y t) (grid (n + k)) x
  have hΦ : Measurable Φ := .of_eval fun k ↦ by
    simp only [Φ, quadraticSum_def]
    fun_prop
  have hinv (j : Fin (N n + 1)) (x : ℝ≥0 → ℝ) :
      Φ (fun t ↦ 2 * x (min t (grid n j)) - x t) = Φ x := by
    ext k
    obtain ⟨i, hi⟩ := hnest (n.le_add_right k) (Set.mem_range_self j)
    have h := congrFun
      (quadraticSum_two_mul_min_sub (fun t (y : ℝ≥0 → ℝ) ↦ y t) (hgrid (n + k)) i) x
    simpa only [Φ, ← hi, quadraticSum_def] using h
  have hσ : tailFamily (fun k ↦ quadraticSum B (grid k)) n =
      MeasurableSpace.comap (fun ω ↦ Φ (B · ω)) inferInstance := by
    simp only [tailFamily_eq_comap_shift, Φ, quadraticSum_def]
  have hQ (k : ℕ) : Measurable (quadraticSum B (grid k)) := by
    rw [quadraticSum_def]
    fun_prop
  have h := hB.condExp_quadraticSum_ae_eq hBm hΦ (hgrid m) (hgrid n) (hnest hmn)
    ((ha m).trans (ha n).symm) ((hb m).trans (hb n).symm) hinv
  rw [← hσ] at h
  exact h.trans (.of_eq (condExp_of_stronglyMeasurable (tailFamily_le_ambient n fun k _ ↦ hQ k)
    (measurable_tailFamily_of_le (X := fun k ↦ quadraticSum B (grid k)) le_rfl).stronglyMeasurable
    ((hB.memLp_quadraticSum _).integrable one_le_two)))

/-- **Lévy's theorem on quadratic variation.** Let `B` be a pre-Brownian motion, and let
`grid 0, grid 1, …` be nondecreasing finite sequences of times from `a` to `b` whose meshes tend to
`0` and such that every point of `grid n` is a point of `grid (n + 1)`. The quadratic sums of `B`
along `grid n` converge almost surely to `b - a`. The exceptional null set may depend on the
grids. -/
theorem ae_tendsto_quadraticSum_of_nested (hB : IsPreBrownianReal B P)
    {N : ℕ → ℕ} {grid : ∀ n, Fin (N n + 1) → ℝ≥0} {a b : ℝ≥0}
    (hgrid : ∀ n, Monotone (grid n)) (ha : ∀ n, grid n 0 = a)
    (hb : ∀ n, grid n (Fin.last (N n)) = b) (hnest : Monotone fun n ↦ Set.range (grid n))
    {δ : ℕ → ℝ} (hmesh : ∀ n (i : Fin (N n)), (grid n i.succ : ℝ) - grid n i.castSucc ≤ δ n)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ quadraticSum B (grid n) ω) atTop (𝓝 ((b : ℝ) - a)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  -- Pass to a version with measurable values.
  let C : ℝ≥0 → Ω → ℝ := fun t ↦ (hB.aemeasurable t).mk
  have hBC (t : ℝ≥0) : B t =ᵐ[P] C t := (hB.aemeasurable t).ae_eq_mk
  have hC : IsPreBrownianReal C P := hB.congr hBC
  have hCm (t : ℝ≥0) : Measurable (C t) := (hB.aemeasurable t).measurable_mk
  have hle : tailFamily (fun k ↦ quadraticSum C (grid k)) 0 ≤ mΩ :=
    tailFamily_le_ambient 0 fun k _ ↦ by
      rw [quadraticSum_def]
      fun_prop
  have hmart (n : ℕ) : P[quadraticSum C (grid 0) | tailFamily (fun k ↦ quadraticSum C (grid k)) n]
      =ᵐ[P] quadraticSum C (grid n) :=
    hC.condExp_quadraticSum_of_nested hCm hgrid ha hb hnest n.zero_le
  -- A subsequence converges almost surely to `b - a`, which identifies the limit.
  obtain ⟨ns, hns, hsub⟩ :=
    (hC.tendstoInMeasure_quadraticSum hgrid ha hb hmesh hδ).exists_seq_tendsto_ae
  filter_upwards [tendsto_ae_condExp_iInf (tailFamily_antitone _) hle (quadraticSum C (grid 0)),
    ae_all_iff.2 hmart,
    hsub, ae_all_iff.2 fun n ↦ ae_all_iff.2 fun i ↦ hBC (grid n i)] with ω h1 h2 h3 h4
  simp only [h2] at h1
  rw [tendsto_nhds_unique (h1.comp hns.tendsto_atTop) h3] at h1
  simpa only [quadraticSum_def, h4] using h1

/-- The quadratic sums of a pre-Brownian motion along the dyadic partitions of `[0, T]` converge
almost surely to `T`. -/
theorem ae_tendsto_quadraticSum_dyadicTime (hB : IsPreBrownianReal B P) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ quadraticSum B (TauCeti.dyadicTime T n) ω) atTop (𝓝 T) := by
  simpa using hB.ae_tendsto_quadraticSum_of_nested (TauCeti.dyadicTime_monotone T)
    (TauCeti.dyadicTime_zero T) (TauCeti.dyadicTime_last T) (TauCeti.monotone_range_dyadicTime T)
    (fun n i ↦ (le_abs_self _).trans_eq
      ((NNReal.dist_eq _ _).symm.trans (TauCeti.dist_dyadicTime_succ T n i)))
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))

end ProbabilityTheory.IsPreBrownianReal
