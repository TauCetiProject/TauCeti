/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Distance.Energy
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
public import TauCeti.Topology.MetricSpace.DiscreteEnergy.Cyclic

/-!
# Discrete energy of sampled curves

The discrete energy `TauCeti.discreteEnergy t x = ½ ∑ dist(xᵢ, xᵢ₊₁)² / (tᵢ₊₁ - tᵢ)` of a tuple of
points at increasing times, and its closed-loop form `TauCeti.cyclicDiscreteEnergy`, are defined on
a metric space before any interpolating curve is chosen. On a Riemannian manifold they compare
with the energy `TauCeti.Manifold.energy I γ a b = ½ ∫ₐᵇ ‖γ'‖²` of curves, as in Milnor's
finite-dimensional approximation of path spaces by broken geodesics.

* **Sampling lowers energy.** Let `γ` be a piecewise `C¹` curve and `t₀ < ⋯ < tₙ` times. On each
  piece, Cauchy–Schwarz and the comparison of distance with length give
  `dist(γ tᵢ, γ tᵢ₊₁)² ≤ 2 (tᵢ₊₁ - tᵢ) E(γ|[tᵢ, tᵢ₊₁])`. Summing, the discrete energy of the
  samples `γ ∘ t` is at most the energy of `γ` on `[t₀, tₙ]`
  (`TauCeti.Manifold.discreteEnergy_comp_le_energy`). For a closed curve, the cyclic discrete
  energy of the samples is at most the energy over one period
  (`TauCeti.Manifold.cyclicDiscreteEnergy_comp_le_energy`).
* **Equality along broken minimizing geodesics.** A curve with
  `dist (γ s) (γ s') = |s - s'| * c` on `[a, b]` is a minimizing geodesic run at speed `c`, and its
  energy there is `(b - a) c² / 2` (`TauCeti.Manifold.energy_eq_of_dist_eq_mul_abs`), which is the
  edge `dist(γ a, γ b)² / (2 (b - a))` of the discrete energy
  (`TauCeti.Manifold.energy_eq_dist_sq_div_of_dist_eq_mul_abs`). So if `γ` is such a
  constant-speed minimizing segment between consecutive sample times, the discrete energy of its
  samples equals its energy (`TauCeti.Manifold.discreteEnergy_comp_eq_energy`), and the same
  holds cyclically (`TauCeti.Manifold.cyclicDiscreteEnergy_comp_eq_energy`).
* **Broken geodesics minimize energy.** Together, among the piecewise `C¹` curves through given
  points at given times, a broken minimizing geodesic through them has the least energy
  (`TauCeti.Manifold.energy_le_energy_of_dist_eq_mul_abs`).

So the samples of a curve of energy below `c` lie in the strict discrete energy sublevel below
`c`, and a broken minimizing geodesic through the points of such a sublevel has energy below `c`:
these are the two comparisons between the finite-dimensional energy carriers
`TauCeti.discreteEnergyStrictSublevel` and `TauCeti.cyclicDiscreteEnergyStrictSublevel` and the
energy sublevels of paths and loops.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton, 1963, §16.
* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry
  and topology*, IRMA Lect. Math. Theor. Phys. 24 (2015), §11.2.
-/

public section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-! ### Sampling lowers energy -/

section Sampling

variable {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {n : ℕ} {γ : ℝ → M}

/-- One edge of the discrete energy of a piecewise `C¹` curve is at most its energy on the
corresponding piece: `dist(γ a, γ b)² / (b - a) ≤ 2 E(γ|[a, b])`. -/
theorem IsPiecewiseContMDiffOn.dist_sq_div_le_two_mul_energy {a b : ℝ}
    (hγ : IsPiecewiseContMDiffOn I 1 γ a b) :
    dist (γ a) (γ b) ^ 2 / (b - a) ≤ 2 * energy I γ a b := by
  have hba : 0 < b - a := sub_pos.mpr hγ.lt
  have hE : 0 ≤ 2 * (b - a) * energy I γ a b :=
    mul_nonneg (by positivity) (energy_nonneg γ hγ.lt.le)
  rw [div_le_iff₀ hba]
  calc dist (γ a) (γ b) ^ 2 ≤ Real.sqrt (2 * (b - a) * energy I γ a b) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hγ.dist_le_sqrt_two_mul_energy 2
    _ = 2 * energy I γ a b * (b - a) := by rw [Real.sq_sqrt hE]; ring

/-- **Sampling a curve lowers its energy.** For increasing times `t₀ < ⋯ < tₙ` and a piecewise
`C¹` curve `γ` on `[t₀, tₙ]`, the discrete energy of the samples `γ tᵢ` is at most the energy of
`γ` on `[t₀, tₙ]`. -/
theorem discreteEnergy_comp_le_energy {t : Fin (n + 1) → ℝ} (ht : StrictMono t)
    (hγ : IsPiecewiseContMDiffOn I 1 γ (t 0) (t (Fin.last n))) :
    discreteEnergy t (γ ∘ t) ≤ energy I γ (t 0) (t (Fin.last n)) := by
  have hpiece (i : Fin n) : IsPiecewiseContMDiffOn I 1 γ (t i.castSucc) (t i.succ) :=
    hγ.mono (ht.monotone (Fin.zero_le _)) (ht i.castSucc_lt_succ)
      (ht.monotone (Fin.le_last _))
  rw [← sum_energy_adjacent_intervals γ t fun i ↦
    (hpiece i).intervalIntegrable_norm_curveVelocity_sq, discreteEnergy_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have := (hpiece i).dist_sq_div_le_two_mul_energy
  simp only [Function.comp_apply]
  linarith

/-- **Sampling a closed curve lowers its energy.** Let `t₀ < ⋯ < tₙ₊₁` be times and `γ` a
piecewise `C¹` curve on `[t₀, tₙ₊₁]` with `γ tₙ₊₁ = γ t₀`. The cyclic discrete energy of the
samples `γ t₀, …, γ tₙ`, with the steps `τ (k + 1) = tₖ₊₁ - tₖ` and the closing step
`τ 0 = tₙ₊₁ - tₙ`, is at most the energy of `γ` on `[t₀, tₙ₊₁]`. -/
theorem cyclicDiscreteEnergy_comp_le_energy {t : Fin (n + 2) → ℝ} (ht : StrictMono t)
    {τ : Fin (n + 1) → ℝ} (hτ : ∀ k : Fin (n + 1), t k.succ - t k.castSucc = τ (k + 1))
    (hγ : IsPiecewiseContMDiffOn I 1 γ (t 0) (t (Fin.last (n + 1))))
    (hloop : (γ ∘ t) (Fin.last (n + 1)) = (γ ∘ t) 0) :
    cyclicDiscreteEnergy τ (Fin.init (γ ∘ t)) ≤
      energy I γ (t 0) (t (Fin.last (n + 1))) := by
  rw [cyclicDiscreteEnergy_init_eq_discreteEnergy hτ hloop]
  exact discreteEnergy_comp_le_energy ht hγ

end Sampling

/-! ### Equality along broken minimizing geodesics -/

section Geodesic

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {n : ℕ} {γ : ℝ → M}

/-- The energy of a constant-speed minimizing segment on `[a, b]`, with `a < b`, is the edge
`dist(γ a, γ b)² / (2 (b - a))` of the discrete energy. -/
theorem energy_eq_dist_sq_div_of_dist_eq_mul_abs {a b c : ℝ} (hab : a < b)
    (hdist : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, dist (γ s) (γ s') = |s - s'| * c) :
    energy I γ a b = dist (γ a) (γ b) ^ 2 / (b - a) / 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hd : dist (γ a) (γ b) = (b - a) * c := by
    rw [hdist a (left_mem_Icc.mpr hab.le) b (right_mem_Icc.mpr hab.le), abs_sub_comm,
      abs_of_pos hba]
  rw [energy_eq_of_dist_eq_mul_abs hab.le hdist, hd]
  field_simp

/-- **Broken minimizing geodesics realize the discrete energy.** For increasing times
`t₀ < ⋯ < tₙ`, if `γ` runs at constant speed along a minimizing segment on each `[tᵢ, tᵢ₊₁]`, in
the sense that `dist (γ s) (γ s') = |s - s'| * cᵢ` there, then the discrete energy of its samples
`γ tᵢ` is its energy on `[t₀, tₙ]`. -/
theorem discreteEnergy_comp_eq_energy {t : Fin (n + 1) → ℝ} (ht : StrictMono t)
    (hγ : ∀ i : Fin n, ∃ c : ℝ, ∀ s ∈ Icc (t i.castSucc) (t i.succ),
      ∀ s' ∈ Icc (t i.castSucc) (t i.succ), dist (γ s) (γ s') = |s - s'| * c) :
    discreteEnergy t (γ ∘ t) = energy I γ (t 0) (t (Fin.last n)) := by
  choose c hc using hγ
  have hint (i : Fin n) : IntervalIntegrable (fun r ↦ ‖curveVelocity I γ r‖ ^ 2)
      MeasureTheory.volume (t i.castSucc) (t i.succ) := by
    have hlt := ht i.castSucc_lt_succ
    refine (intervalIntegrable_const (c := c i ^ 2)).congr_uIoo fun r hr ↦ ?_
    rw [uIoo_of_le hlt.le] at hr
    simp only [norm_curveVelocity_eq_of_dist_eq_mul_abs_of_mem_Ioo (hc i) hr]
  rw [← sum_energy_adjacent_intervals γ t hint, discreteEnergy_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [energy_eq_dist_sq_div_of_dist_eq_mul_abs (ht i.castSucc_lt_succ) (hc i)]
  simp only [Function.comp_apply]
  ring

/-- **Closed broken minimizing geodesics realize the cyclic discrete energy.** Let
`t₀ < ⋯ < tₙ₊₁` be times and `γ` a curve with `γ tₙ₊₁ = γ t₀` running at constant speed along a
minimizing segment on each `[tₖ, tₖ₊₁]`. The cyclic discrete energy of the samples
`γ t₀, …, γ tₙ`, with the steps `τ (k + 1) = tₖ₊₁ - tₖ` and the closing step `τ 0 = tₙ₊₁ - tₙ`, is
the energy of `γ` on `[t₀, tₙ₊₁]`. -/
theorem cyclicDiscreteEnergy_comp_eq_energy {t : Fin (n + 2) → ℝ} (ht : StrictMono t)
    {τ : Fin (n + 1) → ℝ} (hτ : ∀ k : Fin (n + 1), t k.succ - t k.castSucc = τ (k + 1))
    (hγ : ∀ k : Fin (n + 1), ∃ c : ℝ, ∀ s ∈ Icc (t k.castSucc) (t k.succ),
      ∀ s' ∈ Icc (t k.castSucc) (t k.succ), dist (γ s) (γ s') = |s - s'| * c)
    (hloop : (γ ∘ t) (Fin.last (n + 1)) = (γ ∘ t) 0) :
    cyclicDiscreteEnergy τ (Fin.init (γ ∘ t)) =
      energy I γ (t 0) (t (Fin.last (n + 1))) := by
  rw [cyclicDiscreteEnergy_init_eq_discreteEnergy hτ hloop]
  exact discreteEnergy_comp_eq_energy ht hγ

/-- **Broken minimizing geodesics minimize energy.** For increasing times `t₀ < ⋯ < tₙ`, let `δ`
run at constant speed along a minimizing segment on each `[tᵢ, tᵢ₊₁]`. Every piecewise `C¹` curve
`γ` on `[t₀, tₙ]` through the same points at the same times, `γ tᵢ = δ tᵢ`, has at least the
energy of `δ` on `[t₀, tₙ]`. -/
theorem energy_le_energy_of_dist_eq_mul_abs {t : Fin (n + 1) → ℝ} (ht : StrictMono t)
    {δ : ℝ → M} (hδ : ∀ i : Fin n, ∃ c : ℝ, ∀ s ∈ Icc (t i.castSucc) (t i.succ),
      ∀ s' ∈ Icc (t i.castSucc) (t i.succ), dist (δ s) (δ s') = |s - s'| * c)
    (hγ : IsPiecewiseContMDiffOn I 1 γ (t 0) (t (Fin.last n))) (hγδ : ∀ i, γ (t i) = δ (t i)) :
    energy I δ (t 0) (t (Fin.last n)) ≤ energy I γ (t 0) (t (Fin.last n)) := by
  -- the sampling inequality is stated for a continuous metric, which the smooth one is
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  rw [← discreteEnergy_comp_eq_energy ht hδ]
  have hcomp : δ ∘ t = γ ∘ t := funext fun i ↦ (hγδ i).symm
  rw [hcomp]
  exact discreteEnergy_comp_le_energy ht hγ

end Geodesic

end TauCeti.Manifold
