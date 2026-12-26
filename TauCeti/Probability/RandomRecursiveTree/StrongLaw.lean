/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import TauCeti.Probability.RandomRecursiveTree.Growth
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.Probability.StochasticApproximation.Noise

/-!
# A strong law for the increments of a random recursive tree

Let `h` be the history of a random recursive tree following a growth law with parameters `(α, θ)`
(`TauCeti.RandomRecursiveTree.History.FollowsGrowth`). A statistic of the growing tree changes at
step `n + 1` by a function `f n` of the first `n + 1` entries of the history. Its conditional
mean given the first `n` entries is the average of `f n` over the possible parents `i` of the
vertex `n + 1`, weighted by their chances
(`TauCeti.RandomRecursiveTree.History.FollowsGrowth.condExp_ae_eq_sum_chance_mul`).

If the increments `f n` are uniformly bounded, their sum differs from the sum of these conditional
means by `o(n)`, almost surely
(`TauCeti.RandomRecursiveTree.History.FollowsGrowth.ae_tendsto_sum_sub_sum_chance_mul_div`). So the
linear growth rate of the statistic can be read off from a recursion along a single history.
No condition on the parameters is needed beyond the existence of the growth law.
-/

public section

open Filter Finset Function MeasureTheory Topology

namespace TauCeti.RandomRecursiveTree

namespace History

variable {α θ : ℝ} {μ : Measure History} {n : ℕ}

/-- A function of the first `n` entries of the history takes finitely many values, so it is
integrable for every finite measure. -/
private theorem integrable_of_dependsOn [IsFiniteMeasure μ] {f : History → ℝ}
    (hf : DependsOn f (Set.Iio n)) : Integrable f μ := by
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.mp hf
  exact (Integrable.of_finite (μ := μ.map (Set.Iio n).domRestrict)).comp_measurable
    (Set.measurable_restrict _)

/-- The average over the possible parents of the vertex `n + 1` depends only on the first `n`
entries of the history. -/
private theorem dependsOn_sum_chance_mul (α θ : ℝ) {f : History → ℝ}
    (hf : DependsOn f (Set.Iio (n + 1))) :
    DependsOn (fun g : History ↦ ∑ i : Fin (n + 1), g.chance α θ n i * f (update g n i))
      (Set.Iio n) := by
  intro g h hgh
  refine sum_congr rfl fun i _ ↦ ?_
  rw [show chance α θ g n i = chance α θ h n i from dependsOn_chance α θ n i hgh]
  congr 1
  refine hf fun k hk ↦ ?_
  rcases eq_or_ne k n with rfl | hkn
  · simp
  · rw [update_of_ne hkn, update_of_ne hkn, hgh k (by grind)]

/-- **Conditional means under the growth law.** For a function `f` of the first `n + 1` entries of
the history, the conditional expectation given the first `n` entries is the average of `f` over the
possible entries `i` at position `n`, weighted by their chances. -/
theorem FollowsGrowth.condExp_ae_eq_sum_chance_mul [IsFiniteMeasure μ]
    (hμ : FollowsGrowth μ α θ) {f : History → ℝ} (hf : DependsOn f (Set.Iio (n + 1))) :
    μ[f | cylinderEvents (Set.Iio n)] =ᵐ[μ]
      fun g ↦ ∑ i : Fin (n + 1), g.chance α θ n i * f (update g n i) := by
  have hA := dependsOn_sum_chance_mul α θ hf
  refine (ae_eq_condExp_of_forall_setIntegral_eq cylinderEvents_le_pi (integrable_of_dependsOn hf)
    (fun _ _ _ ↦ (integrable_of_dependsOn hA).integrableOn) (fun s hs _ ↦ ?_)
    (hA.measurable_cylinderEvents (Set.finite_Iio n)).stronglyMeasurable.aestronglyMeasurable).symm
  have hs' : DependsOn (· ∈ s) (Set.Iio n) := hs.dependsOn_of_cylinderEvents
  have hsm : MeasurableSet s := cylinderEvents_le_pi _ hs
  -- apply the one-step formula to `f` cut off outside `s`; membership in `s` ignores entry `n`
  have hsf : DependsOn (s.indicator f) (Set.Iio (n + 1)) := by
    intro g h hgh
    have hmem : g ∈ s ↔ h ∈ s := (hs' fun k hk ↦ hgh k (by grind)).to_iff
    by_cases hg : g ∈ s
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (hmem.mp hg), hf hgh]
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (hmem.not.mp hg)]
  rw [← integral_indicator hsm, ← integral_indicator hsm,
    hμ.integral_eq_integral_sum_chance_mul hsf]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  have hmem (i : Fin (n + 1)) : update g n i ∈ s ↔ g ∈ s :=
    (hs' fun k hk ↦ update_of_ne (Set.mem_Iio.mp hk).ne _ _).to_iff
  by_cases hg : g ∈ s <;> simp [hmem, hg]

/-- The filtration of the growing tree: at time `n` the first `n` entries are known. -/
private def prefixFiltration : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace History) where
  seq n := cylinderEvents (Set.Iio n)
  mono' _ _ hmn := cylinderEvents_mono (Set.Iio_subset_Iio hmn)
  le' _ := cylinderEvents_le_pi

private theorem prefixFiltration_apply (n : ℕ) :
    prefixFiltration n = cylinderEvents (Set.Iio n) := rfl

/-- **A strong law for bounded increments.** Let `f m` be functions of the first `m + 1` entries of
the history, bounded by a common constant. Under a growth law, the sums of the `f m` and of their
conditional means given the first `m` entries differ by `o(n)`, almost surely. -/
theorem FollowsGrowth.ae_tendsto_sum_sub_sum_chance_mul_div [IsFiniteMeasure μ]
    (hμ : FollowsGrowth μ α θ) {f : ℕ → History → ℝ} {C : ℝ}
    (hf : ∀ m, DependsOn (f m) (Set.Iio (m + 1))) (hC : ∀ m h, |f m h| ≤ C) :
    ∀ᵐ h ∂μ, Tendsto (fun n : ℕ ↦ (∑ m ∈ range n, (f m h -
      ∑ i : Fin (m + 1), h.chance α θ m i * f m (update h m i))) / n) atTop (𝓝 0) := by
  set A : ℕ → History → ℝ := fun m h ↦
    ∑ i : Fin (m + 1), h.chance α θ m i * f m (update h m i)
  have hAdep (m : ℕ) : DependsOn (A m) (Set.Iio m) := dependsOn_sum_chance_mul α θ (hf m)
  have hAcond (m : ℕ) : μ[f m | cylinderEvents (Set.Iio m)] =ᵐ[μ] A m :=
    hμ.condExp_ae_eq_sum_chance_mul (hf m)
  have hwdep (m : ℕ) : DependsOn (f m - A m) (Set.Iio (m + 1)) := fun g h hgh ↦ by
    simp only [Pi.sub_apply, hf m hgh, hAdep m fun k hk ↦ hgh k (by grind)]
  have hbound (m : ℕ) : ∀ᵐ h ∂μ, |(f m - A m) h| ≤ C + C := by
    filter_upwards [hAcond m, ae_bdd_abs_condExp_of_ae_bdd_abs
      (m := cylinderEvents (Set.Iio m)) (.of_forall (hC m))] with h h₁ h₂
    exact (abs_sub _ _).trans (add_le_add (hC m h) (h₁ ▸ h₂))
  have hint (m : ℕ) : Integrable ((f m - A m) ^ 2) μ :=
    integrable_of_dependsOn (n := m + 1) fun g h hgh ↦ by simp only [Pi.pow_apply, hwdep m hgh]
  have key := ae_tendsto_zero_noise (P := μ) (ℱ := prefixFiltration)
    (α := fun t _ ↦ ((t : ℝ) + 1)⁻¹) (w := fun m ↦ f m - A m) (B := fun _ _ ↦ (C + C) ^ 2)
    (W := fun n h ↦ (∑ m ∈ range n, (f m h - A m h)) / n)
    (fun _ ↦ measurable_const) (fun _ _ ↦ by positivity)
    (fun m ↦ (hwdep m).measurable_cylinderEvents (Set.finite_Iio _))
    (fun m ↦ MemLp.of_bound (integrable_of_dependsOn (hwdep m)).aestronglyMeasurable (C + C)
      (hbound m))
    (fun m ↦ ?_) (fun m ↦ ?_) (.of_forall fun _ ↦ ⟨(C + C) ^ 2, by simp⟩)
    (.of_forall fun _ ↦ ?_) (.of_forall fun _ ↦ ?_) (fun n h ↦ ?_)
  · exact key
  · have hAint : Integrable (A m) μ := integrable_of_dependsOn (hAdep m)
    have hself : μ[A m | cylinderEvents (Set.Iio m)] = A m :=
      condExp_of_stronglyMeasurable cylinderEvents_le_pi
        ((hAdep m).measurable_cylinderEvents (Set.finite_Iio m)).stronglyMeasurable hAint
    filter_upwards [condExp_sub (integrable_of_dependsOn (hf m)) hAint
      (cylinderEvents (Set.Iio m)), hAcond m] with h h₁ h₂
    rw [prefixFiltration_apply, h₁, Pi.sub_apply, h₂, hself, sub_self, Pi.zero_apply]
  · have hle : (f m - A m) ^ 2 ≤ᵐ[μ] fun _ ↦ (C + C) ^ 2 := by
      filter_upwards [hbound m] with h hh
      exact sq_le_sq' (abs_le.mp hh).1 (abs_le.mp hh).2
    refine (condExp_mono (hint m) (integrable_const _) hle).trans_eq ?_
    rw [condExp_const (prefixFiltration.le m)]
  · exact fun hs ↦ Real.not_summable_natCast_inv
      ((summable_nat_add_iff 1).mp (by simpa using hs))
  · simpa using (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [sum_range_succ, Pi.sub_apply]
      push_cast
      field_simp
      ring

end History

end TauCeti.RandomRecursiveTree
