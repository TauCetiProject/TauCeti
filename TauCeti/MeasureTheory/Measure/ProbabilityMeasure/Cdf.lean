/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Cdf

/-!
# Cumulative-distribution criteria for weak convergence on the real line

A family of probability measures on `ℝ` indexed by a countably generated filter converges weakly if
and only if the cumulative distribution functions converge pointwise at every continuity point of
the limiting cumulative distribution function (the Helly–Bray theorem). More generally, pointwise
convergence on any dense set of reals suffices: the half-open intervals `(a, b]` with endpoints in
that dense set form a π-system containing arbitrarily small neighborhoods of every point, and their
masses are differences of cumulative distribution functions, so Mathlib's portmanteau π-system
criterion `IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem` applies. Conversely, continuity
of `cdf ν` at `x` is equivalent to `ν {x} = 0`, which makes `Iic x` a `ν`-continuity set since its
boundary lies in `{x}`.

When the limiting law is atomless (`NullSingletonClass`), its cumulative distribution function is
continuous everywhere, so weak convergence and `MeasureTheory.TendstoInDistribution` are equivalent
to pointwise convergence of cumulative distribution functions at every real point.

## Main statements

* `MeasureTheory.ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt` — weak convergence
  implies convergence of `cdf` at every continuity point of the limiting `cdf`.
* `MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_cdf_of_dense` — pointwise `cdf` convergence
  on a dense set implies weak convergence along any countably generated filter.
* `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_continuousAt_tendsto_cdf` — **Helly–Bray
  theorem**: weak convergence on `ℝ` is equivalent to `cdf` convergence at continuity points of the
  limiting `cdf`.
* `MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_cdf` — for an atomless limit law, weak
  convergence is equivalent to pointwise `cdf` convergence everywhere.
* `MeasureTheory.FiniteMeasure.tendsto_of_tendsto_mass_of_tendsto_Iic_rat` — convergence of total
  masses and cumulative masses at rational points implies weak convergence of finite measures.
* `MeasureTheory.tendsto_setIntegral_Ioi_of_tendsto_measureReal_Ioi` — convergence of the masses of
  the half-lines `(x, ∞)`, `x ≥ r`, gives convergence of the integrals over `(r, ∞)` of bounded
  continuous functions.
* `MeasureTheory.tendsto_cdf_of_eventually_ae_le_iff_lt` — pointwise `cdf` convergence transferred
  across an eventual almost-everywhere sublevel equivalence `X i ω ≤ x ↔ Y i ω < α i` with
  `α i → x` at a continuity point of the limiting `cdf`.
* `MeasureTheory.tendstoInDistribution_iff_forall_continuousAt_tendsto_cdf` and
  `MeasureTheory.tendstoInDistribution_iff_tendsto_cdf` — counterparts for
  `MeasureTheory.TendstoInDistribution`.

## References

* Patrick Billingsley, *Convergence of Probability Measures*, 2nd edition, Wiley, 1999, §2.
* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. II, 2nd
  edition, Wiley, 1971, Chapter VIII, §1.
-/

public section

open Filter Function ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace MeasureTheory.ProbabilityMeasure

variable {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}

/-- Weak convergence of probability measures on `ℝ` implies convergence of cumulative distribution
functions at every continuity point of the limiting cumulative distribution function. -/
theorem tendsto_cdf_of_tendsto_of_continuousAt (h : Tendsto μs l (𝓝 μ)) {x : ℝ}
    (hx : ContinuousAt (cdf (μ : Measure ℝ)) x) :
    Tendsto (fun i ↦ cdf (μs i : Measure ℝ) x) l (𝓝 (cdf (μ : Measure ℝ) x)) := by
  have hnull : (μ : Measure ℝ) (frontier (Iic x)) = 0 :=
    measure_mono_null (frontier_Iic_subset x)
      ((Measure.continuousAt_cdf_iff (μ : Measure ℝ) x).1 hx)
  have hmeas := tendsto_measure_of_null_frontier_of_tendsto' h hnull
  simpa only [cdf_eq_real, Measure.real, Function.comp_def] using
    (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure ℝ) (Iic x))).comp hmeas

/-- Pointwise convergence of cumulative distribution functions on a dense subset of `ℝ` implies
weak convergence of probability measures along any countably generated filter. -/
theorem tendsto_of_tendsto_cdf_of_dense [l.IsCountablyGenerated] {D : Set ℝ} (hD : Dense D)
    (h : ∀ x ∈ D, Tendsto (fun i ↦ cdf (μs i : Measure ℝ) x) l (𝓝 (cdf (μ : Measure ℝ) x))) :
    Tendsto μs l (𝓝 μ) := by
  set S : Set (Set ℝ) := {s | ∃ a ∈ D, ∃ b ∈ D, s = Ioc a b}
  have hpi : IsPiSystem S := by
    rintro _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ _ ⟨a₂, ha₂, b₂, hb₂, rfl⟩ -
    exact ⟨max a₁ a₂, (max_choice a₁ a₂).elim (·.symm ▸ ha₁) (·.symm ▸ ha₂),
      min b₁ b₂, (min_choice b₁ b₂).elim (·.symm ▸ hb₁) (·.symm ▸ hb₂), Ioc_inter_Ioc⟩
  refine hpi.tendsto_probabilityMeasure_of_tendsto_of_mem ?_ ?_ ?_
  · rintro _ ⟨a, -, b, -, rfl⟩
    exact measurableSet_Ioc
  · intro u hu x hx
    obtain ⟨a', b', ⟨ha'x, hxb'⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hu.mem_nhds hx)
    obtain ⟨a, ⟨ha'a, hax⟩, haD⟩ := hD.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 ha'x)
    obtain ⟨b, ⟨hxb, hbb'⟩, hbD⟩ := hD.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 hxb')
    exact ⟨Ioc a b, ⟨a, haD, b, hbD, rfl⟩, Ioc_mem_nhds hax hxb,
      fun y hy ↦ hsub ⟨ha'a.trans hy.1, hy.2.trans_lt hbb'⟩⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    rcases le_or_gt a b with hab | hba
    · rw [← NNReal.tendsto_coe]
      have hcoe (ρ : ProbabilityMeasure ℝ) :
          (ρ (Ioc a b) : ℝ) = cdf (ρ : Measure ℝ) b - cdf (ρ : Measure ℝ) a := by
        rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn,
          (ρ : Measure ℝ).measureReal_Ioc_eq_cdf_sub hab]
      simpa only [hcoe] using (h b hb).sub (h a ha)
    · simp only [Ioc_eq_empty_of_le hba.le, coeFn_empty]
      exact tendsto_const_nhds

/-- **Helly–Bray theorem.** Along a countably generated filter, probability measures on `ℝ`
converge weakly if and only if their cumulative distribution functions converge pointwise at every
continuity point of the limiting cumulative distribution function. -/
theorem tendsto_iff_forall_continuousAt_tendsto_cdf [l.IsCountablyGenerated] :
    Tendsto μs l (𝓝 μ) ↔
      ∀ x, ContinuousAt (cdf (μ : Measure ℝ)) x →
        Tendsto (fun i ↦ cdf (μs i : Measure ℝ) x) l (𝓝 (cdf (μ : Measure ℝ) x)) where
  mp h _ hx := tendsto_cdf_of_tendsto_of_continuousAt h hx
  mpr h :=
    tendsto_of_tendsto_cdf_of_dense (dense_setOf_continuousAt_cdf (μ : Measure ℝ)) h

/-- When the limiting law has no atoms, weak convergence of probability measures on `ℝ` along a
countably generated filter is equivalent to pointwise convergence of cumulative distribution
functions everywhere. -/
theorem tendsto_iff_tendsto_cdf [l.IsCountablyGenerated]
    [NullSingletonClass (μ : Measure ℝ)] :
    Tendsto μs l (𝓝 μ) ↔
      ∀ x, Tendsto (fun i ↦ cdf (μs i : Measure ℝ) x) l (𝓝 (cdf (μ : Measure ℝ) x)) := by
  rw [tendsto_iff_forall_continuousAt_tendsto_cdf]
  exact ⟨fun h x ↦ h x (Measure.continuous_cdf_of_noAtoms (μ : Measure ℝ)).continuousAt,
    fun h x _ ↦ h x⟩

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory

open FiniteMeasure in
/-- Finite measures on the real line converge weakly if their total masses and their cumulative
masses at rational points converge to those of the limiting measure. -/
theorem FiniteMeasure.tendsto_of_tendsto_mass_of_tendsto_Iic_rat {ι : Type*} {l : Filter ι}
    {μs : ι → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ}
    (hm : Tendsto (fun i ↦ (μs i).mass) l (𝓝 μ.mass))
    (h : ∀ q : ℚ, Tendsto (fun i ↦ μs i (Iic (q : ℝ))) l (𝓝 (μ (Iic (q : ℝ))))) :
    Tendsto μs l (𝓝 μ) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · exact tendsto_zero_of_tendsto_zero_mass (by simpa only [zero_mass] using hm)
  -- The filter testing only the total mass and rational cutoffs is countably generated.
  let massData (ν : FiniteMeasure ℝ) := (ν.mass, fun q : ℚ ↦ ν (Iic (q : ℝ)))
  let L := Filter.comap massData (𝓝 (massData μ))
  have : L.IsCountablyGenerated :=
    inferInstanceAs (Filter.comap massData (𝓝 (massData μ))).IsCountablyGenerated
  have hL : Tendsto massData L (𝓝 (massData μ)) := tendsto_comap
  suffices hlim : Tendsto id L (𝓝 μ) from
    hlim.comp (tendsto_comap_iff.2 (hm.prodMk_nhds (tendsto_pi_nhds.2 h)))
  have hmL : Tendsto (fun ν : FiniteMeasure ℝ ↦ ν.mass) L (𝓝 μ.mass) :=
    (continuous_fst.tendsto _).comp hL
  have hmass := (mass_ne_zero_iff μ).2 hμ
  refine (tendsto_normalize_iff_tendsto hμ).1 ⟨?_, hmL⟩
  apply ProbabilityMeasure.tendsto_of_tendsto_cdf_of_dense Rat.denseRange_cast
  rintro _ ⟨q, rfl⟩
  simp only [cdf_eq_real, ProbabilityMeasure.measureReal_eq_coe_coeFn, NNReal.tendsto_coe]
  rw [normalize_eq_of_ne_zero _ hμ]
  have hq := tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hL) q
  refine ((hmL.inv₀ hmass).mul hq).congr' ?_
  filter_upwards [hmL.eventually_ne hmass] with ν hν
  exact (ν.normalize_eq_of_ne_zero ((mass_ne_zero_iff ν).1 hν) _).symm

/-- Let measures `ν i` and `ν₀` on `ℝ` give finite mass to `(r, ∞)`. If the masses of the
half-lines `(x, ∞)` converge for every `x ≥ r`, then so do the integrals over `(r, ∞)` of every
bounded continuous function. -/
theorem tendsto_setIntegral_Ioi_of_tendsto_measureReal_Ioi {ι : Type*} {l : Filter ι}
    {ν : ι → Measure ℝ} {ν₀ : Measure ℝ} {r : ℝ} (hν : ∀ i, ν i (Ioi r) ≠ ∞) (hν₀ : ν₀ (Ioi r) ≠ ∞)
    (h : ∀ x ≥ r, Tendsto (fun i ↦ (ν i).real (Ioi x)) l (𝓝 (ν₀.real (Ioi x))))
    (f : ℝ →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ x in Ioi r, f x ∂ν i) l (𝓝 (∫ x in Ioi r, f x ∂ν₀)) := by
  have (i : ι) : IsFiniteMeasure ((ν i).restrict (Ioi r)) := isFiniteMeasure_restrict.2 (hν i)
  have : IsFiniteMeasure (ν₀.restrict (Ioi r)) := isFiniteMeasure_restrict.2 hν₀
  let ρ (i : ι) : FiniteMeasure ℝ := ⟨(ν i).restrict (Ioi r), inferInstance⟩
  let ρ₀ : FiniteMeasure ℝ := ⟨ν₀.restrict (Ioi r), inferInstance⟩
  suffices Tendsto ρ l (𝓝 ρ₀) from FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 this f
  refine FiniteMeasure.tendsto_of_tendsto_mass_of_tendsto_Iic_rat ?_ fun q ↦ ?_
  · simp only [← NNReal.tendsto_coe, FiniteMeasure.mass,
      ← FiniteMeasure.measureReal_eq_coe_coeFn]
    simpa [ρ, ρ₀] using h r le_rfl
  · -- `(r, ∞) ∩ (-∞, q]` is the difference of the half-lines `(r, ∞)` and `(max r q, ∞)`.
    have hIic (m : Measure ℝ) (hm : m (Ioi r) ≠ ∞) :
        (m.restrict (Ioi r)).real (Iic (q : ℝ)) = m.real (Ioi r) - m.real (Ioi (max r q)) := by
      have hsub : Ioi (max r q) ⊆ Ioi r := Ioi_subset_Ioi (le_max_left r q)
      rw [measureReal_restrict_apply measurableSet_Iic,
        ← measureReal_sdiff hsub measurableSet_Ioi hm]
      congr 1
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Ioi, Set.mem_sdiff, max_lt_iff, not_and, not_lt]
      tauto
    simp only [← NNReal.tendsto_coe, ← FiniteMeasure.measureReal_eq_coe_coeFn]
    simpa only [ρ, ρ₀, FiniteMeasure.toMeasure_mk, hIic _ (hν _), hIic _ hν₀] using
      (h r le_rfl).sub (h _ (le_max_left r q))

variable {ι Ω' : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  {X : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {l : Filter ι}

/-- If `X i ω ≤ x` is eventually almost everywhere equivalent to `Y i ω < α i` with `α i → x`,
and the cumulative distribution functions of `Y i` converge pointwise to a function `Φ` continuous
at `x`, then `cdf ((μ i).map (X i)) x` converges to `Φ x`. -/
theorem tendsto_cdf_of_eventually_ae_le_iff_lt {Y : (i : ι) → Ω i → ℝ} {α : ι → ℝ}
    {Φ : ℝ → ℝ} {x : ℝ} (hX : ∀ i, AEMeasurable (X i) (μ i))
    (hY : ∀ i, AEMeasurable (Y i) (μ i)) (hΦ : ContinuousAt Φ x) (hα : Tendsto α l (𝓝 x))
    (hY_cdf : ∀ y, Tendsto (fun i ↦ cdf ((μ i).map (Y i)) y) l (𝓝 (Φ y)))
    (hinv : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, X i ω ≤ x ↔ Y i ω < α i) :
    Tendsto (fun i ↦ cdf ((μ i).map (X i)) x) l (𝓝 (Φ x)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨z, hzx, haΦz⟩ := (hΦ.eventually (lt_mem_nhds ha)).exists_lt
    filter_upwards [hinv, (tendsto_order.1 hα).1 z hzx,
      (tendsto_order.1 (hY_cdf z)).1 a haΦz] with i hi hαz hY_gt
    refine hY_gt.trans_le ?_
    rw [Measure.cdf_map (μ i) (Y i) (hY i) z, Measure.cdf_map (μ i) (X i) (hX i) x,
      measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top (μ i) _) (measure_mono_ae ?_)
    filter_upwards [hi] with ω hω hYz
    exact hω.2 (lt_of_le_of_lt hYz hαz)
  · obtain ⟨y, hxy, hΦyb⟩ := (hΦ.eventually (gt_mem_nhds hb)).exists_gt
    filter_upwards [hinv, (tendsto_order.1 hα).2 y hxy,
      (tendsto_order.1 (hY_cdf y)).2 b hΦyb] with i hi hαy hY_lt
    refine lt_of_le_of_lt ?_ hY_lt
    rw [Measure.cdf_map (μ i) (X i) (hX i) x, Measure.cdf_map (μ i) (Y i) (hY i) y,
      measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top (μ i) _) (measure_mono_ae ?_)
    filter_upwards [hi] with ω hω hXx
    exact (hω.1 hXx).le.trans hαy.le

/-- Convergence in distribution of real random variables implies convergence of cumulative
distribution functions at every continuity point of the limiting cumulative distribution
function. -/
protected theorem TendstoInDistribution.tendsto_cdf_of_continuousAt
    (h : TendstoInDistribution X l Z μ μ') {x : ℝ} (hx : ContinuousAt (cdf (μ'.map Z)) x) :
    Tendsto (fun i ↦ cdf ((μ i).map (X i)) x) l (𝓝 (cdf (μ'.map Z) x)) :=
  ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt h.tendsto hx

/-- Pointwise convergence of the cumulative distribution functions of real random variables on a
dense set implies convergence in distribution along any countably generated filter. -/
protected theorem TendstoInDistribution.of_tendsto_cdf_of_dense [l.IsCountablyGenerated]
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (hZ : AEMeasurable Z μ') {D : Set ℝ} (hD : Dense D)
    (h : ∀ x ∈ D, Tendsto (fun i ↦ cdf ((μ i).map (X i)) x) l (𝓝 (cdf (μ'.map Z) x))) :
    TendstoInDistribution X l Z μ μ' where
  forall_aemeasurable := hX
  aemeasurable_limit := hZ
  tendsto := ProbabilityMeasure.tendsto_of_tendsto_cdf_of_dense hD h

/-- Along a countably generated filter, real random variables converge in distribution if and only
if their cumulative distribution functions converge at every continuity point of the limiting
cumulative distribution function. -/
theorem tendstoInDistribution_iff_forall_continuousAt_tendsto_cdf [l.IsCountablyGenerated]
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (hZ : AEMeasurable Z μ') :
    TendstoInDistribution X l Z μ μ' ↔
      ∀ x, ContinuousAt (cdf (μ'.map Z)) x →
        Tendsto (fun i ↦ cdf ((μ i).map (X i)) x) l (𝓝 (cdf (μ'.map Z) x)) where
  mp h _ hx := h.tendsto_cdf_of_continuousAt hx
  mpr h :=
    TendstoInDistribution.of_tendsto_cdf_of_dense hX hZ
      (dense_setOf_continuousAt_cdf (μ'.map Z)) h

/-- If a family of real random variables converges in distribution to a limit whose law has no
atoms, the cumulative distribution functions converge pointwise everywhere. -/
protected theorem TendstoInDistribution.tendsto_cdf [NullSingletonClass (μ'.map Z)]
    (h : TendstoInDistribution X l Z μ μ') (x : ℝ) :
    Tendsto (fun i ↦ cdf ((μ i).map (X i)) x) l (𝓝 (cdf (μ'.map Z) x)) :=
  h.tendsto_cdf_of_continuousAt (Measure.continuous_cdf_of_noAtoms (μ'.map Z)).continuousAt

/-- Pointwise convergence everywhere of cumulative distribution functions implies convergence in
distribution along any countably generated filter. -/
protected theorem TendstoInDistribution.of_tendsto_cdf [l.IsCountablyGenerated]
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (hZ : AEMeasurable Z μ')
    (h : ∀ x, Tendsto (fun i ↦ cdf ((μ i).map (X i)) x) l (𝓝 (cdf (μ'.map Z) x))) :
    TendstoInDistribution X l Z μ μ' :=
  TendstoInDistribution.of_tendsto_cdf_of_dense hX hZ dense_univ fun x _ ↦ h x

/-- When the limiting law has no atoms, convergence in distribution of real random variables along
a countably generated filter is equivalent to pointwise convergence of their cumulative
distribution functions everywhere. -/
theorem tendstoInDistribution_iff_tendsto_cdf [l.IsCountablyGenerated]
    [NullSingletonClass (μ'.map Z)]
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (hZ : AEMeasurable Z μ') :
    TendstoInDistribution X l Z μ μ' ↔
      ∀ x, Tendsto (fun i ↦ cdf ((μ i).map (X i)) x) l (𝓝 (cdf (μ'.map Z) x)) where
  mp := TendstoInDistribution.tendsto_cdf
  mpr := TendstoInDistribution.of_tendsto_cdf hX hZ

end MeasureTheory
