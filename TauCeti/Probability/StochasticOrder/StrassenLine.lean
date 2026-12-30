/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.Probability.StochasticOrder.Convex
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import TauCeti.Algebra.Order.Group.MinMax
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Continuous
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.TruncatedMoment
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Disintegration
import TauCeti.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.StochasticOrder.MeanPooling
import TauCeti.Probability.StochasticOrder.Strassen

/-!
# Strassen's theorem for the convex order on the line

For probability measures `μ, ν` on `ℝ`, where `ν` has finite first moment, `μ` is below `ν` in the
convex order exactly when `ν` arises from `μ` by a martingale transition: there is a Markov kernel
`κ` with `ν = κ ∘ₘ μ` such that, for `μ`-almost every `x`, the law `κ x` is integrable with mean `x`
(`TauCeti.convexOrderLE_iff_exists_martingale_kernel`).

If there is such a kernel, the order follows from Jensen's inequality for each `κ x`. For the
converse, `TauCeti.exists_dilation_of_convexOrder` gives the kernel for laws on a compact set. In
general, the laws are approximated by laws of bounded support:

* the mass of `μ` outside `[-n, n]` is pooled at its mean, which gives a law `μₙ ≤cx μ`;
* the mass of `ν` on each of the tails `(R, ∞)` and `(-∞, -R)` is pooled at its mean, which gives a
  law `νₙ ≤cx ν`. This does not change the stop-loss transform on `[-R, R]`, so `μₙ ≤cx νₙ` once
  `[-R, R]` carries `μₙ`.

The joint laws of the kernels for `μₙ, νₙ` have a weak limit point, which is a coupling of `μ` and
`ν`. The martingale property is `∫ (y - x) g(x) = 0` for every bounded continuous `g`. It passes to
the limit because the functions `(|x| - K)⁺` are convex, so that their integrals under `μₙ` and `νₙ`
are at most the one under `ν`, which tends to `0` as `K → ∞`. The conditional kernel of the
limit coupling is the kernel sought.

## Main results

* `TauCeti.convexOrderLE_iff_exists_martingale_kernel`: Strassen's theorem on the line.

## References

* V. Strassen, *The existence of probability measures with given marginals*, Ann. Math. Statist.
  36 (1965), 423–439, Theorem 8.
* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Theorem 3.A.4, p. 112.
* A. W. Marshall, I. Olkin and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer, 2011, 17.C.12, p. 719.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BoundedContinuousFunction

namespace TauCeti

variable {μ ν : Measure ℝ}

/-- If the convex order holds between laws carried by a compact set, there is a coupling `π` of
them with `∫ (y - x) g(x) dπ = 0` for every bounded continuous `g`. -/
private theorem ConvexOrderLE.exists_isCoupling_of_isCompact [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ConvexOrderLE μ ν) {K : Set ℝ} (hK : IsCompact K)
    (hμK : μ Kᶜ = 0) (hνK : ν Kᶜ = 0) :
    ∃ π : ProbabilityMeasure (ℝ × ℝ), IsCoupling π.toMeasure μ ν ∧
      ∀ g : ℝ →ᵇ ℝ, ∫ z, g z.1 * (z.2 - z.1) ∂π.toMeasure = 0 := by
  have hint {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hρ : ρ Kᶜ = 0) {ψ : ℝ → ℝ}
      (hψ : Continuous ψ) : Integrable ψ ρ := by
    have := hψ.continuousOn.integrableOn_compact (μ := ρ) hK
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hρ)] at this
  obtain ⟨κ, hκ, hν, -, hmean⟩ := exists_dilation_of_convexOrder hK μ ν hμK hνK
    fun ψ hψ hc ↦ h.integral_le hψ (hint hμK hc) (hint hνK hc)
  have hπ : IsCoupling (μ ⊗ₘ κ) μ ν := (isCoupling_compProd_iff μ κ).2 hν.symm
  refine ⟨⟨μ ⊗ₘ κ, inferInstance⟩, hπ, fun g ↦ ?_⟩
  have h1 : Integrable (fun z : ℝ × ℝ ↦ z.1) (μ ⊗ₘ κ) :=
    hπ.measurePreserving_fst.integrable_comp_of_integrable h.integrable_left
  have h2 : Integrable (fun z : ℝ × ℝ ↦ z.2) (μ ⊗ₘ κ) :=
    hπ.measurePreserving_snd.integrable_comp_of_integrable h.integrable_right
  have hg : Integrable (fun z : ℝ × ℝ ↦ g z.1 * (z.2 - z.1)) (μ ⊗ₘ κ) :=
    (h2.sub h1).bdd_mul (c := ‖g‖) (by fun_prop) (ae_of_all _ fun z ↦ g.norm_coe_le_norm z.1)
  rw [ProbabilityMeasure.coe_mk, Measure.integral_compProd hg]
  refine integral_eq_zero_of_ae ?_
  have hκi := Measure.ae_integrable_of_integrable_comp (hν ▸ h.integrable_right)
  filter_upwards [hmean, hκi] with x hx hix
  rw [integral_const_mul, integral_sub (f := fun y ↦ y) hix (integrable_const x), hx]
  simp

/-- The convex order orders the integrals of the convex functions `(|x| - K)⁺`, `K ≥ 0`. -/
private theorem ConvexOrderLE.lintegral_abs_sub_le (h : ConvexOrderLE μ ν) {K : ℝ} (hK : 0 ≤ K) :
    ∫⁻ x, ENNReal.ofReal (max (|x| - K) 0) ∂μ ≤ ∫⁻ y, ENNReal.ofReal (max (|y| - K) 0) ∂ν := by
  have hconv : ConvexOn ℝ univ fun x : ℝ ↦ max (|x| - K) 0 :=
    ((convexOn_norm (E := ℝ) convex_univ).add_const (-K)).sup (convexOn_const 0 convex_univ)
  have h0 {ρ : Measure ℝ} : 0 ≤ᵐ[ρ] fun x ↦ max (|x| - K) 0 := ae_of_all _ fun _ ↦ le_max_right _ _
  have hμ := Integrable.max_abs_sub (g := fun x ↦ x) h.integrable_left hK
  have hν := Integrable.max_abs_sub (g := fun x ↦ x) h.integrable_right hK
  rw [← ofReal_integral_eq_lintegral_ofReal hμ h0, ← ofReal_integral_eq_lintegral_ofReal hν h0]
  exact ENNReal.ofReal_le_ofReal (h.integral_le hconv hμ hν)

/-- If the integrals of `(|z.1| - K)⁺` and `(|z.2| - K)⁺` under `π` are at most the one of
`(|y| - K)⁺` under `ν`, truncating both coordinates to `[-K, K]` changes `∫ (y - x) g(x) dπ` by at
most `2 ‖g‖ ∫ (|y| - K)⁺ dν`. -/
private theorem abs_integral_mul_sub_le {π : Measure (ℝ × ℝ)} (hν : Integrable id ν) {K : ℝ}
    (hK : 0 ≤ K) (h₁ : ∫⁻ z, ENNReal.ofReal (max (|z.1| - K) 0) ∂π ≤
      ∫⁻ y, ENNReal.ofReal (max (|y| - K) 0) ∂ν)
    (h₂ : ∫⁻ z, ENNReal.ofReal (max (|z.2| - K) 0) ∂π ≤
      ∫⁻ y, ENNReal.ofReal (max (|y| - K) 0) ∂ν) (g : ℝ →ᵇ ℝ) :
    |∫ z, g z.1 * (z.2 - z.1) ∂π -
        ∫ z, g z.1 * (max (-K) (min K z.2) - max (-K) (min K z.1)) ∂π| ≤
      2 * ‖g‖ * ∫ y, max (|y| - K) 0 ∂ν := by
  have hKν := Integrable.max_abs_sub (g := fun x ↦ x) hν hK
  have h0 : 0 ≤ ∫ y, max (|y| - K) 0 ∂ν := integral_nonneg fun _ ↦ le_max_right _ _
  have key {f : ℝ × ℝ → ℝ} (hf : Continuous f) (h : ∫⁻ z, ENNReal.ofReal (max (|f z| - K) 0) ∂π ≤
      ∫⁻ y, ENNReal.ofReal (max (|y| - K) 0) ∂ν) : Integrable (fun z ↦ max (|f z| - K) 0) π ∧
        ∫ z, max (|f z| - K) 0 ∂π ≤ ∫ y, max (|y| - K) 0 ∂ν := by
    have hi : Integrable (fun z ↦ max (|f z| - K) 0) π :=
      (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun _ ↦
        le_max_right _ _)).1 (ne_top_of_le_ne_top hKν.lintegral_lt_top.ne h)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ le_max_right _ _),
      ← ofReal_integral_eq_lintegral_ofReal hKν (ae_of_all _ fun _ ↦ le_max_right _ _),
      ENNReal.ofReal_le_ofReal_iff h0] at h
    exact ⟨hi, h⟩
  obtain ⟨e1, l1⟩ := key continuous_fst h₁
  obtain ⟨e2, l2⟩ := key continuous_snd h₂
  have hle (z : ℝ × ℝ) : ‖g z.1 * (z.2 - z.1) -
      g z.1 * (max (-K) (min K z.2) - max (-K) (min K z.1))‖ ≤
        ‖g‖ * (max (|z.2| - K) 0 + max (|z.1| - K) 0) := by
    rw [← mul_sub, norm_mul, sub_sub_sub_comm]
    exact mul_le_mul (g.norm_coe_le_norm _)
      ((abs_sub _ _).trans (add_le_add (abs_sub_max_min_le K _) (abs_sub_max_min_le K _)))
      (norm_nonneg _) (norm_nonneg _)
  have hbd : Integrable (fun z : ℝ × ℝ ↦
      ‖g‖ * (max (|z.2| - K) 0 + max (|z.1| - K) 0)) π := (e2.add e1).const_mul ‖g‖
  have hd : Integrable (fun z : ℝ × ℝ ↦ g z.1 * (z.2 - z.1) -
      g z.1 * (max (-K) (min K z.2) - max (-K) (min K z.1))) π :=
    hbd.mono' (by fun_prop) (ae_of_all _ hle)
  by_cases hi : Integrable (fun z : ℝ × ℝ ↦ g z.1 * (z.2 - z.1)) π
  · rw [← integral_sub hi ((hi.sub hd).congr (.of_forall fun z ↦ sub_sub_cancel _ _)),
      ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hbd (ae_of_all _ hle)).trans ?_
    rw [integral_const_mul, integral_add e2 e1, two_mul, add_mul, ← mul_add]
    gcongr
  · -- The two integrals exist together.
    rw [integral_undef hi, integral_undef fun h ↦ hi ((hd.add h).congr
      (.of_forall fun z ↦ sub_add_cancel _ _)), sub_zero, abs_zero]
    positivity

/-- **Weak convergence of couplings with uniformly small tails.** Let `πᵢ → π` weakly, and let the
integrals of `(|z.1| - K)⁺` and `(|z.2| - K)⁺` under every `πᵢ` be at most the one of `(|y| - K)⁺`
under a measure `ν` with finite first moment. Then `∫ (y - x) g(x) dπᵢ → ∫ (y - x) g(x) dπ`. -/
private theorem tendsto_integral_mul_sub {ι : Type*} {l : Filter ι} (hν : Integrable id ν)
    {πs : ι → ProbabilityMeasure (ℝ × ℝ)} {π : ProbabilityMeasure (ℝ × ℝ)}
    (hlim : Tendsto πs l (𝓝 π))
    (h₁ : ∀ i, ∀ K, 0 ≤ K → ∫⁻ z, ENNReal.ofReal (max (|z.1| - K) 0) ∂(πs i).toMeasure ≤
      ∫⁻ y, ENNReal.ofReal (max (|y| - K) 0) ∂ν)
    (h₂ : ∀ i, ∀ K, 0 ≤ K → ∫⁻ z, ENNReal.ofReal (max (|z.2| - K) 0) ∂(πs i).toMeasure ≤
      ∫⁻ y, ENNReal.ofReal (max (|y| - K) 0) ∂ν) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ z, g z.1 * (z.2 - z.1) ∂(πs i).toMeasure) l
      (𝓝 (∫ z, g z.1 * (z.2 - z.1) ∂π.toMeasure)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  -- The bounds on the tails pass to the limit.
  have hfatou {f : ℝ × ℝ → ℝ} (hf : Continuous f) {K : ℝ}
      (h : ∀ i, ∫⁻ z, ENNReal.ofReal (max (|f z| - K) 0) ∂(πs i).toMeasure ≤
        ∫⁻ y, ENNReal.ofReal (max (|y| - K) 0) ∂ν) :
      ∫⁻ z, ENNReal.ofReal (max (|f z| - K) 0) ∂π.toMeasure ≤
        ∫⁻ y, ENNReal.ofReal (max (|y| - K) 0) ∂ν :=
    (Measure.lintegral_le_liminf_lintegral_of_forall_isOpen_le_liminf (fun _ hU ↦
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hU) (by fun_prop)).trans
        (liminf_le_of_frequently_le' (.of_forall h))
  have h0 := (Integrable.tendsto_integral_max_abs_sub (g := fun x ↦ x) hν).const_mul (2 * ‖g‖)
  rw [mul_zero] at h0
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨K, hKε, hK⟩ := ((h0.eventually_lt_const (show 0 < ε / 3 by positivity)).and
    (eventually_ge_atTop 0)).exists
  let F : ℝ × ℝ →ᵇ ℝ := .ofNormedAddCommGroup
    (fun z ↦ g z.1 * (max (-K) (min K z.2) - max (-K) (min K z.1))) (by fun_prop)
    (‖g‖ * (|K| + |K|)) fun z ↦ by
      rw [norm_mul]
      gcongr
      · exact g.norm_coe_le_norm _
      · exact (abs_sub _ _).trans (add_le_add (abs_max_min_le K _) (abs_max_min_le K _))
  have hF := Metric.tendsto_nhds.1
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim F) (ε / 3) (by positivity)
  have hπ := abs_integral_mul_sub_le hν hK (hfatou continuous_fst fun i ↦ h₁ i K hK)
    (hfatou continuous_snd fun i ↦ h₂ i K hK) g
  filter_upwards [hF] with i hi
  have hπs := abs_integral_mul_sub_le hν hK (h₁ i K hK) (h₂ i K hK) g
  rw [Real.dist_eq, abs_lt] at hi ⊢
  simp only [F, BoundedContinuousFunction.coe_ofNormedAddCommGroup] at hi
  rw [abs_le] at hπ hπs
  constructor <;> linarith

/-- If a law `μ` carried by `[-R, R]` is below `ν` in the convex order, its stop-loss transform
stays below the one of `ν` when the mass of `ν` on `(R, ∞)` and then the mass on `(-∞, -R)` are
pooled at their means. -/
private theorem ConvexOrderLE.integral_max_sub_zero_le_map_meanPooling_tails [IsFiniteMeasure ν]
    (h : ConvexOrderLE μ ν) {R : ℝ} (hμR : ∀ᵐ x ∂μ, |x| ≤ R) (t : ℝ) :
    ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂((ν.map (meanPooling ν (Ioi R))).map
      (meanPooling (ν.map (meanPooling ν (Ioi R))) (Iio (-R)))) := by
  set ν₁ := ν.map (meanPooling ν (Ioi R))
  have : IsFiniteMeasure ν₁ := Measure.isFiniteMeasure_map ν _
  have hle₁ : ConvexOrderLE ν₁ ν :=
    convexOrderLE_map_meanPooling h.integrable_right measurableSet_Ioi
  have hle₂ := convexOrderLE_map_meanPooling hle₁.integrable_left (measurableSet_Iio (a := -R))
  rcases lt_or_ge R t with ht | ht
  · -- Above `R` the smaller law has no mass.
    rw [integral_eq_zero_of_ae (f := fun x ↦ max (x - t) 0) (hμR.mono fun x hx ↦
      max_eq_right (sub_nonpos.2 ((abs_le.1 hx).2.trans ht.le)))]
    exact integral_nonneg fun x ↦ le_max_right _ _
  rcases lt_or_ge t (-R) with ht' | ht'
  · -- Below `-R` the stop-loss transform of the smaller law is `∫ (x - t)`, if `μ` is finite.
    by_cases hi : Integrable (fun x ↦ max (x - t) 0) μ
    · have : IsFiniteMeasure μ := by
        refine (integrable_const_iff_isFiniteMeasure (sub_pos.2 ht').ne').1
          (hi.mono' aestronglyMeasurable_const (hμR.mono fun x hx ↦ ?_))
        rw [Real.norm_of_nonneg (sub_pos.2 ht').le]
        exact (sub_le_sub_right (abs_le.1 hx).1 t).trans (le_max_left _ _)
      calc _ = ∫ x, (x - t) ∂μ :=
            integral_congr_ae (hμR.mono fun x hx ↦
              max_eq_left (by linarith [(abs_le.1 hx).1]))
        _ = ∫ x, (x - t) ∂ν₁.map (meanPooling ν₁ (Iio (-R))) := by
            rw [integral_sub (f := fun x ↦ x) h.integrable_left (integrable_const t),
              integral_sub (f := fun x ↦ x) hle₂.integrable_left (integrable_const t),
              h.integral_id_eq, hle₂.integral_id_eq, hle₁.integral_id_eq, integral_const,
              integral_const, h.measureReal_univ_eq, hle₂.measureReal_univ_eq,
              hle₁.measureReal_univ_eq]
        _ ≤ _ := integral_mono (hle₂.integrable_left.sub (integrable_const t))
            (hle₂.integrable_left.sub (integrable_const t)).pos_part fun x ↦ le_max_left _ _
    · rw [integral_undef hi]
      exact integral_nonneg fun x ↦ le_max_right _ _
  · -- In between, pooling the tails of `ν` does not change its stop-loss transform.
    rw [integral_max_sub_zero_map_meanPooling hle₁.integrable_left measurableSet_Iio
        (.inr (Iio_subset_Iic_self.trans (Iic_subset_Iic.2 ht'))),
      integral_max_sub_zero_map_meanPooling h.integrable_right measurableSet_Ioi
        (.inl (Ioi_subset_Ici_self.trans (Ici_subset_Ici.2 ht)))]
    exact h.integral_max_sub_zero_le t

/-- Approximation of two laws in the convex order by laws of bounded support: for every `n` there
are measurable maps `S`, `T` of bounded range that fix the points of `[-n, n]`, such that the image
of `μ` under `S` and the image of `ν` under `T` are laws, the first is below the second, and the
second is below `ν`. -/
private theorem ConvexOrderLE.exists_bounded_approx [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ConvexOrderLE μ ν) (n : ℕ) :
    ∃ S T : ℝ → ℝ, Measurable S ∧ Measurable T ∧
      (∀ x, |x| ≤ (n : ℝ) → S x = x) ∧ (∀ x, |x| ≤ (n : ℝ) → T x = x) ∧
      (∃ C, ∀ x, |S x| ≤ C ∧ |T x| ≤ C) ∧
      IsProbabilityMeasure (μ.map S) ∧ IsProbabilityMeasure (ν.map T) ∧
      ConvexOrderLE (μ.map S) (ν.map T) ∧ ConvexOrderLE (ν.map T) ν := by
  -- `S` pools the complement of `[-n, n]`; `T` pools `(R, ∞)` and then `(-∞, -R)`.
  set s : Set ℝ := (Icc (-n : ℝ) n)ᶜ
  have hsm : MeasurableSet s := measurableSet_Icc.compl
  set R : ℝ := max n |⨍ y in s, y ∂μ|
  have hnR : (n : ℝ) ≤ R := le_max_left _ _
  have hSR (x : ℝ) : |meanPooling μ s x| ≤ R :=
    abs_meanPooling_le (le_max_right _ _) fun hx ↦ (abs_le.2 (notMem_compl_iff.1 hx)).trans hnR
  have hT₁ := measurable_meanPooling (μ := ν) (measurableSet_Ioi (a := R))
  set ν₁ := ν.map (meanPooling ν (Ioi R))
  have hT₂ := measurable_meanPooling (μ := ν₁) (measurableSet_Iio (a := -R))
  have : IsProbabilityMeasure ν₁ :=
    (Measure.isProbabilityMeasure_map_iff hT₁.aemeasurable).2 inferInstance
  have hT : ν.map (meanPooling ν₁ (Iio (-R)) ∘ meanPooling ν (Ioi R)) =
      ν₁.map (meanPooling ν₁ (Iio (-R))) := (Measure.map_map hT₂ hT₁).symm
  have : IsProbabilityMeasure (μ.map (meanPooling μ s)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_meanPooling hsm).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (ν₁.map (meanPooling ν₁ (Iio (-R)))) :=
    (Measure.isProbabilityMeasure_map_iff hT₂.aemeasurable).2 inferInstance
  have hle₁ : ConvexOrderLE ν₁ ν := convexOrderLE_map_meanPooling h.integrable_right
    measurableSet_Ioi
  have hle₂ := convexOrderLE_map_meanPooling hle₁.integrable_left (measurableSet_Iio (a := -R))
  have hSμ := convexOrderLE_map_meanPooling h.integrable_left hsm
  have hSν := hSμ.trans h
  refine ⟨meanPooling μ s, meanPooling ν₁ (Iio (-R)) ∘ meanPooling ν (Ioi R),
    measurable_meanPooling hsm, hT₂.comp hT₁, fun x hx ↦ ?_, fun x hx ↦ ?_,
    ⟨max R (max |⨍ y in Ioi R, y ∂ν| |⨍ y in Iio (-R), y ∂ν₁|), fun x ↦
      ⟨(hSR x).trans (le_max_left _ _), ?_⟩⟩, inferInstance, hT ▸ inferInstance, ?_,
    hT ▸ hle₂.trans hle₁⟩
  · exact meanPooling_of_notMem (notMem_compl_iff.2 (abs_le.1 hx))
  · have hx' := abs_le.1 (hx.trans hnR)
    rw [Function.comp_apply, meanPooling_of_notMem (s := Ioi R) (notMem_Ioi.2 hx'.2),
      meanPooling_of_notMem (notMem_Iio.2 hx'.1)]
  · refine abs_meanPooling_le (by simp) fun hx₂ ↦ abs_le.2 ⟨?_, ?_⟩
    · exact (neg_le_neg (le_max_left _ _)).trans (notMem_Iio.1 hx₂)
    · by_cases hx : x ∈ Ioi R
      · rw [meanPooling_of_mem hx]
        exact (le_abs_self _).trans (by simp)
      · rw [meanPooling_of_notMem hx]
        exact (notMem_Ioi.1 hx).trans (le_max_left _ _)
  · rw [hT]
    exact convexOrderLE_iff_stopLoss.2 ⟨hSμ.integrable_left, hle₂.integrable_left,
      hSν.integral_id_eq.trans (hle₂.trans hle₁).integral_id_eq.symm,
      hSν.integral_max_sub_zero_le_map_meanPooling_tails ((ae_map_iff
        (measurable_meanPooling hsm).aemeasurable (by measurability)).2 (ae_of_all _ hSR))⟩

/-- If the convex order holds between two probability measures, there is a coupling `π` of them
with `∫ (y - x) g(x) dπ = 0` for every bounded continuous `g`. -/
private theorem ConvexOrderLE.exists_isCoupling [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ConvexOrderLE μ ν) :
    ∃ π : ProbabilityMeasure (ℝ × ℝ), IsCoupling π.toMeasure μ ν ∧
      ∀ g : ℝ →ᵇ ℝ, ∫ z, g z.1 * (z.2 - z.1) ∂π.toMeasure = 0 := by
  choose S T hS hT hSx hTx hC hSp hTp hST hTν using h.exists_bounded_approx
  have hex (n : ℕ) : ∃ π : ProbabilityMeasure (ℝ × ℝ),
      IsCoupling π.toMeasure (μ.map (S n)) (ν.map (T n)) ∧
        ∀ g : ℝ →ᵇ ℝ, ∫ z, g z.1 * (z.2 - z.1) ∂π.toMeasure = 0 := by
    obtain ⟨C, hC⟩ := hC n
    refine (hST n).exists_isCoupling_of_isCompact (isCompact_Icc (a := -C) (b := C)) ?_ ?_
    · rw [Measure.map_apply (hS n) measurableSet_Icc.compl, preimage_compl,
        eq_univ_of_forall (s := S n ⁻¹' Icc (-C) C) fun x ↦ abs_le.1 (hC x).1,
        compl_univ, measure_empty]
    · rw [Measure.map_apply (hT n) measurableSet_Icc.compl, preimage_compl,
        eq_univ_of_forall (s := T n ⁻¹' Icc (-C) C) fun x ↦ abs_le.1 (hC x).2,
        compl_univ, measure_empty]
  choose πs hπs hg using hex
  -- The approximating maps are eventually the identity at each point, so the laws converge weakly.
  have hw {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {V : ℕ → ℝ → ℝ} (hV : ∀ n, Measurable (V n))
      (hVx : ∀ (n : ℕ) (x : ℝ), |x| ≤ n → V n x = x) :
      TendstoInDistribution V atTop id (fun _ ↦ ρ) ρ :=
    (tendstoInMeasure_of_tendsto_ae (fun n ↦ (hV n).aestronglyMeasurable) (ae_of_all _ fun x ↦
      tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_ge_atTop ⌈|x|⌉₊] with n hn
        exact (hVx n x (Nat.ceil_le.1 hn)).symm)).tendstoInDistribution
      fun n ↦ (hV n).aemeasurable
  have hμlim := (hw (ρ := μ) hS hSx).tendsto
  have hνlim := (hw (ρ := ν) hT hTx).tendsto
  simp only [Measure.map_id] at hμlim hνlim
  obtain ⟨l, π, hl, -, hlim, hπ⟩ := exists_isCoupling_tendsto_of_isTightMeasureSet (πs := πs)
    ⟨univ, univ_mem, by simpa using isTightMeasureSet_range_of_tendsto hμlim⟩
    ⟨univ, univ_mem, by simpa using isTightMeasureSet_range_of_tendsto hνlim⟩ hμlim hνlim
    (.of_forall hπs)
  have h₁ (n : ℕ) (K : ℝ) (hK : 0 ≤ K) := ((hπs n).measurePreserving_fst.lintegral_comp
    (f := fun x ↦ ENNReal.ofReal (max (|x| - K) 0)) (by fun_prop)).trans_le
      (((hST n).trans (hTν n)).lintegral_abs_sub_le hK)
  have h₂ (n : ℕ) (K : ℝ) (hK : 0 ≤ K) := ((hπs n).measurePreserving_snd.lintegral_comp
    (f := fun x ↦ ENNReal.ofReal (max (|x| - K) 0)) (by fun_prop)).trans_le
      ((hTν n).lintegral_abs_sub_le hK)
  refine ⟨π, hπ, fun g ↦ tendsto_nhds_unique (tendsto_integral_mul_sub h.integrable_right hlim
    (fun n ↦ h₁ _) (fun n ↦ h₂ _) g) ?_⟩
  simp only [hg]
  exact tendsto_const_nhds

/-- **Strassen's theorem on the line.** Let `μ, ν` be probability measures on `ℝ`, and let `ν` have
finite first moment. Then `μ` is below `ν` in the convex order exactly when there is a Markov kernel
`κ` with `ν = κ ∘ₘ μ` such that, for `μ`-almost every `x`, the law `κ x` is integrable with mean
`x`. Either side implies that `μ` has finite first moment. -/
theorem convexOrderLE_iff_exists_martingale_kernel [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hν : Integrable id ν) :
    ConvexOrderLE μ ν ↔ ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ ν = κ ∘ₘ μ ∧
      ∀ᵐ x ∂μ, Integrable id (κ x) ∧ ∫ y, y ∂κ x = x := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨π, hπ, hg⟩ := h.exists_isCoupling
    have hκν : π.toMeasure.condKernel ∘ₘ μ = ν := hπ.condKernel_comp
    have hκi := Measure.ae_integrable_of_integrable_comp (hκν ▸ hν)
    refine ⟨π.toMeasure.condKernel, inferInstance, hκν.symm, ?_⟩
    -- The barycentre of the conditional law less `x` integrates to `0` against test functions.
    have h1 : Integrable (fun z : ℝ × ℝ ↦ z.1) π.toMeasure :=
      hπ.measurePreserving_fst.integrable_comp_of_integrable h.integrable_left
    have h2 : Integrable (fun z : ℝ × ℝ ↦ z.2) π.toMeasure :=
      hπ.measurePreserving_snd.integrable_comp_of_integrable hν
    rw [← hπ.compProd_condKernel] at h1 h2
    have hint : Integrable (fun x ↦ ∫ y, (y - x) ∂π.toMeasure.condKernel x) μ :=
      (h2.sub h1).integral_measure_compProd
    have h0 := hint.ae_eq_zero_of_forall_integral_smul_eq_zero fun g ↦ by
      have hgi : Integrable (fun z : ℝ × ℝ ↦ g z.1 * (z.2 - z.1))
          (μ ⊗ₘ π.toMeasure.condKernel) :=
        (h2.sub h1).bdd_mul (c := ‖g‖) (by fun_prop) (ae_of_all _ fun z ↦ g.norm_coe_le_norm z.1)
      have := hg g
      rw [← hπ.compProd_condKernel, Measure.integral_compProd hgi] at this
      simpa only [integral_const_mul, smul_eq_mul] using this
    filter_upwards [h0, hκi] with x hx hix
    refine ⟨hix, ?_⟩
    rw [integral_sub (f := fun y ↦ y) hix (integrable_const x)] at hx
    simpa [sub_eq_zero] using hx
  · -- Jensen's inequality for each `κ x`, integrated against `μ`.
    rintro ⟨κ, hκ, rfl, h⟩
    refine convexOrderLE_def.2 ⟨(Measure.integrable_integral_bind κ.aemeasurable hν).congr
      (h.mono fun _ hx ↦ hx.2), hν, fun φ hφ hφμ hφν ↦ ?_⟩
    have hφκ := Measure.ae_integrable_of_integrable_comp hφν
    rw [Measure.comp_eq_comp_const_apply] at hφν ⊢
    rw [Kernel.integral_comp hφν, Kernel.const_apply]
    have hi := hφν.integral_comp
    rw [Kernel.const_apply] at hi
    refine integral_mono_ae hφμ hi ?_
    filter_upwards [h, hφκ] with x ⟨hix, hx⟩ hφx
    simpa [hx] using hφ.map_integral_le (hφ.continuousOn isOpen_univ) isClosed_univ
      (by simp) hix hφx

end TauCeti
