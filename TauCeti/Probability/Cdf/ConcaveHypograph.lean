/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Convex.Function.Approximation
import TauCeti.Analysis.Convex.Intrinsic.Fiber
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.Prod

/-!
# Masses of hypographs of concave functions with a convex domain

Let `f` be concave on a convex set `D ⊆ E × F`. For a finite measure `μ` on `F` and a real
probability law `ν`, the integral `∫ y in {y | (x, y) ∈ D}, cdf ν (f (x, y)) ∂μ` is the mass under
`μ.prod ν` of the hypograph of `f (x, ·)` over the fiber of `D` at `x`
(`MeasureTheory.Measure.real_prod_hypograph`). When `μ` is absolutely continuous, these masses are
limits of the masses obtained from concave functions which are finite on all of `E × F`.

Hence an inequality between the masses over the two endpoints and an intermediate point of a
segment, such as Ehrhard's inequality for standard Gaussian laws, has to be proved only for finite
concave functions. Functions with a convex domain are unavoidable in applications: the height
functions of a convex body are defined only over the projection of the body.

## Main statements

* `ConcaveOn.exists_antitone_seq_tendsto_setIntegral_cdf`: approximation of the hypograph masses;
* `ConcaveOn.le_setIntegral_cdf_of_forall_concaveOn_univ`: the transfer of inequalities from finite
  concave functions to concave functions on a convex set.

## References

* A. Ehrhard, *Symétrisation dans l'espace de Gauss*, Math. Scand. 53 (1983), 281–301.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology

/-- **Hypograph masses of concave functions on a convex domain.** Let `f` be concave on
`D ⊆ E × F`, let `μ` be a finite absolutely continuous measure on `F` and let `ν` be a measure on
`ℝ`. There is a decreasing sequence of concave functions `G n` on all of `E × F` whose masses
`∫ y, cdf ν (G n (x, y)) ∂μ` bound the mass of `f` over the fiber of `D` from above for every `x`,
and converge to it for every relative interior point `x` of the projection of `D`. -/
theorem ConcaveOn.exists_antitone_seq_tendsto_setIntegral_cdf {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {μ η : Measure F} [IsFiniteMeasure μ]
    [η.IsAddHaarMeasure] (hμ : μ ≪ η) (ν : Measure ℝ) {D : Set (E × F)} {f : E × F → ℝ}
    (hf : ConcaveOn ℝ D f) :
    ∃ G : ℕ → E × F → ℝ, Antitone G ∧ (∀ n, ConcaveOn ℝ univ (G n)) ∧
      (∀ n x, ∫ y in Prod.mk x ⁻¹' D, cdf ν (f (x, y)) ∂μ ≤ ∫ y, cdf ν (G n (x, y)) ∂μ) ∧
      ∀ x ∈ intrinsicInterior ℝ (Prod.fst '' D),
        Tendsto (fun n ↦ ∫ y, cdf ν (G n (x, y)) ∂μ) atTop
          (𝓝 (∫ y in Prod.mk x ⁻¹' D, cdf ν (f (x, y)) ∂μ)) := by
  obtain ⟨G, hanti, hconc, hlip, hle, heq, hbot⟩ := hf.exists_antitone_seq_concaveOn_univ
  have hfiber (x : E) : Convex ℝ (Prod.mk x ⁻¹' D) := hf.1.preimage_prodMk x
  have hnull (x : E) : NullMeasurableSet (Prod.mk x ⁻¹' D) μ :=
    ((hfiber x).nullMeasurableSet η).mono_ac hμ
  have hmeas (n : ℕ) (x : E) : Measurable fun y ↦ cdf ν (G n (x, y)) :=
    (monotone_cdf ν).measurable.comp
      ((hlip n).choose_spec.continuous.comp (Continuous.prodMk_right x)).measurable
  have hbound (n : ℕ) (x : E) (y : F) : ‖cdf ν (G n (x, y))‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (cdf_nonneg ν _)]
    exact cdf_le_one ν _
  have hint (n : ℕ) (x : E) : Integrable (fun y ↦ cdf ν (G n (x, y))) μ :=
    .of_bound (hmeas n x).aestronglyMeasurable 1 (ae_of_all _ (hbound n x))
  refine ⟨G, hanti, hconc, fun n x ↦ ?_, fun x hx ↦ ?_⟩
  · calc ∫ y in Prod.mk x ⁻¹' D, cdf ν (f (x, y)) ∂μ
        ≤ ∫ y in Prod.mk x ⁻¹' D, cdf ν (G n (x, y)) ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ cdf_nonneg ν _)
            (hint n x).integrableOn ?_
          filter_upwards [ae_restrict_mem₀ (hnull x)] with y hy
          exact monotone_cdf ν (hle n _ hy)
      _ ≤ ∫ y, cdf ν (G n (x, y)) ∂μ :=
          setIntegral_le_integral (hint n x) (ae_of_all _ fun _ ↦ cdf_nonneg ν _)
  · rw [← integral_indicator₀ (hnull x)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ (hmeas n x).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ ae_of_all _ (hbound n x)) ?_
    filter_upwards [hμ.ae_le (measure_eq_zero_iff_ae_notMem.1 ((hfiber x).addHaar_frontier η))]
      with y hy
    by_cases hyD : y ∈ closure (Prod.mk x ⁻¹' D)
    · -- `y` is an interior point of the fiber, so `(x, y)` is a relative interior point of `D`.
      have hyi : y ∈ intrinsicInterior ℝ (Prod.mk x ⁻¹' D) :=
        interior_subset_intrinsicInterior (not_not.1 fun h ↦ hy ⟨hyD, h⟩)
      rw [indicator_of_mem (intrinsicInterior_subset hyi)]
      rw [← hf.1.preimage_prodMk_intrinsicInterior hx] at hyi
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [heq _ hyi] with n hn
      rw [hn]
    · rw [indicator_of_notMem fun h ↦ hyD (subset_closure h)]
      rw [← hf.1.preimage_prodMk_closure hx] at hyD
      exact (tendsto_cdf_atBot ν).comp (hbot _ hyD)

/-- **Transfer principle for hypograph masses.** Suppose that, for every finite concave function `G`
on `ℝ × F`, lower bounds `c₀` and `c₁` for the masses below `G (0, ·)` and `G (1, ·)` imply the
lower bound `c` for the mass below `G (θ, ·)`. Then the same implication holds for a concave
function `f` on a subset `D` of `E × F`, at the points `x₀`, `x₁` and `(1 - θ) • x₀ + θ • x₁` of any
real vector space `E`, where only the part of the hypograph over the fibers of `D` is counted.

The bounds `c₀` and `c₁` have to be positive, so that the fibers over `x₀` and `x₁` are nonempty. -/
theorem ConcaveOn.le_setIntegral_cdf_of_forall_concaveOn_univ {E F : Type*} [AddCommGroup E]
    [Module ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {μ η : Measure F} [IsFiniteMeasure μ] [η.IsAddHaarMeasure]
    (hμ : μ ≪ η) (ν : Measure ℝ) {θ c₀ c₁ c : ℝ} (hθ : θ ∈ Ioo 0 1)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (h : ∀ G : ℝ × F → ℝ, ConcaveOn ℝ univ G → c₀ ≤ ∫ y, cdf ν (G (0, y)) ∂μ →
      c₁ ≤ ∫ y, cdf ν (G (1, y)) ∂μ → c ≤ ∫ y, cdf ν (G (θ, y)) ∂μ)
    {D : Set (E × F)} {f : E × F → ℝ} (hf : ConcaveOn ℝ D f) {x₀ x₁ : E}
    (h₀ : c₀ ≤ ∫ y in Prod.mk x₀ ⁻¹' D, cdf ν (f (x₀, y)) ∂μ)
    (h₁ : c₁ ≤ ∫ y in Prod.mk x₁ ⁻¹' D, cdf ν (f (x₁, y)) ∂μ) :
    c ≤ ∫ y in Prod.mk (AffineMap.lineMap x₀ x₁ θ) ⁻¹' D,
      cdf ν (f (AffineMap.lineMap x₀ x₁ θ, y)) ∂μ := by
  -- Pull `f` back to the line through `x₀` and `x₁`.
  let L : ℝ × F →ᵃ[ℝ] E × F := (AffineMap.lineMap x₀ x₁).prodMap (AffineMap.id ℝ F)
  have hL (t : ℝ) (y : F) : L (t, y) = (AffineMap.lineMap x₀ x₁ t, y) := rfl
  have hfiber (t : ℝ) : Prod.mk t ⁻¹' (L ⁻¹' D) = Prod.mk (AffineMap.lineMap x₀ x₁ t) ⁻¹' D := rfl
  obtain ⟨G, -, hconc, hle, hlim⟩ :=
    (hf.comp_affineMap L).exists_antitone_seq_tendsto_setIntegral_cdf hμ ν
  simp only [Function.comp_apply, hL, hfiber] at hle hlim
  have hmem {t d : ℝ} (hd : 0 < d) (hdt : d ≤ ∫ y in Prod.mk (AffineMap.lineMap x₀ x₁ t) ⁻¹' D,
      cdf ν (f (AffineMap.lineMap x₀ x₁ t, y)) ∂μ) : t ∈ Prod.fst '' (L ⁻¹' D) := by
    by_contra ht
    have hempty : Prod.mk (AffineMap.lineMap x₀ x₁ t) ⁻¹' D = ∅ :=
      eq_empty_of_forall_notMem fun y hy ↦ ht ⟨(t, y), hy, rfl⟩
    rw [hempty, setIntegral_empty] at hdt
    exact hd.not_ge hdt
  rw [← AffineMap.lineMap_apply_zero (k := ℝ) x₀ x₁] at h₀
  rw [← AffineMap.lineMap_apply_one (k := ℝ) x₀ x₁] at h₁
  -- The parameter `θ` is an interior point of the projection, so the masses converge there.
  have hθD : θ ∈ intrinsicInterior ℝ (Prod.fst '' (L ⁻¹' D)) := by
    have hconv : Convex ℝ (Prod.fst '' (L ⁻¹' D)) :=
      (hf.comp_affineMap L).1.linear_image (LinearMap.fst ℝ ℝ F)
    have hIcc : Icc (0 : ℝ) 1 ⊆ Prod.fst '' (L ⁻¹' D) :=
      hconv.ordConnected.out (hmem hc₀ h₀) (hmem hc₁ h₁)
    exact interior_subset_intrinsicInterior (interior_mono hIcc (by rwa [interior_Icc]))
  exact ge_of_tendsto' (hlim θ hθD) fun n ↦
    h (G n) (hconc n) (h₀.trans (hle n 0)) (h₁.trans (hle n 1))
