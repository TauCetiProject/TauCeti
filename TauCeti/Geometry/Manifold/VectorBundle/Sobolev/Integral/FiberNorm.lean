/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.PositiveDensity
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Basic
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.FiberNorm
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.PositiveDensity.Lp
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory
import TauCeti.Topology.VectorBundle.Section.Basic

/-!
# The norm of `W^{0,p}(V)` through fibre norms

Let `V → M` be a real vector bundle with finite-dimensional model fibre `F` and a continuous fibre
norm (`TauCeti.ContinuousFiberNorm`) over a manifold without boundary modelled on a
finite-dimensional real inner product space, with a finite bundle atlas `A` (so `M` is compact), and
let `ν` be a positive continuous density measure on `M` (`TauCeti.IsPositiveDensityMeasure`), such
as a Riemannian volume. The norm of the space `W^{0,p}(V)` of `Lᵖ` sections
(`TauCeti.SobolevSection`) is computed from the components of the chart readings of a section. This
file shows that, for `1 ≤ p ≤ ∞`, it is equivalent to the `Lᵖ(M, ν)` norm of the function
`x ↦ ‖s x‖`, for the sections `s` which represent an element of `W^{0,p}(V)`.

Two comparisons are combined. On the domain of a chart the fibre norm of `s` and the norm of its
reading in `F` are uniformly comparable
(`TauCeti.FiniteBundleAtlas.exists_norm_coord_chart_le_and_norm_le`), and the `Lᵖ` norm on `M` for
`ν` is equivalent to the `Lᵖ` norms over the chart images
(`TauCeti.FiniteBundleAtlas.exists_eLpNorm_le_mul_sum_eLpNorm`,
`TauCeti.FiniteBundleAtlas.exists_eLpNorm_comp_chart_symm_le_mul_eLpNorm`).

## Main results

* `TauCeti.SobolevSection.exists_eLpNorm_norm_le_mul_enorm`: the `Lᵖ(M, ν)` norm of the fibre norms
  is bounded by the norm of `W^{k,p}(V)`, for every order `k`.
* `TauCeti.SobolevSection.exists_enorm_le_mul_eLpNorm_norm`: conversely, it bounds the norm of
  `W^{0,p}(V)`.
-/

public section

open Bundle MeasureTheory Module Set
open scoped ENNReal NNReal Manifold

universe u

namespace TauCeti.SobolevSection

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, NormedSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [ContinuousFiberNorm F V]
  {A : FiniteBundleAtlas E M F V} {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {k : ℕ}

/-- The fibre norm of a section representing a Sobolev section, read in chart `i`, is almost
everywhere strongly measurable on the chart image. -/
private theorem aestronglyMeasurable_norm_comp_chart_symm {w : SobolevSection A μ p k}
    {s : ∀ x, V x} (hs : w.Represents s) (i : Fin A.n) :
    AEStronglyMeasurable (fun y ↦ ‖s ((A.chart i).symm y)‖) (μ.restrict (A.image i)) := by
  have hmeas : MeasurableSet (A.image i : Set E) := (A.image i).isOpen.measurableSet
  have hcoord : AEStronglyMeasurable (A.coord i s) (μ.restrict (A.image i)) :=
    (Lp.aestronglyMeasurable (A.sectionChartData.chartValueL μ p k i w)).congr (hs i)
  have hbase {y : E} (hy : y ∈ A.image i) : (A.chart i).symm y ∈ (A.triv i).baseSet :=
    A.dom_subset_baseSet i (A.symm_mem_dom hy)
  -- The fibre norm of the value with reading `v` at `y` is continuous in `v`, and in `y`.
  refine (hcoord.apply_of_forall_of_continuousAt
    (g := fun y v ↦ ‖(A.triv i).symmL ℝ ((A.chart i).symm y) v‖) (fun v ↦ ?_)
    (ae_of_all _ fun y ↦ ((A.triv i).symmL ℝ _).continuous.norm.continuousAt)).congr ?_
  · exact (ContinuousOn.norm_bundle_of_continuousFiberNorm (b := (A.chart i).symm)
      (v := fun y ↦ (A.triv i).symmL ℝ ((A.chart i).symm y) v)
      (((A.triv i).continuousOn_mk_symmL v).comp (A.continuousOn_chart_symm i)
        fun _ hy ↦ hbase hy)).aestronglyMeasurable hmeas
  · filter_upwards [ae_restrict_mem hmeas] with y hy
    rw [A.symmL_coord (hbase hy)]

variable [MeasurableSpace M] [BorelSpace M] {ν : Measure M}

variable (A μ p k) in
/-- **Sobolev sections have fibre norms in `Lᵖ`.** For a positive density measure `ν` on `M` there
is a constant `C` with `(∫ ‖s x‖ᵖ dν)^{1/p} ≤ C ‖w‖_{W^{k,p}}`, with the essential supremum of
`‖s x‖` for `p = ∞`, for every `w ∈ W^{k,p}(V)` and every section `s` representing `w`. -/
theorem exists_eLpNorm_norm_le_mul_enorm (hν : IsPositiveDensityMeasure 𝓘(ℝ, E) ν) :
    ∃ C : ℝ≥0, ∀ (w : SobolevSection A μ p k) (s : ∀ x, V x), w.Represents s →
      eLpNorm (fun x ↦ ‖s x‖) p ν ≤ C * ‖w‖ₑ := by
  obtain ⟨C₀, hC₀⟩ := A.exists_eLpNorm_le_mul_sum_eLpNorm (ε := ℝ) hν μ (Fact.out : 1 ≤ p)
  obtain ⟨C₁, hC₁⟩ := A.exists_norm_coord_chart_le_and_norm_le
  set T := A.sectionChartData.chartValuesL μ p k
  refine ⟨C₀ * ∑ _i : Fin A.n, C₁ * ‖T‖₊, fun w s hs ↦ (hC₀ _).trans ?_⟩
  push_cast
  rw [mul_assoc, Finset.sum_mul]
  gcongr with i
  calc eLpNorm (fun y ↦ ‖s ((A.chart i).symm y)‖) p (μ.restrict (A.image i))
      ≤ C₁ * eLpNorm (A.coord i s) p (μ.restrict (A.image i)) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          (aestronglyMeasurable_norm_comp_chart_symm hs i) ?_ p
        filter_upwards [ae_restrict_mem (A.image i).isOpen.measurableSet] with y hy
        have h := (hC₁ s i _ (A.symm_mem_dom hy)).2
        rwa [(A.chart i).right_inv (A.image_subset_target_inter_preimage_baseSet i hy).1,
          ← norm_norm (s _)] at h
    _ = C₁ * ‖T w i‖ₑ := by
        rw [← eLpNorm_congr_ae (hs i)]
        exact congrArg _ ((congrArg (‖·‖ₑ) (SectionChartData.chartValuesL_apply _ μ p k w i)).trans
          (Lp.eNorm_def _)).symm
    _ ≤ C₁ * (‖T‖₊ * ‖w‖ₑ) := by
        gcongr
        refine le_trans ?_ (T.le_opENorm w)
        simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (norm_le_pi_norm (T w) i)
    _ = _ := (mul_assoc _ _ _).symm

variable (A μ p) in
/-- **The norm of `W^{0,p}` is bounded by the `Lᵖ` norm of the fibre norms.** For a positive density
measure `ν` on `M` there is a constant `C` with `‖w‖_{W^{0,p}} ≤ C (∫ ‖s x‖ᵖ dν)^{1/p}`, with the
essential supremum of `‖s x‖` for `p = ∞`, for every `w ∈ W^{0,p}(V)` and every section `s`
representing `w`. -/
theorem exists_enorm_le_mul_eLpNorm_norm (hν : IsPositiveDensityMeasure 𝓘(ℝ, E) ν) :
    ∃ C : ℝ≥0, ∀ (w : SobolevSection A μ p 0) (s : ∀ x, V x), w.Represents s →
      ‖w‖ₑ ≤ C * eLpNorm (fun x ↦ ‖s x‖) p ν := by
  obtain ⟨C₀, hC₀⟩ :=
    A.exists_eLpNorm_comp_chart_symm_le_mul_eLpNorm (ε := ℝ) hν μ p
  obtain ⟨C₁, hC₁⟩ := A.exists_norm_coord_chart_le_and_norm_le
  let ℓ (j : Fin (finrank ℝ F)) : F →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((finBasis ℝ F).coord j)
  have hℓ (v : F) (j : Fin (finrank ℝ F)) : (finBasis ℝ F).repr v j = ℓ j v := by
    rw [LinearMap.coe_toContinuousLinearMap', Basis.coord_apply]
  refine ⟨∑ _i : Fin A.n, ∑ j, ‖ℓ j‖₊ * C₁ * C₀, fun w s hs ↦ ?_⟩
  have key (i : Fin A.n) (j : Fin (finrank ℝ F)) :
      ‖(w : A.sectionChartData.SobolevData μ p 0) i j‖ₑ ≤
        ‖ℓ j‖₊ * C₁ * C₀ * eLpNorm (fun x ↦ ‖s x‖) p ν := by
    have hval := SectionChartData.value_ae_eq_repr_coord
      ((A.ae_eq_sectionChartData_coord_iff μ).2 (hs i)) j
    calc ‖(w : A.sectionChartData.SobolevData μ p 0) i j‖ₑ
        = eLpNorm (Wkp.value 0 ((w : A.sectionChartData.SobolevData μ p 0) i j)) p
            (μ.restrict (A.image i)) := by rw [Wkp.value_zero]; exact Lp.eNorm_def _
      _ ≤ (‖ℓ j‖₊ * C₁ : ℝ≥0) *
            eLpNorm (fun y ↦ ‖s ((A.chart i).symm y)‖) p (μ.restrict (A.image i)) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) ?_ p
          filter_upwards [hval, ae_restrict_mem (A.image i).isOpen.measurableSet] with y hy hyi
          have h := (hC₁ s i _ (A.symm_mem_dom hyi)).1
          rw [(A.chart i).right_inv (A.image_subset_target_inter_preimage_baseSet i hyi).1] at h
          rw [hy, A.sectionChartData_coord_of_mem _ hyi, norm_norm, NNReal.coe_mul, mul_assoc,
            hℓ, coe_nnNorm]
          exact ((ℓ j).le_opNorm _).trans (by gcongr)
      _ ≤ (‖ℓ j‖₊ * C₁ : ℝ≥0) * (C₀ * eLpNorm (fun x ↦ ‖s x‖) p ν) := by
          gcongr
          exact hC₀ (fun x ↦ ‖s x‖) i
      _ = _ := by push_cast; ring
  calc ‖w‖ₑ ≤ ENNReal.ofReal
        (∑ i, ∑ j, ‖(w : A.sectionChartData.SobolevData μ p 0) i j‖) := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal
          (A.sectionChartData.norm_le_sum_of_norm_le μ p 0 fun _ _ ↦ le_rfl)
    _ = ∑ i, ∑ j, ‖(w : A.sectionChartData.SobolevData μ p 0) i j‖ₑ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _]
        simp only [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _, ofReal_norm]
    _ ≤ ∑ _i : Fin A.n, ∑ j, ‖ℓ j‖₊ * C₁ * C₀ * eLpNorm (fun x ↦ ‖s x‖) p ν :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ key i j
    _ = _ := by
        push_cast
        simp only [Finset.sum_mul]

end TauCeti.SobolevSection
