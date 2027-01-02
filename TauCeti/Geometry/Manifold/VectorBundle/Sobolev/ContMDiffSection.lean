/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Basic
public import TauCeti.Analysis.Sobolev.Local.Norm
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Sobolev.Local.Norm.ContDiff
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm.Basic

/-!
# `Cᵏ` sections are Sobolev sections

Let `M` be a `Cᵏ` manifold without boundary modelled on a finite-dimensional real inner product
space `E`, let `V → M` be a `Cᵏ` real vector bundle with finite-dimensional model fibre `F`, and let
`A` be a finite bundle atlas. This file shows that every `Cᵏ` section of `V` defines an element of
the Sobolev space `W^{k,p}(V)` of `TauCeti.SobolevSection`, for every `1 ≤ p ≤ ∞`, and that the
resulting linear map `TauCeti.SobolevSection.ofContMDiffSection` is injective, with norm bounded
by the `Lᵖ` norms of the classical derivatives of the chart components. These are the smooth
elements of the Sobolev scale of sections.

In chart `i` a `Cᵏ` section `s` is read as the `F`-valued function `A.coord i s`, which is `Cᵏ` on
the open set of points whose preimage lies in the base set of the bundle chart
(`TauCeti.FiniteBundleAtlas.contDiffOn_coord`). This open set contains the compact set
`chart i '' closure (dom i)`, so the derivatives of the components of `A.coord i s` through order
`k` are bounded on `A.image i`, and the components lie in `W^{k,p}(A.image i)`
(`TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact`). The resulting tuple consists of
the components of `s` (`TauCeti.SectionChartData.ofComponents`).

Conversely, when `M` and `V` are `Cⁿ`, `k ≤ n`, a Sobolev section whose chart data agree almost
everywhere with `Cⁿ` functions is the Sobolev class of a `Cⁿ` section
(`TauCeti.SobolevSection.exists_contMDiffSection_of_ae_eq_chartValueL`). For `n = ∞` this is the
gluing step of the regularity theorems for Cauchy–Riemann operators, and for `n = k` it describes
the range of `TauCeti.SobolevSection.ofContMDiffSection`
(`TauCeti.SobolevSection.mem_range_ofContMDiffSection_iff`).

## Main definitions

* `TauCeti.SobolevSection.ofContMDiffSection`: the linear map from `Cᵏ` sections of `V` to
  `W^{k,p}(V)`.

## Main results

* `TauCeti.SobolevSection.lowerOrdersL_ofContMDiffSection`: lowering the order preserves
  the underlying smooth section.
* `TauCeti.SobolevSection.chartValueL_ofContMDiffSection_ae`: the chart data are the chart
  coordinates of the section.
* `TauCeti.SobolevSection.represents_ofContMDiffSection_ofLE`: a `Cⁿ` section, `k ≤ n`, represents
  the element of `W^{k,p}(V)` which it defines.
* `TauCeti.SobolevSection.norm_ofContMDiffSection_le`: the Sobolev norm is bounded by the `Lᵖ`
  norms of the classical derivatives of the chart components.
* `TauCeti.SobolevSection.ofContMDiffSection_injective`: distinct `Cᵏ` sections give distinct
  Sobolev sections.
* `TauCeti.SobolevSection.exists_contMDiffSection_of_ae_eq_chartValueL`: for `M` and `V` of class
  `Cⁿ`, `k ≤ n`, a Sobolev section whose chart data agree almost everywhere with `Cⁿ` functions is
  the Sobolev class of a `Cⁿ` section.
* `TauCeti.SobolevSection.mem_range_ofContMDiffSection_iff`: the Sobolev classes of `Cᵏ` sections
  are the elements whose components have `Cᵏ` representatives on the chart images.
* `TauCeti.SectionChartData.exists_eLpNormWkp_le_of_chartValueL_ae_eq`,
  `TauCeti.SectionChartData.exists_ofReal_norm_le_eLpNormWkp_of_chartValueL_ae_eq`: for planar
  charts, the norm of the chart-`i` components of a tuple whose chart data agree with a `Cᵏ`
  function `f` is comparable with the `W^{k,p}` norm of `f`.
* `TauCeti.SectionChartData.norm_iteratedFDeriv_le_of_chartValueL_ae_eq`: in every chart, the
  derivatives through order `k` of a `Cᵏ` function agreeing with the chart data of an element `w`
  of `W^{k,∞}` are bounded at each point of the chart image by a constant multiple of `‖w‖`.

## References

* R. S. Palais, *Foundations of Global Non-linear Analysis*, Benjamin (1968), §9.
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton (1989), Chapter III, §2.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace TauCeti

open FiniteBundleAtlas

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (A : FiniteBundleAtlas E M F V) (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (k : ℕ)

namespace SobolevSection

section FixedOrder

variable [IsManifold 𝓘(ℝ, E) k M] [ContMDiffVectorBundle k F V 𝓘(ℝ, E)]

/-- The component of the chart coordinates of a `Cᵏ` section along the `j`th vector of the basis
`Module.finBasis ℝ F` is a `W^{k,p}` function on the image of chart `i`. -/
private theorem exists_value_ae_eq_coord (s : Cₛ^k⟮𝓘(ℝ, E); F, V⟯) (i : Fin A.n)
    (j : Fin (finrank ℝ F)) :
    ∃ w : Wkp μ (A.image i) p k, (Wkp.value k w : E → ℝ) =ᵐ[μ.restrict (A.image i)]
      fun y ↦ (finBasis ℝ F).coord j (A.sectionChartData.coord i s y) := by
  obtain ⟨w, hw⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k
    ((A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet)
    ((LinearMap.toContinuousLinearMap ((finBasis ℝ F).coord j)).contDiff.comp_contDiffOn
      (A.contDiffOn_coord s.contMDiff i))
    (A.isCompact_chart_image_closure_dom i) (A.image_subset_chart_image_closure_dom i)
    (A.chart_image_closure_dom_subset i) (mu := μ) (p := p)
  exact ⟨w, hw.trans ((A.sectionChartData_coord_ae_eq μ i s).fun_comp _).symm⟩

/-- **`Cᵏ` sections are Sobolev sections.** The linear map sending a `Cᵏ` section `s` of `V` to the
element of `W^{k,p}(V)` whose components in chart `i` are the components of `A.coord i s` in the
basis `Module.finBasis ℝ F`. -/
def ofContMDiffSection : Cₛ^k⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] SobolevSection A μ p k :=
  A.sectionChartData.ofComponents μ p k
    { toFun := fun s ↦ s, map_add' := ContMDiffSection.coe_add,
      map_smul' := ContMDiffSection.coe_smul }
    (exists_value_ae_eq_coord A μ p k)

/-- The chart data in chart `i` of the Sobolev section of a `Cᵏ` section `s` are the chart
coordinates `A.coord i s`, almost everywhere on the image of the chart. -/
theorem chartValueL_ofContMDiffSection_ae (s : Cₛ^k⟮𝓘(ℝ, E); F, V⟯) (i : Fin A.n) :
    A.sectionChartData.chartValueL μ p k i (ofContMDiffSection A μ p k s)
      =ᵐ[μ.restrict (A.image i)] A.coord i s :=
  (A.sectionChartData.chartValueL_ofComponents_ae μ p k _ _ s i).trans
    (A.sectionChartData_coord_ae_eq μ i s)

variable {k} in
/-- A `Cⁿ` section `s`, `k ≤ n`, represents the element of `W^{k,p}(V)` which it defines. -/
theorem represents_ofContMDiffSection_ofLE {n : ℕ∞ω} (hn : k ≤ n) (s : Cₛ^n⟮𝓘(ℝ, E); F, V⟯) :
    (ofContMDiffSection A μ p k (ContMDiffSection.ofLE hn s)).Represents s := fun i ↦ by
  simpa only [ContMDiffSection.coe_ofLE] using
    chartValueL_ofContMDiffSection_ae A μ p k (ContMDiffSection.ofLE hn s) i

/-- **Norm bound.** The norm of the Sobolev section of a `Cᵏ` section `s` is at most the sum, over
all charts `i` and basis vectors `j`, of the `Lᵖ` norms on `A.image i` of the classical derivatives
of orders `0` through `k` of the components of `A.coord i s`. -/
theorem norm_ofContMDiffSection_le (s : Cₛ^k⟮𝓘(ℝ, E); F, V⟯) :
    ‖ofContMDiffSection A μ p k s‖ ≤ ∑ i, ∑ j, ∑ l ∈ Finset.range (k + 1),
      lpNorm (iteratedFDeriv ℝ l fun y ↦ (finBasis ℝ F).coord j (A.coord i s y)) p
        (μ.restrict (A.image i)) :=
  A.sectionChartData.norm_le_sum_of_norm_le μ p k fun i j ↦
    Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn k _
      (((LinearMap.toContinuousLinearMap ((finBasis ℝ F).coord j)).contDiff.comp_contDiffOn
        (A.contDiffOn_coord s.contMDiff i)).mono
          (A.image_subset_target_inter_preimage_baseSet i))
      ((A.sectionChartData.value_ofComponents_ae μ p k _ _ s i j).trans
        ((A.sectionChartData_coord_ae_eq μ i s).fun_comp _))

/-- **Injectivity.** A `Cᵏ` section whose Sobolev section vanishes is zero: its chart coordinates
are continuous and vanish almost everywhere on the open chart images, hence everywhere there. -/
theorem ofContMDiffSection_injective : Function.Injective (ofContMDiffSection A μ p k) := by
  refine (injective_iff_map_eq_zero _).2 fun s hs ↦ ContMDiffSection.ext fun x ↦ ?_
  obtain ⟨i, hx⟩ := A.exists_mem_dom x
  have hO := A.chart_image_closure_dom_subset i
  have hcont : ContinuousOn (A.coord i s) (A.image i) :=
    ((A.contDiffOn_coord s.contMDiff i).continuousOn).mono
      ((A.image_subset_chart_image_closure_dom i).trans hO)
  have hae : A.coord i s =ᵐ[μ.restrict (A.image i)] 0 :=
    (A.sectionChartData_coord_ae_eq μ i s).symm.trans
      (A.sectionChartData.coord_ae_eq_zero_of_ofComponents_eq_zero μ p k _ _ hs i)
  have hzero := Measure.eqOn_open_of_ae_eq hae (A.image i).isOpen hcont continuousOn_const
    (A.mem_image.2 ⟨x, hx, rfl⟩)
  rw [A.coord_chart s hx] at hzero
  have hb := A.dom_subset_baseSet i hx
  rw [ContMDiffSection.coe_zero, Pi.zero_apply,
    ← ((A.triv i).continuousLinearEquivAt ℝ x hb).map_eq_zero_iff]
  exact hzero

/-- Lowering the Sobolev order preserves the underlying smooth section. -/
theorem lowerOrdersL_ofContMDiffSection (d : ℕ)
    [IsManifold 𝓘(ℝ, E) (k + d : ℕ) M] [ContMDiffVectorBundle (k + d : ℕ) F V 𝓘(ℝ, E)]
    (s : Cₛ^(k + d : ℕ)⟮𝓘(ℝ, E); F, V⟯) :
    A.sectionChartData.lowerOrdersL μ p k d (ofContMDiffSection A μ p (k + d) s) =
      ofContMDiffSection A μ p k
        ⟨s, s.contMDiff.of_le (by exact_mod_cast Nat.le_add_right k d)⟩ := by
  apply SobolevSection.eq_of_ae_eq_coord (s := s)
  · intro i
    rw [SectionChartData.chartValueL_lowerOrdersL]
    exact chartValueL_ofContMDiffSection_ae A μ p (k + d) s i
  · exact fun i ↦ chartValueL_ofContMDiffSection_ae A μ p k
      ⟨s, s.contMDiff.of_le (by exact_mod_cast Nat.le_add_right k d)⟩ i

end FixedOrder

/-- **Uniform bound at order zero.** There is a constant `C`, depending only on the atlas, the
measure and the exponent, such that the `Lᵖ` norm of a continuous section whose chart coordinates
are bounded by `δ` on the chart images is at most `C δ`. -/
theorem exists_forall_norm_ofContMDiffSection_zero_le [IsManifold 𝓘(ℝ, E) (0 : ℕ) M]
    [ContMDiffVectorBundle (0 : ℕ) F V 𝓘(ℝ, E)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Cₛ^(0 : ℕ)⟮𝓘(ℝ, E); F, V⟯) {δ : ℝ}, 0 ≤ δ →
      (∀ i, ∀ y ∈ A.image i, ‖A.coord i s y‖ ≤ δ) → ‖ofContMDiffSection A μ p 0 s‖ ≤ C * δ := by
  -- The norm of the `j`th coordinate functional, and the `Lᵖ` norm of `1` on the image of chart
  -- `i`.
  set K : Fin (finrank ℝ F) → ℝ :=
    fun j ↦ ‖LinearMap.toContinuousLinearMap ((finBasis ℝ F).coord j)‖
  set m : Fin A.n → ℝ := fun i ↦ lpNorm (fun _ : E ↦ (1 : ℝ)) p (μ.restrict (A.image i))
  refine ⟨∑ i, ∑ j, K j * m i, Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (norm_nonneg _) lpNorm_nonneg, fun s δ hδ hs ↦ ?_⟩
  refine (norm_ofContMDiffSection_le A μ p 0 s).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [zero_add, Finset.sum_range_one]
  set f : E → ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ E) ℝ :=
    iteratedFDeriv ℝ 0 fun y ↦ (finBasis ℝ F).coord j (A.coord i s y)
  -- On the image of chart `i` the coordinate is bounded by `K j * δ`.
  have hf : ∀ᵐ y ∂μ.restrict (A.image i), ‖f y‖ ≤ K j * δ :=
    ae_restrict_of_forall_mem (A.image i).isOpen.measurableSet fun y hy ↦ by
      rw [norm_iteratedFDeriv_zero]
      exact ((LinearMap.toContinuousLinearMap ((finBasis ℝ F).coord j)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hs i y hy) (norm_nonneg _))
  by_cases hfm : AEStronglyMeasurable f (μ.restrict (A.image i))
  · calc lpNorm f p (μ.restrict (A.image i)) ≤ K j * δ * m i :=
          lpNorm_le_mul_lpNorm_of_ae_le_mul hfm (memLp_const (1 : ℝ))
            (hf.mono fun y h ↦ by simpa using h)
      _ = K j * m i * δ := by ring
  · rw [lpNorm_of_not_aestronglyMeasurable hfm]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) lpNorm_nonneg) hδ

section Gluing

variable [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) k M] [ContMDiffVectorBundle k F V 𝓘(ℝ, E)]

variable {k} in
/-- `Cⁿ` representatives, `k ≤ n`, of the Sobolev chart expressions glue to a `Cⁿ` section with
the original Sobolev class. -/
theorem exists_contMDiffSection_of_ae_eq_chartValueL {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M]
    [ContMDiffVectorBundle n F V 𝓘(ℝ, E)] (hkn : k ≤ n) {w : SobolevSection A μ p k}
    {g : Fin A.n → E → F} (hg : ∀ i, ContDiffOn ℝ n (g i) (A.image i))
    (hw : ∀ i, A.sectionChartData.chartValueL μ p k i w =ᵐ[μ.restrict (A.image i)] g i) :
    ∃ s : Cₛ^n⟮𝓘(ℝ, E); F, V⟯,
      w = ofContMDiffSection A μ p k ⟨s, s.contMDiff.of_le hkn⟩ := by
  obtain ⟨s₀, hs₀⟩ := exists_ae_eq_coord w
  obtain ⟨s, -, hsg⟩ := A.exists_continuous_coord_eqOn_of_ae_eq (μ := μ)
    (fun i ↦ (hg i).continuousOn) fun i ↦ (hs₀ i).symm.trans (hw i)
  have hs : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) n (T% s) :=
    A.contMDiff_of_forall_contDiffOn_coord fun i ↦ (hg i).congr (hsg i)
  refine ⟨⟨s, hs⟩, eq_of_ae_eq_coord (s := s) ?_ ?_⟩
  · intro i
    exact (hw i).trans (ae_restrict_of_forall_mem (A.image i).isOpen.measurableSet
      fun z hz ↦ (hsg i hz).symm)
  · intro i
    simpa only [ContMDiffSection.coeFn_mk] using
      chartValueL_ofContMDiffSection_ae A μ p k ⟨s, hs.of_le hkn⟩ i

variable {A μ p k} in
/-- An element of `W^{k,p}(V)` is the Sobolev class of a `Cᵏ` section if and only if each of its
components has a representative that is `Cᵏ` on the chart image. -/
theorem mem_range_ofContMDiffSection_iff {w : SobolevSection A μ p k} :
    w ∈ range (ofContMDiffSection A μ p k) ↔ ∀ i j, ∃ f : E → ℝ, ContDiffOn ℝ k f (A.image i) ∧
      (Wkp.value k ((w : A.sectionChartData.SobolevData μ p k) i j) : E → ℝ)
        =ᵐ[μ.restrict (A.image i)] f := by
  constructor
  · rintro ⟨s, rfl⟩ i j
    exact ⟨_, (LinearMap.toContinuousLinearMap ((finBasis ℝ F).coord j)).contDiff.comp_contDiffOn
      (A.contDiffOn_coord_image s.contMDiff i), SectionChartData.value_ae_eq_repr_coord
        (chartValueL_ofContMDiffSection_ae A μ p k s i) j⟩
  · intro h
    choose f hf hwf using h
    obtain ⟨s, rfl⟩ := exists_contMDiffSection_of_ae_eq_chartValueL A μ p le_rfl
      (g := fun i y ↦ ∑ j, f i j y • finBasis ℝ F j)
      (fun i ↦ ContDiffOn.sum fun j _ ↦ (hf i j).smul contDiffOn_const) fun i ↦ by
        filter_upwards [A.sectionChartData.chartValueL_apply_ae μ p k i w,
          ae_all_iff.2 (hwf i)] with y h₁ h₂
        rw [h₁]
        exact Finset.sum_congr rfl fun j _ ↦ congrArg (· • finBasis ℝ F j) (h₂ j)
    exact ⟨_, rfl⟩

end Gluing

end SobolevSection

/-! ### Chart data of `Cᵏ` readings on planar charts -/

namespace SectionChartData

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Type*} [AddCommGroup S] [Module ℝ S] (C : SectionChartData ℂ F S)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

/-- The `j`th coordinate of `Module.finBasis ℝ F`, as a continuous linear map. -/
private def coordL (j : Fin (finrank ℝ F)) : F →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((finBasis ℝ F).coord j)

/-- **`W^{k,p}` size of a `Cᵏ` reading.** If the chart data in chart `i` of a tuple agree almost
everywhere with a function `f` that is `Cᵏ` on the image of the chart, the `W^{k,p}` norm of `f`
on the image is bounded by a constant multiple of the norm of the chart-`i` components. -/
theorem exists_eLpNormWkp_le_of_chartValueL_ae_eq (k : ℕ) :
    ∃ c : ℝ≥0, ∀ {w : C.SobolevData volume p k} {i : Fin C.n} {f : ℂ → F},
      ContDiffOn ℝ k f (C.image i) →
      C.chartValueL volume p k i w =ᵐ[volume.restrict (C.image i)] f →
      eLpNormWkp p (C.image i) k f ≤ c * ENNReal.ofReal ‖w i‖ := by
  refine ⟨(k + 1) * ∑ j, ‖finBasis ℝ F j‖₊, fun {w i f} hf hw ↦ ?_⟩
  set U := C.image i
  have hj (j : Fin (finrank ℝ F)) :
      eLpNormWkp p U k (fun y ↦ coordL j (f y)) ≤ (k + 1 : ℝ≥0∞) * ENNReal.ofReal ‖w i‖ := by
    have hg : ContDiffOn ℝ k (fun y ↦ coordL j (f y)) U :=
      (coordL j).contDiff.comp_contDiffOn hf
    have hv := value_ae_eq_repr_coord hw j
    rw [eLpNormWkp_eq_sum_eLpNorm_iteratedFDeriv U.isOpen k hg]
    calc ∑ l ∈ Finset.range (k + 1), eLpNorm (iteratedFDeriv ℝ l fun y ↦ coordL j (f y)) p
          (volume.restrict U)
        ≤ ∑ _l ∈ Finset.range (k + 1), ENNReal.ofReal ‖w i‖ := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hl : l ≤ k := Finset.mem_range_succ_iff.1 hl
          rw [← ENNReal.ofReal_toReal
            (Wkp.memLp_iteratedFDeriv_of_contDiffOn k (w i j) hg hv l hl).eLpNorm_ne_top]
          exact ENNReal.ofReal_le_ofReal
            ((Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn k (w i j) hg hv l hl).trans
              (norm_le_pi_norm (w i) j))
      _ = (k + 1 : ℝ≥0∞) * ENNReal.ofReal ‖w i‖ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  calc eLpNormWkp p U k f
      ≤ ∑ j, ‖finBasis ℝ F j‖ₑ * eLpNormWkp p U k (fun y ↦ coordL j (f y)) :=
        eLpNormWkp_le_sum_basis_coord (finBasis ℝ F) (Fact.out : 1 ≤ p)
    _ ≤ ∑ j, (‖finBasis ℝ F j‖₊ : ℝ≥0∞) * ((k + 1 : ℝ≥0∞) * ENNReal.ofReal ‖w i‖) := by
        gcongr with j
        · exact (eNorm_eq_nnNorm _).le
        · exact hj j
    _ = ((k + 1 : ℝ≥0) * ∑ j, ‖finBasis ℝ F j‖₊ : ℝ≥0) * ENNReal.ofReal ‖w i‖ := by
        rw [← Finset.sum_mul]
        push_cast
        ring

/-- **Components from a `Cᵏ` reading.** If the chart data in chart `i` of a tuple agree almost
everywhere with a function `f` that is `Cᵏ` on the image of the chart, the norm of the chart-`i`
components is bounded by a constant multiple of the `W^{k,p}` norm of `f` on the image. -/
theorem exists_ofReal_norm_le_eLpNormWkp_of_chartValueL_ae_eq (k : ℕ) :
    ∃ c : ℝ≥0, ∀ {w : C.SobolevData volume p k} {i : Fin C.n} {f : ℂ → F},
      ContDiffOn ℝ k f (C.image i) →
      C.chartValueL volume p k i w =ᵐ[volume.restrict (C.image i)] f →
      ENNReal.ofReal ‖w i‖ ≤ c * eLpNormWkp p (C.image i) k f := by
  refine ⟨∑ j, ‖coordL (F := F) j‖₊, fun {w i f} hf hw ↦ ?_⟩
  set U := C.image i
  have hj (j : Fin (finrank ℝ F)) :
      ENNReal.ofReal ‖w i j‖ ≤ ‖coordL (F := F) j‖ₑ * eLpNormWkp p U k f := by
    have hg : ContDiffOn ℝ k (fun y ↦ coordL j (f y)) U :=
      (coordL j).contDiff.comp_contDiffOn hf
    have hv := value_ae_eq_repr_coord hw j
    refine le_trans ?_ (eLpNormWkp_clm_comp_le (coordL j))
    rw [eLpNormWkp_eq_sum_eLpNorm_iteratedFDeriv U.isOpen k hg]
    refine (ENNReal.ofReal_le_ofReal
      (Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn k (w i j) hg hv)).trans ?_
    simp only [← toReal_eLpNorm]
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
    exact Finset.sum_le_sum fun l _ ↦ ENNReal.ofReal_toReal_le
  have hpi : ‖w i‖ ≤ ∑ j, ‖w i j‖ :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).2 fun j ↦
      Finset.single_le_sum (f := fun j ↦ ‖w i j‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
  calc ENNReal.ofReal ‖w i‖ ≤ ENNReal.ofReal (∑ j, ‖w i j‖) := ENNReal.ofReal_le_ofReal hpi
    _ = ∑ j, ENNReal.ofReal ‖w i j‖ :=
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _
    _ ≤ ∑ j, ‖coordL (F := F) j‖ₑ * eLpNormWkp p U k f := Finset.sum_le_sum fun j _ ↦ hj j
    _ = _ := by
        simp [eNorm_eq_nnNorm, ← Finset.sum_mul, U]

end SectionChartData

/-! ### Pointwise bounds of `Cᵏ` chart data by the `W^{k,∞}` norm -/

namespace SectionChartData

variable {S : Type*} [AddCommGroup S] [Module ℝ S] {C : SectionChartData E F S} {k}

/-- **The `W^{k,∞}` norm controls `Cᵏ` chart data.** If the chart data in chart `i` of an element
`w` of the Sobolev sections of order `k` and exponent `∞` agree almost everywhere with a function
`h` that is `Cᵏ` on the image of the chart, then at every point of the image each derivative of `h`
of order at most `k` has norm at most `(∑ⱼ ‖bⱼ‖) ‖w‖`, where `bⱼ` runs through the basis
`Module.finBasis ℝ F`. -/
theorem norm_iteratedFDeriv_le_of_chartValueL_ae_eq {w : C.sobolevSections μ ∞ k} {i : Fin C.n}
    {h : E → F} (hh : ContDiffOn ℝ k h (C.image i))
    (hw : C.chartValueL μ ∞ k i w =ᵐ[μ.restrict (C.image i)] h) {m : ℕ} (hm : m ≤ k) {y : E}
    (hy : y ∈ C.image i) :
    ‖iteratedFDeriv ℝ m h y‖ ≤ (∑ j, ‖finBasis ℝ F j‖) * ‖w‖ := by
  set b := finBasis ℝ F
  -- The `j`th component `ℓⱼ ∘ h` of `h`, with `ℓⱼ = coordL j`, has derivative `ℓⱼ ∘ D^m h`.
  have hcd (j : Fin (finrank ℝ F)) : ContDiffOn ℝ k (fun y ↦ coordL j (h y)) (C.image i) :=
    (coordL j).contDiff.comp_contDiffOn hh
  have hD (j : Fin (finrank ℝ F)) : iteratedFDeriv ℝ m (fun y ↦ coordL j (h y)) y =
      (coordL j).compContinuousMultilinearMap (iteratedFDeriv ℝ m h y) :=
    (coordL j).iteratedFDeriv_comp_left (hh.contDiffAt ((C.image i).isOpen.mem_nhds hy))
      (by exact_mod_cast hm)
  -- Each component derivative is bounded at `y` by its essential supremum, hence by `‖w‖`.
  have hj (j : Fin (finrank ℝ F)) :
      ‖(coordL j).compContinuousMultilinearMap (iteratedFDeriv ℝ m h y)‖ ≤ ‖w‖ := by
    have hv : (Wkp.value k ((w : C.SobolevData μ ∞ k) i j) : E → ℝ)
        =ᵐ[μ.restrict (C.image i)] fun y ↦ coordL j (h y) :=
      value_ae_eq_repr_coord hw j
    have hmem := Wkp.memLp_iteratedFDeriv_of_contDiffOn k _ (hcd j) hv m hm
    have hcont : ContinuousWithinAt (iteratedFDeriv ℝ m fun y ↦ coordL j (h y)) (C.image i) y :=
      (ContinuousOn.continuousOn_iteratedFDeriv (hcd j) (C.image i).isOpen
        (by exact_mod_cast hm)) y hy
    have hle := hcont.eNorm_le_eLpNorm_top_restrict (μ := μ) ((C.image i).isOpen.mem_nhds hy)
    rw [← ofReal_lpNorm hmem, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff lpNorm_nonneg,
      hD j] at hle
    exact hle.trans ((Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn k _ (hcd j) hv m hm).trans
      (norm_component_le w i j))
  -- Reassemble `D^m h` from its components in the basis `b`.
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  calc ‖iteratedFDeriv ℝ m h y v‖
      = ‖∑ j, (coordL j).compContinuousMultilinearMap (iteratedFDeriv ℝ m h y) v • b j‖ := by
        simp [coordL, b, Basis.sum_repr]
    _ ≤ ∑ j, ‖(coordL j).compContinuousMultilinearMap (iteratedFDeriv ℝ m h y) v‖ * ‖b j‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_smul _ _)
    _ ≤ ∑ j, (‖w‖ * ∏ l, ‖v l‖) * ‖b j‖ := by
        gcongr with j
        exact ((coordL j).compContinuousMultilinearMap _).le_of_opNorm_le (hj j) v
    _ = (∑ j, ‖b j‖) * ‖w‖ * ∏ l, ‖v l‖ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

end SectionChartData

end TauCeti
