/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Geometry.Manifold.Measure.AE
import TauCeti.Analysis.Sobolev.WeakDeriv.LevelSet.FDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Measure.Atlas

/-!
# The weak differential of a function on a manifold

Let `M` be a manifold modelled on a real normed space `E` and `F` a Banach space. A family
`Du x : T_xM →L[ℝ] F` is a *weak differential* of `u : M → F`, `TauCeti.HasWeakMFDerivFun I u Du`,
when in every preferred chart `φ = extChartAt I x` the chart expression
`y ↦ Du (φ⁻¹ y) ∘ dφ⁻¹_y` (`TauCeti.chartWeakMFDeriv`) is a weak derivative
(`TauCeti.HasWeakFDerivOn`) of the chart representative `u ∘ φ⁻¹` on the interior of the chart
target, for the measure `volume` on the model.
The factor `dφ⁻¹_y` is there so that the notion does not depend on how the charts are scaled:
without it, the chart `x ↦ 2x` of `ℝ` would give the identity function the differential `1/2`.
This file does not prove independence of the chart; the definition only tests the preferred charts.
The definition uses neither a metric nor a measure on `M`, and `u` need not be continuous.

* Weak differentials are linear in `u` and compose with continuous linear maps `F → G`; `0` is a
  weak differential of `0` and, over a finite-dimensional model, of every constant.
* On a normed space seen as a manifold over itself, they are the weak derivatives on the whole
  space (`TauCeti.hasWeakMFDerivFun_modelWithCornersSelf_iff`).
* On a `C¹` manifold modelled on a finite-dimensional space, changing `u` or `Du` on a null set
  of `M` (`TauCeti.Manifold.ae`) gives a weak differential (`TauCeti.HasWeakMFDerivFun.congr_ae`,
  `TauCeti.HasWeakMFDerivFun.congr_ae_deriv`), and a `C¹` function has the weak differential
  `mvfderiv u` (`ContMDiff.hasWeakMFDerivFun_mvfderiv`), which is also `mfderiv u`
  (`ContMDiff.hasWeakMFDerivFun_mfderiv`): at interior points of a chart target the chart expression
  of `mvfderiv u` is the derivative of the representative (`TauCeti.chartWeakMFDeriv_mvfderiv`).
  The product rule for chart expressions is `TauCeti.chartWeakMFDeriv_smul_add_smulRight`.
* On such a manifold, possibly with boundary, the weak differentials of two functions agree almost
  everywhere on the set where the functions agree, which need not be open
  (`TauCeti.HasWeakMFDerivFun.ae_eq_on_eq`): in each chart the chart expressions agree almost
  everywhere on this set in the interior of the chart target, `dφ⁻¹_y` is invertible there, and the
  rest of the chart target lies in the frontier of the convex set `range I`, which is null
  (`TauCeti.ae_eq_on_of_chartWeakMFDeriv_ae_eq_on`, for any two fields of linear maps). In
  particular, two weak differentials of a function agree almost everywhere
  (`TauCeti.HasWeakMFDerivFun.ae_eq`).

## References

* A. Convent, J. Van Schaftingen, *Intrinsic colocal weak derivatives and Sobolev spaces between
  manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 16 (2016), §1.1 (weak derivatives of
  functions on a manifold, defined in charts).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold

namespace TauCeti

variable {E H M F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u v : M → F} {Du Dv : (x : M) → TangentSpace I x →L[ℝ] F}

variable (I) in
/-- The expression of a family `Du x : T_xM →L[ℝ] F` in a chart `e`: the map
`y ↦ Du (e⁻¹ y) ∘ de⁻¹_y` on the model. -/
noncomputable def chartWeakMFDeriv (e : OpenPartialHomeomorph M H)
    (Du : (x : M) → TangentSpace I x →L[ℝ] F) (y : E) : E →L[ℝ] F :=
  (Du ((e.extend I).symm y)).comp (mfderiv 𝓘(ℝ, E) I (e.extend I).symm y)

omit [MeasureSpace E] in
/-- Unfolding lemma for `chartWeakMFDeriv`. -/
theorem chartWeakMFDeriv_apply (e : OpenPartialHomeomorph M H) (y : E) :
    chartWeakMFDeriv I e Du y =
      (Du ((e.extend I).symm y)).comp (mfderiv 𝓘(ℝ, E) I (e.extend I).symm y) :=
  (rfl)

section Algebra

omit [MeasureSpace E]

variable (e : OpenPartialHomeomorph M H) (y : E)

/-- The chart expression of `0` is `0`. -/
@[simp] theorem chartWeakMFDeriv_zero :
    chartWeakMFDeriv I e (0 : (x : M) → TangentSpace I x →L[ℝ] F) y = 0 :=
  ContinuousLinearMap.zero_comp _

variable {e y} in
/-- The chart expression of a field vanishes at the points where the field does. -/
theorem chartWeakMFDeriv_eq_zero (h : Du ((e.extend I).symm y) = 0) :
    chartWeakMFDeriv I e Du y = 0 := by
  rw [chartWeakMFDeriv_apply, h]
  exact ContinuousLinearMap.zero_comp _

/-- The chart expression preserves addition. -/
@[simp] theorem chartWeakMFDeriv_add :
    chartWeakMFDeriv I e (Du + Dv) y = chartWeakMFDeriv I e Du y + chartWeakMFDeriv I e Dv y :=
  ContinuousLinearMap.add_comp ..

/-- The chart expression preserves negation. -/
@[simp] theorem chartWeakMFDeriv_neg :
    chartWeakMFDeriv I e (-Du) y = -chartWeakMFDeriv I e Du y :=
  ContinuousLinearMap.neg_comp ..

/-- The chart expression preserves subtraction. -/
@[simp] theorem chartWeakMFDeriv_sub :
    chartWeakMFDeriv I e (Du - Dv) y = chartWeakMFDeriv I e Du y - chartWeakMFDeriv I e Dv y :=
  ContinuousLinearMap.sub_comp ..

/-- The chart expression preserves scalar multiplication. -/
@[simp] theorem chartWeakMFDeriv_smul (c : ℝ) :
    chartWeakMFDeriv I e (c • Du) y = c • chartWeakMFDeriv I e Du y :=
  ContinuousLinearMap.smul_comp ..

/-- The chart expression commutes with postcomposition by a continuous linear map `L : F → G`. -/
@[simp] theorem chartWeakMFDeriv_clm_comp (L : F →L[ℝ] G) :
    chartWeakMFDeriv I e (fun x ↦ L.comp (Du x)) y = L.comp (chartWeakMFDeriv I e Du y) :=
  ContinuousLinearMap.comp_assoc ..

/-- On a normed space seen as a manifold over itself, the expression of a field in the identity
chart is the field. -/
@[simp] theorem chartWeakMFDeriv_refl (Du : (x : E) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] F) (y : E) :
    chartWeakMFDeriv 𝓘(ℝ, E) (OpenPartialHomeomorph.refl E) Du y = Du y := by
  have hsymm : ⇑((OpenPartialHomeomorph.refl E).extend 𝓘(ℝ, E)).symm = id := by ext; simp
  rw [chartWeakMFDeriv_apply, hsymm, mfderiv_id]
  exact ContinuousLinearMap.comp_id _

end Algebra

variable (I) in
/-- `Du` is a weak differential of `u : M → F`: in every preferred chart `φ = extChartAt I x`, the
chart expression `y ↦ Du (φ⁻¹ y) ∘ dφ⁻¹_y` (`TauCeti.chartWeakMFDeriv`) is a weak derivative of
the chart representative `u ∘ φ⁻¹` on the interior of the chart target, for the measure `volume`
on the model. -/
def HasWeakMFDerivFun (u : M → F) (Du : (x : M) → TangentSpace I x →L[ℝ] F) : Prop :=
  ∀ x : M, HasWeakFDerivOn volume ⟨interior (extChartAt I x).target, isOpen_interior⟩
    (u ∘ (extChartAt I x).symm) (chartWeakMFDeriv I (chartAt H x) Du)

/-- Unfolding characterization of `HasWeakMFDerivFun`. -/
theorem hasWeakMFDerivFun_iff :
    HasWeakMFDerivFun I u Du ↔ ∀ x : M, HasWeakFDerivOn volume
      ⟨interior (extChartAt I x).target, isOpen_interior⟩ (u ∘ (extChartAt I x).symm)
      (chartWeakMFDeriv I (chartAt H x) Du) :=
  Iff.rfl

/-- A family equal at every point to a weak differential of `u` is a weak differential of `u`. -/
theorem HasWeakMFDerivFun.congr_deriv (hu : HasWeakMFDerivFun I u Du) (h : ∀ x, Du x = Dv x) :
    HasWeakMFDerivFun I u Dv := funext h ▸ hu

/-- Weak differentials add. -/
theorem HasWeakMFDerivFun.add [OpensMeasurableSpace E] (hu : HasWeakMFDerivFun I u Du)
    (hv : HasWeakMFDerivFun I v Dv) : HasWeakMFDerivFun I (u + v) (Du + Dv) := fun x ↦
  ((hu x).add (hv x)).congr_ae_deriv (.of_forall fun _ ↦ (chartWeakMFDeriv_add ..).symm)

/-- The weak differential of `-u` is `-Du`. -/
theorem HasWeakMFDerivFun.neg (hu : HasWeakMFDerivFun I u Du) :
    HasWeakMFDerivFun I (-u) (-Du) := fun x ↦
  (hu x).neg.congr_ae_deriv (.of_forall fun _ ↦ (chartWeakMFDeriv_neg ..).symm)

/-- Weak differentials subtract. -/
theorem HasWeakMFDerivFun.sub [OpensMeasurableSpace E] (hu : HasWeakMFDerivFun I u Du)
    (hv : HasWeakMFDerivFun I v Dv) : HasWeakMFDerivFun I (u - v) (Du - Dv) := fun x ↦
  ((hu x).sub (hv x)).congr_ae_deriv (.of_forall fun _ ↦ (chartWeakMFDeriv_sub ..).symm)

/-- The weak differential of `c • u` is `c • Du`. -/
theorem HasWeakMFDerivFun.const_smul (hu : HasWeakMFDerivFun I u Du) (c : ℝ) :
    HasWeakMFDerivFun I (c • u) (c • Du) := fun x ↦
  ((hu x).const_smul c).congr_ae_deriv
    (.of_forall fun _ ↦ (chartWeakMFDeriv_smul ..).symm)

/-- A continuous linear map `L : F → G` carries a weak differential `Du` of `u` to the weak
differential `L ∘ Du` of `L ∘ u`. -/
theorem HasWeakMFDerivFun.clm_comp [OpensMeasurableSpace E] [CompleteSpace G]
    (hu : HasWeakMFDerivFun I u Du) (L : F →L[ℝ] G) :
    HasWeakMFDerivFun I (fun x ↦ L (u x)) (fun x ↦ L.comp (Du x)) := fun x ↦
  ((hu x).clm_comp L).congr_ae_deriv (.of_forall fun _ ↦ (chartWeakMFDeriv_clm_comp ..).symm)

/-- `0` is a weak differential of the zero function. -/
@[simp]
theorem hasWeakMFDerivFun_zero [CompleteSpace F] : HasWeakMFDerivFun I (0 : M → F) 0 := fun _ ↦
  hasWeakFDerivOn_zero.congr_ae_deriv
    (.of_forall fun _ ↦ (chartWeakMFDeriv_zero ..).symm)

/-- A weak differential has a complete codomain. -/
theorem HasWeakMFDerivFun.completeSpace [Nonempty M] (hu : HasWeakMFDerivFun I u Du) :
    CompleteSpace F :=
  (hu (Classical.arbitrary M)).completeSpace

/-- On a normed space seen as a manifold over itself, `Du` is a weak differential of `u` exactly
when it is a weak derivative of `u` on the whole space. -/
theorem hasWeakMFDerivFun_modelWithCornersSelf_iff {u : E → F}
    {Du : (x : E) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] F} :
    HasWeakMFDerivFun 𝓘(ℝ, E) u Du ↔ HasWeakFDerivOn volume ⊤ u Du := by
  refine hasWeakMFDerivFun_iff.trans <| (forall_congr' fun x ↦ ?_).trans (forall_const E)
  have hΩ : (⟨interior (extChartAt 𝓘(ℝ, E) x).target, isOpen_interior⟩ : Opens E) = ⊤ := by
    ext; simp
  have hD (y : E) : chartWeakMFDeriv 𝓘(ℝ, E) (chartAt E x) Du y = Du y := by
    rw [chartAt_self_eq, chartWeakMFDeriv_refl]
  have hu : u ∘ (extChartAt 𝓘(ℝ, E) x).symm = u := by simp
  rw [hΩ, hu]
  exact ⟨fun h ↦ h.congr_ae_deriv (.of_forall hD),
    fun h ↦ h.congr_ae_deriv (.of_forall fun y ↦ (hD y).symm)⟩

/-! ### Chart expressions of differentials of functions -/

section Differential

omit [MeasureSpace E]

variable {e : OpenPartialHomeomorph M H} {y : E}

/-- At an interior point of the chart target, the chart expression of the differential of a function
is the derivative of its representative in the chart. The manifold may have a boundary. -/
theorem chartWeakMFDeriv_mvfderiv (he : e ∈ IsManifold.maximalAtlas I 1 M)
    (hy : y ∈ interior (e.extend I).target)
    (hu : MDifferentiableAt I 𝓘(ℝ, F) u ((e.extend I).symm y)) :
    chartWeakMFDeriv I e (fun x ↦ mvfderiv I u x) y = fderiv ℝ (u ∘ (e.extend I).symm) y := by
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (e.extend I).symm y :=
    e.mdifferentiableAt_extend_symm_of_mem_interior one_ne_zero he hy
  ext v
  rw [chartWeakMFDeriv_apply]
  exact (mvfderiv_comp_apply y hu hsymm v).symm.trans (mvfderiv_eq_fderiv_apply _ y v)

/-- **Product rule for chart expressions.** At an interior point of the chart target, the chart
expression of `ρ • Du + dρ ⊗ u` is `ρ • Du + D(ρ) ⊗ u`, with `ρ`, `u` and `Du` read in the chart.
The manifold may have a boundary. -/
theorem chartWeakMFDeriv_smul_add_smulRight (he : e ∈ IsManifold.maximalAtlas I 1 M) {ρ : M → ℝ}
    (hy : y ∈ interior (e.extend I).target)
    (hρ : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ ((e.extend I).symm y)) :
    chartWeakMFDeriv I e (fun x ↦ ρ x • Du x + (mvfderiv I ρ x).smulRight (u x)) y =
      (ρ ∘ (e.extend I).symm) y • chartWeakMFDeriv I e Du y +
        (fderiv ℝ (ρ ∘ (e.extend I).symm) y).smulRight ((u ∘ (e.extend I).symm) y) := by
  have hcomp {x : M} (A : TangentSpace I x →L[ℝ] F) (c : TangentSpace I x →L[ℝ] ℝ)
      (B : E →L[ℝ] TangentSpace I x) (r : ℝ) (w : F) :
      (r • A + c.smulRight w).comp B = r • A.comp B + (c.comp B).smulRight w := by
    ext v
    simp
  rw [← chartWeakMFDeriv_mvfderiv he hy hρ]
  simp only [chartWeakMFDeriv_apply]
  -- The domain of `mfderiv (e.extend I).symm y` is `TangentSpace 𝓘(ℝ, E) y`, which is `E` by
  -- definition, so `hcomp` applies but cannot be used for rewriting.
  exact hcomp ..

end Differential

/-! ### Almost-everywhere properties and `C¹` functions -/

section Atlas

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [IsManifold I 1 M]

omit [IsManifold I 1 M] in
/-- Over a finite-dimensional model, a constant function has the weak differential `0`. -/
theorem hasWeakMFDerivFun_const [CompleteSpace F] (c : F) :
    HasWeakMFDerivFun I (fun _ : M ↦ c) 0 := fun _ ↦
  (hasWeakFDerivOn_const c).congr_ae_deriv
    (.of_forall fun _ ↦ (chartWeakMFDeriv_zero ..).symm)

/-- Changing a function on a null set of `M` keeps its weak differentials. -/
theorem HasWeakMFDerivFun.congr_ae (hu : HasWeakMFDerivFun I u Du) (h : u =ᶠ[Manifold.ae I M] v) :
    HasWeakMFDerivFun I v Du := fun x ↦ by
  have hae := Manifold.ae_extend_of_ae h (IsManifold.chart_mem_maximalAtlas x) volume
  refine (hu x).congr_ae ((ae_restrict_iff' isOpen_interior.measurableSet).2 ?_)
  filter_upwards [hae] with y hy hyΩ
  exact hy (interior_subset hyΩ)

/-- Changing a weak differential on a null set of `M` gives a weak differential. -/
theorem HasWeakMFDerivFun.congr_ae_deriv (hu : HasWeakMFDerivFun I u Du)
    (h : ∀ᶠ x in Manifold.ae I M, Du x = Dv x) : HasWeakMFDerivFun I u Dv := fun x ↦ by
  have hae := Manifold.ae_extend_of_ae h (IsManifold.chart_mem_maximalAtlas x) volume
  refine (hu x).congr_ae_deriv ((ae_restrict_iff' isOpen_interior.measurableSet).2 ?_)
  filter_upwards [hae] with y hy hyΩ
  exact congrArg (·.comp (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm y))
    (hy (interior_subset hyΩ))

/-- Two fields of linear maps `T_xM → F` agree almost everywhere on the set where `P` holds if, in
every preferred chart, their chart expressions agree almost everywhere on this set in the interior
of the chart target. The manifold may have a boundary. -/
theorem ae_eq_on_of_chartWeakMFDeriv_ae_eq_on {P : M → Prop}
    (h : ∀ x : M, ∀ᵐ y ∂volume.restrict (interior (extChartAt I x).target),
      P ((extChartAt I x).symm y) →
        chartWeakMFDeriv I (chartAt H x) Du y = chartWeakMFDeriv I (chartAt H x) Dv y) :
    ∀ᶠ x in Manifold.ae I M, P x → Du x = Dv x := by
  refine Manifold.ae_iff.2 <| isNullSet_iff_forall_exists_nhds.2 fun x _ ↦
    ⟨(chartAt H x).source, (chartAt H x).open_source.mem_nhds (mem_chart_source H x), ?_⟩
  refine isNullSet_of_measure_extend_image_eq_zero inter_subset_right
    (IsManifold.chart_mem_maximalAtlas x) volume ?_
  have hae := (ae_restrict_iff' isOpen_interior.measurableSet).1 (h x)
  -- The chart target differs from its interior by a null set.
  have hbd := (chartAt H x).measure_diff_interior_extend_eq_zero (I := I) isOpen_univ volume
  simp only [preimage_univ, inter_univ] at hbd
  refine measure_mono_null ?_ (measure_union_null (ae_iff.1 hae) hbd)
  rintro _ ⟨z, ⟨hz, hzs⟩, rfl⟩
  have hzs' : z ∈ (extChartAt I x).source := by rwa [extChartAt_source]
  have hzt := (extChartAt I x).map_source hzs'
  refine or_iff_not_imp_right.2 fun hy' h ↦ hz fun hP ↦ ?_
  have hy : extChartAt I x z ∈ interior (extChartAt I x).target := not_not.1 fun hy ↦ hy' ⟨hzt, hy⟩
  -- The differential of the inverse chart is surjective, so it can be cancelled.
  have hsurj : Function.Surjective
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x z)) := by
    rw [← mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1
      (interior_mono (extChartAt_target_subset_range x) hy))]
    obtain ⟨e, he⟩ := isInvertible_mfderivWithin_extChartAt_symm hzt
    rw [← he]
    exact e.surjective
  have key : Du ((extChartAt I x).symm (extChartAt I x z)) =
      Dv ((extChartAt I x).symm (extChartAt I x z)) := by
    ext w
    obtain ⟨w, rfl⟩ := hsurj w
    have hl := (extChartAt I x).left_inv hzs'
    exact congrArg (· w) (h hy (hl.symm ▸ hP))
  rwa [(extChartAt I x).left_inv hzs'] at key

/-- **Locality on equality sets.** On a `C¹` manifold, possibly with boundary, the weak
differentials of two functions agree almost everywhere on the set where the functions agree. -/
theorem HasWeakMFDerivFun.ae_eq_on_eq (hu : HasWeakMFDerivFun I u Du)
    (hv : HasWeakMFDerivFun I v Dv) : ∀ᶠ x in Manifold.ae I M, u x = v x → Du x = Dv x :=
  ae_eq_on_of_chartWeakMFDeriv_ae_eq_on fun x ↦ (hu x).ae_eq_on_eq (hv x)

/-- **Uniqueness.** On a `C¹` manifold, possibly with boundary, two weak differentials of a
function agree almost everywhere. -/
theorem HasWeakMFDerivFun.ae_eq (hu : HasWeakMFDerivFun I u Du)
    (hv : HasWeakMFDerivFun I u Dv) : ∀ᶠ x in Manifold.ae I M, Du x = Dv x :=
  (hu.ae_eq_on_eq hv).mono fun _ hx ↦ hx rfl

/-- A `C¹` function has the weak differential `mvfderiv`, the differential with values in `F`. -/
theorem _root_.ContMDiff.hasWeakMFDerivFun_mvfderiv [CompleteSpace F]
    (hu : ContMDiff I 𝓘(ℝ, F) 1 u) : HasWeakMFDerivFun I u (fun x ↦ mvfderiv I u x) := fun x ↦ by
  set Ω : Opens E := ⟨interior (extChartAt I x).target, isOpen_interior⟩
  -- The chart representative is `C¹` on the interior of the chart target.
  have hC1 : ContDiffOn ℝ 1 (u ∘ (extChartAt I x).symm) Ω := by
    have h := (contMDiff_iff.1 hu).2 x 0
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
      PartialEquiv.refl_source, preimage_univ, inter_univ] at h
    exact h.mono interior_subset
  refine hC1.hasWeakFDerivOn_fderiv.congr_ae_deriv ?_
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with y hy
  exact (chartWeakMFDeriv_mvfderiv (IsManifold.chart_mem_maximalAtlas x) hy
    (hu.mdifferentiableAt one_ne_zero)).symm

/-- A `C¹` function has the weak differential `mfderiv`. -/
theorem _root_.ContMDiff.hasWeakMFDerivFun_mfderiv [CompleteSpace F]
    (hu : ContMDiff I 𝓘(ℝ, F) 1 u) :
    HasWeakMFDerivFun I u (fun x ↦ mfderiv I 𝓘(ℝ, F) u x) :=
  -- `mvfderiv` is `mfderiv` followed by the identification of the tangent spaces of `F` with `F`,
  -- which is the identity by definition.
  hu.hasWeakMFDerivFun_mvfderiv.congr_deriv fun _ ↦ rfl

end Atlas

end TauCeti
