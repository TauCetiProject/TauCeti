/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.FirstOrder.HigherOrder

/-!
# Covariant derivatives on higher-order Sobolev sections and the connection norm

Let `M` be a smooth manifold without boundary modelled on a finite-dimensional real inner product
space `E`, and `V → M` a smooth real vector bundle with finite-dimensional model fibre `F` and a
finite bundle atlas `A` (so `M` is compact). A smooth covariant derivative `∇` on `V` extends to a
bounded operator

`∇ : W^{k+1,p}(V) → W^{k,p}(T*M ⊗ V)`

for every natural number `k` and every `1 ≤ p ≤ ∞` (`IsCovariantDerivativeOn.sobolevSuccL`). In
chart `i` it sends a Sobolev section with chart data `uᵢ` to `Duᵢ + Zᵢ uᵢ`, for the weak derivative
`Duᵢ` of `uᵢ` and the connection form `Zᵢ` of `∇` in the frame of chart `i`
(`IsCovariantDerivativeOn.chartValueL_sobolevSuccL_ae`). It is the realization
`TauCeti.FiniteBundleAtlas.firstOrderSobolevSuccL` with the identity as leading part, and at
`k = 0` it is the realization `IsCovariantDerivativeOn.sobolevL` from `W^{1,p}`
(`IsCovariantDerivativeOn.sobolevSuccL_zero`).

**The connection norm.** Measuring the highest derivatives of a section through `∇` gives a norm
equivalent to the finite-chart norm of `W^{k+1,p}(V)`: there is `C` with

`‖u‖_{W^{k+1,p}} ≤ C (‖u‖_{W^{k,p}} + ‖∇u‖_{W^{k,p}})`

for every `u ∈ W^{k+1,p}(V)`
(`IsCovariantDerivativeOn.exists_norm_le_mul_norm_lowerOrderL_add_norm_sobolevSuccL`), and
conversely `‖u‖_{W^{k,p}} + ‖∇u‖_{W^{k,p}} ≤ C' ‖u‖_{W^{k+1,p}}`
(`IsCovariantDerivativeOn.exists_norm_lowerOrderL_add_norm_sobolevSuccL_le`). Here `‖u‖_{W^{k,p}}`
is the norm of `u` with its highest weak derivative forgotten and `‖∇u‖_{W^{k,p}}` that of `∇u` in
`W^{k,p}(T*M ⊗ V)`, both measured in the charts of `A`; at `k = 0` they are the `Lᵖ` norms of `u`
and of `∇u`. Indeed, in chart `i` the components of the weak derivative of `uᵢ` are those of
`(∇u)ᵢ - Zᵢ uᵢ`, multiplication by the smooth connection form `Zᵢ` only sees the order-`k` norm of
`uᵢ`, and the order-`k + 1` norm of a chart component is controlled by its order-`k` norm and the
order-`k` norms of its derivative components
(`TauCeti.SectionChartData.exists_norm_le_norm_lowerOrder_add_sum_norm_chartDerivDataL`).

## Main definitions

* `IsCovariantDerivativeOn.sobolevSuccL`: the bounded realization of a smooth covariant derivative
  from `W^{k+1,p}` sections to `W^{k,p}` one-forms.

## Main results

* `IsCovariantDerivativeOn.chartValueL_sobolevSuccL_ae`: in chart `i` the realization is
  `Duᵢ + Zᵢ uᵢ`, for any weak derivative `Duᵢ` of the chart data `uᵢ`.
* `IsCovariantDerivativeOn.restrictL_sobolevSuccL_apply`: its order-`k` components in chart `i` are
  those of the weak derivative of `uᵢ` plus those of `Zᵢ uᵢ`.
* `IsCovariantDerivativeOn.sobolevSuccL_zero`: at `k = 0` it is `IsCovariantDerivativeOn.sobolevL`.
* `IsCovariantDerivativeOn.lowerOrdersL_sobolevSuccL_add`,
  `IsCovariantDerivativeOn.lowerOrderL_sobolevSuccL`: the realizations at different orders commute
  with forgetting weak derivatives.
* `IsCovariantDerivativeOn.chartValueL_sobolevSuccL_ofContMDiffSection_ae`,
  `IsCovariantDerivativeOn.coe_sobolevSuccL_ofContMDiffSection`: on `C^{k+1}` sections the
  realization is `∇`.
* `IsCovariantDerivativeOn.exists_norm_le_mul_norm_lowerOrderL_add_norm_sobolevSuccL`,
  `IsCovariantDerivativeOn.exists_norm_lowerOrderL_add_norm_sobolevSuccL_le`: the finite-chart norm
  of `W^{k+1,p}(V)` and the connection norm `‖u‖_{W^{k,p}} + ‖∇u‖_{W^{k,p}}` are equivalent.

## References

* E. Hebey, *Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities*, Courant Lecture
  Notes **5**, AMS, 1999, Chapter 2 (Sobolev spaces of a compact manifold defined by covariant
  derivatives, and their description in charts).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set TauCeti TauCeti.FiniteBundleAtlas
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace IsCovariantDerivativeOn

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {cov : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x}
  (hcov : IsCovariantDerivativeOn F cov) (hs : ContMDiffCovariantDerivativeOn F ∞ cov univ)
  (A : FiniteBundleAtlas E M F V) (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (k : ℕ)

/-! ### The realization -/

include hcov hs in
/-- **The realization of a smooth covariant derivative at order `k + 1`** `∇` as a bounded
operator `W^{k+1,p}(V) → W^{k,p}(T*M ⊗ V)`, for `1 ≤ p ≤ ∞`: the realization
`TauCeti.FiniteBundleAtlas.firstOrderSobolevSuccL` with leading part the identity. In chart `i` it
sends a Sobolev section with chart data `uᵢ` to `Duᵢ + Zᵢ uᵢ`, for the weak derivative `Duᵢ` of
`uᵢ` and the connection form `Zᵢ` of `∇` in chart `i`
(`IsCovariantDerivativeOn.chartValueL_sobolevSuccL_ae`). -/
def sobolevSuccL : SobolevSection A μ p (k + 1) →L[ℝ] SobolevSection A.tangentHom μ p k :=
  A.firstOrderSobolevSuccL μ p (ContinuousLinearMap.id ℝ (E →L[ℝ] F))
    (fun _ ↦ (hcov.mono (subset_univ _)).contDiffOn_chartZeroOrder hs) (fun _ _ _ _ _ ↦ rfl)
    (fun _ _ _ hy v ↦ (hcov.mono (subset_univ _)).fderiv_coordChangeL_add_chartZeroOrder hy v) k

/-- The realization of `∇` at order `k + 1` is the realization
`TauCeti.FiniteBundleAtlas.firstOrderSobolevSuccL` with the identity as leading part. -/
theorem sobolevSuccL_eq_firstOrderSobolevSuccL :
    hcov.sobolevSuccL hs A μ p k =
      A.firstOrderSobolevSuccL μ p (ContinuousLinearMap.id ℝ (E →L[ℝ] F))
        (fun _ ↦ (hcov.mono (subset_univ _)).contDiffOn_chartZeroOrder hs) (fun _ _ _ _ _ ↦ rfl)
        (fun _ _ _ hy v ↦ (hcov.mono (subset_univ _)).fderiv_coordChangeL_add_chartZeroOrder hy v)
        k :=
  (rfl)

/-- **The chart formula of the realization.** In chart `i`, the realization of a Sobolev section
of order `k + 1` with chart data `uᵢ` is `Duᵢ + Zᵢ uᵢ` almost everywhere on the image of the
chart, where `Duᵢ` is any weak derivative of `uᵢ` and `Zᵢ` is the connection form of `∇` in
chart `i`. -/
theorem chartValueL_sobolevSuccL_ae (w : SobolevSection A μ p (k + 1)) {i : Fin A.n}
    {Du : E → E →L[ℝ] F}
    (hDu : HasWeakFDerivOn μ (A.image i) (A.sectionChartData.chartValueL μ p (k + 1) i w) Du) :
    A.tangentHom.sectionChartData.chartValueL μ p k i
        (hcov.sobolevSuccL hs A μ p k w : A.tangentHom.sectionChartData.SobolevData μ p k)
      =ᵐ[μ.restrict (A.image i)] fun y ↦
        Du y + A.chartZeroOrder cov i y (A.sectionChartData.chartValueL μ p (k + 1) i w y) := by
  rw [sobolevSuccL_eq_firstOrderSobolevSuccL]
  exact A.chartValueL_firstOrderSobolevSuccL_ae μ p _ _ _ _ k w hDu

/-- **The components of the realization.** In chart `i`, the order-`k` components of the
realization of a Sobolev section `w` of order `k + 1`, read on the image of chart `i` of `A`, are
the components `TauCeti.SectionChartData.chartDerivDataL` of the weak derivative of the chart data
of `w`, plus those of the connection form applied to the chart data. -/
theorem restrictL_sobolevSuccL_apply (w : SobolevSection A μ p (k + 1)) (i : Fin A.n)
    (c : Fin (finrank ℝ (E →L[ℝ] F))) :
    Wkp.restrictL (U := A.sectionChartData.image i) (sectionChartData_image_tangentHom A i).ge k
        ((hcov.sobolevSuccL hs A μ p k w : A.tangentHom.sectionChartData.SobolevData μ p k) i c) =
      A.sectionChartData.chartDerivDataL μ p k i w c +
        A.zeroOrderL μ p k ((hcov.mono (subset_univ _)).contDiffOn_chartZeroOrder hs) w c := by
  rw [sobolevSuccL_eq_firstOrderSobolevSuccL]
  refine (A.restrictL_firstOrderSobolevSuccL_apply μ p _ _ _ _ k w i c).trans ?_
  rw [SectionChartData.fiberMap_id]
  -- the identity acts on the components by restriction, here to the same open set
  exact congrArg (· + _) (Wkp.restrictL_self k _)

/-- **Agreement at order one.** The realization from `W^{1,p}` (the case `k = 0`) is
`IsCovariantDerivativeOn.sobolevL`. -/
@[simp]
theorem sobolevSuccL_zero : hcov.sobolevSuccL hs A μ p 0 = hcov.sobolevL hs A μ p := by
  refine ContinuousLinearMap.ext fun w ↦ SectionChartData.eq_of_chartValueL_ae_eq fun i ↦
    (ae_image_tangentHom_iff A μ i).2 ?_
  have hDu := A.sectionChartData.hasWeakFDerivOn_chartValueL μ p i w
  filter_upwards [chartValueL_sobolevSuccL_ae hcov hs A μ p 0 w hDu,
    chartValueL_sobolevL_ae hcov hs A μ p w hDu] with y h₁ h₂
  rw [h₁, h₂]

/-- **Compatibility with the order.** Forgetting the highest weak derivative of the realization of
a Sobolev section of order `k + 2` gives the realization of the section regarded as one of order
`k + 1`. -/
@[simp]
theorem lowerOrderL_sobolevSuccL (w : SobolevSection A μ p (k + 1 + 1)) :
    A.tangentHom.sectionChartData.lowerOrderL μ p k (hcov.sobolevSuccL hs A μ p (k + 1) w) =
      hcov.sobolevSuccL hs A μ p k (A.sectionChartData.lowerOrderL μ p (k + 1) w) := by
  simp only [sobolevSuccL_eq_firstOrderSobolevSuccL]
  exact A.lowerOrderL_firstOrderSobolevSuccL μ p _ _ _ _ k w

/-- **Compatibility with the order.** Forgetting the `d` highest weak derivatives of the
realization of a Sobolev section of order `k + d + 1` gives the realization of the section regarded
as one of order `k + 1`. -/
theorem lowerOrdersL_sobolevSuccL_add (d : ℕ) (w : SobolevSection A μ p (k + d + 1)) :
    A.tangentHom.sectionChartData.lowerOrdersL μ p k d (hcov.sobolevSuccL hs A μ p (k + d) w) =
      hcov.sobolevSuccL hs A μ p k
        (A.sectionChartData.lowerOrdersL μ p (k + 1) d ((Nat.add_right_comm k d 1) ▸ w)) := by
  simp only [sobolevSuccL_eq_firstOrderSobolevSuccL]
  exact A.lowerOrdersL_firstOrderSobolevSuccL_add μ p _ _ _ _ k d w

/-- **Agreement on smooth sections.** The realization of `∇` sends the Sobolev section of a
`C^{k+1}` section `s` to the one-form whose chart data are the readings of `∇ s`. -/
theorem chartValueL_sobolevSuccL_ofContMDiffSection_ae
    (s : Cₛ^((k + 1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, E); F, V⟯) (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ p k i
        (hcov.sobolevSuccL hs A μ p k (SobolevSection.ofContMDiffSection A μ p (k + 1) s) :
          A.tangentHom.sectionChartData.SobolevData μ p k)
      =ᵐ[μ.restrict (A.image i)] A.tangentHom.coord i (cov s) := by
  rw [sobolevSuccL_eq_firstOrderSobolevSuccL]
  exact chartValueL_firstOrderSobolevSuccL_ofContMDiffSection_ae k (fun s _ _ hz ↦
    (hcov.mono (subset_univ _)).coord_tangentHom_eq_fderiv_add_chartZeroOrder hz
      ((s.contMDiff _).mdifferentiableAt one_ne_zero)) s i

/-- **The realization on smooth sections.** If `∇ s` is a `Cᵏ` one-form `η` for a `C^{k+1}`
section `s`, then the realization of `∇` at order `k + 1` sends the Sobolev section of `s` to the
Sobolev section of `η`. -/
theorem coe_sobolevSuccL_ofContMDiffSection {s : Cₛ^((k + 1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, E); F, V⟯}
    {η : Cₛ^((k : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, E); E →L[ℝ] F,
      fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x⟯}
    (h : ∀ x, cov s x = η x) :
    hcov.sobolevSuccL hs A μ p k (SobolevSection.ofContMDiffSection A μ p (k + 1) s) =
      SobolevSection.ofContMDiffSection A.tangentHom μ p k η := by
  rw [sobolevSuccL_eq_firstOrderSobolevSuccL]
  exact firstOrderSobolevSuccL_ofContMDiffSection k (fun s _ _ hz ↦
    (hcov.mono (subset_univ _)).coord_tangentHom_eq_fderiv_add_chartZeroOrder hz
      ((s.contMDiff _).mdifferentiableAt one_ne_zero)) h

/-! ### The connection norm -/

/-- In chart `i`, the components of the weak derivative of the chart data of a Sobolev section of
order `k + 1` are controlled by the realization of `∇` and by the section with its highest weak
derivative forgotten: they are the components of `(∇u)ᵢ - Zᵢ uᵢ`. -/
private theorem exists_norm_chartDerivDataL_le (i : Fin A.n) :
    ∃ C, 0 ≤ C ∧ ∀ (w : SobolevSection A μ p (k + 1)) (a : Fin (finrank ℝ (E →L[ℝ] F))),
      ‖A.sectionChartData.chartDerivDataL μ p k i w a‖ ≤
        ‖hcov.sobolevSuccL hs A μ p k w‖ + C * ‖A.sectionChartData.lowerOrderL μ p k w‖ := by
  obtain ⟨C, hC⟩ := A.exists_norm_zeroOrderL_apply_le μ p k
    ((hcov.mono (subset_univ _)).contDiffOn_chartZeroOrder (A := A) (i := i) hs)
  refine ⟨max C 0, le_max_right _ _, fun w a ↦ ?_⟩
  -- the components of the weak derivative are those of the realization minus the connection form
  calc ‖A.sectionChartData.chartDerivDataL μ p k i w a‖
      = ‖Wkp.restrictL (U := A.sectionChartData.image i)
            (sectionChartData_image_tangentHom A i).ge k
            ((hcov.sobolevSuccL hs A μ p k w : A.tangentHom.sectionChartData.SobolevData μ p k) i a)
          - A.zeroOrderL μ p k ((hcov.mono (subset_univ _)).contDiffOn_chartZeroOrder hs)
            (w : A.sectionChartData.SobolevData μ p (k + 1)) a‖ :=
        congrArg norm (eq_sub_of_add_eq (hcov.restrictL_sobolevSuccL_apply hs A μ p k w i a).symm)
    _ ≤ ‖hcov.sobolevSuccL hs A μ p k w‖ + max C 0 * ‖A.sectionChartData.lowerOrderL μ p k w‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · exact (Wkp.norm_restrictL_le _ k _).trans
            (SectionChartData.norm_component_le (hcov.sobolevSuccL hs A μ p k w) i a)
        · refine (hC _ a).trans ?_
          rw [← SectionChartData.coe_lowerOrderL]
          exact mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)

include hcov hs in
/-- **The finite-chart norm is bounded by the connection norm.** For a smooth covariant derivative
`∇` on a vector bundle with a finite bundle atlas, there is `C` with
`‖u‖_{W^{k+1,p}} ≤ C (‖u‖_{W^{k,p}} + ‖∇u‖_{W^{k,p}})` for every `u ∈ W^{k+1,p}(V)`, where
`‖u‖_{W^{k,p}}` is the norm of `u` with its highest weak derivative forgotten and
`‖∇u‖_{W^{k,p}}` that of its covariant derivative in `W^{k,p}(T*M ⊗ V)`. -/
theorem exists_norm_le_mul_norm_lowerOrderL_add_norm_sobolevSuccL :
    ∃ C, ∀ w : SobolevSection A μ p (k + 1),
      ‖w‖ ≤ C * (‖A.sectionChartData.lowerOrderL μ p k w‖ + ‖hcov.sobolevSuccL hs A μ p k w‖) := by
  obtain ⟨K, hK⟩ := A.sectionChartData.exists_norm_le_norm_lowerOrder_add_sum_norm_chartDerivDataL
    μ p k
  choose C hC0 hC using exists_norm_chartDerivDataL_le hcov hs A μ p k
  set N : ℝ := (Fintype.card (Fin (finrank ℝ (E →L[ℝ] F))) : ℝ)
  set K' := max K 0
  refine ⟨∑ i : Fin A.n, ∑ _j : Fin (finrank ℝ F), (1 + K' * N * (1 + C i)), fun w ↦ ?_⟩
  set a := ‖A.sectionChartData.lowerOrderL μ p k w‖
  set b := ‖hcov.sobolevSuccL hs A μ p k w‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hK' : 0 ≤ K' := le_max_right _ _
  have key (i : Fin A.n) (j : Fin (finrank ℝ F)) :
      ‖(w : A.sectionChartData.SobolevData μ p (k + 1)) i j‖ ≤
        (1 + K' * N * (1 + C i)) * (a + b) := by
    -- the order-`k` part of the component is a component of the lowered section
    have hlow : ‖Wkp.lowerOrder k ((w : A.sectionChartData.SobolevData μ p (k + 1)) i j)‖ ≤ a := by
      have h := SectionChartData.norm_component_le (A.sectionChartData.lowerOrderL μ p k w) i j
      exact (congrArg norm (A.sectionChartData.lowerOrderL_apply μ p k w i j)).symm.trans_le h
    have hsum : ∑ c, ‖A.sectionChartData.chartDerivDataL μ p k i w c‖ ≤ N * (b + C i * a) := by
      calc ∑ c, ‖A.sectionChartData.chartDerivDataL μ p k i w c‖
          ≤ ∑ _c : Fin (finrank ℝ (E →L[ℝ] F)), (b + C i * a) :=
            Finset.sum_le_sum fun c _ ↦ hC i w c
        _ = N * (b + C i * a) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hS : 0 ≤ ∑ c, ‖A.sectionChartData.chartDerivDataL μ p k i w c‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    calc ‖(w : A.sectionChartData.SobolevData μ p (k + 1)) i j‖
        ≤ a + K' * (N * (b + C i * a)) :=
          (hK i w j).trans (add_le_add hlow ((mul_le_mul_of_nonneg_right (le_max_left K 0) hS).trans
            (mul_le_mul_of_nonneg_left hsum hK')))
      _ ≤ (1 + K' * N * (1 + C i)) * (a + b) := by
          have := hC0 i
          nlinarith [mul_nonneg hK' hN, mul_nonneg (mul_nonneg hK' hN) this,
            mul_nonneg (mul_nonneg (mul_nonneg hK' hN) this) hb]
  calc ‖w‖ ≤ ∑ i, ∑ j, (1 + K' * N * (1 + C i)) * (a + b) :=
        A.sectionChartData.norm_le_sum_of_norm_le μ p (k + 1) key
    _ = _ := by simp only [Finset.sum_mul]

include hcov hs in
/-- **The connection norm is bounded by the finite-chart norm.** For a smooth covariant derivative
`∇` on a vector bundle with a finite bundle atlas, there is `C` with
`‖u‖_{W^{k,p}} + ‖∇u‖_{W^{k,p}} ≤ C ‖u‖_{W^{k+1,p}}` for every `u ∈ W^{k+1,p}(V)`. Together with
`IsCovariantDerivativeOn.exists_norm_le_mul_norm_lowerOrderL_add_norm_sobolevSuccL`, the
finite-chart and connection norms of `W^{k+1,p}(V)` are equivalent. -/
theorem exists_norm_lowerOrderL_add_norm_sobolevSuccL_le :
    ∃ C, ∀ w : SobolevSection A μ p (k + 1),
      ‖A.sectionChartData.lowerOrderL μ p k w‖ + ‖hcov.sobolevSuccL hs A μ p k w‖ ≤ C * ‖w‖ :=
  ⟨‖A.sectionChartData.lowerOrderL μ p k‖ + ‖hcov.sobolevSuccL hs A μ p k‖, fun w ↦ by
    rw [add_mul]
    exact add_le_add ((A.sectionChartData.lowerOrderL μ p k).le_opNorm _)
      ((hcov.sobolevSuccL hs A μ p k).le_opNorm w)⟩

end IsCovariantDerivativeOn
