/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
import TauCeti.Geometry.Manifold.ContMDiff.HalfCylinder
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Readings of maps and structures along the ends of the pair of pants

Read a map `u` on the pair of pants `S = ℂ ∖ {0, 1}` along the end `q` in its positive end chart
`φ'_q` (`TauCeti.Floer.positiveEndChart`) at a height `ρ`, `w(z) = u(φ'_q(z + (ρ, 0)))`. The
reading is defined on the half-plane `s > -ρ`, where it lies in `S`. Compactness theorems for
Floer cylinders, such as the theorem on long necks, ask for maps on the whole cylinder and for
structures `t ↦ J(t)` read in charts and uniformly tame. This file supplies these facts for the
readings and for the structures `t ↦ J(±t)` of the positive end of `q`.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.integrableOn_floerEnergyDensity_comp_positiveEndChart_add`:
  the energy density of the reading of a `C¹` map, for the cylindrical datum `H'_q(t) dt` of the
  positive end Hamiltonian, is integrable over every band above the height `-ρ`; the same holds for
  any datum `K_t(s, t) dt` of class `C¹`, such as a continuation homotopy on a neck
  (`IsNondegenerate.integrableOn_floerEnergyDensity_comp_positiveEndChart_add_of_contMDiff`).
* `TauCeti.Floer.exists_contMDiff_eventuallyEq_comp_positiveEndChart_add`: the reading of a map
  smooth on `S` agrees above the height `2 - ρ` with a map smooth on the whole cylinder, the
  extension of the reading from the half-cylinder `s > -ρ`
  (`TauCeti.exists_contMDiff_periodic_eq_of_contMDiffOn_Ioi_prod`).
* `TauCeti.Floer.tendstoLocallyUniformlyOn_comp_positiveEndChart_add_of_eventuallyEq`: for heights
  `ρₖ → ∞`, readings and such smoothings have the same locally uniform limits.
* `TauCeti.Floer.eventually_forall_norm_comp_sub_add_norm_sub_le`: if maps on `S` converge in
  `C¹` locally uniformly, then their readings in a `C¹` chart converge in `C¹` uniformly on every
  compact set the chart sends into `S`; in the positive end chart of an end, on every window
  `[T₀, T] × [0, 1]` with `T₀ > 0`
  (`TauCeti.Floer.eventually_forall_norm_comp_positiveEndChart_sub_add_norm_sub_le`).
* `IsNondegenerate.contDiffOn_almostComplexInChartAt_and_exists_pos_forall_mul_norm_le`, in the
  namespace `TauCeti.SmoothTwoForm`: the structures `t ↦ J(±t)` of the end `q`, for `C³`
  structures `J` of period one tamed by a nondegenerate two-form on a closed manifold, read `C³`
  in charts and are uniformly tame.
-/

public section

open Bundle Filter Function MeasureTheory Set Topology
open TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti

namespace Floer

variable {E X M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  {I : ModelWithCorners ℝ E X} [TopologicalSpace M] [ChartedSpace X M]

/-- **Smoothing a reading of an end.** The reading `z ↦ u(φ'_q(z + (ρ, 0)))` of a map `u` smooth on
`S` agrees, near every point at a height above `2 - ρ`, with a map smooth on the whole cylinder
and of period one in `t`: the reading is smooth on the half-cylinder `s > -ρ`, where it lies in
`S`, so it extends from there
(`TauCeti.exists_contMDiff_periodic_eq_of_contMDiffOn_Ioi_prod`). -/
theorem exists_contMDiff_eventuallyEq_comp_positiveEndChart_add {q : Puncture}
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u thricePuncturedSphereReal)
    (ρ : ℝ) :
    ∃ w : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧ (∀ s t, w (s, t + 1) = w (s, t)) ∧
      ∀ z : ℝ × ℝ, 2 < z.1 + ρ → w =ᶠ[𝓝 z] fun z ↦ u (positiveEndChart q (z + (ρ, 0))) := by
  obtain ⟨w, hw, hwper, h⟩ := exists_contMDiff_periodic_eq_of_contMDiffOn_Ioi_prod
    (a := -ρ) (m := 2 - ρ)
    (u := fun z ↦ u (positiveEndChart q (z + (ρ, 0)))) (by linarith)
    (hu.comp ((contDiff_positiveEndChart q _).comp
      (contDiff_id.add contDiff_const)).contMDiff.contMDiffOn fun z hz ↦
        positiveEndChart_mem_thricePuncturedSphereReal (by
          simp only [Prod.fst_add]; linarith [mem_Ioi.1 hz.1]))
    fun s t ↦ by simp only [Prod.mk_add_mk, add_zero, positiveEndChart_add_one]
  exact ⟨w, hw, hwper, fun z hz ↦ eventuallyEq_nhds_of_forall_lt_fst h (by linarith)⟩

omit [TopologicalSpace M] in
/-- **Readings and their smoothings have the same locally uniform limits.** If maps `w k` agree near
every point at a height above `2 - ρ k` with the readings `z ↦ u k (φ'_q(z + (ρ k, 0)))`, and
`ρ k → ∞`, then along every subsequence along which the `w k` converge locally uniformly after `e`
on a set, so do the readings. -/
theorem tendstoLocallyUniformlyOn_comp_positiveEndChart_add_of_eventuallyEq
    [NormedAddCommGroup F] {e : M → F} {q : Puncture} {u w : ℕ → ℝ × ℝ → M} {ρ : ℕ → ℝ}
    (hρ : Tendsto ρ atTop atTop)
    (hev : ∀ k (z : ℝ × ℝ), 2 < z.1 + ρ k →
      w k =ᶠ[𝓝 z] fun z ↦ u k (positiveEndChart q (z + (ρ k, 0))))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {g : ℝ × ℝ → F} {s : Set (ℝ × ℝ)}
    (h : TendstoLocallyUniformlyOn (fun n ↦ e ∘ w (φ n)) g atTop s) :
    TendstoLocallyUniformlyOn
      (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (ρ (φ n), 0)))) g atTop s := by
  rw [tendstoLocallyUniformlyOn_iff_filter] at h ⊢
  intro y hy
  refine (h y hy).congr ?_
  -- Near `y` and for `n` large, the height `z.1 + ρ (φ n)` exceeds `2`.
  filter_upwards [((hρ.comp hφ.tendsto_atTop).eventually_gt_atTop (3 - y.1)).prod_mk
    (nhdsWithin_le_nhds (continuous_fst.continuousAt.eventually
      (lt_mem_nhds (sub_one_lt y.1))))] with ⟨n, z⟩ ⟨hn, hz⟩
  simp only [comp_apply] at hn hz ⊢
  exact congrArg e ((hev (φ n) z (by linarith)).eq_of_nhds)

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **`C¹` convergence read in a chart.** If `w_k → u` in `C¹` locally uniformly on `S`, then for a
`C¹` map `φ` of the plane sending a compact set `K` into `S`, `w_k ∘ φ → u ∘ φ` in `C¹` uniformly
on `K`. -/
theorem eventually_forall_norm_comp_sub_add_norm_sub_le {ι : Type*} {l : Filter ι}
    {w : ι → ℝ × ℝ → V} {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) thricePuncturedSphereReal)
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    {φ : ℝ × ℝ → ℝ × ℝ} (hφ : ContDiff ℝ 1 φ) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKS : MapsTo φ K thricePuncturedSphereReal) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in l, ∀ ζ ∈ K, ‖(w k ∘ φ) ζ - (u ∘ φ) ζ‖ +
      ‖fderiv ℝ (w k ∘ φ) ζ - fderiv ℝ (u ∘ φ) ζ‖ ≤ ε := by
  have hφK : IsCompact (φ '' K) := hK.image hφ.continuous
  have hφS : φ '' K ⊆ thricePuncturedSphereReal := hKS.image_subset
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hφ.continuous_fderiv one_ne_zero).continuousOn
  set M' := max M 0
  have hη : 0 < ε / 2 / (M' + 1) := by positivity
  filter_upwards [hwu.eventually_forall_dist_lt hφK hφS (half_pos hε),
    hdwu.eventually_forall_dist_lt hφK hφS hη] with k h₁ h₂ ζ hζ
  have hφζ := hKS hζ
  have hdφ : DifferentiableAt ℝ φ ζ := hφ.differentiable one_ne_zero ζ
  have hd {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f thricePuncturedSphereReal) :
      DifferentiableAt ℝ f (φ ζ) :=
    (hf.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hφζ)).differentiableAt one_ne_zero
  have hA := h₁ _ (mem_image_of_mem _ hζ)
  have hB := h₂ _ (mem_image_of_mem _ hζ)
  rw [dist_eq_norm] at hA hB
  have hMζ : ‖fderiv ℝ φ ζ‖ ≤ M' := (hM ζ hζ).trans (le_max_left _ _)
  rw [Function.comp_apply, Function.comp_apply, fderiv_comp ζ (hd (hw k)) hdφ,
    fderiv_comp ζ (hd hu) hdφ, ← ContinuousLinearMap.sub_comp]
  have hc := (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hMζ
    (norm_nonneg (fderiv ℝ (w k) (φ ζ) - fderiv ℝ u (φ ζ))))
  have hM0 : 0 ≤ M' := le_max_right _ _
  have h3 : ε / 2 / (M' + 1) * M' ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hB.le hM0]

/-- **`C¹` convergence read in an end chart.** If `w_k → u` in `C¹` locally uniformly on `S`, then
read in the positive end chart of an end, `w_k ∘ φ'_r → u ∘ φ'_r` in `C¹` uniformly on every window
`[T₀, T] × [0, 1]`, `T₀ > 0`. -/
theorem eventually_forall_norm_comp_positiveEndChart_sub_add_norm_sub_le (r : Puncture) {ι : Type*}
    {l : Filter ι} {w : ι → ℝ × ℝ → V} {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) thricePuncturedSphereReal)
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in l, ∀ ζ ∈ Icc T₀ T ×ˢ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart r) ζ - (u ∘ positiveEndChart r) ζ‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart r) ζ - fderiv ℝ (u ∘ positiveEndChart r) ζ‖ ≤ ε :=
  eventually_forall_norm_comp_sub_add_norm_sub_le hu hw hwu hdwu (contDiff_positiveEndChart r 1)
    (isCompact_Icc.prod isCompact_Icc)
    (fun _ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal (hT₀.trans_le hζ.1.1)) hε

end Normed

end Floer

namespace SmoothTwoForm

open Floer

variable {E X M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [TopologicalSpace M] [ChartedSpace X M]
  [IsManifold I ⊤ M] {σ : SmoothTwoForm I M}

/-- The energy density of the reading `z ↦ u(φ'_q(z + (ρ, 0)))` of a map `u` of class `C¹` on `S`,
for a datum `K_t(s, t) dt` with `K_t` of class `C¹` on `(ℝ × ℝ) × M`, is integrable over every band
`[a', b'] × [0, 1)` of heights above `-ρ`, where the reading lies in `S`. -/
theorem IsNondegenerate.integrableOn_floerEnergyDensity_comp_positiveEndChart_add_of_contMDiff
    (hω : σ.IsNondegenerate) {q : Puncture} {Kt : ℝ × ℝ → M → ℝ}
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt)) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {ρ a' b' : ℝ}
    (ha' : 0 < a' + ρ) :
    IntegrableOn (σ.floerEnergyDensity (fun _ _ ↦ 0) Kt
      (fun z ↦ u (positiveEndChart q (z + (ρ, 0))))) (Icc a' b' ×ˢ Ico 0 1) := by
  -- The reading is `C¹` on the open half-plane `s > -ρ`, and the Hamiltonian vector fields of the
  -- data `0` and `K_t dt` are continuous, so the energy density is continuous there.
  have hU : IsOpen {z : ℝ × ℝ | 0 < z.1 + ρ} :=
    isOpen_lt continuous_const (continuous_fst.add continuous_const)
  have hw : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (fun z ↦ u (positiveEndChart q (z + (ρ, 0))))
      {z | 0 < z.1 + ρ} :=
    hu.comp ((contDiff_positiveEndChart q 1).comp
      (contDiff_id.add contDiff_const)).contMDiff.contMDiffOn fun z hz ↦
        positiveEndChart_mem_thricePuncturedSphereReal (by
          rw [Prod.fst_add]
          exact Set.mem_ofPred_eq.mp hz)
  have hX₀ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (0 + 1)
      (uncurry fun (_ : ℝ × ℝ) (_ : M) ↦ (0 : ℝ)) := contMDiff_const
  have hX₁ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (0 + 1) (uncurry Kt) := by
    rwa [zero_add]
  have hcont := σ.continuousOn_floerEnergyDensity (Ks := fun _ _ ↦ 0) (Kt := Kt) hU hw
    (hω.contMDiff_hamiltonianVectorField_uncurry (n := 0) (by simp) hX₀).continuous.continuousOn
    (hω.contMDiff_hamiltonianVectorField_uncurry (n := 0) (by simp) hX₁).continuous.continuousOn
  refine ((hcont.mono fun z hz ↦ ?_).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono subset_rfl Ico_subset_Icc_self)
  rw [Set.mem_ofPred_eq]
  linarith [hz.1.1]

/-- The energy density of the reading `z ↦ u(φ'_q(z + (ρ, 0)))` of a map `u` of class `C¹` on `S`,
for the cylindrical datum `H'_q(t) dt` of a `C¹` Hamiltonian, is integrable over every band
`[a', b'] × [0, 1)` of heights above `-ρ`, where the reading lies in `S`. -/
theorem IsNondegenerate.integrableOn_floerEnergyDensity_comp_positiveEndChart_add
    (hω : σ.IsNondegenerate) {q : Puncture} {Hb : Puncture → ℝ → M → ℝ}
    (hHbs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb q))) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {ρ a' b' : ℝ}
    (ha' : 0 < a' + ρ) :
    IntegrableOn (σ.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ positiveEndHamiltonian Hb q z.2)
      (fun z ↦ u (positiveEndChart q (z + (ρ, 0))))) (Icc a' b' ×ˢ Ico 0 1) :=
  hω.integrableOn_floerEnergyDensity_comp_positiveEndChart_add_of_contMDiff
    ((contMDiff_uncurry_positiveEndHamiltonian hHbs).comp
      ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) hu ha'

variable [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}

/-- The structures `t ↦ Jb(±t)` of the positive end of `q`, for `C³` structures `Jb` of period one
tamed by `σ`, read `C³` in the charts of the closed manifold `M`, and they are uniformly tame with
respect to a `C¹` map `e : M → F`. -/
theorem IsNondegenerate.contDiffOn_almostComplexInChartAt_and_exists_pos_forall_mul_norm_le
    (hω : σ.IsNondegenerate) (q : Puncture) {Jb : ℝ → SmoothAlmostComplexStructure I M}
    (hJb : ∀ t, σ.Tames (Jb t)) (hJbp : Periodic Jb 1)
    (hJbs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jb p.1).toEndomorphism p.2)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    (∀ α : M, ContDiffOn ℝ 3
      (almostComplexInChartAt I α fun t ↦ (Jb (q.endSign * t)).almostComplexStructureAt)
      (univ ×ˢ (extChartAt I α).target)) ∧
    ∃ c > 0, ∀ t x (v : TangentSpace I x), c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v ((Jb (q.endSign * t)).almostComplexStructureAt x v) := by
  have hJqs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jb (q.endSign * p.1)).toEndomorphism p.2)) :=
    hJbs.comp (((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hJt (α : M) : ContDiffOn ℝ 3
      (almostComplexInChartAt I α fun t ↦ (Jb (q.endSign * t)).almostComplexStructureAt)
      (univ ×ˢ (extChartAt I α).target) :=
    contDiffOn_almostComplexInChartAt_almostComplexStructureAt (U := univ)
      (fun _ _ _ ↦ hJqs.contMDiffAt) α
  -- Uniform tameness on the period window, which periodicity spreads to every `t`.
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic one_pos
    (fun t ↦ congrArg SmoothAlmostComplexStructure.almostComplexStructureAt
      (periodic_comp_endSign_mul (q := q) hJbp t)) isCompact_univ
    (fun α _ ↦ (hJt α).continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
    (fun t _ y _ ↦ hω.tames_iff.1 (hJb _) y) he
  exact ⟨hJt, c, hc, fun t y ↦ hJc t y (mem_univ y)⟩

end SmoothTwoForm

end TauCeti
