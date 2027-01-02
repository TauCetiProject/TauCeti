/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
public import TauCeti.Geometry.Symplectic.Floer.Pregluing
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.Chart
import TauCeti.Topology.UniformSpace.UniformConvergence.Rate

/-!
# Pre-gluing Floer cylinders broken at an orbit in a symplectic chart of a manifold

Let `M` be a manifold, and let `u` and `v` be maps of the cylinder into `M` whose loops converge to
the same loop, those of `u` as `s → +∞` and those of `v` as `s → -∞`. On a vector space the
pre-glued map `TauCeti.Floer.preglue` of `TauCeti.Geometry.Symplectic.Floer.Pregluing` interpolates
linearly between them through the loop. Here the interpolation is made in a chart `φ` of `M` around
the loop, in which the loop is `x`: the *pre-glued map* `TauCeti.Floer.chartPreglue φ x u v R` is

`u(s + R, t)` for `s ≤ -1`, `v(s - R, t)` for `s ≥ 1`, and `φ⁻¹(w_R(s, t))` for `|s| < 1`,

where `w_R = preglue x (φ ∘ u) (φ ∘ v) R` is the pre-glued map of the coordinate maps. Only the neck
`|s| ≤ 1` has to lie in the chart; away from it `u` and `v` are arbitrary maps into `M`.

* **Agreement with the linear construction.** For the identity chart of a vector space it is
  `preglue x u v R` (`TauCeti.Floer.chartPreglue_refl`). Where the pieces lie in the source of the
  chart, the three formulas agree, and the pre-glued map is `φ⁻¹ ∘ w_R`
  (`TauCeti.Floer.chartPreglue_eq_symm`); where `w_R` takes values in the target, it is the reading
  `φ ∘ chartPreglue φ x u v R` (`TauCeti.Floer.apply_chartPreglue`).
* **It is smooth** at the points where its pieces and `x` are, jointly with the gluing parameter,
  as soon as the neck lies in the chart (`TauCeti.Floer.contMDiffAt_uncurry_chartPreglue`,
  `TauCeti.Floer.contMDiffAt_chartPreglue`), which holds for every large `R` when `u` and `v`
  converge to the loop uniformly in the chart
  (`TauCeti.Floer.eventually_contMDiffAt_chartPreglue`). It has period one in `t` when `x`, `u` and
  `v` have (`TauCeti.Floer.periodic_chartPreglue`).
* **The pre-gluing error vanishes off the neck**, where the pre-glued map is a translate of `u` or
  of `v` (`TauCeti.SmoothTwoForm.floerOperator_chartPreglue_eq_zero`).
* **The pre-gluing error is exponentially small.** Let `ω` be a nondegenerate two-form on `M`, and
  let `φ` pull a constant symplectic form `ω₀` back to `ω` over a set `B ⊆ φ.source`, as a Darboux
  chart does on its source. On the neck the differential of `φ` carries the intrinsic Floer operator
  `TauCeti.SmoothTwoForm.floerOperator` of the pre-glued map to the Floer operator of `w_R` for the
  data read in the chart
  (`TauCeti.SmoothTwoForm.IsNondegenerate.mvfderiv_floerOperator_chartPreglue`). So if `u` and `v`
  converge to an orbit `x` in the interior of `φ(B)` exponentially in `C¹`, at the rate `κ`, then
  for every large `R` the neck lies in `B` and the error, measured in the chart, is at most
  `C' e^{-κ R}` there (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
  `exists_eventually_chartPreglue_mem_and_norm_floerOperator_le`), and at every point at which the
  pre-glued map is a translate of a solution
  (`exists_eventually_norm_floerOperator_chartPreglue_le_of_eqOn`).

The size of a tangent vector `ξ` at a point `y ∈ B` is measured by `‖dφ_y ξ‖`, so no Riemannian
metric on `M` is chosen. The exponential convergence in the chart is what
`TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.Manifold` proves for finite-energy ends at
nondegenerate orbits. The version at a cylindrical end of another surface is in
`TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.Manifold`. A right inverse of the linearized
operator of the pre-glued map and the Newton iteration are not treated here.

## Main definitions

* `TauCeti.Floer.chartPreglue φ x u v R`: the pre-glued map in a manifold.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the pre-gluing construction and its error estimate.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), on gluing Floer trajectories.
-/

public section

open Filter Set Topology Function
open scoped Manifold

namespace TauCeti

/-! ### The pre-glued map -/

namespace Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

section PartialEquiv

variable {M : Type*}

/-- **The pre-glued map in a manifold** of a map `u`, asymptotic as `s → +∞` to the loop with
coordinates `x` in the chart `φ`, and a map `v`, asymptotic to the same loop as `s → -∞`, with
gluing parameter `R`. It is `u(s + R, t)` for `s ≤ -1` and `v(s - R, t)` for `s ≥ 1`, and on the
neck `|s| < 1` it is `φ⁻¹` of the pre-glued map `TauCeti.Floer.preglue` of the coordinate maps
`φ ∘ u` and `φ ∘ v` through `x`. -/
noncomputable def chartPreglue (φ : PartialEquiv M V) (x : ℝ → V) (u v : ℝ × ℝ → M) (R : ℝ)
    (z : ℝ × ℝ) : M :=
  if z.1 ≤ -1 then u (z + (R, 0))
  else if 1 ≤ z.1 then v (z - (R, 0))
  else φ.symm (preglue x (φ ∘ u) (φ ∘ v) R z)

variable {φ : PartialEquiv M V} {x : ℝ → V} {u v : ℝ × ℝ → M} {R : ℝ} {z : ℝ × ℝ}

theorem chartPreglue_def (φ : PartialEquiv M V) (x : ℝ → V) (u v : ℝ × ℝ → M) (R : ℝ)
    (z : ℝ × ℝ) :
    chartPreglue φ x u v R z =
      if z.1 ≤ -1 then u (z + (R, 0))
      else if 1 ≤ z.1 then v (z - (R, 0))
      else φ.symm (preglue x (φ ∘ u) (φ ∘ v) R z) :=
  (rfl)

/-- For `s ≤ -1` the pre-glued map is the translate `u(s + R, t)`. -/
theorem chartPreglue_of_le_neg_one (hz : z.1 ≤ -1) :
    chartPreglue φ x u v R z = u (z + (R, 0)) :=
  ite_eq_left hz

/-- For `s ≥ 1` the pre-glued map is the translate `v(s - R, t)`. -/
theorem chartPreglue_of_one_le (hz : 1 ≤ z.1) :
    chartPreglue φ x u v R z = v (z - (R, 0)) := by
  rw [chartPreglue, ite_eq_right (by linarith), ite_eq_left hz]

/-- On the neck `|s| < 1` the pre-glued map is read in the chart. -/
theorem chartPreglue_of_mem_Ioo (hz : z.1 ∈ Ioo (-1 : ℝ) 1) :
    chartPreglue φ x u v R z = φ.symm (preglue x (φ ∘ u) (φ ∘ v) R z) := by
  rw [chartPreglue, ite_eq_right (not_le.2 hz.1), ite_eq_right (not_le.2 hz.2)]

/-- For the identity chart of a vector space, the pre-glued map in the chart is the pre-glued map
`TauCeti.Floer.preglue`. -/
@[simp]
theorem chartPreglue_refl (x : ℝ → V) (u v : ℝ × ℝ → V) (R : ℝ) :
    chartPreglue (PartialEquiv.refl V) x u v R = preglue x u v R := by
  funext z
  rcases le_or_gt z.1 (-1) with h₁ | h₁
  · rw [chartPreglue_of_le_neg_one h₁, preglue_of_le_neg_one h₁]
  rcases le_or_gt 1 z.1 with h₂ | h₂
  · rw [chartPreglue_of_one_le h₂, preglue_of_one_le h₂]
  simp only [chartPreglue_of_mem_Ioo ⟨h₁, h₂⟩, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    id_comp, id_eq]

/-- Near a point with `s < -1` the pre-glued map agrees with the translate of `u`. -/
theorem chartPreglue_eventuallyEq_of_lt_neg_one (hz : z.1 < -1) :
    chartPreglue φ x u v R =ᶠ[𝓝 z] fun p ↦ u (p + (R, 0)) :=
  (continuous_fst.continuousAt.eventually_lt continuousAt_const hz).mono fun _ hp ↦
    chartPreglue_of_le_neg_one (le_of_lt hp)

/-- Near a point with `s > 1` the pre-glued map agrees with the translate of `v`. -/
theorem chartPreglue_eventuallyEq_of_one_lt (hz : 1 < z.1) :
    chartPreglue φ x u v R =ᶠ[𝓝 z] fun p ↦ v (p - (R, 0)) :=
  (continuousAt_const.eventually_lt continuous_fst.continuousAt hz).mono fun _ hp ↦
    chartPreglue_of_one_le (le_of_lt hp)

/-- **The pre-glued map read in the chart.** Where the pre-glued map of the coordinate maps takes
a value in the target of the chart, it is the reading of the pre-glued map. -/
theorem apply_chartPreglue (h : preglue x (φ ∘ u) (φ ∘ v) R z ∈ φ.target) :
    φ (chartPreglue φ x u v R z) = preglue x (φ ∘ u) (φ ∘ v) R z := by
  rcases le_or_gt z.1 (-1) with h₁ | h₁
  · rw [chartPreglue_of_le_neg_one h₁, preglue_of_le_neg_one h₁, comp_apply]
  rcases le_or_gt 1 z.1 with h₂ | h₂
  · rw [chartPreglue_of_one_le h₂, preglue_of_one_le h₂, comp_apply]
  rw [chartPreglue_of_mem_Ioo ⟨h₁, h₂⟩, φ.right_inv h]

/-- **The pre-glued map is read in the chart wherever its pieces are.** If `u(s + R, t)` lies in
the source of the chart when `s ≤ -1`, and `v(s - R, t)` when `s ≥ 1`, then the pre-glued map at
`(s, t)` is `φ⁻¹` of the pre-glued map of the coordinate maps: the three formulas in its definition
agree at `s = ±1`, and where they overlap in the chart. -/
theorem chartPreglue_eq_symm (hu : z.1 ≤ -1 → u (z + (R, 0)) ∈ φ.source)
    (hv : 1 ≤ z.1 → v (z - (R, 0)) ∈ φ.source) :
    chartPreglue φ x u v R z = φ.symm (preglue x (φ ∘ u) (φ ∘ v) R z) := by
  rcases le_or_gt z.1 (-1) with h₁ | h₁
  · rw [chartPreglue_of_le_neg_one h₁, preglue_of_le_neg_one h₁, comp_apply, φ.left_inv (hu h₁)]
  rcases le_or_gt 1 z.1 with h₂ | h₂
  · rw [chartPreglue_of_one_le h₂, preglue_of_one_le h₂, comp_apply, φ.left_inv (hv h₂)]
  exact chartPreglue_of_mem_Ioo ⟨h₁, h₂⟩

/-- The pre-glued map lies in a subset `B` of the source of the chart at every point where
`u(s + R, t)` lies in `B` if `s ≤ -1`, `v(s - R, t)` if `s ≥ 1`, and the pre-glued map of the
coordinate maps in `φ(B)`. -/
theorem chartPreglue_mem {B : Set M} (hB : B ⊆ φ.source)
    (hu : z.1 ≤ -1 → u (z + (R, 0)) ∈ B) (hv : 1 ≤ z.1 → v (z - (R, 0)) ∈ B)
    (h : preglue x (φ ∘ u) (φ ∘ v) R z ∈ φ '' B) : chartPreglue φ x u v R z ∈ B := by
  rw [chartPreglue_eq_symm (fun hz ↦ hB (hu hz)) fun hz ↦ hB (hv hz)]
  obtain ⟨y, hy, hyz⟩ := h
  rwa [← hyz, φ.left_inv (hB hy)]

/-- The pre-glued map of a loop `x` and of maps `u` and `v` of period one in `t` has period one
in `t`. -/
theorem periodic_chartPreglue (hx : Periodic x 1) (hu : ∀ s, Periodic (fun t ↦ u (s, t)) 1)
    (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (s : ℝ) :
    Periodic (fun t ↦ chartPreglue φ x u v R (s, t)) 1 := fun t ↦ by
  have h := periodic_preglue (u := φ ∘ u) (v := φ ∘ v) (R := R) hx
    (fun s t ↦ congrArg φ (hu s t)) (fun s t ↦ congrArg φ (hv s t)) s t
  simp only at h
  simp only [chartPreglue, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, h, hu (s + R) t,
    hv (s - R) t]

end PartialEquiv

/-! ### Smoothness -/

section Smooth

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  {φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)} {x : ℝ → V} {u v : ℝ × ℝ → M} {R : ℝ}
  {z : ℝ × ℝ}

/-- Near a point `(R, z)` of the closed neck at which the pieces `u(s + R, t)` and `v(s - R, t)` are
continuous with values in the source of the chart, the pre-glued map is `φ⁻¹` of the pre-glued map
of the coordinate maps. -/
theorem uncurry_chartPreglue_eventuallyEq (hu : ContinuousAt u (z + (R, 0)))
    (hv : ContinuousAt v (z - (R, 0))) (huφ : u (z + (R, 0)) ∈ φ.source)
    (hvφ : v (z - (R, 0)) ∈ φ.source) :
    uncurry (chartPreglue φ.toPartialEquiv x u v) =ᶠ[𝓝 (R, z)]
      φ.symm ∘ uncurry (preglue x (φ ∘ u) (φ ∘ v)) := by
  have hcu : ContinuousAt (fun p : ℝ × (ℝ × ℝ) ↦ u (p.2 + (p.1, 0))) (R, z) :=
    ContinuousAt.comp (g := u) (f := fun p : ℝ × (ℝ × ℝ) ↦ p.2 + (p.1, 0)) hu (by fun_prop)
  have hcv : ContinuousAt (fun p : ℝ × (ℝ × ℝ) ↦ v (p.2 - (p.1, 0))) (R, z) :=
    ContinuousAt.comp (g := v) (f := fun p : ℝ × (ℝ × ℝ) ↦ p.2 - (p.1, 0)) hv (by fun_prop)
  filter_upwards [hcu.eventually (φ.open_source.mem_nhds huφ),
    hcv.eventually (φ.open_source.mem_nhds hvφ)] with p hpu hpv
  exact chartPreglue_eq_symm (fun _ ↦ hpu) fun _ ↦ hpv

/-- **The pre-glued map is smooth in the gluing parameter and the point together.** At a point
`(R, z)`, `z = (s, t)`, let `u` be `Cⁿ` at `(s + R, t)` if `s ≤ 1` and `v` at `(s - R, t)` if
`s ≥ -1`. If `z` lies on the closed neck `|s| ≤ 1`, suppose moreover that `x` is `Cⁿ` at `t`, that
both pieces take values in the source of the chart there, and that the pre-glued map of the
coordinate maps takes a value in its target. Then the pre-glued map is `Cⁿ` at `(R, z)`. -/
theorem contMDiffAt_uncurry_chartPreglue {n : ℕ∞}
    (hu : z.1 ≤ 1 → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n u (z + (R, 0)))
    (hv : -1 ≤ z.1 → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n v (z - (R, 0)))
    (hN : z.1 ∈ Icc (-1 : ℝ) 1 → ContDiffAt ℝ n x z.2 ∧ u (z + (R, 0)) ∈ φ.source ∧
      v (z - (R, 0)) ∈ φ.source ∧ preglue x (φ ∘ u) (φ ∘ v) R z ∈ φ.target) :
    ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) I n (uncurry (chartPreglue φ.toPartialEquiv x u v)) (R, z) := by
  have hadd : ContDiff ℝ n fun p : ℝ × (ℝ × ℝ) ↦ p.2 + (p.1, 0) := by fun_prop
  have hsub : ContDiff ℝ n fun p : ℝ × (ℝ × ℝ) ↦ p.2 - (p.1, 0) := by fun_prop
  have hfst : ContinuousAt (fun p : ℝ × (ℝ × ℝ) ↦ p.2.1) (R, z) := by fun_prop
  rcases lt_or_ge z.1 (-1) with h₁ | h₁
  · refine ((hu (by linarith)).comp (R, z) hadd.contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
    exact (hfst.eventually_lt continuousAt_const h₁).mono fun p hp ↦
      chartPreglue_of_le_neg_one (le_of_lt hp)
  rcases lt_or_ge 1 z.1 with h₂ | h₂
  · refine ((hv (by linarith)).comp (R, z) hsub.contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
    exact (continuousAt_const.eventually_lt hfst h₂).mono fun p hp ↦
      chartPreglue_of_one_le (le_of_lt hp)
  obtain ⟨hx, huφ, hvφ, hpre⟩ := hN ⟨h₁, h₂⟩
  have hle : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hφu : ContDiffAt ℝ n (φ ∘ u) (z + (R, 0)) :=
    φ.contDiffWithinAt_comp_of_contMDiffWithinAt hle (hu h₂) huφ
  have hφv : ContDiffAt ℝ n (φ ∘ v) (z - (R, 0)) :=
    φ.contDiffWithinAt_comp_of_contMDiffWithinAt hle (hv h₁) hvφ
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (uncurry_chartPreglue_eventuallyEq
    (hu h₂).continuousAt (hv h₁).continuousAt huφ hvφ)
  exact ((φ.symm.contMDiffOn.contMDiffAt (φ.open_target.mem_nhds hpre)).of_le hle).comp (R, z)
    (contDiffAt_uncurry_preglue (p := (R, z)) hx hφu hφv).contMDiffAt

/-- **The pre-glued map is smooth.** Under the hypotheses of
`TauCeti.Floer.contMDiffAt_uncurry_chartPreglue` at `(R, z)`, the pre-glued map with gluing
parameter `R` is `Cⁿ` at `z`. -/
theorem contMDiffAt_chartPreglue {n : ℕ∞}
    (hu : z.1 ≤ 1 → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n u (z + (R, 0)))
    (hv : -1 ≤ z.1 → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n v (z - (R, 0)))
    (hN : z.1 ∈ Icc (-1 : ℝ) 1 → ContDiffAt ℝ n x z.2 ∧ u (z + (R, 0)) ∈ φ.source ∧
      v (z - (R, 0)) ∈ φ.source ∧ preglue x (φ ∘ u) (φ ∘ v) R z ∈ φ.target) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n (chartPreglue φ.toPartialEquiv x u v R) z :=
  (contMDiffAt_uncurry_chartPreglue hu hv hN).comp z
    (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt

/-- **For large gluing parameters the pre-glued map is as smooth as its pieces.** Let `x` be a `Cⁿ`
loop whose values at the times in `T` form a compact subset of the target of the chart, as they do
for a periodic orbit in the chart and `T = ℝ`. Suppose that `u(s, t)`, as `s → +∞`, and `v(s, t)`,
as `s → -∞`, eventually lie in the source of the chart for all `t ∈ T` and converge to `x` there,
uniformly in `t ∈ T`. Then for every large `R` the pre-glued map is `Cⁿ` at every `z = (s, t)` with
`t ∈ T` such that `u` is `Cⁿ` at `(s + R, t)` if `s ≤ 1`, and `v` at `(s - R, t)` if `s ≥ -1`. -/
theorem eventually_contMDiffAt_chartPreglue {n : ℕ∞} {T : Set ℝ} (hx : ContDiff ℝ n x)
    (hT : IsCompact (x '' T)) (hxφ : ∀ t ∈ T, x t ∈ φ.target)
    (huφ : ∀ᶠ s in atTop, ∀ t ∈ T, u (s, t) ∈ φ.source)
    (hux : TendstoUniformlyOn (fun s t ↦ φ (u (s, t))) x atTop T)
    (hvφ : ∀ᶠ s in atBot, ∀ t ∈ T, v (s, t) ∈ φ.source)
    (hvx : TendstoUniformlyOn (fun s t ↦ φ (v (s, t))) x atBot T) :
    ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.2 ∈ T →
      (z.1 ≤ 1 → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n u (z + (R, 0))) →
      (-1 ≤ z.1 → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n v (z - (R, 0))) →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n (chartPreglue φ.toPartialEquiv x u v R) z := by
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 huφ
  obtain ⟨s₂, hs₂⟩ := eventually_atBot.1 hvφ
  filter_upwards [eventually_ge_atTop (s₁ + 1), eventually_ge_atTop (1 - s₂),
    eventually_preglue_mem_of_isOpen (u := φ ∘ u) (v := φ ∘ v) φ.open_target hT hxφ hux
      hvx 1]
    with R hR₁ hR₂ hRφ z hz hu hv
  have hzu : z + (R, 0) = (z.1 + R, z.2) := by ext <;> simp
  have hzv : z - (R, 0) = (z.1 - R, z.2) := by ext <;> simp
  exact contMDiffAt_chartPreglue hu hv fun hN ↦ ⟨hx.contDiffAt,
    hzu ▸ hs₁ (z.1 + R) (by linarith [hN.1]) z.2 hz,
    hzv ▸ hs₂ (z.1 - R) (by linarith [hN.2]) z.2 hz, hRφ z ⟨hN, hz⟩⟩

/-- **The pre-glued map is differentiable on the closed neck**, where the two pieces are
differentiable with values in the source of the chart, `x` is differentiable, and the pre-glued map
of the coordinate maps takes a value in the target. -/
theorem mdifferentiableAt_chartPreglue (hx : DifferentiableAt ℝ x z.2)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (z + (R, 0)))
    (hv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I v (z - (R, 0))) (huφ : u (z + (R, 0)) ∈ φ.source)
    (hvφ : v (z - (R, 0)) ∈ φ.source) (hpre : preglue x (φ ∘ u) (φ ∘ v) R z ∈ φ.target) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (chartPreglue φ.toPartialEquiv x u v R) z := by
  have hp : DifferentiableAt ℝ (preglue x (φ ∘ u) (φ ∘ v) R) z :=
    differentiableAt_preglue hx
      ((φ.mdifferentiableAt (by simp) huφ).comp _ hu).differentiableAt
      ((φ.mdifferentiableAt (by simp) hvφ).comp _ hv).differentiableAt
  refine ((φ.symm.mdifferentiableAt (by simp) hpre).comp z
    hp.mdifferentiableAt).congr_of_eventuallyEq ?_
  exact (Continuous.prodMk_right R).continuousAt.eventually
    (uncurry_chartPreglue_eventuallyEq hu.continuousAt hv.continuousAt huφ hvφ)

end Smooth

end Floer

/-! ### The pre-gluing error -/

namespace SmoothTwoForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {J : ℝ → ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y} {H : ℝ → M → ℝ} {x : ℝ → V}
  {u v : ℝ × ℝ → M}

/-- **The pre-gluing error vanishes off the neck.** Let `z = (s, t)` with `s ∉ [-1, 1]`. If `u`
solves the Floer equation at `(s + R, t)` when `s < -1`, and `v` solves it at `(s - R, t)` when
`s > 1`, then the pre-glued map solves it at `z`, whatever the chart. -/
theorem floerOperator_chartPreglue_eq_zero (ω : SmoothTwoForm I M) (φ : PartialEquiv M V)
    (x : ℝ → V) {R : ℝ} {z : ℝ × ℝ}
    (huF : z.1 < -1 →
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u (z + (R, 0)) = 0)
    (hvF : 1 < z.1 →
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v (z - (R, 0)) = 0)
    (hzN : z.1 ∉ Icc (-1 : ℝ) 1) :
    ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (chartPreglue φ x u v R) z =
      0 := by
  rcases lt_or_ge z.1 (-1) with h₁ | h₁
  · rw [ω.floerOperator_eq_zero_iff_of_eventuallyEq _ _ _
      (chartPreglue_eventuallyEq_of_lt_neg_one h₁), floerOperator_cylindrical_comp_add_right]
    exact huF h₁
  rcases lt_or_ge 1 z.1 with h₂ | h₂
  · rw [ω.floerOperator_eq_zero_iff_of_eventuallyEq _ _ _
      (chartPreglue_eventuallyEq_of_one_lt h₂), floerOperator_cylindrical_comp_sub_right]
    exact hvF h₂
  exact absurd ⟨h₁, h₂⟩ hzN

namespace IsNondegenerate

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] {ω : SmoothTwoForm I M}
  {ω₀ : SymplecticForm V} {φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)} {B : Set M}
  {J' : ℝ → V → V →L[ℝ] V} {H' : ℝ → V → ℝ}

/-- **The pre-gluing error read in a symplectic chart.** Let `φ` be a smooth partial diffeomorphism
which over `B ⊆ φ.source` pulls `ω₀` back to `ω` and reads `H_t` as `H'_t` and `J_t` as `J'_t`. At a
point `z = (s, t)` where the pieces `u(s + R, t)` and `v(s - R, t)` are differentiable with values
in `B`, `x` is differentiable, and the pre-glued map of the coordinate maps takes a value in `φ(B)`,
the differential of `φ` carries the Floer operator of the pre-glued map in `M` to that of the
pre-glued map of the coordinate maps. -/
theorem mvfderiv_floerOperator_chartPreglue (hω : ω.IsNondegenerate) (hBφ : B ⊆ φ.source)
    (hφ : ∀ y ∈ B, ∀ a b : TangentSpace I y,
      ω.eval₂ y a b = ω₀ (mvfderiv I φ y a) (mvfderiv I φ y b))
    {R : ℝ} {z : ℝ × ℝ} (hHH' : ∀ y ∈ B, H z.2 =ᶠ[𝓝 y] H' z.2 ∘ φ)
    (hH' : Differentiable ℝ (H' z.2))
    (hJJ' : ∀ y ∈ B, ∀ a, mvfderiv I φ y (J z.2 y a) = J' z.2 (φ y) (mvfderiv I φ y a))
    (hx : DifferentiableAt ℝ x z.2) (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (z + (R, 0)))
    (hv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I v (z - (R, 0))) (huB : u (z + (R, 0)) ∈ B)
    (hvB : v (z - (R, 0)) ∈ B) (hpre : preglue x (φ ∘ u) (φ ∘ v) R z ∈ φ '' B) :
    mvfderiv I φ (chartPreglue φ.toPartialEquiv x u v R z)
        (ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (chartPreglue φ.toPartialEquiv x u v R) z) =
      ω₀.floerOperator (fun p ↦ J' p.2) (fun _ _ ↦ 0) (fun p ↦ H' p.2)
        (preglue x (φ ∘ u) (φ ∘ v) R) z := by
  have hpre' : preglue x (φ ∘ u) (φ ∘ v) R z ∈ φ.target := by
    obtain ⟨y, hy, hyz⟩ := hpre
    exact hyz ▸ φ.map_source (hBφ hy)
  have hw := mdifferentiableAt_chartPreglue hx hu hv (hBφ huB) (hBφ hvB) hpre'
  have hwB : chartPreglue φ.toPartialEquiv x u v R z ∈ B :=
    chartPreglue_mem hBφ (fun _ ↦ huB) (fun _ ↦ hvB) hpre
  have hp : DifferentiableAt ℝ (preglue x (φ ∘ u) (φ ∘ v) R) z :=
    differentiableAt_preglue hx
      ((φ.mdifferentiableAt (by simp) (hBφ huB)).comp _ hu).differentiableAt
      ((φ.mdifferentiableAt (by simp) (hBφ hvB)).comp _ hv).differentiableAt
  -- Near `z` the pre-glued map of the coordinate maps is the reading of the pre-glued map.
  have hread : φ ∘ chartPreglue φ.toPartialEquiv x u v R =ᶠ[𝓝 z]
      preglue x (φ ∘ u) (φ ∘ v) R :=
    (hp.continuousAt.eventually (φ.open_target.mem_nhds hpre')).mono fun _ hq ↦
      apply_chartPreglue hq
  rw [← ω₀.floerOperator_congr_of_eventuallyEq _ _ _ hread]
  exact (hω.floerOperator_comp (J := fun p ↦ J p.2) (J' := fun p ↦ J' p.2) (Ks := fun _ _ ↦ 0)
    (Ks' := fun _ _ ↦ 0) (Kt := fun p ↦ H p.2) (Kt' := fun p ↦ H' p.2) hw
    (φ.mdifferentiableAt (by simp) (hBφ hwB)) (φ.bijective_mvfderiv (by simp) (hBφ hwB)).surjective
    (hφ _ hwB) (Eventually.of_forall fun _ ↦ rfl) (hHH' _ hwB) (differentiableAt_const _) (hH' _)
    (hJJ' _ hwB)).symm

/-- **The pre-gluing error in a manifold is exponentially small on the neck.** Let `φ` be a smooth
partial diffeomorphism from `M` to `V` which over `B ⊆ φ.source` pulls the symplectic form `ω₀` back
to the nondegenerate form `ω`, reads `H_t` as a `C²` Hamiltonian `H'_t` on `V`, and `J_t` as a
family of endomorphisms `J'_t`, continuous over the interior of `φ(B)`. Let `x` be an orbit of `H'`
with `x(t)` in the interior of `φ(B)` for `t ∈ [0, 1]`. Suppose that `u(s, t)`, as `s → +∞`, and
`v(s, t)`, as `s → -∞`, are for `t ∈ [0, 1]` eventually differentiable with values in `B`, and that
in the chart they converge to `x` in `C¹` at the exponential rate `κ > 0`. Then for every large
gluing parameter `R`, on the neck `[-1, 1] × [0, 1]` the pre-glued map takes values in `B` and its
Floer operator, measured in the chart, is at most `C' e^{-κ R}`. -/
theorem exists_eventually_chartPreglue_mem_and_norm_floerOperator_le (hω : ω.IsNondegenerate)
    (hBφ : B ⊆ φ.source)
    (hφ : ∀ y ∈ B, ∀ a b : TangentSpace I y,
      ω.eval₂ y a b = ω₀ (mvfderiv I φ y a) (mvfderiv I φ y b))
    (hHH' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ)
    (hH' : ContDiff ℝ 2 (uncurry H'))
    (hJJ' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ B, ∀ a,
      mvfderiv I φ y (J t y a) = J' t (φ y) (mvfderiv I φ y a))
    (hJ' : ContinuousOn (uncurry J') (Icc (0 : ℝ) 1 ×ˢ interior (φ '' B)))
    (hx : ∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t)
    (hxB : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ interior (φ '' B)) {C κ : ℝ} (hκ : 0 < κ)
    (hud : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (s, t))
    (huB : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, u (s, t) ∈ B)
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖φ (u (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (φ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω₀.hamiltonianVectorField (H' t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvd : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I v (s, t))
    (hvB : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, v (s, t) ∈ B)
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖φ (v (s, t)) - x t‖ ≤ C * Real.exp (κ * s))
    (hdv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (φ ∘ v) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω₀.hamiltonianVectorField (H' t) (x t))‖ ≤ C * Real.exp (κ * s)) :
    ∃ C', ∀ᶠ R in atTop, ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      chartPreglue φ.toPartialEquiv x u v R z ∈ B ∧
        ‖mvfderiv I φ (chartPreglue φ.toPartialEquiv x u v R z)
          (ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
            (chartPreglue φ.toPartialEquiv x u v R) z)‖ ≤ C' * Real.exp (-(κ * R)) := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  have hH't (t : ℝ) : Differentiable ℝ (H' t) :=
    (hH'.differentiable two_ne_zero).comp (differentiable_const t |>.prodMk differentiable_id)
  obtain ⟨C', hC'⟩ := ω₀.exists_eventually_norm_floerOperator_preglue_le_of_continuousOn
    (u := φ ∘ u) (v := φ ∘ v) hH' isOpen_interior hxB hJ' hx hκ
    ((hud.and huB).mono fun s hs t ht ↦
      ((φ.mdifferentiableAt (by simp) (hBφ (hs.2 t ht))).comp _ (hs.1 t ht)).differentiableAt)
    hu hdu
    ((hvd.and hvB).mono fun s hs t ht ↦
      ((φ.mdifferentiableAt (by simp) (hBφ (hs.2 t ht))).comp _ (hs.1 t ht)).differentiableAt)
    hv hdv
  obtain ⟨hux, -, hvx, -⟩ := tendstoUniformlyOn_ends_of_exp (u := φ ∘ u) (v := φ ∘ v) hκ hu hdu hv
    hdv
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (hud.and huB)
  obtain ⟨s₂, hs₂⟩ := eventually_atBot.1 (hvd.and hvB)
  refine ⟨C', ?_⟩
  filter_upwards [hC', eventually_ge_atTop (s₁ + 1), eventually_ge_atTop (1 - s₂),
    eventually_preglue_mem_of_isOpen isOpen_interior (isCompact_Icc.image hxc) hxB hux hvx 1]
    with R hR hR₁ hR₂ hRB z hz
  obtain ⟨hud', huB'⟩ := hs₁ (z.1 + R) (by linarith [hz.1.1])
  obtain ⟨hvd', hvB'⟩ := hs₂ (z.1 - R) (by linarith [hz.1.2])
  have hzu : z + (R, 0) = (z.1 + R, z.2) := by ext <;> simp
  have hzv : z - (R, 0) = (z.1 - R, z.2) := by ext <;> simp
  have hu₁ : u (z + (R, 0)) ∈ B := hzu ▸ huB' z.2 hz.2
  have hv₁ : v (z - (R, 0)) ∈ B := hzv ▸ hvB' z.2 hz.2
  have hpre := interior_subset (hRB z hz)
  refine ⟨chartPreglue_mem hBφ (fun _ ↦ hu₁) (fun _ ↦ hv₁) hpre, ?_⟩
  rw [hω.mvfderiv_floerOperator_chartPreglue hBφ hφ (hHH' z.2 hz.2) (hH't z.2) (hJJ' z.2 hz.2)
    (hx z.2).differentiableAt (hzu ▸ hud' z.2 hz.2) (hzv ▸ hvd' z.2 hz.2) hu₁ hv₁ hpre]
  exact hR z hz

/-- **The pre-gluing error of two Floer solutions in a manifold.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.`
`exists_eventually_chartPreglue_mem_and_norm_floerOperator_le`, suppose moreover that `u` solves the
Floer equation on a set `A` and `v` on a set `A'`. Then for every large gluing parameter `R`, the
Floer operator of the pre-glued map, measured in the chart, is at most `C' e^{-κ R}` at every point
`z = (s, t)` with `t ∈ [0, 1]` such that `z + (R, 0) ∈ A` if `s < -1` and `z - (R, 0) ∈ A'` if
`s > 1`. Off the neck it vanishes there
(`TauCeti.SmoothTwoForm.floerOperator_chartPreglue_eq_zero`). -/
theorem exists_eventually_norm_floerOperator_chartPreglue_le_of_eqOn (hω : ω.IsNondegenerate)
    (hBφ : B ⊆ φ.source)
    (hφ : ∀ y ∈ B, ∀ a b : TangentSpace I y,
      ω.eval₂ y a b = ω₀ (mvfderiv I φ y a) (mvfderiv I φ y b))
    (hHH' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ)
    (hH' : ContDiff ℝ 2 (uncurry H'))
    (hJJ' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ B, ∀ a,
      mvfderiv I φ y (J t y a) = J' t (φ y) (mvfderiv I φ y a))
    (hJ' : ContinuousOn (uncurry J') (Icc (0 : ℝ) 1 ×ˢ interior (φ '' B)))
    (hx : ∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t)
    (hxB : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ interior (φ '' B)) {C κ : ℝ} (hκ : 0 < κ)
    (hud : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (s, t))
    (huB : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, u (s, t) ∈ B)
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖φ (u (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (φ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω₀.hamiltonianVectorField (H' t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvd : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I v (s, t))
    (hvB : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, v (s, t) ∈ B)
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖φ (v (s, t)) - x t‖ ≤ C * Real.exp (κ * s))
    (hdv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (φ ∘ v) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω₀.hamiltonianVectorField (H' t) (x t))‖ ≤ C * Real.exp (κ * s))
    {A A' : Set (ℝ × ℝ)}
    (huF : ∀ z ∈ A, ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ A', ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0) :
    ∃ C', ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → (z.1 < -1 → z + (R, 0) ∈ A) →
      (1 < z.1 → z - (R, 0) ∈ A') →
      ‖mvfderiv I φ (chartPreglue φ.toPartialEquiv x u v R z)
        (ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (chartPreglue φ.toPartialEquiv x u v R) z)‖ ≤ C' * Real.exp (-(κ * R)) := by
  obtain ⟨C', hC'⟩ := hω.exists_eventually_chartPreglue_mem_and_norm_floerOperator_le hBφ hφ hHH'
    hH' hJJ' hJ' hx hxB hκ hud huB hu hdu hvd hvB hv hdv
  refine ⟨C', hC'.mono fun R hR z hz hA hA' ↦ ?_⟩
  by_cases hzN : z.1 ∈ Icc (-1 : ℝ) 1
  · exact (hR z ⟨hzN, hz⟩).2
  rw [ω.floerOperator_chartPreglue_eq_zero φ.toPartialEquiv x (fun h ↦ huF _ (hA h))
    (fun h ↦ hvF _ (hA' h)) hzN, map_zero, norm_zero]
  exact (norm_nonneg _).trans (hR (0, z.2) ⟨⟨by norm_num, by norm_num⟩, hz⟩).2

end IsNondegenerate

end SmoothTwoForm

end TauCeti
