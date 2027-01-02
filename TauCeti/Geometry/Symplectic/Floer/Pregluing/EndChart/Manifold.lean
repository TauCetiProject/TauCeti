/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Manifold
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Pre-gluing a Floer cylinder in a manifold at a cylindrical end

Let `u` be a map into a manifold `M` on a Riemann surface with a cylindrical end, in real
coordinates `ℝ × ℝ`, the end being described by a chart `ψ` of period one in `t` with end
coordinates `e` (`TauCeti.Floer.IsEndChart`). Let `v` be a map of the cylinder into `M` whose loops
converge as `s → -∞` to the loop that `u ∘ ψ` converges to as `s → ∞`, and let `φ` be a chart of `M`
around that loop, in which it is `x`. The *pre-glued map*
`TauCeti.Floer.chartPreglueEndChart ψ e φ x u v R` is `u` up to the height `R - 1` of the end, and
further out the pre-glued map `TauCeti.Floer.chartPreglue φ x (u ∘ ψ) v R` of
`TauCeti.Geometry.Symplectic.Floer.Pregluing.Manifold`, moved out along the end by `R`. It is the
version with values in a manifold of `TauCeti.Floer.preglueEndChart`, to which it reduces for the
identity chart of a vector space (`TauCeti.Floer.chartPreglueEndChart_refl`).

* **Away from the neck** it is `u` at the points of height at most `R - 1`
  (`TauCeti.Floer.chartPreglueEndChart_of_le`), also near a point of smaller height
  (`TauCeti.Floer.chartPreglueEndChart_eventuallyEq_of_lt`), and the translate `v(s - 2R, t)` beyond
  the height `R + 1` (`TauCeti.Floer.chartPreglueEndChart_chart_of_add_one_le`).
* **In the end chart** it is the pre-glued cylinder `chartPreglue φ x (u ∘ ψ) v R` translated by
  `R`, when `x` and `v` have period one in `t` and `R ≥ 1`
  (`TauCeti.Floer.chartPreglueEndChart_comp_chart`).
* **It is smooth** for large `R` where its pieces are
  (`TauCeti.Floer.eventually_contMDiffAt_chartPreglueEndChart`).
* **The pre-gluing error.** If `u ∘ ψ` and `v` solve the cylindrical Floer equation, then the
  pre-glued map read in the end chart solves it off the neck `[R - 1, R + 1]`
  (`TauCeti.SmoothTwoForm.floerOperator_chartPreglueEndChart_comp_eq_zero`). If they converge to an
  orbit in a symplectic chart exponentially in `C¹`, at the rate `κ`, then the Floer operator of the
  pre-glued map, measured in the chart, is at most `C' e^{-κ R}` (in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`,
  `exists_eventually_norm_floerOperator_chartPreglueEndChart_comp_le`).

## Main definitions

* `TauCeti.Floer.chartPreglueEndChart ψ e φ x u v R`: the pre-glued map in a manifold at a
  cylindrical end.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the pre-gluing construction and its error estimate.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a surface.
-/

public section

open Filter Set Topology Function
open scoped Manifold

namespace TauCeti

namespace Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

section PartialEquiv

variable {M : Type*}

/-- **The pre-glued map in a manifold at a cylindrical end** of a map `u` and a map `v` on the
cylinder, through the loop with coordinates `x` in the chart `φ`, with gluing parameter `R`, for the
end chart `ψ` with end coordinates `e`. At a point `z` with end coordinates `e z = (s, t)`, `s > 0`,
it is the pre-glued map `chartPreglue φ x (u ∘ ψ) v R` at `(s - R, t)`; elsewhere it is `u`. -/
noncomputable def chartPreglueEndChart (ψ e : ℝ × ℝ → ℝ × ℝ) (φ : PartialEquiv M V) (x : ℝ → V)
    (u v : ℝ × ℝ → M) (R : ℝ) (z : ℝ × ℝ) : M :=
  if 0 < (e z).1 then chartPreglue φ x (u ∘ ψ) v R ((e z).1 - R, (e z).2) else u z

theorem chartPreglueEndChart_def (ψ e : ℝ × ℝ → ℝ × ℝ) (φ : PartialEquiv M V) (x : ℝ → V)
    (u v : ℝ × ℝ → M) (R : ℝ) (z : ℝ × ℝ) :
    chartPreglueEndChart ψ e φ x u v R z =
      if 0 < (e z).1 then chartPreglue φ x (u ∘ ψ) v R ((e z).1 - R, (e z).2) else u z :=
  (rfl)

/-- For the identity chart of a vector space, the pre-glued map in the chart is the pre-glued map
`TauCeti.Floer.preglueEndChart`. -/
@[simp]
theorem chartPreglueEndChart_refl (ψ e : ℝ × ℝ → ℝ × ℝ) (x : ℝ → V) (u v : ℝ × ℝ → V) (R : ℝ) :
    chartPreglueEndChart ψ e (PartialEquiv.refl V) x u v R = preglueEndChart ψ e x u v R := by
  funext z
  rw [chartPreglueEndChart_def, preglueEndChart_def, chartPreglue_refl]

variable {ψ e : ℝ × ℝ → ℝ × ℝ} {φ : PartialEquiv M V} {x : ℝ → V} {u v : ℝ × ℝ → M} {R : ℝ}
  {z : ℝ × ℝ}

/-- **Away from the neck the pre-glued map is `u`.** At a point of height at most `R - 1` on the
end, the pre-glued map is `u`. -/
theorem chartPreglueEndChart_of_le (hψ : IsEndChart ψ e) (h : (e z).1 ≤ R - 1) :
    chartPreglueEndChart ψ e φ x u v R z = u z := by
  rw [chartPreglueEndChart_def]
  split_ifs with h₀
  · rw [chartPreglue_of_le_neg_one (by dsimp only; linarith), Prod.mk_add_mk, sub_add_cancel,
      add_zero, comp_apply, Prod.mk.eta, hψ.chart_endCoord z h₀]
  · rfl

/-- Near a point of height less than `R - 1` at which the height is continuous, the pre-glued map
agrees with `u`. -/
theorem chartPreglueEndChart_eventuallyEq_of_lt (hψ : IsEndChart ψ e)
    (hc : ContinuousAt (fun w ↦ (e w).1) z) (h : (e z).1 < R - 1) :
    chartPreglueEndChart ψ e φ x u v R =ᶠ[𝓝 z] u :=
  (hc.eventually_lt continuousAt_const h).mono fun _ hw ↦ chartPreglueEndChart_of_le hψ hw.le

/-- **The pre-glued map on the end.** At the image under the end chart of a point `(s, t)` with
`s > 0`, the pre-glued map is `chartPreglue φ x (u ∘ ψ) v R` at `(s - R, t)`, when the loop `x` and
the map `v` have period one in `t`. -/
theorem chartPreglueEndChart_chart (hψ : IsEndChart ψ e) (hx : Periodic x 1)
    (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    chartPreglueEndChart ψ e φ x u v R (ψ (s, t)) = chartPreglue φ x (u ∘ ψ) v R (s - R, t) := by
  obtain ⟨k, h₁, h₂⟩ := hψ.exists_endCoord_chart (s, t)
  have hU (s : ℝ) : Periodic (fun t ↦ (u ∘ ψ) (s, t)) 1 := fun t ↦ by
    simp only [comp_apply, hψ.chart_add_one]
  have hper := (periodic_chartPreglue (φ := φ) hx hU hv (R := R) (s - R)).int_mul k t
  rw [mul_one] at hper
  simpa only [chartPreglueEndChart_def, h₁, h₂, hs, ↓reduceIte] using hper

/-- **The pre-glued map in the end chart.** If the loop `x` and the map `v` have period one in `t`
and `R ≥ 1`, the pre-glued map read in the end chart `ψ` is the pre-glued map of `u ∘ ψ` and `v`,
translated by `R`. -/
theorem chartPreglueEndChart_comp_chart (hψ : IsEndChart ψ e) (hx : Periodic x 1)
    (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hR : 1 ≤ R) :
    chartPreglueEndChart ψ e φ x u v R ∘ ψ =
      fun y ↦ chartPreglue φ x (u ∘ ψ) v R (y - (R, 0)) := by
  funext ⟨s, t⟩
  rw [comp_apply, Prod.mk_sub_mk, sub_zero]
  rcases lt_or_ge 0 s with hs | hs
  · exact chartPreglueEndChart_chart hψ hx hv hs t
  · obtain ⟨k, h₁, -⟩ := hψ.exists_endCoord_chart (s, t)
    rw [chartPreglueEndChart_of_le hψ (by rw [h₁]; dsimp only; linarith),
      chartPreglue_of_le_neg_one (by dsimp only; linarith), Prod.mk_add_mk, sub_add_cancel,
      add_zero, comp_apply]

/-- **Far out on the end the pre-glued map is the cylinder.** If the loop `x` and the map `v` have
period one in `t` and `R ≥ 0`, then at the image under the end chart of a point `(s, t)` with
`s ≥ R + 1` the pre-glued map is `v(s - 2R, t)`. -/
theorem chartPreglueEndChart_chart_of_add_one_le (hψ : IsEndChart ψ e) (hx : Periodic x 1)
    (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hR : 0 ≤ R) {s : ℝ} (hs : R + 1 ≤ s) (t : ℝ) :
    chartPreglueEndChart ψ e φ x u v R (ψ (s, t)) = v (s - 2 * R, t) := by
  rw [chartPreglueEndChart_chart hψ hx hv (by linarith) t,
    chartPreglue_of_one_le (by dsimp only; linarith), Prod.mk_sub_mk, sub_zero, sub_sub, ← two_mul]

/-- **Far out on the end the pre-glued map is locally the translated cylinder.** If the loop `x`
and the map `v` have period one in `t` and `R ≥ 0`, then near a point `ζ = (s, t)` with
`s > R + 1`, the pre-glued map read in the end chart is `y ↦ v(y - (2R, 0))`. -/
theorem chartPreglueEndChart_comp_chart_eventuallyEq (hψ : IsEndChart ψ e) (hx : Periodic x 1)
    (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hR : 0 ≤ R) {ζ : ℝ × ℝ} (hζ : R + 1 < ζ.1) :
    chartPreglueEndChart ψ e φ x u v R ∘ ψ =ᶠ[𝓝 ζ] fun y ↦ v (y - (2 * R, 0)) := by
  filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt hζ] with y hy
  obtain ⟨s, t⟩ := y
  rw [comp_apply, chartPreglueEndChart_chart_of_add_one_le hψ hx hv hR hy.le, Prod.mk_sub_mk,
    sub_zero]

end PartialEquiv

section Smooth

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  {φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)} {ψ e : ℝ × ℝ → ℝ × ℝ} {x : ℝ → V}
  {u v : ℝ × ℝ → M}

/-- **For large gluing parameters the pre-glued map at an end is smooth.** Let `x` be a `Cⁿ` loop of
period one in the target of the chart `φ`, and let `v` have period one in `t`. Suppose that
`u(ψ(s, t))`, as `s → ∞`, and `v(s, t)`, as `s → -∞`, eventually lie in the source of `φ` and
converge to `x` in the chart, uniformly in `t`. Then for every large `R` the pre-glued map is `Cⁿ`
at `ψ y` for every `y` at which `ψ` is a local diffeomorphism, such that `u` is `Cⁿ` at
`ψ y` if `y.1 ≤ R + 1`, and `v` is `Cⁿ` at `y - (2R, 0)` if `y.1 ≥ R - 1`. -/
theorem eventually_contMDiffAt_chartPreglueEndChart {n : ℕ∞} (hψ : IsEndChart ψ e)
    (hx : ContDiff ℝ n x) (hxper : Periodic x 1) (hxφ : ∀ t, x t ∈ φ.target)
    (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (huφ : ∀ᶠ s in atTop, ∀ t, u (ψ (s, t)) ∈ φ.source)
    (hux : TendstoUniformly (fun s t ↦ φ (u (ψ (s, t)))) x atTop)
    (hvφ : ∀ᶠ s in atBot, ∀ t, v (s, t) ∈ φ.source)
    (hvx : TendstoUniformly (fun s t ↦ φ (v (s, t))) x atBot) :
    ∀ᶠ R in atTop, ∀ y : ℝ × ℝ,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (⊤ : ℕ∞) ψ y →
      (y.1 ≤ R + 1 → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n u (ψ y)) →
      (R - 1 ≤ y.1 → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n v (y - (2 * R, 0))) →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n (chartPreglueEndChart ψ e φ.toPartialEquiv x u v R) (ψ y) := by
  have hT : IsCompact (x '' univ) := by
    rw [image_univ, ← hxper.image_Icc one_pos 0]
    exact isCompact_Icc.image hx.continuous
  filter_upwards [eventually_ge_atTop 1, eventually_contMDiffAt_chartPreglue (u := u ∘ ψ) hx hT
    (fun t _ ↦ hxφ t) (huφ.mono fun _ h t _ ↦ h t) hux.tendstoUniformlyOn
    (hvφ.mono fun _ h t _ ↦ h t) hvx.tendstoUniformlyOn] with R hR₁ hR y hloc hu hv
  have hle : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  rw [← hloc.contMDiffAt_comp_iff hle, chartPreglueEndChart_comp_chart hψ hxper hvper hR₁]
  refine ContMDiffAt.comp (g := chartPreglue φ.toPartialEquiv x (u ∘ ψ) v R) y
    (hR (y - (R, 0)) (mem_univ _) (fun h ↦ ?_) fun h ↦ ?_)
    (contDiffAt_id.sub contDiffAt_const).contMDiffAt
  · rw [sub_add_cancel]
    exact (hu (by simp only [Prod.fst_sub] at h; linarith)).comp y
      (hloc.contMDiffAt.of_le hle)
  · rw [sub_sub, Prod.mk_add_mk, add_zero, ← two_mul]
    exact hv (by simp only [Prod.fst_sub] at h; linarith)

end Smooth

end Floer

namespace SmoothTwoForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {J : ℝ → ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y} {H : ℝ → M → ℝ} {x : ℝ → V}
  {u v : ℝ × ℝ → M} {ψ e : ℝ × ℝ → ℝ × ℝ}

/-- **The pre-gluing error vanishes off the neck.** Let `R ≥ 1`, and let `ζ` be a point off the
neck, `ζ.1 ∉ [R - 1, R + 1]`. If `u ∘ ψ` solves the Floer equation of the cylindrical data
`(J_t, H_t dt)` of the end at `ζ` when `ζ.1 < R - 1`, and `v` solves it at `ζ - (2R, 0)` when
`ζ.1 > R + 1`, then the pre-glued map read in the end chart solves it at `ζ`. -/
theorem floerOperator_chartPreglueEndChart_comp_eq_zero (ω : SmoothTwoForm I M)
    (hψ : IsEndChart ψ e) (φ : PartialEquiv M V) {R : ℝ} (hR : 1 ≤ R) (hxper : Periodic x 1)
    (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {ζ : ℝ × ℝ}
    (huF : ζ.1 < R - 1 →
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (u ∘ ψ) ζ = 0)
    (hvF : R + 1 < ζ.1 →
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v (ζ - (2 * R, 0)) = 0)
    (hN : ζ.1 ∉ Icc (R - 1) (R + 1)) :
    ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
      (chartPreglueEndChart ψ e φ x u v R ∘ ψ) ζ = 0 := by
  rw [chartPreglueEndChart_comp_chart hψ hxper hvper hR, floerOperator_cylindrical_comp_sub_right]
  refine ω.floerOperator_chartPreglue_eq_zero φ x (fun h ↦ ?_) (fun h ↦ ?_) fun h ↦ ?_
  · rw [sub_add_cancel]
    exact huF (by simp only [Prod.fst_sub] at h; linarith)
  · rw [sub_sub, Prod.mk_add_mk, add_zero, ← two_mul]
    exact hvF (by simp only [Prod.fst_sub] at h; linarith)
  · simp only [Prod.fst_sub] at h
    exact hN ⟨by linarith [h.1], by linarith [h.2]⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] {ω : SmoothTwoForm I M}
  {ω₀ : SymplecticForm V} {φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)} {B : Set M}
  {J' : ℝ → V → V →L[ℝ] V} {H' : ℝ → V → ℝ}

/-- **The pre-gluing error in a manifold at a cylindrical end is exponentially small.** Let `φ` be a
smooth partial diffeomorphism from `M` to `V` which over `B ⊆ φ.source` pulls the symplectic form
`ω₀` back to the nondegenerate form `ω`, reads `H_t` as a `C²` Hamiltonian `H'_t` on `V`, and `J_t`
as a family of endomorphisms `J'_t`, continuous over the interior of `φ(B)`. Let `x` be an orbit of
`H'` of period one in the interior of `φ(B)`. Suppose that `u ∘ ψ` lies eventually in `B` and
converges in the chart to `x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`, and solves the
Floer equation of the cylindrical data of the end beyond the height `T`, and that `v`, of period one
in `t`, lies eventually in `B` and converges to `x` in `C¹` at the rate `κ` as `s → -∞`, and solves
the Floer equation on `S × [0, 1]`. Then for every large gluing parameter `R`, the Floer operator of
the pre-glued map, read in the end chart and measured in the chart `φ`, is at most `C' e^{-κ R}` at
every point `(s, t)` of `(T, ∞) × [0, 1]` with `s - 2R ∈ S`. -/
theorem IsNondegenerate.exists_eventually_norm_floerOperator_chartPreglueEndChart_comp_le
    (hω : ω.IsNondegenerate) (hψ : IsEndChart ψ e) (hBφ : B ⊆ φ.source)
    (hφ : ∀ y ∈ B, ∀ a b : TangentSpace I y,
      ω.eval₂ y a b = ω₀ (mvfderiv I φ y a) (mvfderiv I φ y b))
    (hHH' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ)
    (hH' : ContDiff ℝ 2 (uncurry H'))
    (hJJ' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ B, ∀ a,
      mvfderiv I φ y (J t y a) = J' t (φ y) (mvfderiv I φ y a))
    (hJ' : ContinuousOn (uncurry J') (Icc (0 : ℝ) 1 ×ˢ interior (φ '' B)))
    (hx : ∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t) (hxper : Periodic x 1)
    (hxB : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ interior (φ '' B)) {C κ T : ℝ} (hκ : 0 < κ)
    (hud : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (u ∘ ψ) (s, t))
    (huB : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, u (ψ (s, t)) ∈ B)
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖φ (u (ψ (s, t))) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (φ ∘ u ∘ ψ) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω₀.hamiltonianVectorField (H' t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (huF : ∀ z ∈ Ioi T ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (u ∘ ψ) z = 0)
    (hvd : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I v (s, t))
    (hvB : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, v (s, t) ∈ B)
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖φ (v (s, t)) - x t‖ ≤ C * Real.exp (κ * s))
    (hdv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (φ ∘ v) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω₀.hamiltonianVectorField (H' t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {S : Set ℝ}
    (hvF : ∀ z ∈ S ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0) :
    ∃ C', ∀ᶠ R in atTop, ∀ z ∈ Ioi T ×ˢ Icc (0 : ℝ) 1, z.1 - 2 * R ∈ S →
      ‖mvfderiv I φ ((chartPreglueEndChart ψ e φ.toPartialEquiv x u v R ∘ ψ) z)
        (ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (chartPreglueEndChart ψ e φ.toPartialEquiv x u v R ∘ ψ) z)‖ ≤
        C' * Real.exp (-(κ * R)) := by
  obtain ⟨C', hC'⟩ := hω.exists_eventually_norm_floerOperator_chartPreglue_le_of_eqOn (u := u ∘ ψ)
    hBφ hφ hHH' hH' hJJ' hJ' hx hxB hκ hud huB hu hdu hvd hvB hv hdv huF hvF
  refine ⟨C', (hC'.and (eventually_ge_atTop 1)).mono fun R ⟨hR, hR₁⟩ z hz hzS ↦ ?_⟩
  rw [chartPreglueEndChart_comp_chart hψ hxper hvper hR₁, floerOperator_cylindrical_comp_sub_right]
  refine hR _ (by simpa using hz.2) (fun _ ↦ ⟨?_, by simpa using hz.2⟩)
    fun _ ↦ ⟨?_, by simpa using hz.2⟩
  · simpa using hz.1
  · simpa [sub_sub, ← two_mul] using hzS

end SmoothTwoForm

end TauCeti
