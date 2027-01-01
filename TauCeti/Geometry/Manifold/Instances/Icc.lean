/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Topology.UnitInterval.SmoothTransition

import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Smooth time maps into the unit interval

The reflection `t ↦ 1 - t` and the multiplication `(s, t) ↦ s t` are smooth for the
manifold-with-boundary structure of the unit interval, and the reflection is a diffeomorphism
(`unitInterval.symmDiffeomorph`). The smooth transition function also gives
smooth interval-valued maps: `unitInterval.smoothTransition`, the smooth transition function
itself as a map into the unit interval, is smooth (`ContMDiff.smoothTransition`), and so is the
collared transition
`TauCeti.collaredSmoothTransitionUnit`, which is `0` up to time `1 / 4` and `1` from time
`3 / 4` on; its derivative is smooth and vanishes outside `[1 / 4, 3 / 4]`. Restricted to the
unit interval it is the `C^n` time map `TauCeti.collaredSmoothTransitionMap`. Run at double speed
on each half of the interval it gives the time maps
`TauCeti.collaredFirstHalf` and `TauCeti.collaredSecondHalf` of a stationary-time concatenation,
which glue two `C^n` maps on `M × [0, 1]` agreeing at the seam into a `C^n` map
(`ContMDiff.glue_collaredHalves`). Convex combinations of smooth interval-valued maps are smooth
(`ContMDiff.convexComb`). The inclusion `[a, b] → ℝ` is the bundled `C^n` map
`ContMDiffMap.subtypeValIcc`, so `C^n` maps of the line restrict to `C^n` maps of the interval
(`ContDiff.contMDiff_comp_subtypeVal_Icc`), and the map `(x, t) ↦ (t, x)` from `M × [a, b]` to
`ℝ × M` is `C^n` (`TauCeti.contMDiff_subtypeVal_snd_prodMk_fst`). These support reversal, rescaling,
straight-line homotopies and stationary-time concatenation of smooth isotopies.

The constructions reuse Mathlib’s interval immersion and `Real.smoothTransition`.
The preferred interval charts also expose their actual affine coordinate formulas and the
within-range derivatives of the inclusion composed with their inverses. The derivative of the
inclusion is invertible at every point, including both endpoints. At interior points the projection
`ℝ → [a, b]` is differentiable and sends the unit vector of `ℝ` to that of the interval, and the
map `(s, t) ↦ (γ s, t)` from the plane to `M × [a, b]` has the product derivative.

The source of the preferred chart is `[a, b)` for the left chart and `(a, b]` for the right chart
(`TauCeti.mem_extChartAt_Icc_source_iff`), equivalently the points whose coordinate is below
`b - a` (`TauCeti.mem_extChartAt_Icc_source_iff_apply_zero_lt`).

Both preferred charts send their endpoints to `0` (`extChartAt_Icc_bot`, `extChartAt_Icc_top`).
The unit tangent vector `1` of the interval has the chart sign as its coordinate in its own chart
(`TauCeti.one_tangentSpace_Icc_apply`), every preferred chart sends it to its sign times the
unit vector (`TauCeti.mvfderiv_extChartAt_Icc_one`), and the unit vector field `t ↦ 1` is a
smooth section of the tangent bundle, including at both endpoints
(`TauCeti.contMDiff_one_tangentSpace_Icc`). The differential of the inclusion sends this vector
to `1 ∈ ℝ` (`TauCeti.mvfderiv_subtypeVal_Icc_one`) and recovers the coefficient of every tangent
vector in this basis (`TauCeti.eq_mvfderiv_subtypeVal_smul_one_Icc`). On a cylinder `M × [a, b]`
this gives the spatial and time decomposition of a linear map on tangent vectors
(`ContinuousLinearMap.apply_eq_apply_add_smul_apply_one_Icc`).
-/

public section

open scoped Manifold ContDiff

namespace unitInterval

/-- Time reversal is smooth, including at both endpoints of the unit interval. -/
theorem contMDiff_symm {n : ℕ∞ω} : ContMDiff (𝓡∂ 1) (𝓡∂ 1) n symm := by
  apply contMDiff_iff_comp_subtypeVal_Icc.mpr
  refine ⟨continuous_symm, ?_⟩
  simpa only [Function.comp_def, coe_symm_eq] using
    (contMDiff_const.sub (contMDiff_subtypeVal_Icc (x := 0) (y := 1) (n := n)))

/-- The reflection `t ↦ 1 - t` as a `C^n` diffeomorphism of the unit interval. -/
def symmDiffeomorph (n : ℕ∞ω) : I ≃ₘ^n⟮𝓡∂ 1, 𝓡∂ 1⟯ I where
  toEquiv := symmHomeomorph.toEquiv
  contMDiff_toFun := contMDiff_symm
  contMDiff_invFun := contMDiff_symm

@[simp]
theorem coe_symmDiffeomorph (n : ℕ∞ω) : ⇑(symmDiffeomorph n) = symm := (rfl)

@[simp]
theorem symm_symmDiffeomorph (n : ℕ∞ω) : (symmDiffeomorph n).symm = symmDiffeomorph n := (rfl)

/-- Multiplication `(s, t) ↦ s t` of the unit interval is analytic, including at the boundary, so
it is `C^n` for every `n` (`contMDiff_mul`). -/
instance : ContMDiffMul (𝓡∂ 1) ω I where
  contMDiff_mul := by
    apply contMDiff_iff_comp_subtypeVal_Icc.mpr
    refine ⟨continuous_mul, ?_⟩
    simpa only [Function.comp_def, Set.Icc.coe_mul, Pi.mul_def] using
      ((contMDiff_subtypeVal_Icc (x := 0) (y := 1) (n := ω)).comp contMDiff_fst).mul
        ((contMDiff_subtypeVal_Icc (x := 0) (y := 1) (n := ω)).comp contMDiff_snd)

end unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} {f : M → ℝ}

/-- Applying the smooth transition function gives a smooth map into the unit interval.
This applies to finite regularity and `C^∞`, without asserting analyticity. -/
theorem ContMDiff.smoothTransition (hf : ContMDiff I 𝓘(ℝ) n f) (hn : n ≤ ∞) :
    ContMDiff I (𝓡∂ 1) n fun x ↦ unitInterval.smoothTransition (f x) := by
  apply contMDiff_iff_comp_subtypeVal_Icc.mpr
  refine ⟨unitInterval.continuous_smoothTransition.comp hf.continuous, ?_⟩
  simpa only [Function.comp_def, unitInterval.coe_smoothTransition] using
    ((Real.smoothTransition.contDiff (n := ⊤)).contMDiff.of_le hn).comp hf

/-- A convex combination `(1 - h) f + h g` of `C^n` maps `f` and `g` into a closed interval, with a
`C^n` weight `h` in the unit interval, is `C^n` (`Set.Icc.convexComb`). -/
theorem ContMDiff.convexComb {a b : ℝ} [Fact (a < b)] {f g : M → Set.Icc a b} {h : M → unitInterval}
    (hf : ContMDiff I (𝓡∂ 1) n f) (hg : ContMDiff I (𝓡∂ 1) n g) (hh : ContMDiff I (𝓡∂ 1) n h) :
    ContMDiff I (𝓡∂ 1) n fun x ↦ Set.Icc.convexComb (f x) (g x) (h x) := by
  have hval {c d : ℝ} [Fact (c < d)] {u : M → Set.Icc c d} (hu : ContMDiff I (𝓡∂ 1) n u) :
      ContMDiff I 𝓘(ℝ) n fun x ↦ (u x : ℝ) :=
    contMDiff_subtypeVal_Icc.comp hu
  have hreal : ContMDiff I 𝓘(ℝ) n fun x ↦ (1 - (h x : ℝ)) * f x + h x * g x :=
    ((contMDiff_const.sub (hval hh)).mul (hval hf)).add ((hval hh).mul (hval hg))
  exact contMDiff_iff_comp_subtypeVal_Icc.mpr ⟨continuous_induced_rng.mpr hreal.continuous, hreal⟩

namespace ContMDiffMap

/-- The inclusion `[a, b] → ℝ` as a `C^n` map. -/
noncomputable def subtypeValIcc {a b : ℝ} [Fact (a < b)] : C^n⟮𝓡∂ 1, Set.Icc a b; 𝓘(ℝ), ℝ⟯ :=
  ⟨Subtype.val, contMDiff_subtypeVal_Icc⟩

/-- The inclusion `[a, b] → ℝ` is the coercion. -/
@[simp]
theorem coe_subtypeValIcc {a b : ℝ} [Fact (a < b)] :
    ⇑(subtypeValIcc : C^n⟮𝓡∂ 1, Set.Icc a b; 𝓘(ℝ), ℝ⟯) = Subtype.val :=
  (rfl)

end ContMDiffMap

/-- The restriction of a `C^n` map of the real line to a closed interval is `C^n`. -/
theorem ContDiff.contMDiff_comp_subtypeVal_Icc {a b : ℝ} [Fact (a < b)] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} (hf : ContDiff ℝ n f) :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, F) n fun t : Set.Icc a b ↦ f t :=
  hf.contMDiff.comp contMDiff_subtypeVal_Icc

namespace TauCeti

/-- The map `(x, t) ↦ (t, x)` from the cylinder `M × [x₀, x₁]` to `ℝ × M` is smooth. Composing a
homotopy `F : ℝ × M → N` with it gives its restriction `Φ (x, t) = F (t, x)` to the cylinder. -/
theorem contMDiff_subtypeVal_snd_prodMk_fst {x₀ x₁ : ℝ} [Fact (x₀ < x₁)] :
    ContMDiff (I.prod (𝓡∂ 1)) (𝓘(ℝ).prod I) n fun p : M × Set.Icc x₀ x₁ ↦ ((p.2 : ℝ), p.1) :=
  (contMDiff_subtypeVal_Icc.comp contMDiff_snd).prodMk contMDiff_fst

/-- The time reparametrization `t ↦ Real.smoothTransition (2 * t - 1 / 2)`, as a map into the
unit interval: a smooth transition from `0` to `1` which is constant on neighborhoods of both ends
of the unit interval. -/
noncomputable def collaredSmoothTransitionUnit (t : ℝ) : unitInterval :=
  unitInterval.smoothTransition (2 * t - 1 / 2)

/-- The collared smooth transition at `t` is `Real.smoothTransition (2 * t - 1 / 2)`. -/
@[simp]
theorem coe_collaredSmoothTransitionUnit (t : ℝ) :
    (collaredSmoothTransitionUnit t : ℝ) = Real.smoothTransition (2 * t - 1 / 2) := by
  rw [collaredSmoothTransitionUnit, unitInterval.coe_smoothTransition]

/-- The collared smooth transition is `C^n` for every `n ≤ ∞`. -/
theorem contMDiff_collaredSmoothTransitionUnit (hn : n ≤ ∞) :
    ContMDiff 𝓘(ℝ) (𝓡∂ 1) n collaredSmoothTransitionUnit := by
  unfold collaredSmoothTransitionUnit
  exact ContMDiff.smoothTransition (by fun_prop : ContDiff ℝ n fun t : ℝ ↦ 2 * t - 1 / 2).contMDiff
    hn

/-- The collared smooth transition is smooth as a real-valued function. -/
theorem contDiff_coe_collaredSmoothTransitionUnit {n : ℕ∞} :
    ContDiff ℝ n fun t ↦ (collaredSmoothTransitionUnit t : ℝ) := by
  simp only [coe_collaredSmoothTransitionUnit]
  fun_prop

/-- The collared smooth transition is continuous. -/
@[continuity, fun_prop]
theorem continuous_collaredSmoothTransitionUnit : Continuous collaredSmoothTransitionUnit := by
  unfold collaredSmoothTransitionUnit
  fun_prop

/-- The collared smooth transition is `0` up to time `1 / 4`. -/
theorem collaredSmoothTransitionUnit_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 4) :
    collaredSmoothTransitionUnit t = 0 := by
  rw [collaredSmoothTransitionUnit, unitInterval.smoothTransition_eq_zero_iff]
  linarith

/-- The collared smooth transition is `1` from time `3 / 4` on. -/
theorem collaredSmoothTransitionUnit_eq_one_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) :
    collaredSmoothTransitionUnit t = 1 := by
  rw [collaredSmoothTransitionUnit, unitInterval.smoothTransition_eq_one_iff]
  linarith

/-- The collared smooth transition, read in `ℝ`, has derivative `0` below time `1 / 4`, where it is
constant. -/
theorem deriv_coe_collaredSmoothTransitionUnit_eq_zero_of_lt {t : ℝ} (ht : t < 1 / 4) :
    deriv (fun s ↦ (collaredSmoothTransitionUnit s : ℝ)) t = 0 := by
  have h : (fun s ↦ (collaredSmoothTransitionUnit s : ℝ)) =ᶠ[nhds t] fun _ ↦ 0 :=
    Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ by
      dsimp only
      rw [collaredSmoothTransitionUnit_eq_zero_of_le (le_of_lt hs), Set.Icc.coe_zero]
  rw [h.deriv_eq, deriv_const]

/-- The collared smooth transition, read in `ℝ`, has derivative `0` above time `3 / 4`, where it is
constant. -/
theorem deriv_coe_collaredSmoothTransitionUnit_eq_zero_of_gt {t : ℝ} (ht : 3 / 4 < t) :
    deriv (fun s ↦ (collaredSmoothTransitionUnit s : ℝ)) t = 0 := by
  have h : (fun s ↦ (collaredSmoothTransitionUnit s : ℝ)) =ᶠ[nhds t] fun _ ↦ 1 :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by
      dsimp only
      rw [collaredSmoothTransitionUnit_eq_one_of_ge (le_of_lt hs), Set.Icc.coe_one]
  rw [h.deriv_eq, deriv_const]

/-- The derivative of the collared smooth transition, read in `ℝ`, is smooth. -/
theorem contDiff_deriv_coe_collaredSmoothTransitionUnit :
    ContDiff ℝ ∞ (deriv fun s ↦ (collaredSmoothTransitionUnit s : ℝ)) :=
  (contDiff_infty_iff_deriv.1 contDiff_coe_collaredSmoothTransitionUnit).2

/-- The collared smooth transition, restricted to the unit interval, as a `C^n` map of the unit
interval: it is `0` up to time `1 / 4` and `1` from time `3 / 4` on. -/
noncomputable def collaredSmoothTransitionMap (hn : n ≤ ∞) :
    C^n⟮𝓡∂ 1, unitInterval; 𝓡∂ 1, unitInterval⟯ :=
  ⟨fun t ↦ collaredSmoothTransitionUnit t,
    (contMDiff_collaredSmoothTransitionUnit hn).comp (contMDiff_subtypeVal_Icc (x := 0) (y := 1))⟩

/-- The collared smooth transition map at `t` is `collaredSmoothTransitionUnit t`. -/
@[simp]
theorem collaredSmoothTransitionMap_apply (hn : n ≤ ∞) (t : unitInterval) :
    collaredSmoothTransitionMap hn t = collaredSmoothTransitionUnit t :=
  (rfl)

/-- The collared smooth transition map fixes `0`. -/
theorem collaredSmoothTransitionMap_zero (hn : n ≤ ∞) : collaredSmoothTransitionMap hn 0 = 0 :=
  collaredSmoothTransitionUnit_eq_zero_of_le (by norm_num)

/-- The collared smooth transition map fixes `1`. -/
theorem collaredSmoothTransitionMap_one (hn : n ≤ ∞) : collaredSmoothTransitionMap hn 1 = 1 :=
  collaredSmoothTransitionUnit_eq_one_of_ge (by norm_num)

/-- The first half of a stationary-time concatenation, `t ↦ collaredSmoothTransitionUnit (2 * t)`,
as a `C^n` map of the unit interval: it is `0` up to time `1 / 8` and `1` from time `3 / 8` on. -/
noncomputable def collaredFirstHalf (hn : n ≤ ∞) :
    C^n⟮𝓡∂ 1, unitInterval; 𝓡∂ 1, unitInterval⟯ :=
  ⟨fun t ↦ collaredSmoothTransitionUnit (2 * t),
    (contMDiff_collaredSmoothTransitionUnit hn).comp
      ((contDiff_const.mul contDiff_id).contMDiff.comp
        (contMDiff_subtypeVal_Icc (x := 0) (y := 1)))⟩

/-- The second half of a stationary-time concatenation,
`t ↦ collaredSmoothTransitionUnit (2 * t - 1)`, as a `C^n` map of the unit interval: it is `0` up to
time `5 / 8` and `1` from time `7 / 8` on. -/
noncomputable def collaredSecondHalf (hn : n ≤ ∞) :
    C^n⟮𝓡∂ 1, unitInterval; 𝓡∂ 1, unitInterval⟯ :=
  ⟨fun t ↦ collaredSmoothTransitionUnit (2 * t - 1),
    (contMDiff_collaredSmoothTransitionUnit hn).comp
      (((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff.comp
        (contMDiff_subtypeVal_Icc (x := 0) (y := 1)))⟩

/-- The first half time map at `t` is `collaredSmoothTransitionUnit (2 * t)`. -/
@[simp]
theorem collaredFirstHalf_apply (hn : n ≤ ∞) (t : unitInterval) :
    collaredFirstHalf hn t = collaredSmoothTransitionUnit (2 * t) :=
  (rfl)

/-- The second half time map at `t` is `collaredSmoothTransitionUnit (2 * t - 1)`. -/
@[simp]
theorem collaredSecondHalf_apply (hn : n ≤ ∞) (t : unitInterval) :
    collaredSecondHalf hn t = collaredSmoothTransitionUnit (2 * t - 1) :=
  (rfl)

/-- The first half time map is `0` up to time `1 / 8`. -/
theorem collaredFirstHalf_eq_zero_of_le (hn : n ≤ ∞) {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 8) :
    collaredFirstHalf hn t = 0 :=
  collaredSmoothTransitionUnit_eq_zero_of_le (by linarith)

/-- The first half time map is `1` from time `3 / 8` on. -/
theorem collaredFirstHalf_eq_one_of_ge (hn : n ≤ ∞) {t : unitInterval} (ht : 3 / 8 ≤ (t : ℝ)) :
    collaredFirstHalf hn t = 1 :=
  collaredSmoothTransitionUnit_eq_one_of_ge (by linarith)

/-- The second half time map is `0` up to time `5 / 8`. -/
theorem collaredSecondHalf_eq_zero_of_le (hn : n ≤ ∞) {t : unitInterval} (ht : (t : ℝ) ≤ 5 / 8) :
    collaredSecondHalf hn t = 0 :=
  collaredSmoothTransitionUnit_eq_zero_of_le (by linarith)

/-- The second half time map is `1` from time `7 / 8` on. -/
theorem collaredSecondHalf_eq_one_of_ge (hn : n ≤ ∞) {t : unitInterval} (ht : 7 / 8 ≤ (t : ℝ)) :
    collaredSecondHalf hn t = 1 :=
  collaredSmoothTransitionUnit_eq_one_of_ge (by linarith)

/-- The first half time map fixes `0`. -/
theorem collaredFirstHalf_zero (hn : n ≤ ∞) : collaredFirstHalf hn 0 = 0 :=
  collaredFirstHalf_eq_zero_of_le hn (by norm_num)

/-- The first half time map fixes `1`. -/
theorem collaredFirstHalf_one (hn : n ≤ ∞) : collaredFirstHalf hn 1 = 1 :=
  collaredFirstHalf_eq_one_of_ge hn (by norm_num)

/-- The second half time map fixes `0`. -/
theorem collaredSecondHalf_zero (hn : n ≤ ∞) : collaredSecondHalf hn 0 = 0 :=
  collaredSecondHalf_eq_zero_of_le hn (by norm_num)

/-- The second half time map fixes `1`. -/
theorem collaredSecondHalf_one (hn : n ≤ ∞) : collaredSecondHalf hn 1 = 1 :=
  collaredSecondHalf_eq_one_of_ge hn (by norm_num)

section Eventually

open Filter Topology

/-- The collared smooth transition map is `0` on a neighborhood of `0`. -/
theorem collaredSmoothTransitionMap_eventually_eq_zero (hn : n ≤ ∞) :
    ∀ᶠ t in 𝓝 (0 : unitInterval), collaredSmoothTransitionMap hn t = 0 :=
  (continuous_subtypeVal.tendsto' 0 0 rfl |>.eventually (eventually_le_nhds
    (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ ↦ collaredSmoothTransitionUnit_eq_zero_of_le

/-- The collared smooth transition map is `1` on a neighborhood of `1`. -/
theorem collaredSmoothTransitionMap_eventually_eq_one (hn : n ≤ ∞) :
    ∀ᶠ t in 𝓝 (1 : unitInterval), collaredSmoothTransitionMap hn t = 1 :=
  (continuous_subtypeVal.tendsto' 1 1 rfl |>.eventually (eventually_ge_nhds
    (by norm_num : (3 / 4 : ℝ) < 1))).mono fun _ ↦ collaredSmoothTransitionUnit_eq_one_of_ge

/-- The first half time map is `0` on a neighborhood of `0`. -/
theorem collaredFirstHalf_eventually_eq_zero (hn : n ≤ ∞) :
    ∀ᶠ t in 𝓝 (0 : unitInterval), collaredFirstHalf hn t = 0 :=
  (continuous_subtypeVal.tendsto' 0 0 rfl |>.eventually (eventually_le_nhds
    (by norm_num : (0 : ℝ) < 1 / 8))).mono fun _ ↦ collaredFirstHalf_eq_zero_of_le hn

/-- The first half time map is `1` on a neighborhood of `1`. -/
theorem collaredFirstHalf_eventually_eq_one (hn : n ≤ ∞) :
    ∀ᶠ t in 𝓝 (1 : unitInterval), collaredFirstHalf hn t = 1 :=
  (continuous_subtypeVal.tendsto' 1 1 rfl |>.eventually (eventually_ge_nhds
    (by norm_num : (3 / 8 : ℝ) < 1))).mono fun _ ↦ collaredFirstHalf_eq_one_of_ge hn

/-- The second half time map is `0` on a neighborhood of `0`. -/
theorem collaredSecondHalf_eventually_eq_zero (hn : n ≤ ∞) :
    ∀ᶠ t in 𝓝 (0 : unitInterval), collaredSecondHalf hn t = 0 :=
  (continuous_subtypeVal.tendsto' 0 0 rfl |>.eventually (eventually_le_nhds
    (by norm_num : (0 : ℝ) < 5 / 8))).mono fun _ ↦ collaredSecondHalf_eq_zero_of_le hn

/-- The second half time map is `1` on a neighborhood of `1`. -/
theorem collaredSecondHalf_eventually_eq_one (hn : n ≤ ∞) :
    ∀ᶠ t in 𝓝 (1 : unitInterval), collaredSecondHalf hn t = 1 :=
  (continuous_subtypeVal.tendsto' 1 1 rfl |>.eventually (eventually_ge_nhds
    (by norm_num : (7 / 8 : ℝ) < 1))).mono fun _ ↦ collaredSecondHalf_eq_one_of_ge hn

end Eventually

end TauCeti

section Glue

open TauCeti Set Filter
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- **Stationary-time gluing.** Two `C^n` maps `f g : M × [0, 1] → N` which agree at the seam,
`f (x, 1) = g (x, 0)`, glue to a `C^n` map running through `f` reparametrized by
`TauCeti.collaredFirstHalf` for `t ≤ 1 / 2` and through `g` reparametrized by
`TauCeti.collaredSecondHalf` afterwards: near `t = 1 / 2` both pieces are stationary at the common
value. -/
theorem ContMDiff.glue_collaredHalves {f g : M × unitInterval → N}
    (hf : ContMDiff (I.prod (𝓡∂ 1)) J n f) (hg : ContMDiff (I.prod (𝓡∂ 1)) J n g)
    (hfg : ∀ x, f (x, 1) = g (x, 0)) (hn : n ≤ ∞) :
    ContMDiff (I.prod (𝓡∂ 1)) J n fun q : M × unitInterval ↦
      if (q.2 : ℝ) ≤ 1 / 2 then f (q.1, collaredFirstHalf hn q.2)
      else g (q.1, collaredSecondHalf hn q.2) := by
  have hcoe : Continuous fun q : M × unitInterval ↦ (q.2 : ℝ) :=
    continuous_subtypeVal.comp continuous_snd
  refine ContMDiff.piecewise (s := {q : M × unitInterval | (q.2 : ℝ) ≤ 1 / 2})
    (hf.comp (contMDiff_fst.prodMk ((collaredFirstHalf hn).contMDiff.comp contMDiff_snd)))
    (hg.comp (contMDiff_fst.prodMk ((collaredSecondHalf hn).contMDiff.comp contMDiff_snd)))
    fun q hq ↦ ?_
  have hq' : (q.2 : ℝ) = 1 / 2 := frontier_le_subset_eq hcoe continuous_const hq
  have hnear : {r : M × unitInterval | 3 / 8 < (r.2 : ℝ) ∧ (r.2 : ℝ) < 5 / 8} ∈ 𝓝 q :=
    (isOpen_Ioo.preimage hcoe).mem_nhds (by simp only [mem_preimage, mem_Ioo, hq']; norm_num)
  filter_upwards [hnear] with r hr
  rw [collaredFirstHalf_eq_one_of_ge hn hr.1.le, collaredSecondHalf_eq_zero_of_le hn hr.2.le, hfg]

end Glue

open Set Filter WithLp
open scoped Topology

namespace TauCeti

variable {a b : ℝ} [hab : Fact (a < b)]

/-- Mathlib's actual preferred interval chart is translation on the left and reflection on
the right. This formula holds for every input, independently of chart-source membership. -/
theorem extChartAt_Icc_apply (α x : Icc a b) :
    extChartAt (𝓡∂ 1) α x =
      if (α : ℝ) < b then toLp 2 (fun _ : Fin 1 ↦ (x : ℝ) - a)
      else toLp 2 (fun _ : Fin 1 ↦ b - (x : ℝ)) := by
  rw [extChartAt, Icc_chartedSpaceChartAt]
  split_ifs <;> rfl

/-- Both preferred interval charts have the actual half-open coordinate target `[0,b-a)`. -/
theorem extChartAt_Icc_target (α : Icc a b) :
    (extChartAt (𝓡∂ 1) α).target =
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) ⁻¹' Ico 0 (b - a) := by
  rw [extChartAt, OpenPartialHomeomorph.extend_target, Icc_chartedSpaceChartAt]
  ext z
  have hab' : 0 < b - a := sub_pos.mpr hab.out
  split_ifs <;> simp [IccLeftChart, IccRightChart,
    modelWithCornersEuclideanHalfSpace_symm_apply, range_modelWithCornersEuclideanHalfSpace,
    max_lt_iff, hab', and_comm]

/-- The source of the preferred interval chart at `α` is `[a, b)` when `α < b`, the left chart,
and `(a, b]` otherwise, the right chart. -/
theorem mem_extChartAt_Icc_source_iff (α x : Icc a b) :
    x ∈ (extChartAt (𝓡∂ 1) α).source ↔ if (α : ℝ) < b then (x : ℝ) < b else a < (x : ℝ) := by
  rw [extChartAt_source, Icc_chartedSpaceChartAt]
  split_ifs <;> simp [IccLeftChart, IccRightChart]

/-- The source of a preferred interval chart is cut out by its coordinate: a point lies in it
exactly when its coordinate is below the length `b - a` of the interval. -/
theorem mem_extChartAt_Icc_source_iff_apply_zero_lt (α x : Icc a b) :
    x ∈ (extChartAt (𝓡∂ 1) α).source ↔ extChartAt (𝓡∂ 1) α x 0 < b - a := by
  rw [mem_extChartAt_Icc_source_iff, extChartAt_Icc_apply]
  split_ifs <;> simp

/-- On the actual coordinate target, the inverse interval chart composed with inclusion is
affine; the model retraction and interval clamps do not alter these values. -/
theorem subtypeVal_extChartAt_Icc_symm (α : Icc a b)
    {z : EuclideanSpace ℝ (Fin 1)} (hz : z ∈ (extChartAt (𝓡∂ 1) α).target) :
    ((extChartAt (𝓡∂ 1) α).symm z : ℝ) =
      if (α : ℝ) < b then z 0 + a else b - z 0 := by
  have hz' : z 0 ∈ Ico 0 (b - a) := by rwa [extChartAt_Icc_target] at hz
  have hnonneg : 0 ≤ z 0 := hz'.1
  have hsmall : z 0 ≤ b - a := hz'.2.le
  rw [extChartAt, OpenPartialHomeomorph.extend_coe_symm, Icc_chartedSpaceChartAt]
  simp only [Function.comp_apply, modelWithCornersEuclideanHalfSpace_symm_apply_of_le hnonneg]
  split_ifs
  · rw [IccLeftChart_symm_apply_of_le hsmall]
  · rw [IccRightChart_symm_apply_of_le hsmall]

/-- The actual inverse interval chart has derivative `+eval₀` in the left chart and
`-eval₀` in the right chart, including derivatives within the half-line at its endpoint. -/
theorem hasFDerivWithinAt_subtypeVal_extChartAt_Icc_symm (α : Icc a b)
    {z : EuclideanSpace ℝ (Fin 1)} (hz : z ∈ (extChartAt (𝓡∂ 1) α).target) :
    HasFDerivWithinAt (fun w ↦ ((extChartAt (𝓡∂ 1) α).symm w : ℝ))
      ((if (α : ℝ) < b then (1 : ℝ) else -1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0)
      (range (𝓡∂ 1)) z := by
  have heq : (fun w ↦ ((extChartAt (𝓡∂ 1) α).symm w : ℝ)) =ᶠ[𝓝[range (𝓡∂ 1)] z]
      fun w ↦ if (α : ℝ) < b then w 0 + a else b - w 0 := by
    filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem hz] with w hw
    exact subtypeVal_extChartAt_Icc_symm α hw
  have hx := subtypeVal_extChartAt_Icc_symm α hz
  by_cases hα : (α : ℝ) < b
  · simp only [ite_eq_left hα, one_smul] at heq hx ⊢
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt.add_const a).hasFDerivWithinAt
      |>.congr_of_eventuallyEq heq hx
  · simp only [ite_eq_right hα, neg_smul, one_smul] at heq hx ⊢
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt.const_sub b).hasFDerivWithinAt
      |>.congr_of_eventuallyEq heq hx

/-- The interval inclusion has its actual signed own-chart derivative. At the right endpoint
the inward half-line coordinate points in the negative real direction. -/
theorem mfderiv_subtypeVal_Icc (x : Icc a b) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc a b → ℝ) x =
      (if (x : ℝ) < b then (1 : ℝ) else -1) •
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 := by
  apply HasMFDerivAt.mfderiv
  refine ⟨continuous_subtypeVal.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp]
  convert! hasFDerivWithinAt_subtypeVal_extChartAt_Icc_symm x (mem_extChartAt_target x) using 1

open Fact.Manifold in
/-- Every intrinsic interior point of the interval belongs to its bottom preferred chart. -/
theorem interior_Icc_subset_extChartAt_bot_source :
    (𝓡∂ 1).interior (Icc a b) ⊆ (extChartAt (𝓡∂ 1) (⊥ : Icc a b)).source := by
  intro x hx
  have ht : (x : ℝ) < b := by
    by_contra hn
    have hxb : (x : ℝ) = b := le_antisymm x.property.2 (le_of_not_gt hn)
    have htop : x = (⊤ : Icc a b) := Subtype.ext hxb
    have hnot := ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint x).mp hx
    exact hnot (htop ▸ Icc_isBoundaryPoint_top)
  rw [extChartAt_source, Icc_chartedSpaceChartAt_of_le_top (z := (⊥ : Icc a b))
    (by simpa only [Icc.coe_bot] using hab.out)]
  exact ht

/-- The preferred interval transition derivative is the product of the two chart signs. -/
theorem tangentCoordChange_Icc (α β x : Icc a b)
    (hx : x ∈ (extChartAt (𝓡∂ 1) α).source) :
    tangentCoordChange (𝓡∂ 1) α β x =
      ((if (β : ℝ) < b then (1 : ℝ) else -1) *
        (if (α : ℝ) < b then (1 : ℝ) else -1)) •
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  have hd := hasFDerivWithinAt_subtypeVal_extChartAt_Icc_symm α
    ((extChartAt (𝓡∂ 1) α).map_source hx)
  let L := (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap
  have hlin (r : ℝ) : L.comp (ContinuousLinearMap.pi
      (fun _ : Fin 1 ↦ r • EuclideanSpace.proj 0)) =
        r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    ext v i
    rw [Subsingleton.elim i 0]
    rfl
  by_cases hβ : (β : ℝ) < b
  · have hp := hasFDerivWithinAt_pi.mpr (fun _ : Fin 1 ↦ hd.sub_const a)
    have h := L.hasFDerivAt.comp_hasFDerivWithinAt (extChartAt (𝓡∂ 1) α x) hp
    have he : (extChartAt (𝓡∂ 1) β ∘ (extChartAt (𝓡∂ 1) α).symm) =
        fun z ↦ L (fun _ : Fin 1 ↦ ((extChartAt (𝓡∂ 1) α).symm z : ℝ) - a) := by
      funext z
      simp only [Function.comp_apply, extChartAt_Icc_apply, hβ, ↓reduceIte]
      rfl
    rw [tangentCoordChange_def, he]
    apply (h.fderivWithin ((𝓡∂ 1).uniqueDiffOn _ (extChartAt_target_subset_range α
      ((extChartAt (𝓡∂ 1) α).map_source hx)))).trans
    rw [hlin]
    simp only [hβ, ↓reduceIte, one_mul]
  · have hp := hasFDerivWithinAt_pi.mpr (fun _ : Fin 1 ↦ hd.const_sub b)
    have h := L.hasFDerivAt.comp_hasFDerivWithinAt (extChartAt (𝓡∂ 1) α x) hp
    have he : (extChartAt (𝓡∂ 1) β ∘ (extChartAt (𝓡∂ 1) α).symm) =
        fun z ↦ L (fun _ : Fin 1 ↦ b - ((extChartAt (𝓡∂ 1) α).symm z : ℝ)) := by
      funext z
      simp only [Function.comp_apply, extChartAt_Icc_apply, hβ, ↓reduceIte]
      rfl
    rw [tangentCoordChange_def, he]
    apply (h.fderivWithin ((𝓡∂ 1).uniqueDiffOn _ (extChartAt_target_subset_range α
      ((extChartAt (𝓡∂ 1) α).map_source hx)))).trans
    simp only [hβ, ↓reduceIte, neg_one_mul]
    rw [← neg_smul, hlin]

/-- The derivative of interval inclusion, on its canonical tangent model and identified with
the real target model, as an invertible continuous linear map. Its own-chart sign changes
at the right endpoint. -/
noncomputable def subtypeValIccTangentEquiv (x : Icc a b) :
    EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  if (x : ℝ) < b then PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)
  else (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).trans (ContinuousLinearEquiv.neg ℝ)

omit hab in
/-- The interval inclusion tangent equivalence is the signed coordinate projection. -/
@[simp]
theorem subtypeValIccTangentEquiv_apply (x : Icc a b) (v : EuclideanSpace ℝ (Fin 1)) :
    subtypeValIccTangentEquiv x v =
      (if (x : ℝ) < b then (1 : ℝ) else -1) *
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 v := by
  by_cases hx : (x : ℝ) < b <;>
    simp only [subtypeValIccTangentEquiv, hx, ↓reduceIte, one_mul, neg_one_mul]
  all_goals rfl

omit hab in
/-- The inverse interval tangent equivalence multiplies the real coordinate by the chart sign. -/
@[simp]
theorem subtypeValIccTangentEquiv_symm_apply (x : Icc a b) (r : ℝ) (i : Fin 1) :
    (subtypeValIccTangentEquiv x).symm r i =
      (if (x : ℝ) < b then (1 : ℝ) else -1) * r := by
  rw [Subsingleton.elim i 0]
  have h := subtypeValIccTangentEquiv_apply x ((subtypeValIccTangentEquiv x).symm r)
  rw [ContinuousLinearEquiv.apply_symm_apply, PiLp.proj_apply] at h
  by_cases hx : (x : ℝ) < b
  · simpa only [hx, ↓reduceIte, one_mul] using h.symm
  · simp only [hx, ↓reduceIte, neg_one_mul] at h ⊢
    linarith

/-- The tangent equivalence is the actual inclusion derivative, with the canonical real
model tangent identification on its target. -/
theorem subtypeValIccTangentEquiv_toContinuousLinearMap (x : Icc a b) :
    (subtypeValIccTangentEquiv x).toContinuousLinearMap =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : ℝ)).toContinuousLinearMap.comp
        (mfderiv (𝓡∂ 1) 𝓘(ℝ) Subtype.val x) := by
  rw [mfderiv_subtypeVal_Icc]
  ext v
  by_cases hx : (x : ℝ) < b <;>
    simp only [subtypeValIccTangentEquiv, hx, ↓reduceIte, one_smul, neg_smul]
  all_goals rfl

/-- The derivative of the interval inclusion is invertible at every point, including both
endpoints. -/
theorem isInvertible_mfderiv_subtypeVal_Icc (x : Icc a b) :
    (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc a b → ℝ) x).IsInvertible := by
  rw [← ContinuousLinearMap.isInvertible_equiv_comp (e := NormedSpace.fromTangentSpace (x : ℝ)),
    ← subtypeValIccTangentEquiv_toContinuousLinearMap]
  exact ContinuousLinearMap.isInvertible_equiv

/-- The unit tangent vector `1` of the interval at `x`, the image of the unit vector of `ℝ`, has
the chart sign as its coordinate in the preferred chart at `x`: it is `+1` in the translation
chart and `-1` in the reflection chart at the right endpoint. -/
theorem one_tangentSpace_Icc_apply (x : Icc a b) (i : Fin 1) :
    WithLp.ofLp (p := 2) (1 : TangentSpace (𝓡∂ 1) x) i = if (x : ℝ) < b then 1 else -1 := by
  rw [Subsingleton.elim i 0]
  have h := mfderiv_subtypeVal_Icc_one x
  rw [mfderiv_subtypeVal_Icc] at h
  -- `h` says `s * v 0 = 1` for the chart sign `s`, an identity in the real tangent space of `ℝ`.
  -- After the rewrite, `h` applies the functional `s • EuclideanSpace.proj 0` on
  -- `EuclideanSpace ℝ (Fin 1)` as a map between tangent spaces, which is type-correct only up to
  -- unfolding `TangentSpace`. Neither `rw [smul_apply]` nor `simp` matches this application, so
  -- `change` performs the unfolding.
  change (if (x : ℝ) < b then (1 : ℝ) else -1) *
    WithLp.ofLp (p := 2) (1 : TangentSpace (𝓡∂ 1) x) 0 = 1 at h
  by_cases hx : (x : ℝ) < b
  · simpa only [hx, ↓reduceIte, one_mul] using h
  · simp only [hx, ↓reduceIte, neg_one_mul] at h ⊢
    linarith

/-- **The unit vector field of the interval is smooth.** The field `t ↦ 1` of unit tangent
vectors, the images of the unit vector of `ℝ`, is a smooth section of the tangent bundle of the
interval `[a, b]`, including at both endpoints. Its coordinate in a fixed preferred chart is the
constant sign of that chart. -/
theorem contMDiff_one_tangentSpace_Icc {n : WithTop ℕ∞} :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1).tangent n
      (fun x : Icc a b ↦ (⟨x, 1⟩ : TangentBundle (𝓡∂ 1) (Icc a b))) := by
  intro x₀
  rw [Bundle.contMDiffAt_section_iff]
  refine (contMDiffAt_const (c := WithLp.toLp 2 fun _ : Fin 1 ↦
    if (x₀ : ℝ) < b then (1 : ℝ) else -1)).congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
  -- In the chart at `x₀` the vector `1` at `x` is `tangentCoordChange x x₀ x 1`, whose coordinate
  -- is the product of the two chart signs times the sign of the chart at `x`.
  beta_reduce
  rw [TangentBundle.trivializationAt_snd_eq_tangentCoordChange,
    tangentCoordChange_Icc x x₀ x (mem_extChartAt_source x)]
  ext i
  -- A scalar multiple of the identity scales each coordinate; the tangent space at `x` is
  -- `EuclideanSpace ℝ (Fin 1)` up to unfolding `TangentSpace`.
  have hsmul (c : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
      ((c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) v).ofLp i = c * v.ofLp i :=
    (rfl)
  refine (hsmul _ _).trans ?_
  rw [one_tangentSpace_Icc_apply, WithLp.ofLp_toLp]
  split_ifs <;> norm_num

/-- If `f : ℝ → F` has derivative `L` within `[a, b]` at a point `x` of the interval, then the
derivative of its restriction to the interval is `L` applied to the actual interval inclusion
derivative, including at both endpoints, where only the one-sided derivative of `f` is used. -/
theorem _root_.HasFDerivWithinAt.mfderiv_comp_subtypeVal_Icc_apply
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {L : ℝ →L[ℝ] F}
    {x : Icc a b} (hf : HasFDerivWithinAt f L (Icc a b) x) (w : TangentSpace (𝓡∂ 1) x) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, F) (fun t : Icc a b ↦ f t) x w) =
        L (subtypeValIccTangentEquiv x w) := by
  have hi := (contMDiff_subtypeVal_Icc (x := a) (y := b) (n := 1)).mdifferentiable
    one_ne_zero x
  have hd := (hasMFDerivWithinAt_univ.mp (hf.hasMFDerivWithinAt.comp x
    hi.hasMFDerivAt.hasMFDerivWithinAt fun t _ ↦ t.property)).mfderiv
  -- Identify the normed target tangent fiber with its model to state the composed linear map.
  change mfderiv (𝓡∂ 1) 𝓘(ℝ, F) (fun t : Icc a b ↦ f t) x =
    L.comp (mfderiv (𝓡∂ 1) 𝓘(ℝ) Subtype.val x) at hd
  rw [hd]
  have he := congrArg (fun A : TangentSpace (𝓡∂ 1) x →L[ℝ] ℝ ↦ A w)
    (subtypeValIccTangentEquiv_toContinuousLinearMap x)
  -- Evaluate the continuous-linear-map equality on w and expose the canonical target fiber.
  change subtypeValIccTangentEquiv x w =
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : ℝ)
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) Subtype.val x w) at he
  rw [he]
  rfl

/-- The derivative of a function of the interval coordinate, with derivative `g'` at `x`, sends
the unit tangent vector `1` of `[a, b]` to `g'`, including at both endpoints. -/
theorem _root_.HasDerivAt.mvfderiv_comp_subtypeVal_Icc_one {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} {g' : F} {x : Icc a b} (hg : HasDerivAt g g' x) :
    mvfderiv (𝓡∂ 1) (g ∘ Subtype.val) x 1 = g' := by
  rw [mvfderiv_comp_apply x hg.differentiableAt.mdifferentiableAt
      ((contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero),
    mfderiv_subtypeVal_Icc_one, mvfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]
  -- `NormedSpace.fromTangentSpace` is the identity of `ℝ`, and `toSpanSingleton ℝ g'` sends `1`
  -- to `1 • g'`.
  exact one_smul ℝ g'

/-- The differential of the inclusion of `[a, b]` into `ℝ`, read in `ℝ`, is injective at every
point, including both endpoints. -/
theorem injective_mvfderiv_subtypeVal_Icc (x : Icc a b) :
    Function.Injective (mvfderiv (𝓡∂ 1) (Subtype.val : Icc a b → ℝ) x) := by
  rw [mvfderiv, ← subtypeValIccTangentEquiv_toContinuousLinearMap]
  exact (subtypeValIccTangentEquiv x).injective

/-- The differential of the inclusion of `[a, b]` into `ℝ`, read in `ℝ`, sends the unit tangent
vector `1` to `1 ∈ ℝ`. -/
@[simp]
theorem mvfderiv_subtypeVal_Icc_one (x : Icc a b) :
    mvfderiv (𝓡∂ 1) (Subtype.val : Icc a b → ℝ) x 1 = 1 := by
  simpa only [Function.id_comp] using (hasDerivAt_id (x : ℝ)).mvfderiv_comp_subtypeVal_Icc_one

/-- Every tangent vector `v` of `[a, b]` is the multiple `v = ι'(v) • 1` of the unit tangent
vector, where `ι'` is the differential of the inclusion into `ℝ`. -/
theorem eq_mvfderiv_subtypeVal_smul_one_Icc (x : Icc a b) (v : TangentSpace (𝓡∂ 1) x) :
    v = mvfderiv (𝓡∂ 1) (Subtype.val : Icc a b → ℝ) x v • (1 : TangentSpace (𝓡∂ 1) x) := by
  apply injective_mvfderiv_subtypeVal_Icc x
  rw [map_smul, mvfderiv_subtypeVal_Icc_one, smul_eq_mul, mul_one]

/-- A continuous linear map on the tangent space of a product `M × [a, b]` is determined by its
values on the vectors `(v, 0)` and on the unit tangent vector `(0, 1)` of `[a, b]`. Its value on
`u` is its value on `(u.1, 0)` plus `ι'(u.2)` times its value on `(0, 1)`, where `ι'` is the
differential of the inclusion of `[a, b]` into `ℝ`. -/
theorem _root_.ContinuousLinearMap.apply_eq_apply_add_smul_apply_one_Icc {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {G : Type*} [AddCommMonoid G] [Module ℝ G]
    [TopologicalSpace G] {p : M × Icc a b} (L : TangentSpace (J.prod (𝓡∂ 1)) p →L[ℝ] G)
    (u : TangentSpace (J.prod (𝓡∂ 1)) p) :
    L u = L (u.1, (0 : EuclideanSpace ℝ (Fin 1))) +
      mvfderiv (𝓡∂ 1) (Subtype.val : Icc a b → ℝ) p.2 u.2 •
        L ((0 : E), (1 : TangentSpace (𝓡∂ 1) p.2)) := by
  -- Read the product tangent space as the product of the two model fibers.
  let D : E × TangentSpace (𝓡∂ 1) p.2 →L[ℝ] G := L
  refine (D.comp_inl_add_comp_inr u).symm.trans (congrArg (_ + ·) ?_)
  exact (congrArg _ (eq_mvfderiv_subtypeVal_smul_one_Icc p.2 u.2)).trans (map_smul _ _ _)

/-- The preferred chart of `[a, b]` at `α` sends the unit tangent vector `1` at any point `x` to
the sign of the chart times the unit vector: `+1` for the translation chart and `-1` for the
reflection chart at the right end. -/
theorem mvfderiv_extChartAt_Icc_one (α x : Icc a b) :
    mvfderiv (𝓡∂ 1) (extChartAt (𝓡∂ 1) α) x 1 =
      (if (α : ℝ) < b then (1 : ℝ) else -1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hcoord (r : ℝ) : WithLp.toLp 2 (fun _ : Fin 1 ↦ r) = r • e := by
    ext i
    fin_cases i
    simp [e]
  -- The chart is an affine function of the real coordinate, by `extChartAt_Icc_apply`.
  have hchart : (extChartAt (𝓡∂ 1) α : Icc a b → EuclideanSpace ℝ (Fin 1)) =
      (fun r : ℝ ↦ if (α : ℝ) < b then (r - a) • e else (b - r) • e) ∘ Subtype.val := by
    funext y
    rw [extChartAt_Icc_apply]
    split_ifs <;> simp [hcoord]
  rw [hchart]
  apply HasDerivAt.mvfderiv_comp_subtypeVal_Icc_one
  split_ifs
  · simpa using ((hasDerivAt_id (x : ℝ)).sub_const a).smul_const e
  · simpa using ((hasDerivAt_id (x : ℝ)).const_sub b).smul_const e

open Fact.Manifold in
/-- The preferred chart of `[a, b]` at its bottom endpoint sends it to `0`. -/
theorem extChartAt_Icc_bot : extChartAt (𝓡∂ 1) (⊥ : Icc a b) ⊥ = 0 := by
  rw [extChartAt, Icc_chartedSpaceChartAt_of_le_top (by simpa using hab.out)]
  exact IccLeftChart_extend_bot

open Fact.Manifold in
/-- The preferred chart of `[a, b]` at its top endpoint sends it to `0`. -/
theorem extChartAt_Icc_top : extChartAt (𝓡∂ 1) (⊤ : Icc a b) ⊤ = 0 := by
  rw [extChartAt, Icc_chartedSpaceChartAt_of_top_le (by simp)]
  exact IccRightChart_extend_top

/-- The projection of the real line onto `[a, b]` is differentiable at every interior point. -/
theorem mdifferentiableAt_projIcc {t : ℝ} (ht : t ∈ Ioo a b) :
    MDifferentiableAt 𝓘(ℝ) (𝓡∂ 1) (projIcc a b hab.out.le) t :=
  ((contMDiffOn_projIcc (n := 1) t (Ioo_subset_Icc_self ht)).contMDiffAt
    (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero

/-- At an interior point, the projection of the real line onto `[a, b]` sends the unit vector of
`ℝ` to the unit vector `1` of the tangent space of the interval. -/
theorem mfderiv_projIcc_one {t : ℝ} (ht : t ∈ Ioo a b) :
    mfderiv 𝓘(ℝ) (𝓡∂ 1) (projIcc a b hab.out.le) t 1 = 1 := by
  rw [← mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  exact mfderivWithin_projIcc_one (Ioo_subset_Icc_self ht)

/-- At an interior time, the derivative of the map `(s, t) ↦ (γ s, t)` from the plane to the
product `M × [a, b]` is the product of the derivatives of `γ` and of the projection of the real
line onto the interval. -/
theorem hasMFDerivAt_prodMk_projIcc {γ : ℝ → M} {s t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ) I γ s)
    (ht : t ∈ Ioo a b) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓡∂ 1)) (fun p ↦ (γ p.1, projIcc a b hab.out.le p.2))
      (s, t) (((mfderiv 𝓘(ℝ) I γ s).comp (.fst ℝ ℝ ℝ)).prod
        ((mfderiv 𝓘(ℝ) (𝓡∂ 1) (projIcc a b hab.out.le) t).comp (.snd ℝ ℝ ℝ))) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact hγ.hasMFDerivAt.prodMap (p := (s, t)) (mdifferentiableAt_projIcc ht).hasMFDerivAt

end TauCeti

namespace unitInterval

/-- The derivative of the rescaling `s ↦ s t` of `[0, 1]` sends the unit tangent vector to `t`
times the unit tangent vector. -/
theorem mfderiv_mul_const_one (s t : unitInterval) :
    mfderiv (𝓡∂ 1) (𝓡∂ 1) (fun s' : unitInterval ↦ s' * t) s 1 =
      (t : ℝ) • (1 : TangentSpace (𝓡∂ 1) (s * t)) := by
  -- Compare both sides after the injective derivative of the inclusion `[0, 1] → ℝ`.
  obtain ⟨e, he⟩ := TauCeti.isInvertible_mfderiv_subtypeVal_Icc (s * t)
  refine e.injective ?_
  have hmul : ContMDiff (𝓡∂ 1) (𝓡∂ 1) 1 fun s' : unitInterval ↦ s' * t := contMDiff_mul_right
  have hcomp : (Subtype.val : unitInterval → ℝ) ∘ (fun s' : unitInterval ↦ s' * t) =
      (fun r : ℝ ↦ r * t) ∘ Subtype.val :=
    funext fun _ ↦ Set.Icc.coe_mul _ _
  have hval : MDifferentiable (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) :=
    contMDiff_subtypeVal_Icc.mdifferentiable one_ne_zero
  rw [← e.coe_coe, map_smul, he,
    ← mfderiv_comp_apply (hg := hval _) (hf := hmul.mdifferentiableAt one_ne_zero), hcomp,
    mfderiv_subtypeVal_Icc_one]
  exact ((hasDerivAt_mul_const (t : ℝ)).mvfderiv_comp_subtypeVal_Icc_one).trans (mul_one _).symm

end unitInterval
