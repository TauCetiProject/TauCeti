/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Geometry.Manifold.ContMDiff.LineMap
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Smooth contractions of star-convex chart domains

An open subset `U` of an extended chart source `(extChartAt I x).source` in a `C^n` manifold
modelled on a real model with corners `I` whose image under `extChartAt I x` is star-convex with
respect to `extChartAt I x c` admits a global `C^n` contraction `F : ℝ × U → U` with
`F (0, z) = z` and `F (1, z) = c`
(`TauCeti.exists_contMDiff_contraction_of_starConvex_image_extChartAt`).

The contraction is defined on all of `ℝ × U` by reparametrizing straight-line interpolation in
chart coordinates via `Real.smoothTransition`, so that the time parameter remains in `[0, 1]` and
the chart coordinates stay inside the star-convex image of `U`.

Without the reparametrization, straight-line interpolation in the preferred chart at a point `x₀` is
the map `(t, x) ↦ chartContract I x₀ t x` (`TauCeti.chartContract`), defined for all `t : ℝ` and
`x : M`. It is the identity near `x₀` for `t = 0`, is constant with value `x₀` for `t = 1`, fixes
`x₀`, and is `C^n` near the points `(t, x₀)` when the model is boundaryless.

## Main definitions

* `TauCeti.chartContract`: the contraction to `x₀` in the preferred chart at `x₀`.

## Main results

* `TauCeti.exists_contMDiff_contraction_of_starConvex_image_extChartAt`: an open subset of an
  extended chart source with star-convex chart image admits a `C^n` contraction.
* `TauCeti.exists_contMDiff_contraction_of_starConvex`: an open subset of the model space `H`
  with star-convex image under `I` admits a smooth contraction to `I.symm c` (vacuously when
  empty).
* `TauCeti.eventually_contMDiffAt_chartContract`: the contraction in the preferred chart at `x₀` is
  jointly `C^n` near every point `(t, x₀)`.
-/

public section

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞}

/-- **Smooth contraction of an open chart domain with star-convex chart image.** Let `U` be an open
subset of `M` contained in `(extChartAt I x).source` whose image under `extChartAt I x` is
star-convex with respect to `extChartAt I x c` for `c : U`. Reparametrizing straight-line
interpolation towards `extChartAt I x c` in chart coordinates by `Real.smoothTransition` produces a
`C^n` map `F : ℝ × U → U` with `F (0, z) = z` and `F (1, z) = c`. -/
theorem exists_contMDiff_contraction_of_starConvex_image_extChartAt [IsManifold I n M]
    {x : M} {U : TopologicalSpace.Opens M} (hU : (U : Set M) ⊆ (extChartAt I x).source) (c : U)
    (hc : StarConvex ℝ (extChartAt I x c) (extChartAt I x '' (U : Set M))) :
    ∃ F : ℝ × U → U, ContMDiff (𝓘(ℝ).prod I) I n F ∧
      (∀ z, F (0, z) = z) ∧ (∀ z, F (1, z) = c) := by
  let φ : U → E := fun y ↦ extChartAt I x y.val
  have hφ : ContMDiff I 𝓘(ℝ, E) n φ :=
    (contMDiffOn_extChartAt (I := I) (x := x) (n := n)).comp_contMDiff contMDiff_subtypeVal
      fun y ↦ (extChartAt_source I x) ▸ hU y.property
  let G : ℝ × U → E := fun p ↦ φ c + (1 - Real.smoothTransition p.1) • (φ p.2 - φ c)
  have hG_im (p : ℝ × U) : G p ∈ extChartAt I x '' (U : Set M) :=
    hc.add_smul_sub_mem ⟨p.2.val, p.2.property, rfl⟩
      (by linarith [Real.smoothTransition.le_one p.1])
      (by linarith [Real.smoothTransition.nonneg p.1])
  have hG_tgt (p : ℝ × U) : G p ∈ (extChartAt I x).target := by
    obtain ⟨w, hwU, hw⟩ := hG_im p
    exact hw ▸ (extChartAt I x).map_source (hU hwU)
  have hF_U (p : ℝ × U) : (extChartAt I x).symm (G p) ∈ U := by
    obtain ⟨w, hwU, hw⟩ := hG_im p
    have heq : (extChartAt I x).symm (G p) = w := by
      rw [← hw]
      exact (extChartAt I x).left_inv (hU hwU)
    exact heq ▸ hwU
  have hlin : ContDiff ℝ n (fun q : ℝ × E ↦ φ c + (1 - Real.smoothTransition q.1) • (q.2 - φ c)) :=
    contDiff_const.add ((contDiff_const.sub
      (Real.smoothTransition.contDiff.comp contDiff_fst)).smul (contDiff_snd.sub contDiff_const))
  have hG : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, E) n G :=
    hlin.comp_contMDiff (contMDiff_fst.prodMk_space (hφ.comp contMDiff_snd))
  refine ⟨fun p ↦ ⟨(extChartAt I x).symm (G p), hF_U p⟩, ?_, ?_, ?_⟩
  · rw [← ContMDiff.subtypeVal_comp_iff]
    exact (contMDiffOn_extChartAt_symm (I := I) (n := n) x).comp_contMDiff hG hG_tgt
  · intro z
    refine Subtype.ext ?_
    dsimp only [G, φ]
    rw [Real.smoothTransition.zero, sub_zero, one_smul, add_sub_cancel]
    exact (extChartAt I x).left_inv (hU z.property)
  · intro z
    refine Subtype.ext ?_
    dsimp only [G, φ]
    rw [Real.smoothTransition.one, sub_self, zero_smul, add_zero]
    exact (extChartAt I x).left_inv (hU c.property)

/-- **The straight-line contraction of an open set with star-convex image in the model.** Let `U`
be an open set of the model space `H` of a model with corners `I` whose image `I '' U` is
star-convex about `c`. When `U` is nonempty, `(t, x) ↦ I.symm (c + (1 - ψ t) • (I x - c))`, with
`ψ` the smooth transition function from `0` to `1`, is a smooth map `ℝ × U → U` joining the
identity to the constant map with value `I.symm c ∈ U`. This is the case `M = H` of
`exists_contMDiff_contraction_of_starConvex_image_extChartAt`, where the extended chart is `I`;
when `U` is empty, the universal conditions over `U` hold vacuously. -/
theorem exists_contMDiff_contraction_of_starConvex {U : TopologicalSpace.Opens H} {c : E}
    (hU : StarConvex ℝ c (I '' U)) :
    ∃ F : ℝ × U → U, ContMDiff (𝓘(ℝ).prod I) I ∞ F ∧ (∀ x, F (0, x) = x) ∧
      ∀ x, (F (1, x) : H) = I.symm c := by
  rcases (U : Set H).eq_empty_or_nonempty with hempty | hne
  · have : IsEmpty U := ⟨fun x ↦ Set.eq_empty_iff_forall_notMem.1 hempty x x.property⟩
    exact ⟨fun p ↦ isEmptyElim p.2, fun p ↦ isEmptyElim p.2, isEmptyElim, isEmptyElim⟩
  obtain ⟨y₀, hy₀, rfl⟩ := hU.mem (hne.image I)
  obtain ⟨F, hF, h₀, h₁⟩ := exists_contMDiff_contraction_of_starConvex_image_extChartAt
    (I := I) (M := H) (n := ⊤) (x := y₀) (by simp) ⟨y₀, hy₀⟩
    (by simpa [extChartAt_self_eq] using hU)
  exact ⟨F, hF, h₀, fun x ↦ by rw [h₁, I.left_inv]⟩

/-! ### Contracting to a point in its preferred chart -/

variable (I) in
/-- The contraction to `x₀` in the preferred chart at `x₀`: the point which divides the segment from
`x` to `x₀`, read in that chart, in the ratio `t`. -/
def chartContract (x₀ : M) (t : ℝ) (x : M) : M :=
  (extChartAt I x₀).symm (AffineMap.lineMap (extChartAt I x₀ x) (extChartAt I x₀ x₀) t)

variable {x₀ x : M}

/-- The contraction in terms of the extended chart at `x₀`. -/
theorem chartContract_apply (t : ℝ) : chartContract I x₀ t x =
    (extChartAt I x₀).symm (AffineMap.lineMap (extChartAt I x₀ x) (extChartAt I x₀ x₀) t) :=
  (rfl)

/-- In the ratio `0`, the contraction fixes the points of the chart domain. -/
@[simp]
theorem chartContract_zero (hx : x ∈ (chartAt H x₀).source) : chartContract I x₀ 0 x = x := by
  rw [chartContract, AffineMap.lineMap_apply_zero,
    (extChartAt I x₀).left_inv (by rwa [extChartAt_source])]

/-- In the ratio `1`, the contraction is constant with value `x₀`. -/
@[simp]
theorem chartContract_one : chartContract I x₀ 1 x = x₀ := by
  rw [chartContract, AffineMap.lineMap_apply_one, extChartAt_to_inv]

/-- The contraction to `x₀` fixes `x₀`. -/
@[simp]
theorem chartContract_self (t : ℝ) : chartContract I x₀ t x₀ = x₀ := by
  rw [chartContract, AffineMap.lineMap_same_apply, extChartAt_to_inv]

/-- The contraction to `x₀` is jointly `C^n` in the ratio and the point near every `(t, x₀)`. -/
theorem eventually_contMDiffAt_chartContract {n : ℕ∞ω} [I.Boundaryless] [IsManifold I n M]
    (t : ℝ) : ∀ᶠ q : ℝ × M in 𝓝 (t, x₀),
      ContMDiffAt (𝓘(ℝ).prod I) I n (fun q : ℝ × M ↦ chartContract I x₀ q.1 q.2) q := by
  set φ := extChartAt I x₀
  have hs : ∀ᶠ q : ℝ × M in 𝓝 (t, x₀), q.2 ∈ φ.source :=
    continuousAt_snd.eventually (extChartAt_source_mem_nhds x₀)
  have hsm {q : ℝ × M} (hq : q.2 ∈ φ.source) : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, E) n
      (fun q : ℝ × M ↦ AffineMap.lineMap (φ q.2) (φ x₀) q.1) q :=
    ((contMDiffAt_extChartAt' (by simpa [φ] using hq)).comp q contMDiffAt_snd).lineMap
      contMDiffAt_const contMDiffAt_fst
  have ht : ∀ᶠ q : ℝ × M in 𝓝 (t, x₀), AffineMap.lineMap (φ q.2) (φ x₀) q.1 ∈ φ.target := by
    refine (hsm (q := (t, x₀)) (mem_extChartAt_source x₀)).continuousAt.eventually ?_
    simp only [AffineMap.lineMap_same_apply]
    exact extChartAt_target_mem_nhds x₀
  filter_upwards [hs, ht] with q hq hq'
  exact ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
    ((isOpen_extChartAt_target x₀).mem_nhds hq')).comp q (hsm hq)

end TauCeti
