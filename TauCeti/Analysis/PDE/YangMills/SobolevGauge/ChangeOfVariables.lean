/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Basic
import TauCeti.Analysis.Sobolev.GraphStep.ChangeOfVariables

/-!
# Affine changes of variables in the class `G^{k,p}_loc`

Let `G` be a closed subgroup of `U(n)`. An invertible affine map of `E` which maps the open set `Ω'`
into the open set `Ω` pulls the class `G^{k,p}_loc(Ω)` (`ClosedSubgroup.MemWkpLoc`) back to
`G^{k,p}_loc(Ω')`, for every order `k` and exponent `p`. In particular the class is preserved by
translations and dilations. These are the symmetries of the gauge transformations that go with the
scaling `A ↦ c A(c ·)` of connections.

## Main results

* `ClosedSubgroup.MemWkpLoc.comp_continuousLinearEquiv_add`: invertible affine maps.
* `ClosedSubgroup.MemWkpLoc.comp_smul_add`: the maps `x ↦ c x + b` with `c ≠ 0`, with the special
  cases `ClosedSubgroup.MemWkpLoc.comp_add_right` and `ClosedSubgroup.MemWkpLoc.comp_smul`.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Matrix.Norms.Frobenius

namespace ClosedSubgroup

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)} {k : ℕ} {p : ℝ≥0∞} {Ω Ω' : Opens E}
  {O : E → Matrix n n 𝕜} {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Affine changes of variables in `G^{k,p}_loc`.** For `A : E ≃L[ℝ] E` and `b : E` with
`x ↦ A x + b` mapping `Ω'` into `Ω`, if `O ∈ G^{k,p}_loc(Ω)` then `x ↦ O (A x + b)` lies in
`G^{k,p}_loc(Ω')`. -/
theorem MemWkpLoc.comp_continuousLinearEquiv_add (h : G.MemWkpLoc k p Ω O μ) (A : E ≃L[ℝ] E)
    (b : E) (hΩ : MapsTo (fun x => A x + b) Ω' Ω) :
    G.MemWkpLoc k p Ω' (fun x => O (A x + b)) μ := by
  let φ : E ≃ₜ E := A.toHomeomorph.trans (Homeomorph.addRight b)
  have hφ : ⇑φ = fun x => A x + b := rfl
  refine memWkpLoc_iff.2 ⟨fun W hW hWΩ => ?_, ?_⟩
  · -- `O` is Sobolev on the image of `W`, which is open with compact closure in `Ω`.
    let V : Opens E := ⟨φ '' W, φ.isOpenMap _ W.isOpen⟩
    have hV : closure (V : Set E) = φ '' closure W := (φ.image_closure W).symm
    refine (h.memWkp (W := V) (hV ▸ hW.image φ.continuous) ?_).comp_continuousLinearEquiv_add A b
      (mapsTo_image φ W)
    rw [hV, hφ]
    exact (hΩ.mono_left hWΩ).image_subset
  · have hA : QuasiMeasurePreserving A μ μ :=
      Measure.ContinuousLinearMap.quasiMeasurePreserving μ (A : E →L[ℝ] E)
        A.toLinearEquiv.isUnit_det'.ne_zero
    exact (((quasiMeasurePreserving_add_right μ b).comp hA).restrict hΩ).ae h.ae_mem

/-- **The maps `x ↦ c x + b` act on `G^{k,p}_loc`.** If `O ∈ G^{k,p}_loc(Ω)` and `c ≠ 0`, then
`x ↦ O (c x + b)` lies in `G^{k,p}_loc` on every open set mapped into `Ω` by `x ↦ c x + b`. -/
theorem MemWkpLoc.comp_smul_add (h : G.MemWkpLoc k p Ω O μ) {c : ℝ} (hc : c ≠ 0) (b : E)
    (hΩ : MapsTo (fun x => c • x + b) Ω' Ω) : G.MemWkpLoc k p Ω' (fun x => O (c • x + b)) μ := by
  simpa [Units.smul_def] using
    h.comp_continuousLinearEquiv_add (.smulLeft (Units.mk0 c hc)) b (by simpa [Units.smul_def])

/-- **Translations in `G^{k,p}_loc`.** If `O ∈ G^{k,p}_loc(Ω)`, then `x ↦ O (x + b)` lies in
`G^{k,p}_loc` on every open set mapped into `Ω` by `x ↦ x + b`. -/
theorem MemWkpLoc.comp_add_right (h : G.MemWkpLoc k p Ω O μ) {b : E}
    (hΩ : MapsTo (· + b) (Ω' : Set E) Ω) : G.MemWkpLoc k p Ω' (fun x => O (x + b)) μ := by
  simpa using h.comp_smul_add one_ne_zero b (by simpa)

/-- **Dilations in `G^{k,p}_loc`.** If `O ∈ G^{k,p}_loc(Ω)` and `c ≠ 0`, then `x ↦ O (c x)` lies in
`G^{k,p}_loc` on every open set mapped into `Ω` by `x ↦ c x`. -/
theorem MemWkpLoc.comp_smul (h : G.MemWkpLoc k p Ω O μ) {c : ℝ} (hc : c ≠ 0)
    (hΩ : MapsTo (c • ·) (Ω' : Set E) Ω) : G.MemWkpLoc k p Ω' (fun x => O (c • x)) μ := by
  simpa using h.comp_smul_add hc 0 (by simpa)

end ClosedSubgroup
