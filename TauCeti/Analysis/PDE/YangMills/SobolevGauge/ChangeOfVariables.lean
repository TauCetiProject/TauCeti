/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Basic
import TauCeti.Analysis.Normed.Operator.FiniteDimensional
import TauCeti.Analysis.Sobolev.GraphStep.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.Haar.Submersion

/-!
# Changes of variables in the class `G^{k,p}_loc`

Let `G` be a closed subgroup of `U(n)`. A map `Φ` of class `Cᵏ` and `C¹` with invertible derivative
which maps the open set `Ω'` into the open set `Ω` pulls the class `G^{k,p}_loc(Ω)`
(`ClosedSubgroup.MemWkpLoc`) back to `G^{k,p}_loc(Ω')`, for every order `k` and exponent `p`. The
map `Φ` need not be injective, and its derivative need not be bounded.

In particular the class is preserved by invertible affine maps, such as translations and dilations.
These are the symmetries of the gauge transformations that go with the scaling `A ↦ c A(c ·)` of
connections. The nonlinear changes of variables are used to extend gauge transformations to larger
open sets.

## Main results

* `ClosedSubgroup.MemWkpLoc.comp_contDiffOn_diffeo`: maps with invertible derivative.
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

/-- **Changes of variables in `G^{k,p}_loc`.** Let `Φ` be `C¹` and `Cᵏ` on `Ω'`, with invertible
derivative there, and map `Ω'` into `Ω`. If `O ∈ G^{k,p}_loc(Ω)` then `O ∘ Φ ∈ G^{k,p}_loc(Ω')`. The
map `Φ` need not be injective. For `k ≥ 1` the first regularity hypothesis follows from the
second. -/
theorem MemWkpLoc.comp_contDiffOn_diffeo (h : G.MemWkpLoc k p Ω O μ) {Φ : E → E}
    (hΦ₁ : ContDiffOn ℝ 1 Φ Ω') (hΦ : ContDiffOn ℝ k Φ Ω')
    (hdet : ∀ x ∈ Ω', (fderiv ℝ Φ x).det ≠ 0) (hΩ : MapsTo Φ Ω' Ω) :
    G.MemWkpLoc k p Ω' (fun x => O (Φ x)) μ := by
  refine memWkpLoc_iff.2 ⟨fun W hW hWΩ => ?_, ?_⟩
  · -- `O` is Sobolev on an open `V` with compact closure in `Ω` that contains `Φ (closure W)`.
    obtain ⟨V, hV, hWV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure
      (hW.image_of_continuousOn (hΦ₁.continuousOn.mono hWΩ)) Ω.isOpen
      (hΩ.mono_left hWΩ).image_subset
    exact (h.memWkp (W := ⟨V, hV⟩) hVc hVΩ).comp_contDiffOn_diffeo hΦ₁ hΦ Ω'.isOpen hW hWΩ
      (fun x hx => hdet x (hWΩ hx)) (mapsTo_iff_image_subset.2 hWV)
  · exact (TauCeti.quasiMeasurePreserving_restrict_of_surjective_fderiv μ μ
      (fun x hx => hΦ₁.contDiffAt (Ω'.isOpen.mem_nhds hx))
      (fun x hx => (ContinuousLinearMap.isInvertible_iff_det_ne_zero.2 (hdet x hx)).surjective)
      hΩ).ae h.ae_mem

/-- **Affine changes of variables in `G^{k,p}_loc`.** For `A : E ≃L[ℝ] E` and `b : E` with
`x ↦ A x + b` mapping `Ω'` into `Ω`, if `O ∈ G^{k,p}_loc(Ω)` then `x ↦ O (A x + b)` lies in
`G^{k,p}_loc(Ω')`. -/
theorem MemWkpLoc.comp_continuousLinearEquiv_add (h : G.MemWkpLoc k p Ω O μ) (A : E ≃L[ℝ] E)
    (b : E) (hΩ : MapsTo (fun x => A x + b) Ω' Ω) :
    G.MemWkpLoc k p Ω' (fun x => O (A x + b)) μ :=
  h.comp_contDiffOn_diffeo (A.contDiff.add contDiff_const).contDiffOn
    (A.contDiff.add contDiff_const).contDiffOn
    (fun x _ => by rw [fderiv_add_const, A.fderiv]; exact A.toLinearEquiv.isUnit_det'.ne_zero) hΩ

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
