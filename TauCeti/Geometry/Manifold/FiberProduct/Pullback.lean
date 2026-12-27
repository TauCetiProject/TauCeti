/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberProduct.Submersion

/-!
# The pullback of a submersion

Let `X`, `Y` and `N` be finite-dimensional real `C^n` manifolds without boundary, `1 ≤ n`. A `C^n`
submersion `g : Y → N` is transverse to every `C^n` map `f : X → N`, so the fibre product `X ×_N Y =
{(x, y) | f x = g y}` is a `C^n` manifold of dimension `dim X + dim Y - dim N`
(`Manifold.IsSubmersion.pullbackChartedSpace`), embedded in `X × Y`, and its projection to `X` is a
submersion, the pullback of `g` along `f`. For `m ≤ n`, a map into it is `C^m` exactly when its two
components are (`Manifold.IsSubmersion.contMDiff_pullback_iff`). These are the specialisations of
the transverse fibre product `TauCeti.transverseFiberProductChartedSpace` in which the
transversality hypothesis is supplied by the submersion.

## Main definitions

* `Manifold.IsSubmersion.pullbackChartedSpace`: the atlas on the pullback of a submersion.

## Main results

* `Manifold.IsSubmersion.isSubmersion_fst_pullback`: the pullback of a submersion is a submersion.
* `Manifold.IsSubmersion.contMDiff_pullback_iff`: the universal property of the pullback.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer (2013), Theorem 6.30.
-/

public section

open Module
open scoped Manifold ContDiff

namespace Manifold.IsSubmersion

variable {EX HX X EY HY Y EN HN N : Type*}
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [IX.Boundaryless]
  [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} [IY.Boundaryless]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  [TopologicalSpace X] [ChartedSpace HX X] [TopologicalSpace Y] [ChartedSpace HY Y]
  [TopologicalSpace N] [ChartedSpace HN N]
  {n : ℕ∞ω} [IsManifold IX n X] [IsManifold IY n Y] [IsManifold IN n N] {f : X → N} {g : Y → N}
  (hn : 1 ≤ n) (hg : IsSubmersion IY IN n g) (hf : ContMDiff IX IN n f)

/-- The `C^n` manifold atlas on the fibre product `X ×_N Y` of a `C^n` map `f : X → N` and a
submersion `g : Y → N`. It is not a global instance. -/
@[instance_reducible]
noncomputable def pullbackChartedSpace :
    ChartedSpace (Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ EN) → ℝ)
      {z : X × Y // f z.1 = g z.2} :=
  TauCeti.transverseFiberProductChartedSpace hn hf hg.contMDiff
    (fun z _ ↦ TauCeti.transverse_of_isSubmersion_right hn hg z)

/-- The atlas on the pullback of a submersion is the transverse fibre-product atlas. -/
theorem pullbackChartedSpace_eq :
    hg.pullbackChartedSpace hn hf = TauCeti.transverseFiberProductChartedSpace hn hf hg.contMDiff
      (fun z _ ↦ TauCeti.transverse_of_isSubmersion_right hn hg z) :=
  (rfl)

/-- The pullback of a submersion is a `C^n` manifold of dimension `dim X + dim Y - dim N`. -/
theorem isManifold_pullback :
    letI := hg.pullbackChartedSpace hn hf
    IsManifold 𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ EN) → ℝ) n
      {z : X × Y // f z.1 = g z.2} :=
  TauCeti.isManifold_transverseFiberProduct hn hf hg.contMDiff
    (fun z _ ↦ TauCeti.transverse_of_isSubmersion_right hn hg z)

/-- The inclusion of the pullback of a submersion into `X × Y` is a `C^n` embedding. -/
theorem isSmoothEmbedding_coe_pullback :
    letI := hg.pullbackChartedSpace hn hf
    IsSmoothEmbedding 𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ EN) → ℝ) (IX.prod IY) n
      (Subtype.val : {z : X × Y // f z.1 = g z.2} → X × Y) :=
  TauCeti.isSmoothEmbedding_coe_transverseFiberProduct hn hf hg.contMDiff
    (fun z _ ↦ TauCeti.transverse_of_isSubmersion_right hn hg z)

/-- **The pullback of a submersion is a submersion**: the projection `X ×_N Y → X`. -/
theorem isSubmersion_fst_pullback :
    letI := hg.pullbackChartedSpace hn hf
    IsSubmersion 𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ EN) → ℝ) IX n
      (fun z : {z : X × Y // f z.1 = g z.2} ↦ z.val.1) :=
  TauCeti.isSubmersion_fst_transverseFiberProduct hn hf hg.contMDiff
    (fun z _ ↦ TauCeti.transverse_of_isSubmersion_right hn hg z) hg

/-- **The universal property of the pullback of a submersion.** A map into `X ×_N Y` is `C^m`, for
`m ≤ n`, exactly when its two components are. -/
theorem contMDiff_pullback_iff {EW HW W : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW]
    [TopologicalSpace HW] {IW : ModelWithCorners ℝ EW HW} [TopologicalSpace W] [ChartedSpace HW W]
    {m : ℕ∞ω} (hm : m ≤ n) {h : W → {z : X × Y // f z.1 = g z.2}} :
    letI := hg.pullbackChartedSpace hn hf
    ContMDiff IW 𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ EN) → ℝ) m h ↔
      ContMDiff IW IX m (fun w ↦ (h w).val.1) ∧ ContMDiff IW IY m (fun w ↦ (h w).val.2) := by
  let := hg.pullbackChartedSpace hn hf
  have := hg.isManifold_pullback hn hf
  rw [((hg.isSmoothEmbedding_coe_pullback hn hf).of_le hm).contMDiff_iff_comp, contMDiff_prod_iff]
  rfl

end Manifold.IsSubmersion
