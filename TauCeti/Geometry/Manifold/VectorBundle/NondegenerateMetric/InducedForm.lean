/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.ConstantRank

/-!
# The form induced by a nondegenerate metric along a map

Let `g` be a nondegenerate metric of any signature on `M` and let `F : S → M` be a map from a
manifold `S`. The induced form `F^* g` on `T_y S` is `(v, w) ↦ g(dF v, dF w)`. It is symmetric. For
an indefinite metric it may be degenerate even where `dF` is injective, for instance along a null
hypersurface, so it is a bilinear form at each point and not a nondegenerate metric on `S`. Where
its radical has constant dimension, the radicals form a distribution on `S`.

## Main definitions

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.inducedForm`: the form `F^* g` on the tangent
  spaces of the source.

## Main results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.isSymm_inducedForm`: it is symmetric.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.mem_ker_inducedForm_iff`: its radical consists of
  the tangent vectors whose image is orthogonal to the tangent image.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.isContMDiffDistribution_ker_inducedForm`: radicals
  of constant dimension form a `C^n` distribution, for a `C^(n+1)` map and a `C^n` metric.
-/

public section

noncomputable section

open Module
open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H' S] {k : ℕ∞ω}
  (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) (F : S → M) (y : S)

variable (J) in
/-- The **induced form** `(v, w) ↦ g(dF v, dF w)` of a map `F : S → M` on the tangent space of `S`
at `y`. It may be degenerate. -/
def inducedForm : LinearMap.BilinForm ℝ (TangentSpace J y) :=
  (g (F y)).toBilinForm.comp (mfderiv J I F y).toLinearMap (mfderiv J I F y).toLinearMap

@[simp]
theorem inducedForm_apply (v w : TangentSpace J y) :
    g.inducedForm J F y v w = g (F y) (mfderiv J I F y v) (mfderiv J I F y w) := (rfl)

/-- The induced form is symmetric. -/
theorem isSymm_inducedForm : (g.inducedForm J F y).IsSymm :=
  ⟨fun v w ↦ by simp [g.apply_comm (F y) (mfderiv J I F y v)]⟩

variable {F y} in
/-- A tangent vector lies in the radical of the induced form exactly when its image is orthogonal
to the tangent image. -/
theorem mem_ker_inducedForm_iff {v : TangentSpace J y} :
    v ∈ LinearMap.ker (g.inducedForm J F y) ↔
      ∀ w : TangentSpace J y, g (F y) (mfderiv J I F y v) (mfderiv J I F y w) = 0 := by
  simp [LinearMap.ext_iff]

variable {F} in
/-- **Radicals of constant dimension form a distribution.** Let `F : S → M` be `C^(n+1)` and let the
metric be of class `C^k` with `n ≤ k`. If the radicals of the induced forms all have dimension `r`,
then they form a `C^n` distribution of rank `r` on `S`. -/
theorem isContMDiffDistribution_ker_inducedForm [FiniteDimensional ℝ E'] {n : ℕ∞ω}
    [IsManifold J (n + 1) S] (hF : ContMDiff J I (n + 1) F) (hn : n ≤ k) {r : ℕ}
    (hr : ∀ y, finrank ℝ (LinearMap.ker (g.inducedForm J F y)) = r) :
    letI : IsManifold J 1 S := .of_le (n := n + 1) le_add_self
    IsContMDiffDistribution J n r fun y ↦ LinearMap.ker (g.inducedForm J F y) := by
  have : IsManifold J 1 S := .of_le (n := n + 1) le_add_self
  have := TangentBundle.contMDiffVectorBundle (n := n) (I := J) (M := S)
  -- The induced form as a bundle map from the tangent bundle to its dual.
  let φ (y : S) : TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ :=
    (ContinuousLinearMap.precomp ℝ (mfderiv J I F y)).comp ((g (F y)).comp (mfderiv J I F y))
  have hker (y : S) : (φ y).ker = LinearMap.ker (g.inducedForm J F y) := by
    ext v
    rw [mem_ker_inducedForm_iff]
    simp [φ, ContinuousLinearMap.ext_iff]
  have hsum (y : S) : finrank ℝ (φ y).range + r = finrank ℝ E' := by
    have : FiniteDimensional ℝ (TangentSpace J y) := inferInstanceAs (FiniteDimensional ℝ E')
    rw [← hr y, ← hker y]
    exact LinearMap.finrank_range_add_finrank_ker _
  have hframes := hasLocalContMDiffSubbundleFrames_ker (n := n) (r := finrank ℝ E' - r) (φ := φ)
    (fun y ↦ Bundle.contMDiffAt_bilinearForm_pullback ((g.contMDiff.of_le hn) (F y)) (hF y))
    fun y ↦ by have := hsum y; omega
  refine isContMDiffDistribution_iff.mpr fun y ↦ ?_
  have hy := hasLocalContMDiffSubbundleFrames_iff.mp hframes y
  rw [show finrank ℝ E' - (finrank ℝ E' - r) = r by have := hsum y; omega] at hy
  obtain ⟨U, hU, hyU, X, hX, hXn⟩ := hy
  exact ⟨U, hU, hyU, X, hXn, fun hz ↦ hX.linearIndependent hz,
    fun {z} hz ↦ (hX.span_eq hz).trans (hker z)⟩

end TauCeti.Manifold.ContMDiffNondegenerateMetric
