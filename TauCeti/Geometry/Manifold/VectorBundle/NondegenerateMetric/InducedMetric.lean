/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.InducedForm
import TauCeti.Geometry.Manifold.Distribution.ConstantRank
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.Algebra.Module.BilinearForm.Pullback
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# The metric induced along a map with nondegenerate induced forms

Let `f : M → N` be a map into a manifold with a nondegenerate metric `g`, of any signature. This
file gives the induced form `(v, w) ↦ g (df_x v, df_x w)` of
`TauCeti.Manifold.ContMDiffNondegenerateMetric.inducedForm` as a continuous bilinear form on
`T_x M`, with its regularity in `x`. The form is *strong* if it is invertible as a map into the
continuous dual. When the model space of `M` has finite dimension, strong means nondegenerate.

If `f` has class `C^m` and `g` has class `C^k`, and the induced form is nondegenerate at every
point, the induced forms are a nondegenerate metric on `M` of class `C^n` for all `n ≤ k` with
`n + 1 ≤ m`.
In particular `m` is at least `1`. If instead the radicals of the induced forms have constant
dimension, they form a distribution on `M`.

## Main definitions

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `inducedFormL`: the induced bilinear form `inducedForm` on `T_x M`, as a continuous form.
* `inducedMetric`: the metric induced by a map whose induced forms are nondegenerate.

## Main results

* `isInvertible_inducedFormL_iff`: if the model space of `M` has finite dimension, strong means
  nondegenerate.
* `isInvertible_inducedFormL_of_nondegenerate`: if the model space of `N` has finite dimension, a
  nondegenerate induced form is strong.
* `injective_mfderiv_of_isInvertible_inducedFormL`: where the induced form is strong, the
  differential is injective.
* `contMDiffAt_inducedFormL`: regularity of the induced form.
* `eventually_isInvertible_inducedFormL`: a form which is strong at a point is strong near it.
* `isContMDiffDistribution_ker_inducedForm`: radicals of constant dimension form a `C^n`
  distribution, for a `C^(n+1)` map and a `C^n` metric.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 4 (semi-Riemannian submanifolds).
-/

public section

noncomputable section

open Bundle Filter Module
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {k : ℕ∞ω} (g : ContMDiffNondegenerateMetric (I := J) (M := N) k) (f : M → N)

/-- The bilinear form `(v, w) ↦ g (df_x v, df_x w)` on `T_x M` induced by a map `f : M → N` from a
nondegenerate metric `g` on `N`, as a continuous bilinear form. It is `inducedForm` with its
continuity, and it may be degenerate. -/
def inducedFormL (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp ((g (f x)).comp (mfderiv I J f x))

theorem inducedFormL_def (x : M) :
    g.inducedFormL I f x =
      (ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp
        ((g (f x)).comp (mfderiv I J f x)) := (rfl)

@[simp]
theorem inducedFormL_apply (x : M) (v w : TangentSpace I x) :
    g.inducedFormL I f x v w = g (f x) (mfderiv I J f x v) (mfderiv I J f x w) := (rfl)

/-- Forgetting continuity gives `inducedForm`. -/
@[simp]
theorem toBilinForm_inducedFormL (x : M) :
    (g.inducedFormL I f x).toBilinForm = g.inducedForm I f x := by
  ext v w
  simp

variable {I g f} {x : M}

/-- If the model space of the source has finite dimension, the induced form is strong exactly when
it is nondegenerate. -/
theorem isInvertible_inducedFormL_iff [FiniteDimensional ℝ E] :
    (g.inducedFormL I f x).IsInvertible ↔ (g.inducedForm I f x).Nondegenerate := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  rw [ContinuousLinearMap.isInvertible_iff_nondegenerate_toBilinForm, toBilinForm_inducedFormL]

/-- If the ambient model space has finite dimension, a nondegenerate induced form is strong. The
model space of the source then has finite dimension as well, since the differential is injective. -/
theorem isInvertible_inducedFormL_of_nondegenerate [FiniteDimensional ℝ F]
    (h : (g.inducedForm I f x).Nondegenerate) : (g.inducedFormL I f x).IsInvertible :=
  have : FiniteDimensional ℝ E :=
    finiteDimensional_of_injective_mfderiv (injective_mfderiv_of_nondegenerate_inducedForm h)
  isInvertible_inducedFormL_iff.2 h

/-- If the ambient model space has finite dimension, an induced form which is the value at `x` of a
nondegenerate metric on the source is strong. -/
theorem isInvertible_inducedFormL_of_apply_eq [FiniteDimensional ℝ F] [IsManifold I ∞ M] {l : ℕ∞ω}
    {gM : ContMDiffNondegenerateMetric (I := I) (M := M) l} (h : gM x = g.inducedFormL I f x) :
    (g.inducedFormL I f x).IsInvertible :=
  isInvertible_inducedFormL_of_nondegenerate <| by
    rw [← toBilinForm_inducedFormL, ← h]
    exact gM.nondegenerate x

/-- A map with strong induced form at `x` has injective differential there. -/
theorem injective_mfderiv_of_isInvertible_inducedFormL (hx : (g.inducedFormL I f x).IsInvertible) :
    Function.Injective (mfderiv I J f x) :=
  ContinuousLinearMap.injective_of_isInvertible_pullback (inducedFormL_def I g f x ▸ hx)

section Regularity

variable [IsManifold I 1 M] {m n : ℕ∞ω}

/-- The forms induced by a `C^m` map from a metric of class `C^k` are of class `C^n` for `n ≤ k` and
`n + 1 ≤ m`. -/
theorem contMDiffAt_inducedFormL (hf : ContMDiffAt I J m f x) (hnk : n ≤ k) (hnm : n + 1 ≤ m) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        y (g.inducedFormL I f y)) x := by
  simpa only [inducedFormL_def] using
    Bundle.contMDiffAt_bilinearForm_pullback ((g.contMDiff.of_le hnk) (f x)) (hf.of_le hnm)

omit [IsManifold I 1 M] in
/-- A strong induced form makes the model space of the source complete, since it identifies that
space with its dual. -/
theorem completeSpace_of_isInvertible_inducedFormL (hx : (g.inducedFormL I f x).IsInvertible) :
    CompleteSpace E :=
  -- The tangent space at `x` is the model space `E` by definition.
  ContinuousLinearMap.completeSpace_of_isInvertible (E := E) (F := E →L[ℝ] ℝ) hx

/-- An induced form which is strong at `x` is strong at all nearby points, for a `C¹` map and a
continuous metric. -/
theorem eventually_isInvertible_inducedFormL (hf : ContMDiffAt I J 1 f x)
    (hx : (g.inducedFormL I f x).IsInvertible) :
    ∀ᶠ y in 𝓝 x, (g.inducedFormL I f y).IsInvertible :=
  have : CompleteSpace E := completeSpace_of_isInvertible_inducedFormL hx
  ContinuousAt.eventually_clm_bundle_isInvertible (𝕜 := ℝ) (F₁ := E) (F₂ := E →L[ℝ] ℝ)
    (E₁ := TangentSpace I) (E₂ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (b := id)
    (ϕ := fun x : M ↦ g.inducedFormL I f x)
    (contMDiffAt_inducedFormL (n := 0) hf bot_le (by simp)).continuousAt hx

end Regularity

variable (g) in
/-- **Radicals of constant dimension form a distribution.** Let `f : M → N` be `C^(n+1)` and let the
metric be of class `C^k` with `n ≤ k`. If the radicals of the induced forms all have dimension `r`,
then they form a `C^n` distribution of rank `r` on `M`. -/
theorem isContMDiffDistribution_ker_inducedForm [FiniteDimensional ℝ E] {n : ℕ∞ω}
    [IsManifold I (n + 1) M] (hf : ContMDiff I J (n + 1) f) (hn : n ≤ k) {r : ℕ}
    (hr : ∀ x, finrank ℝ (LinearMap.ker (g.inducedForm I f x)) = r) :
    letI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
    IsContMDiffDistribution I n r fun x ↦ LinearMap.ker (g.inducedForm I f x) := by
  have : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
  have := TangentBundle.contMDiffVectorBundle (n := n) (I := I) (M := M)
  have hker (x : M) : (g.inducedFormL I f x).ker = LinearMap.ker (g.inducedForm I f x) := by
    ext v
    rw [mem_ker_inducedForm_iff]
    simp [ContinuousLinearMap.ext_iff]
  simpa only [hker] using isContMDiffDistribution_ker (φ := g.inducedFormL I f)
    (fun x ↦ contMDiffAt_inducedFormL (hf x) hn le_rfl) fun x ↦ by rw [hker, hr]

section InducedMetric

variable [IsManifold I ∞ M] {m n : ℕ∞ω}

variable (I g f) in
/-- **The induced metric.** A `C^m` map whose induced forms are all nondegenerate induces from a
nondegenerate metric of class `C^k` a nondegenerate metric of class `C^n`, for `n ≤ k` and
`n + 1 ≤ m`. -/
def inducedMetric (hf : ContMDiff I J m f) (hnk : n ≤ k) (hnm : n + 1 ≤ m)
    (hnd : ∀ x, (g.inducedForm I f x).Nondegenerate) :
    ContMDiffNondegenerateMetric (I := I) (M := M) n where
  toContMDiffSection := ⟨g.inducedFormL I f, fun x ↦ contMDiffAt_inducedFormL (hf x) hnk hnm⟩
  -- The section above coerces to `inducedFormL` by definition.
  symm x := (g.toBilinForm_inducedFormL I f x).symm ▸ g.isSymm_inducedForm f x
  nondegenerate x := (g.toBilinForm_inducedFormL I f x).symm ▸ hnd x

@[simp]
theorem inducedMetric_eq_inducedFormL (hf : ContMDiff I J m f) (hnk : n ≤ k) (hnm : n + 1 ≤ m)
    (hnd : ∀ x, (g.inducedForm I f x).Nondegenerate) (x : M) :
    g.inducedMetric I f hf hnk hnm hnd x = g.inducedFormL I f x := (rfl)

end InducedMetric

end TauCeti.Manifold.ContMDiffNondegenerateMetric
