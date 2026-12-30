/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Continuous
public import TauCeti.Analysis.Convex.Measure
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Rademacher's theorem for locally Lipschitz and convex functions

Mathlib proves Rademacher's theorem for a function between finite-dimensional real normed spaces
that is Lipschitz on a set (`LipschitzOnWith.ae_differentiableWithinAt_of_mem`). This file
localises it: a function that is only *locally* Lipschitz on a set `s` is differentiable within
`s` at almost every point of `s`, and differentiable at almost every point of `s` when `s` is
open or convex. Likewise, a function on `ℝ` of locally bounded variation on an open set is
differentiable at almost every point of it.

A convex function on a convex set `s` of a finite-dimensional real normed space is locally
Lipschitz on the interior of `s` (`ConvexOn.locallyLipschitzOn_interior`), and the frontier of a
convex set is Haar-null (`Convex.addHaar_frontier`). Together these give the classical fact that
a real convex function is differentiable at almost every point of its (convex) domain, with no
assumption that the domain be open or have nonempty interior: when the interior is empty the
domain lies in a proper affine subspace and is itself null.

## Main statements

* `LocallyLipschitzOn.ae_differentiableWithinAt_of_mem`,
  `LocallyLipschitzOn.ae_differentiableAt_of_mem` and
  `LocallyLipschitzOn.ae_differentiableAt_of_mem_of_convex` — Rademacher's theorem for locally
  Lipschitz functions, on any set, on an open set and on a convex set;
* `LocallyLipschitzOn.ae_hasDerivAt_Icc` — the case of curves on a compact interval;
* `LocallyBoundedVariationOn.ae_differentiableAt_of_mem` — a function on `ℝ` of locally bounded
  variation on an open set is differentiable at almost every point of it;
* `Convex.ae_mem_interior` — almost every point of a convex set is an interior point;
* `ConvexOn.ae_differentiableAt_of_mem` — a convex function is differentiable at almost every
  point of its domain;
* `LipschitzOnWith.memLp_lineDeriv` — the directional derivatives of a real function Lipschitz on
  an open set are essentially bounded there.

## References

* H. Rademacher, *Über partielle und totale Differenzierbarkeit von Funktionen mehrerer
  Variabeln und über die Transformation der Doppelintegrale*, Math. Ann. 79 (1919), 340--359;
* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970, Theorem 25.5.
-/

public section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ] {s : Set E}

namespace LocallyLipschitzOn

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : E → F}

/-- **Rademacher's theorem** for locally Lipschitz functions: a function between
finite-dimensional real normed spaces which is locally Lipschitz on a set is differentiable
within that set at almost every point of it. -/
theorem ae_differentiableWithinAt_of_mem (hf : LocallyLipschitzOn s f) :
    ∀ᵐ x ∂μ, x ∈ s → DifferentiableWithinAt ℝ f s x := by
  obtain ⟨U, K, hU, hcov, hK⟩ := hf.exists_open_cover_lipschitzOnWith (.of_separableSpace s)
  filter_upwards [ae_all_iff.2 fun n =>
    (hK n).ae_differentiableWithinAt_of_mem (μ := μ)] with x hx hxs
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov hxs)
  exact (hx n ⟨hxs, hn⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin s ((hU n).mem_nhds hn))

/-- **Rademacher's theorem** for locally Lipschitz functions on an open set: a function between
finite-dimensional real normed spaces which is locally Lipschitz on an open set is differentiable
at almost every point of it. -/
theorem ae_differentiableAt_of_mem (hf : LocallyLipschitzOn s f) (hs : IsOpen s) :
    ∀ᵐ x ∂μ, x ∈ s → DifferentiableAt ℝ f x := by
  filter_upwards [hf.ae_differentiableWithinAt_of_mem] with x hx hxs
  exact (hx hxs).differentiableAt (hs.mem_nhds hxs)

/-- **Rademacher's theorem** for locally Lipschitz functions on a convex set, which need not be
open: a function between finite-dimensional real normed spaces which is locally Lipschitz on a
convex set is differentiable at almost every point of it. -/
theorem ae_differentiableAt_of_mem_of_convex (hf : LocallyLipschitzOn s f) (hs : Convex ℝ s) :
    ∀ᵐ x ∂μ, x ∈ s → DifferentiableAt ℝ f x := by
  filter_upwards [hf.ae_differentiableWithinAt_of_mem, hs.ae_mem_interior] with x hx hxi hxs
  exact (hx hxs).differentiableAt (mem_interior_iff_mem_nhds.1 (hxi hxs))

/-- **Rademacher's theorem on a compact interval**: a locally Lipschitz curve on `[a, b]` with
values in a finite-dimensional real normed space has a derivative at almost every parameter, which
lies in the interior of `[a, b]`. -/
theorem ae_hasDerivAt_Icc {f : ℝ → F} {a b : ℝ} (hf : LocallyLipschitzOn (Icc a b) f) :
    ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b ∧ HasDerivAt f (deriv f t) t := by
  rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hf.ae_differentiableWithinAt_of_mem (μ := volume)] with t ht hmem
  exact ⟨hmem, ((ht (Ioo_subset_Icc_self hmem)).differentiableAt
    (Icc_mem_nhds hmem.1 hmem.2)).hasDerivAt⟩

end LocallyLipschitzOn

/-- A function from `ℝ` to a finite-dimensional real normed space which has locally bounded
variation on an open set `t` is differentiable at almost every point of `t`. -/
theorem LocallyBoundedVariationOn.ae_differentiableAt_of_mem {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f : ℝ → V} {t : Set ℝ}
    (hf : LocallyBoundedVariationOn f t) (ht : IsOpen t) :
    ∀ᵐ x, x ∈ t → DifferentiableAt ℝ f x := by
  filter_upwards [hf.ae_differentiableWithinAt_of_mem] with x hx hxt
  exact (hx hxt).differentiableAt (ht.mem_nhds hxt)

namespace ConvexOn

variable {f : E → ℝ}

/-- A real convex function on a finite-dimensional real normed space is differentiable at almost
every interior point of its domain. -/
theorem ae_differentiableAt_of_mem_interior (hf : ConvexOn ℝ s f) :
    ∀ᵐ x ∂μ, x ∈ interior s → DifferentiableAt ℝ f x :=
  hf.locallyLipschitzOn_interior.ae_differentiableAt_of_mem isOpen_interior

/-- A real convex function on a finite-dimensional real normed space is differentiable at almost
every point of its domain. -/
theorem ae_differentiableAt_of_mem (hf : ConvexOn ℝ s f) :
    ∀ᵐ x ∂μ, x ∈ s → DifferentiableAt ℝ f x := by
  filter_upwards [hf.1.ae_mem_interior, hf.ae_differentiableAt_of_mem_interior] with x h₁ h₂ hx
  exact h₂ (h₁ hx)

end ConvexOn

namespace LipschitzOnWith

open scoped NNReal

omit [FiniteDimensional ℝ E] [IsAddHaarMeasure μ] in
/-- The directional derivatives of a real function that is Lipschitz on an open set are
essentially bounded there. This is the local form of `LipschitzWith.memLp_lineDeriv`. -/
theorem memLp_lineDeriv {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzOnWith K f s) (hs : IsOpen s)
    (v : E) : MemLp (fun x => lineDeriv ℝ f x v) ⊤ (μ.restrict s) := by
  obtain ⟨g, hg, hgf⟩ := hf.extend_real
  refine ((hg.memLp_lineDeriv v).restrict s).ae_eq ?_
  filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
  have hgf' : g =ᶠ[𝓝 x] f := eventually_of_mem (hs.mem_nhds hx) fun y hy => (hgf hy).symm
  exact hgf'.lineDeriv_eq

end LipschitzOnWith
