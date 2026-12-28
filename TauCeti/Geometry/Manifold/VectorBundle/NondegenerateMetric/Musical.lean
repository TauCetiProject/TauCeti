/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Trace.Basic
public import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.Algebra.Module.BilinearForm.Trace

/-!
# Strong nondegenerate metrics and the regularity of their musical isomorphisms

A nondegenerate metric `g` of class `C^k` is, read as a section of `Hom(TM, T*M)` with `T*M` the
continuous dual, its own flat musical map. Nondegeneracy only makes `g x` injective; the metric is
*strong* when every `g x` is a continuous linear isomorphism onto the continuous dual. Every
nondegenerate metric with finite-dimensional model space is strong, while on an
infinite-dimensional Hilbert space a continuous positive-definite form, such as a weighted
`ℓ²` pairing with weights tending to zero, need not be.

For a strong metric the flat maps are continuous linear equivalences, and on a manifold modelled
on a Banach space their fibrewise inverses form a section of `Hom(T*M, TM)` of the same class
`C^k` as the metric. In a bundle chart this is the regularity of the inverse of the metric
operator, obtained from smoothness of inversion of continuous linear maps. Consequently the sharp
of a `C^n` covector field is a `C^n` vector field for `n ≤ k`. No positivity is assumed. This is
the regularity input needed to turn the Koszul functional of an indefinite metric into a
covariant derivative.

For a Riemannian metric, the corresponding statement for the Riesz dual is
`Riemannian.Tensor.contMDiffOn_rieszDual`.

## Main definitions and results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsStrong`: every fibre map `g x` is a continuous
  linear isomorphism onto the continuous dual.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.isOpen_setOf_isInvertible`: on a Banach model
  space, the points where the metric is strong form an open set.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.isInvertible_chartMetric`: the metric read in a
  chart is invertible wherever the metric is.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsStrong.flatEquiv`: the flat musical
  isomorphism of a strong metric, as a continuous linear equivalence.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsStrong.contMDiff_inverse`: on a Banach model
  space, the fibrewise inverses of a strong metric of class `C^k` form a `C^k` section of
  `Hom(T*M, TM)`.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsStrong.contMDiff_inverse_apply` and its
  variants: the sharp of a `C^n` covector field is a `C^n` vector field, for `n ≤ k`.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.isStrong`: with a finite-dimensional model space,
  every nondegenerate metric is strong.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.inverse_apply`: with a finite-dimensional model
  space, the inverse of `g x` is the sharp map.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.contMDiffWithinAt_sharp` and its variants: with a
  finite-dimensional model space, the sharp of a `C^n` covector field is a `C^n` vector field.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.contMDiffWithinAt_traceOf` and its variants: with a
  finite-dimensional model space, the trace of a `C^n` field of bilinear forms is a `C^n` function,
  for `n ≤ k`.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press, 1983, Chapter 3.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 2.
* M. Bruveris, *Riemannian geometry for shape analysis and computational anatomy*,
  arXiv:1807.11290, §2.1 (strong and weak metrics).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {k : ℕ∞ω} (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)

/-- A nondegenerate metric is *strong* when its flat map at every point, the metric itself read as
a continuous linear map into the continuous dual, is a continuous linear isomorphism.
Nondegeneracy alone only makes these maps injective. -/
def IsStrong : Prop :=
  ∀ x, (g x).IsInvertible

/-- A metric is strong exactly when every fibre map `g x` is invertible. -/
theorem isStrong_iff : g.IsStrong ↔ ∀ x, (g x).IsInvertible :=
  Iff.rfl

/-- The flat map at every point of a strong metric is invertible. -/
theorem IsStrong.isInvertible {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}
    (hg : g.IsStrong) (x : M) : (g x).IsInvertible :=
  hg x

/-- Lowering the regularity of a metric does not change whether it is strong. -/
@[simp]
theorem isStrong_ofLE_iff {l : ℕ∞ω} (hlk : l ≤ k) : (g.ofLE hlk).IsStrong ↔ g.IsStrong := by
  simp only [isStrong_iff, ofLE_apply]

/-- On a manifold modelled on a Banach space, the points where a nondegenerate metric of any class
`C^k`, continuous metrics included, is strong form an open set: invertibility of the flat map is
an open condition in the operator norm. -/
theorem isOpen_setOf_isInvertible [CompleteSpace E] : IsOpen {x | (g x).IsInvertible} :=
  Continuous.isOpen_setOf_clm_bundle_isInvertible (𝕜 := ℝ) (F₁ := E) (F₂ := E →L[ℝ] ℝ)
    (E₁ := TangentSpace I) (E₂ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (b := id)
    (ϕ := fun x : M ↦ g x) g.contMDiff.continuous

/-- On a manifold modelled on a Banach space, a nondegenerate metric that is strong at a point is
strong at all nearby points. -/
theorem eventually_isInvertible [CompleteSpace E] {x : M} (hx : (g x).IsInvertible) :
    ∀ᶠ y in nhds x, (g y).IsInvertible :=
  g.isOpen_setOf_isInvertible.mem_nhds hx

/-- The chart metric at a point `z` of the chart target is invertible when the metric is
invertible at the corresponding point of the manifold: it is that metric value read through the
linear isomorphism of the tangent-bundle trivialization. -/
theorem isInvertible_chartMetric {a : M} {z : E} (hz : z ∈ (extChartAt I a).target)
    (h : (g ((extChartAt I a).symm z)).IsInvertible) : (g.chartMetric a z).IsInvertible := by
  have hy : (extChartAt I a).symm z ∈ (trivializationAt E (TangentSpace I) a).baseSet := by
    simpa using (extChartAt I a).map_target hz
  rw [chartMetric_def, inCoordinates_eq_tangentBilinFormInCoordinates,
    tangentBilinFormInCoordinates_def]
  exact (ContinuousLinearMap.isInvertible_inCoordinates_iff hy (by simpa using hy)).2 h

namespace IsStrong

variable {g} (hg : g.IsStrong)
include hg

/-- The flat musical isomorphism of a strong metric at `x`: the metric read as a continuous linear
equivalence between the tangent space and its continuous dual. -/
def flatEquiv (x : M) : TangentSpace I x ≃L[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
  .ofContinuousLinearMap (g x) (g x).inverse (hg.isInvertible x).self_comp_inverse
    (hg.isInvertible x).inverse_comp_self

/-- The flat musical isomorphism of a strong metric is the metric. -/
@[simp]
theorem coe_flatEquiv (x : M) :
    (hg.flatEquiv x : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = g x :=
  (rfl)

/-- The flat musical isomorphism of a strong metric pairs vectors by the metric. -/
@[simp]
theorem flatEquiv_apply (x : M) (v : TangentSpace I x) : hg.flatEquiv x v = g x v :=
  (rfl)

/-- The inverse of the flat musical isomorphism of a strong metric is the inverse of the metric
operator, its sharp map. -/
@[simp]
theorem flatEquiv_symm_apply (x : M) (φ : TangentSpace I x →L[ℝ] ℝ) :
    (hg.flatEquiv x).symm φ = (g x).inverse φ :=
  (rfl)

/-- The sharp of a covector for a strong metric pairs against every vector to give that
covector. -/
theorem apply_inverse_apply (x : M) (φ : TangentSpace I x →L[ℝ] ℝ) (w : TangentSpace I x) :
    g x ((g x).inverse φ) w = φ w := by
  rw [(hg.isInvertible x).self_apply_inverse]

/-- Pairing a covector with the sharp of a second covector is symmetric. -/
theorem apply_inverse_apply_comm (x : M) (φ ψ : TangentSpace I x →L[ℝ] ℝ) :
    φ ((g x).inverse ψ) = ψ ((g x).inverse φ) := by
  calc
    φ ((g x).inverse ψ) = g x ((g x).inverse φ) ((g x).inverse ψ) :=
      (hg.apply_inverse_apply x φ _).symm
    _ = g x ((g x).inverse ψ) ((g x).inverse φ) := g.apply_comm x _ _
    _ = ψ ((g x).inverse φ) := hg.apply_inverse_apply x ψ _

/-- For a strong metric, a vector is the sharp of a covector exactly when contraction with the
metric gives that covector. -/
theorem eq_inverse_apply_iff (x : M) (v : TangentSpace I x) (φ : TangentSpace I x →L[ℝ] ℝ) :
    v = (g x).inverse φ ↔ ∀ w, g x v w = φ w := by
  rw [← hg.flatEquiv_symm_apply, ContinuousLinearEquiv.eq_symm_apply]
  simp only [ContinuousLinearMap.ext_iff, flatEquiv_apply]

section Regularity

variable [CompleteSpace E]

/-- On a Banach model space, the fibrewise inverses of a strong metric of class `C^k` form a
`C^k` section of the bundle `Hom(T*M, TM)`: the sharp musical isomorphism has the regularity of
the metric. -/
theorem contMDiff_inverse :
    ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E)) k
      (fun x ↦ TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] E)
        (E := fun x : M ↦ (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x) x (g x).inverse) :=
  ContMDiff.clm_bundle_inverse (b := fun x ↦ x) (ϕ := fun x ↦ g x) g.contMDiff hg.isInvertible

variable {n : ℕ∞ω} {Φ : (x : M) → TangentSpace I x →L[ℝ] ℝ} {s : Set M} {x : M}

/-- On a Banach model space, the sharp of a `C^n` covector field for a strong metric of class
`C^k` is a `C^n` vector field, for `n ≤ k`.

We give here a version of this statement within a set at a point. -/
theorem contMDiffWithinAt_inverse_apply (hn : n ≤ k)
    (hΦ : ContMDiffWithinAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y (Φ y))
      s x) :
    ContMDiffWithinAt I (I.prod 𝓘(ℝ, E)) n
      (fun y ↦ TotalSpace.mk' E y ((g y).inverse (Φ y))) s x :=
  ((hg.contMDiff_inverse.of_le hn).contMDiffAt.contMDiffWithinAt).clm_bundle_apply hΦ

/-- On a Banach model space, the sharp of a `C^n` covector field for a strong metric of class
`C^k` is a `C^n` vector field, for `n ≤ k`.

We give here a version of this statement at a point. -/
theorem contMDiffAt_inverse_apply (hn : n ≤ k)
    (hΦ : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y (Φ y))
      x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) n (fun y ↦ TotalSpace.mk' E y ((g y).inverse (Φ y))) x :=
  hg.contMDiffWithinAt_inverse_apply hn hΦ

/-- On a Banach model space, the sharp of a `C^n` covector field for a strong metric of class
`C^k` is a `C^n` vector field, for `n ≤ k`.

We give here a version of this statement on a set. -/
theorem contMDiffOn_inverse_apply (hn : n ≤ k)
    (hΦ : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y (Φ y))
      s) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) n (fun y ↦ TotalSpace.mk' E y ((g y).inverse (Φ y))) s :=
  fun x hx ↦ hg.contMDiffWithinAt_inverse_apply hn (hΦ x hx)

/-- On a Banach model space, the sharp of a `C^n` covector field for a strong metric of class
`C^k` is a `C^n` vector field, for `n ≤ k`. -/
theorem contMDiff_inverse_apply (hn : n ≤ k)
    (hΦ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y (Φ y))) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) n (fun y ↦ TotalSpace.mk' E y ((g y).inverse (Φ y))) :=
  fun x ↦ hg.contMDiffAt_inverse_apply hn (hΦ x)

end Regularity

end IsStrong

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- With a finite-dimensional model space every nondegenerate metric is strong: each flat map
`g x : T_x M →L[ℝ] T_x^* M` is invertible. -/
theorem isStrong : g.IsStrong :=
  fun x ↦ ContinuousLinearMap.isInvertible_of_separatingLeft (g.nondegenerate x).1

/-- The inverse of the flat map `g x` is the sharp musical isomorphism. -/
@[simp]
theorem inverse_apply (x : M) (φ : TangentSpace I x →L[ℝ] ℝ) :
    (g x).inverse φ = g.sharp x φ := by
  rw [g.eq_sharp_iff]
  exact g.isStrong.apply_inverse_apply x φ

variable {n : ℕ∞ω} {Φ : (x : M) → TangentSpace I x →L[ℝ] ℝ} {s : Set M} {x : M}

/-- The sharp of a `C^n` covector field is a `C^n` vector field, for a metric of class `C^k` and
`n ≤ k`.

We give here a version of this statement within a set at a point. -/
theorem contMDiffWithinAt_sharp (hn : n ≤ k)
    (hΦ : ContMDiffWithinAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y (Φ y))
      s x) :
    ContMDiffWithinAt I (I.prod 𝓘(ℝ, E)) n
      (fun y ↦ TotalSpace.mk' E y (g.sharp y (Φ y))) s x := by
  simp_rw [← g.inverse_apply]
  exact g.isStrong.contMDiffWithinAt_inverse_apply hn hΦ

/-- The sharp of a `C^n` covector field is a `C^n` vector field, for a metric of class `C^k` and
`n ≤ k`.

We give here a version of this statement at a point. -/
theorem contMDiffAt_sharp (hn : n ≤ k)
    (hΦ : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y (Φ y))
      x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) n (fun y ↦ TotalSpace.mk' E y (g.sharp y (Φ y))) x :=
  g.contMDiffWithinAt_sharp hn hΦ

/-- The sharp of a `C^n` covector field is a `C^n` vector field, for a metric of class `C^k` and
`n ≤ k`.

We give here a version of this statement on a set. -/
theorem contMDiffOn_sharp (hn : n ≤ k)
    (hΦ : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y (Φ y))
      s) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) n (fun y ↦ TotalSpace.mk' E y (g.sharp y (Φ y))) s :=
  fun x hx ↦ g.contMDiffWithinAt_sharp hn (hΦ x hx)

/-- The sharp of a `C^n` covector field is a `C^n` vector field, for a metric of class `C^k` and
`n ≤ k`. -/
theorem contMDiff_sharp (hn : n ≤ k)
    (hΦ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y (Φ y))) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) n (fun y ↦ TotalSpace.mk' E y (g.sharp y (Φ y))) :=
  fun x ↦ g.contMDiffAt_sharp hn (hΦ x)

variable {b : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}

/-- The trace with respect to a `C^k` nondegenerate metric of a `C^n` field of bilinear forms is
`C^n` for `n ≤ k`.

We give here a version of this statement within a set at a point. -/
theorem contMDiffWithinAt_traceOf (hn : n ≤ k)
    (hb : ContMDiffWithinAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (b y)) s x) :
    ContMDiffWithinAt I 𝓘(ℝ) n
      (fun y ↦ (g y).toBilinForm.traceOf (g.nondegenerate y) (b y).toBilinForm) s x := by
  simp only [← ContinuousLinearMap.traceCLM_inverse_comp_eq_traceOf, traceCLM_apply]
  exact ((g.isStrong.contMDiff_inverse.of_le hn).contMDiffAt.contMDiffWithinAt
    |>.clm_bundle_comp hb).trace_clm_bundle

/-- The trace with respect to a `C^k` nondegenerate metric of a `C^n` field of bilinear forms is
`C^n` for `n ≤ k`.

We give here a version of this statement at a point. -/
theorem contMDiffAt_traceOf (hn : n ≤ k)
    (hb : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (b y)) x) :
    ContMDiffAt I 𝓘(ℝ) n
      (fun y ↦ (g y).toBilinForm.traceOf (g.nondegenerate y) (b y).toBilinForm) x :=
  g.contMDiffWithinAt_traceOf hn hb

/-- The trace with respect to a `C^k` nondegenerate metric of a `C^n` field of bilinear forms is
`C^n` for `n ≤ k`.

We give here a version of this statement on a set. -/
theorem contMDiffOn_traceOf (hn : n ≤ k)
    (hb : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (b y)) s) :
    ContMDiffOn I 𝓘(ℝ) n
      (fun y ↦ (g y).toBilinForm.traceOf (g.nondegenerate y) (b y).toBilinForm) s :=
  fun x hx ↦ g.contMDiffWithinAt_traceOf hn (hb x hx)

/-- The trace with respect to a `C^k` nondegenerate metric of a `C^n` field of bilinear forms is
`C^n` for `n ≤ k`. -/
theorem contMDiff_traceOf (hn : n ≤ k)
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (b y))) :
    ContMDiff I 𝓘(ℝ) n
      (fun y ↦ (g y).toBilinForm.traceOf (g.nondegenerate y) (b y).toBilinForm) :=
  fun x ↦ g.contMDiffAt_traceOf hn (hb x)

end FiniteDimensional

end TauCeti.Manifold.ContMDiffNondegenerateMetric
