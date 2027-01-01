/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Geometry.Manifold.ContMDiff.Sqrt
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Basic API for `C^n` Riemannian metrics on vector bundles

A `C^n` Riemannian metric on a vector bundle is in particular a `C^m` Riemannian metric for every
`m ≤ n`. This lets a metric built with more regularity than needed, such as an analytic model
metric, be used by results stated for smooth metrics. The file also evaluates the fibre inner
product space structure that `RiemannianBundle` installs from a `C^n` metric `g`: its inner
product is `g.inner` (`Bundle.ContMDiffRiemannianMetric.inner_eq`) and its squared norm is the
diagonal value `g.inner x v v` (`Bundle.ContMDiffRiemannianMetric.norm_sq`). Over the base set of
an atlas trivialization of a `C^n` vector bundle with finite-dimensional model fibre, a `C^n`
metric reads as a `C^n` family of bilinear forms on the model fibre
(`Bundle.ContMDiffRiemannianMetric.exists_contMDiffOn_apply_eq_inner_symm`).

For a `C^n` metric `g`, the inner product `y ↦ g y (a y, b y)` of two `C^n` sections is a `C^n`
function, within a set, at a point, on a set and globally
(`Bundle.ContMDiffRiemannianMetric.contMDiffWithinAt_inner` and its variants), and for `n ≠ 0` the
inner product of two differentiable sections is differentiable
(`Bundle.ContMDiffRiemannianMetric.mdifferentiableAt_inner`). Mathlib states this
for the metric of an `IsContMDiffRiemannianBundle` instance (`ContMDiffWithinAt.inner_bundle`);
here the metric is a term, so several metrics on the same bundle can be compared.

In a `C^n` Riemannian bundle the squared fibre norm is a `C^n` function on the total space, the
smooth counterpart of `TauCeti.continuous_norm_bundle`, and so is the fibre norm away from the zero
section.

## Main definitions

* `Bundle.ContMDiffRiemannianMetric.ofLE`: a `C^n` metric regarded as a `C^m` metric, `m ≤ n`.

## Main results

* `TauCeti.contMDiff_norm_sq_bundle`: the squared fibre norm `z ↦ ‖z.snd‖²` is `C^n` on the total
  space of a `C^n` Riemannian bundle.
* `TauCeti.contMDiffAt_norm_bundle`: off the zero section, the fibre norm `z ↦ ‖z.snd‖` itself is
  `C^n`.
* `TauCeti.contDiffAt_sum_inner_bundle_smul`: finite sums of fixed vectors weighted by
  fibrewise inner products of regular maps are regular on a normed parameter space.
* `TauCeti.contDiffAt_sum_inner_tangent_smul`: the corresponding result for tangent vectors
  along a map, using the Riemannian fibre norm.
* `ContMDiff.inner_tangent`: the inner product of two `C^n` tangent sections is `C^n`.
-/

public section

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Bundle.ContMDiffRiemannianMetric

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {m n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- A `C^n` Riemannian metric regarded as a `C^m` Riemannian metric, for `m ≤ n`. -/
def ofLE (g : ContMDiffRiemannianMetric IB n F E) (h : m ≤ n) :
    ContMDiffRiemannianMetric IB m F E :=
  { g with contMDiff := g.contMDiff.of_le h }

/-- Lowering the smoothness of a metric does not change its inner products. -/
@[simp]
theorem ofLE_inner (g : ContMDiffRiemannianMetric IB n F E) (h : m ≤ n) :
    (g.ofLE h).inner = g.inner :=
  (rfl)

/-- Lowering the smoothness of a metric does not change the underlying Riemannian metric. -/
@[simp]
theorem toRiemannianMetric_ofLE (g : ContMDiffRiemannianMetric IB n F E) (h : m ≤ n) :
    (g.ofLE h).toRiemannianMetric = g.toRiemannianMetric :=
  (rfl)

/-- The continuous metric underlying a `C^n` metric has the same inner products. -/
@[simp]
theorem toContinuousRiemannianMetric_inner (g : ContMDiffRiemannianMetric IB n F E) :
    g.toContinuousRiemannianMetric.inner = g.inner :=
  (rfl)

/-- The Riemannian metric underlying a `C^n` metric has the same inner products. -/
@[simp]
theorem toRiemannianMetric_inner (g : ContMDiffRiemannianMetric IB n F E) :
    g.toRiemannianMetric.inner = g.inner :=
  (rfl)

/-- Lowering the smoothness of a metric does not change the underlying continuous metric. -/
@[simp]
theorem toContinuousRiemannianMetric_ofLE (g : ContMDiffRiemannianMetric IB n F E) (h : m ≤ n) :
    (g.ofLE h).toContinuousRiemannianMetric = g.toContinuousRiemannianMetric :=
  (rfl)

/-- Forgetting regularity to the same order leaves a metric unchanged. -/
@[simp]
theorem ofLE_refl (g : ContMDiffRiemannianMetric IB n F E) (h : n ≤ n) :
    g.ofLE h = g := (rfl)

/-- Lowering the smoothness of a metric in two steps is lowering it in one step. -/
@[simp]
theorem ofLE_ofLE {l : ℕ∞ω} (g : ContMDiffRiemannianMetric IB n F E) (hmn : m ≤ n) (hlm : l ≤ m) :
    (g.ofLE hmn).ofLE hlm = g.ofLE (hlm.trans hmn) := (rfl)

/-- On an empty base manifold, `C^n` Riemannian metrics form a subsingleton. -/
instance subsingleton_of_isEmpty [IsEmpty B] : Subsingleton (ContMDiffRiemannianMetric IB n F E) :=
  ⟨fun g₁ g₂ ↦ by cases g₁; cases g₂; congr; exact funext isEmptyElim⟩

/-- The native fibre inner product installed from a metric evaluates to that metric. -/
theorem inner_eq [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousConstSMul ℝ (E x)]
    (g : ContMDiffRiemannianMetric IB n F E) (x : B) (v w : E x) :
    letI : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
    Inner.inner ℝ v w = g.inner x v w := by
  -- By construction: Mathlib's scoped fibre `InnerProductSpace` instance for `RiemannianBundle`
  -- is built from `RiemannianMetric.toCore`, whose inner product unfolds to `g.inner`.
  rfl

/-- The squared fibre norm installed from a metric is its diagonal value. -/
theorem norm_sq [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousConstSMul ℝ (E x)]
    (g : ContMDiffRiemannianMetric IB n F E) (x : B) (v : E x) :
    letI : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
    ‖v‖ ^ 2 = g.inner x v v := by
  let : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
  exact (real_inner_self_eq_norm_sq v).symm.trans (g.inner_eq x v v)

/-- **A `C^n` metric read in a trivialization.** Over the base set of a trivialization `e` in the
atlas of a `C^n` vector bundle with finite-dimensional model fibre `F`, a `C^n` metric `g` reads as
a `C^n` family `G` of bilinear forms on `F`, `G x u v = g (e.symm x u, e.symm x v)`. This is
`Bundle.Trivialization.contMDiffOn_compl₁₂_symmₗ` for the field of inner products of `g`. -/
theorem exists_contMDiffOn_apply_eq_inner_symm [FiniteDimensional ℝ F]
    [ContMDiffVectorBundle n F E IB] (g : ContMDiffRiemannianMetric IB n F E)
    (e : Trivialization F (π F E)) [MemTrivializationAtlas e] :
    ∃ G : B → F →L[ℝ] F →L[ℝ] ℝ, ContMDiffOn IB 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) n G e.baseSet ∧
      ∀ x ∈ e.baseSet, ∀ u v, G x u v = g.toRiemannianMetric.inner x (e.symm x u) (e.symm x v) :=
  ⟨fun x ↦ ((g.inner x).toLinearMap₁₂.compl₁₂ (e.symmₗ ℝ x) (e.symmₗ ℝ x)).toContinuousBilinearMap,
    e.contMDiffOn_compl₁₂_symmₗ g.contMDiff.contMDiffOn, fun x hx u v ↦ by
      simp only [LinearMap.toContinuousBilinearMap_apply, LinearMap.compl₁₂_apply,
        ContinuousLinearMap.toLinearMap₁₂_apply, e.symmₗ_apply hx]
      -- The underlying metric of `g` has the inner products of `g`, by definition.
      rfl⟩

section Inner

variable (g : ContMDiffRiemannianMetric IB n F E) {a b : ∀ y, E y} {s : Set B} {x : B}

/-- The inner product of two `C^n` sections for a `C^n` metric is `C^n` within a set at a
point. -/
theorem contMDiffWithinAt_inner
    (ha : ContMDiffWithinAt IB (IB.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F y (a y)) s x)
    (hb : ContMDiffWithinAt IB (IB.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F y (b y)) s x) :
    ContMDiffWithinAt IB 𝓘(ℝ) n (fun y ↦ g.inner y (a y) (b y)) s x :=
  (g.contMDiff x).contMDiffWithinAt.clm_bundle_apply₂_trivial ha hb

/-- The inner product of two `C^n` sections for a `C^n` metric is `C^n` at a point. -/
theorem contMDiffAt_inner
    (ha : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F y (a y)) x)
    (hb : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F y (b y)) x) :
    ContMDiffAt IB 𝓘(ℝ) n (fun y ↦ g.inner y (a y) (b y)) x :=
  g.contMDiffWithinAt_inner ha hb

/-- The inner product of two `C^n` sections for a `C^n` metric is `C^n` on a set. -/
theorem contMDiffOn_inner
    (ha : ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F y (a y)) s)
    (hb : ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F y (b y)) s) :
    ContMDiffOn IB 𝓘(ℝ) n (fun y ↦ g.inner y (a y) (b y)) s :=
  fun y hy ↦ g.contMDiffWithinAt_inner (ha y hy) (hb y hy)

/-- The inner product of two `C^n` sections for a `C^n` metric is `C^n`. -/
theorem contMDiff_inner
    (ha : ContMDiff IB (IB.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F y (a y)))
    (hb : ContMDiff IB (IB.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F y (b y))) :
    ContMDiff IB 𝓘(ℝ) n (fun y ↦ g.inner y (a y) (b y)) :=
  fun y ↦ g.contMDiffAt_inner (ha y) (hb y)

/-- The inner product of two differentiable sections for a `C^n` metric, `n ≠ 0`, is
differentiable at a point. -/
theorem mdifferentiableAt_inner (hn : n ≠ 0)
    (ha : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (a y)) x)
    (hb : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (b y)) x) :
    MDifferentiableAt IB 𝓘(ℝ) (fun y ↦ g.inner y (a y) (b y)) x :=
  ((g.contMDiff x).mdifferentiableAt hn).clm_bundle_apply₂_trivial ha hb

end Inner

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [fiberNorm : ∀ b, NormedAddCommGroup (E b)]
  [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContMDiffRiemannianBundle IB n F E]

variable (IB n F E) in
/-- In a `C^n` Riemannian bundle, the squared fibre norm is a `C^n` function on the total
space. -/
theorem contMDiff_norm_sq_bundle :
    ContMDiff (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ) n fun z : TotalSpace F E ↦ ‖z.snd‖ ^ 2 := by
  have hid : ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) n
      fun z : TotalSpace F E ↦ (⟨z.proj, z.snd⟩ : TotalSpace F E) := contMDiff_id
  simpa only [real_inner_self_eq_norm_sq] using hid.inner_bundle hid

/-- In a `C^n` Riemannian bundle, the fibre norm is `C^n` on the total space away from the zero
section. -/
theorem contMDiffAt_norm_bundle {z : TotalSpace F E} (hz : z.snd ≠ 0) :
    ContMDiffAt (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ) n (fun z : TotalSpace F E ↦ ‖z.snd‖) z :=
  ((contMDiff_norm_sq_bundle IB n F E z).sqrt (pow_ne_zero 2 (norm_ne_zero_iff.2 hz)))
    |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ (Real.sqrt_sq (norm_nonneg z.snd)).symm)

/-- A finite sum of fixed vectors weighted by fibrewise inner products of regular maps
is regular at the given parameter. -/
theorem contDiffAt_sum_inner_bundle_smul
    {D Z ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Fintype ι] {x : D} {f : D → B}
    (b : ι → Z) {P : ι → ∀ y : D, E (f y)} {Y : ∀ y : D, E (f y)}
    (hP : ∀ i, ContMDiffAt 𝓘(ℝ, D) (IB.prod 𝓘(ℝ, F)) n
      (fun y ↦ TotalSpace.mk' F (f y) (P i y)) x)
    (hY : ContMDiffAt 𝓘(ℝ, D) (IB.prod 𝓘(ℝ, F)) n
      (fun y ↦ TotalSpace.mk' F (f y) (Y y)) x) :
    ContDiffAt ℝ n (fun y ↦ ∑ i, inner ℝ (P i y) (Y y) • b i) x := by
  apply ContDiffAt.sum
  intro i _
  exact (contMDiffAt_iff_contDiffAt.mp ((hP i).inner_bundle hY)).smul contDiffAt_const

end TauCeti

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ∞ω}
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I n E (TangentSpace I : M → Type _)]

/-- The fibrewise inner product of two `C^n` tangent sections is `C^n`. -/
theorem _root_.ContMDiff.inner_tangent {U V : Π y : M, TangentSpace I y}
    (hU : CMDiff n (T% U)) (hV : CMDiff n (T% V)) :
    ContMDiff I 𝓘(ℝ) n (fun y ↦ inner ℝ (U y) (V y)) :=
  ContMDiff.inner_bundle (IB := I) (F := E) (E := (TangentSpace I : M → Type _))
    (b := fun y : M ↦ y) hU hV

/-- A sum of fixed vectors weighted by inner products of regular tangent vectors along the
same map is regular at the parameter point. -/
theorem contDiffAt_sum_inner_tangent_smul
    {D Z ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Fintype ι] {x : D} {f : D → M}
    (b : ι → Z) {P : ι → ∀ y : D, TangentSpace I (f y)}
    {Y : ∀ y : D, TangentSpace I (f y)}
    (hP : ∀ i, ContMDiffAt 𝓘(ℝ, D) I.tangent n
      (fun y ↦ TotalSpace.mk' E (f y) (P i y)) x)
    (hY : ContMDiffAt 𝓘(ℝ, D) I.tangent n
      (fun y ↦ TotalSpace.mk' E (f y) (Y y)) x) :
    ContDiffAt ℝ n (fun y ↦ ∑ i, inner ℝ (P i y) (Y y) • b i) x :=
  -- Pin the fibrewise norm to the Riemannian tangent-space instance. The fibre type
  -- is definitionally the model space, which can otherwise supply the norm.
  contDiffAt_sum_inner_bundle_smul (IB := I) (F := E) (n := n) (D := D)
    (E := fun y : M ↦ TangentSpace I y)
    (fiberNorm := fun y ↦ inferInstanceAs (NormedAddCommGroup (TangentSpace I y))) b hP hY

end TauCeti
