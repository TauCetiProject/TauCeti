/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.Category.Orbibundle
public import TauCeti.Topology.CategoryTheory.Cutoff
import Mathlib.Analysis.Convex.Combination
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.Groupoid.Cutoff
import TauCeti.Geometry.Manifold.LocalDiffeomorph.FiberSum
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Invariant fibre metrics on orbibundles

Let `C` be a groupoid whose objects and total arrows are manifolds, such as a proper étale
presentation of an orbifold, and let `ρ` be an orbibundle structure on a real vector bundle `V`
over its objects (`TauCeti.Orbibundle`): every arrow `a : x ⟶ y` acts by a linear isomorphism
`V x → V y`, smoothly in the total arrow. A fibre metric on `V` descends to the orbifold when it is
**invariant**: every arrow acts isometrically, `g_y (a • v, a • w) = g_x (v, w)`. This file shows
that, for `n ≤ ∞`, every `C^n` orbibundle of finite rank over a proper étale groupoid whose objects
form a σ-compact Hausdorff manifold modelled on a finite-dimensional space carries an invariant
`C^n` metric (`TauCeti.Orbibundle.exists_contMDiffRiemannianMetric_inner_act_act`).

The metric is an average over the arrows. A cutoff function `c` of the groupoid
(`TauCeti.Quiver.IsCutoff`) is a nonnegative function on the objects whose values at the targets of
the arrows out of each object `x` sum to `1`, such that the arrows with source in a compact set and
target in `tsupport c` form a compact set. As the source is a local homeomorphism, only finitely
many of the terms at each object are nonzero (`TauCeti.Quiver.IsCutoff.finite_support_sigma`). For
a `C^n` metric `g` on `V`, the **cutoff average** (`TauCeti.Orbibundle.averageMetric`) is

`ĝ_x (v, w) = ∑_{a : x ⟶ y} c y · g_y (a • v, a • w)`,

the sum running over all arrows out of `x`, isotropy arrows included
(`TauCeti.Orbibundle.averageMetric_inner`).

* **It is a metric.** At each object it is a finite convex combination of the forms
  `(v, w) ↦ g_y (a • v, a • w)`, which are metrics on `V x` because `a` acts by a linear
  isomorphism (`ContinuousLinearEquiv.mem_setOfPred_symm_pos_isVonNBounded_of_apply`). The
  conditions on a metric (symmetry, positivity and a bounded unit set) cut out a convex set of
  bilinear forms (`TauCeti.convex_setOfPred_symm_pos_isVonNBounded`).
* **It is invariant.** For an arrow `b : x ⟶ x'`, precomposition with `b` is a bijection from the
  arrows out of `x'` onto the arrows out of `x` preserving targets, and `a • b • v = (b ≫ a) • v`
  (`TauCeti.Orbibundle.averageMetric_inner_act_act`). Averaging fixes exactly the invariant metrics
  (`TauCeti.Orbibundle.averageMetric_eq_self_iff`), as the cutoff sums to `1`.
* **It is `C^n`.** Since the model fibre is finite-dimensional, it suffices that `ĝ` pairs two
  sections `U`, `W` of `V` that are `C^n` at `x₀` to a function that is `C^n` at `x₀`
  (`TauCeti.Manifold.contMDiffAt_bilinearField_of_apply₂`). The value `ĝ_y (U y, W y)` is the sum
  of a function `f` on the total arrows over the arrows with source `y`, and `f` is `C^n` at the
  arrows out of `x₀` because the action of the arrows is. Since the source is a local
  diffeomorphism and the cutoff confines the support, this fibre sum is `C^n`
  (`IsLocalDiffeomorph.contMDiffAt_finsum_mem_preimage_singleton`). This is the argument of
  `TauCeti.LinearBundleAction.contMDiffAverageMetric` for compact group actions, with the Haar
  integral replaced by a locally finite sum over the arrows.

Every arrow is counted, so the isotropy representations of the orbibundle at every object act by
isometries of `ĝ`, including the arrows that act trivially on the objects. Proper étale groupoids
with σ-compact Hausdorff finite-dimensional object manifolds have smooth cutoff functions
(`TauCeti.Quiver.exists_isCutoff_contMDiff`), and real vector bundles of finite rank over them have
`C^n` metrics (`TauCeti.nonempty_contMDiffRiemannianMetric`), which gives the existence theorem.
For the action groupoid of a finite group `G`, the constant function `1 / |G|` is a cutoff
function, and the cutoff average is then the average over the group, as in
`TauCeti.averageRiemannianMetric`.

## Main definitions

* `TauCeti.Orbibundle.averageMetric`: the cutoff average of a `C^n` metric on an orbibundle.

## Main results

* `TauCeti.Orbibundle.averageMetric_inner`: the averaged metric is the cutoff-weighted sum of the
  metrics moved by the arrows.
* `TauCeti.Orbibundle.averageMetric_inner_act_act`: every arrow acts isometrically for it.
* `TauCeti.Orbibundle.averageMetric_eq_self_iff`: averaging fixes exactly the invariant metrics.
* `TauCeti.Orbibundle.averageMetric_averageMetric`: averaging is idempotent.
* `TauCeti.Orbibundle.exists_contMDiffRiemannianMetric_inner_act_act`: every orbibundle over a
  proper étale groupoid with σ-compact Hausdorff finite-dimensional object manifold, of finite rank,
  carries an invariant `C^n` metric.

## References

* I. Moerdijk and D. A. Pronk, *Orbifolds, sheaves and groupoids*, K-Theory 12 (1997), 3–21
  (vector bundles over étale groupoids).
* M. Crainic, *Differentiable and algebroid cohomology, van Est isomorphisms, and characteristic
  classes*, Comment. Math. Helv. 78 (2003), Section 2 (cutoff functions and averaging over proper
  groupoids).
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge University Press,
  2007, Chapter 1 (invariant metrics on orbifolds).
-/

public section

noncomputable section

open Bundle CategoryTheory Set Topology Function
open scoped Manifold ContDiff

namespace TauCeti

namespace Orbibundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ A K}
  {C : Type*} [Groupoid C] [TopologicalSpace C] [ChartedSpace H C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace K (Quiver.Total C)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : C → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

section Average

variable {n : ℕ∞ω} (ρ : Orbibundle J n F V) {c : C → ℝ}

/-! ### The averaged forms -/

/-- The cutoff average of a metric, evaluated on two vectors, is the cutoff-weighted sum of the
metric moved by the arrows. -/
private theorem finsum_smul_precomp_comp_apply_apply (hc : Quiver.IsCutoff c)
    (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C))
    (g : ContMDiffRiemannianMetric I n F V) (x : C) (v w : V x) :
    (∑ᶠ p : Σ y, (x ⟶ y), c p.1 •
        (ContinuousLinearMap.precomp ℝ (ρ.act p.2)).comp ((g.inner p.1).comp (ρ.act p.2))) v w =
      ∑ᶠ p : Σ y, (x ⟶ y), c p.1 * g.inner p.1 (ρ.act p.2 v) (ρ.act p.2 w) := by
  have hfin := hc.finite_support_sigma hs x
  -- Only the finitely many arrows whose target lies in the support of `c` contribute.
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?_,
    finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?_]
  · simp
  · exact fun p hp ↦ hfin.mem_toFinset.2 (support_mul_subset_left _ _ hp)
  · exact fun p hp ↦ hfin.mem_toFinset.2 (support_smul_subset_left _ _ hp)

/-! ### Regularity of the cutoff average -/

variable [FiniteDimensional ℝ E] [T2Space C] [T2Space (Quiver.Total C)]

/-- The cutoff average `ĝ_y` pairs two sections of `V` that are `C^n` at `x₀` to a function that
is `C^n` at `x₀`. -/
private theorem contMDiffAt_finsum_inner_act (hc : Quiver.IsCutoff c) (hcs : CMDiff n c)
    (hs : IsLocalDiffeomorph J I n (Quiver.Total.left : Quiver.Total C → C))
    (ht : IsLocalDiffeomorph J I n (Quiver.Total.right : Quiver.Total C → C))
    (g : ContMDiffRiemannianMetric I n F V) {x₀ : C} {U W : ∀ y, V y}
    (hU : ContMDiffAt I (I.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F y (U y)) x₀)
    (hW : ContMDiffAt I (I.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F y (W y)) x₀) :
    ContMDiffAt I 𝓘(ℝ) n (fun y ↦ ∑ᶠ p : Σ z, (y ⟶ z), c p.1 *
      g.inner p.1 (ρ.act p.2 (U y)) (ρ.act p.2 (W y))) x₀ := by
  have : LocallyCompactSpace C := Manifold.locallyCompact_of_finiteDimensional I
  -- The summand, as a function on the total arrows.
  let f : Quiver.Total C → ℝ := fun a ↦ c a.right *
    g.inner a.right (ρ.act a.hom (U a.left)) (ρ.act a.hom (W a.left))
  -- Its support meets the arrows with source in a compact set in a compact set.
  have hsupp (L : Set C) (hL : IsCompact L) :
      IsCompact (Quiver.Total.left ⁻¹' L ∩ tsupport f) :=
    (hc.isCompact_preimage_left_inter_tsupport_comp ht.isLocalHomeomorph.continuous hL
      ).of_isClosed_subset ((hL.isClosed.preimage hs.isLocalHomeomorph.continuous).inter
        (isClosed_tsupport f)) (inter_subset_inter_right _ tsupport_mul_subset_left)
  -- The summand is `C^n` at every arrow with source `x₀`, because the action is.
  refine (hs.contMDiffAt_finsum_mem_preimage_singleton hsupp fun a ha ↦ ?_).congr_of_eventuallyEq
    (.of_forall fun y ↦ (Quiver.Total.finsum_mem_preimage_left_singleton f y).symm)
  have hl := (hs a).contMDiffAt
  have hr := (ht a).contMDiffAt
  have hv := ρ.contMDiffAt_act_apply (hU.comp_of_eq hl ha) hr
  have hw := ρ.contMDiffAt_act_apply (hW.comp_of_eq hl ha) hr
  have hcoeff := (g.contMDiff _).comp a hr
  exact (hcs.contMDiffAt.comp a hr).mul (contMDiffAt_totalSpace_iff.mp
    (hcoeff.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial C ℝ) hv hw)).2

variable [FiniteDimensional ℝ F]

/-- The cutoff average of a metric is a `C^n` section of the bundle of bilinear forms. -/
private theorem contMDiff_finsum_smul_precomp_comp (hc : Quiver.IsCutoff c) (hcs : CMDiff n c)
    (hs : IsLocalDiffeomorph J I n (Quiver.Total.left : Quiver.Total C → C))
    (ht : IsLocalDiffeomorph J I n (Quiver.Total.right : Quiver.Total C → C))
    (g : ContMDiffRiemannianMetric I n F V) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ) y
        (∑ᶠ p : Σ z, (y ⟶ z), c p.1 •
          (ContinuousLinearMap.precomp ℝ (ρ.act p.2)).comp ((g.inner p.1).comp (ρ.act p.2)))) :=
  fun _ ↦ Manifold.contMDiffAt_bilinearField_of_apply₂ fun _ _ hU hW ↦
    (contMDiffAt_finsum_inner_act ρ hc hcs hs ht g hU hW).congr_of_eventuallyEq
      (.of_forall fun y ↦ finsum_smul_precomp_comp_apply_apply ρ hc hs.isLocalHomeomorph g y _ _)

variable [∀ x, ContinuousConstSMul ℝ (V x)]

/-- The **cutoff average** of a `C^n` metric `g` on an orbibundle `ρ`, for a `C^n` cutoff function
`c` of a groupoid with locally diffeomorphic source and target: the `C^n` metric
`ĝ_x (v, w) = ∑_{a : x ⟶ y} c y · g_y (a • v, a • w)` (`TauCeti.Orbibundle.averageMetric_inner`),
the sum running over all arrows out of `x`. Every arrow acts isometrically for it
(`TauCeti.Orbibundle.averageMetric_inner_act_act`). -/
def averageMetric (hc : Quiver.IsCutoff c) (hcs : CMDiff n c)
    (hs : IsLocalDiffeomorph J I n (Quiver.Total.left : Quiver.Total C → C))
    (ht : IsLocalDiffeomorph J I n (Quiver.Total.right : Quiver.Total C → C))
    (g : ContMDiffRiemannianMetric I n F V) : ContMDiffRiemannianMetric I n F V := by
  -- At each object the average is a convex combination of metrics moved by the arrows, which are
  -- metrics since arrows act by continuous linear equivalences.
  have h (x : C) := (convex_setOfPred_symm_pos_isVonNBounded (V := V x)).finsum_mem
    (fun p : Σ y, (x ⟶ y) ↦ hc.nonneg p.1) (hc.finsum_sigma_eq_one x)
    (fun p _ ↦ (ρ.actEquiv p.2).mem_setOfPred_symm_pos_isVonNBounded_of_apply
      ⟨g.symm p.1, g.pos p.1, g.isVonNBounded p.1⟩
      (g := (ContinuousLinearMap.precomp ℝ (ρ.act p.2)).comp ((g.inner p.1).comp (ρ.act p.2)))
      fun v w ↦ by simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
        actEquiv_apply])
  exact
    { inner x := ∑ᶠ p : Σ y, (x ⟶ y), c p.1 •
        (ContinuousLinearMap.precomp ℝ (ρ.act p.2)).comp ((g.inner p.1).comp (ρ.act p.2))
      symm x := (h x).1
      pos x := (h x).2.1
      isVonNBounded x := (h x).2.2
      contMDiff := contMDiff_finsum_smul_precomp_comp ρ hc hcs hs ht g }

variable (hc : Quiver.IsCutoff c) (hcs : CMDiff n c)
  (hs : IsLocalDiffeomorph J I n (Quiver.Total.left : Quiver.Total C → C))
  (ht : IsLocalDiffeomorph J I n (Quiver.Total.right : Quiver.Total C → C))
  (g : ContMDiffRiemannianMetric I n F V)

/-- The cutoff average of a metric is the cutoff-weighted sum of the metric moved by the arrows. -/
@[simp]
theorem averageMetric_inner (x : C) (v w : V x) :
    (ρ.averageMetric hc hcs hs ht g).inner x v w =
      ∑ᶠ p : Σ y, (x ⟶ y), c p.1 * g.inner p.1 (ρ.act p.2 v) (ρ.act p.2 w) :=
  finsum_smul_precomp_comp_apply_apply ρ hc hs.isLocalHomeomorph g x v w

/-- **Every arrow acts isometrically for the cutoff average.** -/
theorem averageMetric_inner_act_act {x x' : C} (b : x ⟶ x') (v w : V x) :
    (ρ.averageMetric hc hcs hs ht g).inner x' (ρ.act b v) (ρ.act b w) =
      (ρ.averageMetric hc hcs hs ht g).inner x v w := by
  simp only [averageMetric_inner, ← act_comp_apply]
  -- Precomposition with `b` matches the arrows out of `x'` with the arrows out of `x`.
  rw [← finsum_comp_equiv (Equiv.sigmaCongrRight fun _ ↦ (asIso b).homFromEquiv.symm)]
  refine finsum_congr fun p ↦ ?_
  rw [Equiv.sigmaCongrRight_apply]
  simp only [Iso.homFromEquiv_symm_apply, asIso_hom]

/-- **Averaging fixes exactly the invariant metrics.** -/
theorem averageMetric_eq_self_iff :
    ρ.averageMetric hc hcs hs ht g = g ↔ ∀ ⦃x y : C⦄ (a : x ⟶ y) (v w : V x),
      g.inner y (ρ.act a v) (ρ.act a w) = g.inner x v w := by
  refine ⟨fun h ↦ h ▸ fun _ _ ↦ ρ.averageMetric_inner_act_act hc hcs hs ht g, fun hg ↦ ?_⟩
  ext x v w
  simp only [averageMetric_inner, hg]
  rw [← finsum_mul, hc.finsum_sigma_eq_one x, one_mul]

/-- Averaging a metric twice gives the same invariant metric. -/
@[simp]
theorem averageMetric_averageMetric :
    ρ.averageMetric hc hcs hs ht (ρ.averageMetric hc hcs hs ht g) =
      ρ.averageMetric hc hcs hs ht g :=
  (ρ.averageMetric_eq_self_iff hc hcs hs ht _).2 fun _ _ ↦
    ρ.averageMetric_inner_act_act hc hcs hs ht g

end Average

/-! ### Existence of invariant metrics -/

/-- **Orbibundles carry invariant metrics.** Let `C` be a proper étale groupoid: its objects form a
Hausdorff σ-compact manifold modelled on a finite-dimensional space, its total arrows a Hausdorff
manifold, its source and target are `C^n` local diffeomorphisms and the map
`a ↦ (a.left, a.right)` is proper. Then every `C^n` orbibundle of finite rank over `C` carries a
`C^n` metric for which every arrow acts isometrically. -/
theorem exists_contMDiffRiemannianMetric_inner_act_act {n : ℕ∞} [FiniteDimensional ℝ E]
    [T2Space C] [SigmaCompactSpace C] [IsManifold I ∞ C] [T2Space (Quiver.Total C)]
    [∀ x, ContinuousConstSMul ℝ (V x)] [FiniteDimensional ℝ F]
    [ContMDiffVectorBundle n F V I] (ρ : Orbibundle J n F V)
    (hp : IsProperMap fun a : Quiver.Total C ↦ (a.left, a.right))
    (hs : IsLocalDiffeomorph J I n (Quiver.Total.left : Quiver.Total C → C))
    (ht : IsLocalDiffeomorph J I n (Quiver.Total.right : Quiver.Total C → C)) :
    ∃ g : ContMDiffRiemannianMetric I n F V, ∀ ⦃x y : C⦄ (a : x ⟶ y) (v w : V x),
      g.inner y (ρ.act a v) (ρ.act a w) = g.inner x v w := by
  obtain ⟨c, hc, hcs⟩ := Quiver.exists_isCutoff_contMDiff hp hs ht
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := n) (F := F) (E := V)
  exact ⟨ρ.averageMetric hc hcs hs ht g, fun _ _ ↦ ρ.averageMetric_inner_act_act hc hcs hs ht g⟩

end Orbibundle

end TauCeti
