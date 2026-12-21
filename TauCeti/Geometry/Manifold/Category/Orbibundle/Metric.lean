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
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Invariant fibre metrics on orbibundles

Let `C` be a groupoid whose objects and total arrows are manifolds, such as a proper étale
presentation of an orbifold, and let `ρ` be an orbibundle structure on a real vector bundle `V`
over its objects (`TauCeti.Orbibundle`): every arrow `a : x ⟶ y` acts by a linear isomorphism
`V x → V y`, smoothly in the total arrow. A fibre metric on `V` descends to the orbifold when it is
**invariant**: every arrow acts isometrically, `g_y (a • v, a • w) = g_x (v, w)`. This file shows
that every orbibundle over a proper étale groupoid carries an invariant `C^n` metric
(`TauCeti.Orbibundle.exists_contMDiffRiemannianMetric_inner_act_act`).

The metric is an average over the arrows. A cutoff function `c` of the groupoid
(`TauCeti.Quiver.IsCutoff`) is a nonnegative function on the objects whose values at the targets of
the arrows out of each object `x` sum to `1`, with only finitely many of these values nonzero. For
a `C^n` metric `g` on `V`, the **cutoff average** (`TauCeti.Orbibundle.averageMetric`) is

`ĝ_x (v, w) = ∑_{a : x ⟶ y} c y · g_y (a • v, a • w)`,

the sum running over all arrows out of `x`, isotropy arrows included
(`TauCeti.Orbibundle.averageMetric_inner`).

* **It is a metric.** At each object it is a finite convex combination of the forms
  `(v, w) ↦ g_y (a • v, a • w)`, which are metrics on `V x` because `a` acts by a linear
  isomorphism. The conditions on a metric (symmetry, positivity and a bounded unit set) cut out a
  convex set of bilinear forms (`TauCeti.convex_setOfPred_symm_pos_isVonNBounded`).
* **It is invariant.** For an arrow `b : x ⟶ x'`, precomposition with `b` is a bijection from the
  arrows out of `x'` onto the arrows out of `x` preserving targets, and `a • b • v = (b ≫ a) • v`
  (`TauCeti.Orbibundle.averageMetric_inner_act_act`). Averaging fixes exactly the invariant metrics
  (`TauCeti.Orbibundle.averageMetric_eq_self_iff`), as the cutoff sums to `1`.
* **It is `C^n`.** Read in the trivialization of `V` at `x₀`, the value of `ĝ_y` on two local
  sections `y ↦ e⁻¹ v` and `y ↦ e⁻¹ w` is the sum of a function `f` on the total arrows over the
  arrows with source `y`. Since the source is a local diffeomorphism and the cutoff confines the
  support, near `x₀` this is a fixed finite sum of `f` composed with local inverses of the source
  (`IsLocalHomeomorph.eventually_finsum_mem_preimage_singleton_eq_sum`), and `f` is `C^n` because
  the action of the arrows is.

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

/-- A metric moved back along an arrow, `(v, w) ↦ g_y (a • v, a • w)`, satisfies the fibrewise
conditions on a metric: arrows act by linear isomorphisms. -/
private theorem precomp_comp_act_mem (g : ContMDiffRiemannianMetric I n F V) {x y : C}
    (a : x ⟶ y) :
    (ContinuousLinearMap.precomp ℝ (ρ.act a)).comp ((g.inner y).comp (ρ.act a)) ∈
      {q : V x →L[ℝ] V x →L[ℝ] ℝ | (∀ v w, q v w = q w v) ∧ (∀ v, v ≠ 0 → 0 < q v v) ∧
        Bornology.IsVonNBounded ℝ {v | q v v < 1}} := by
  refine ⟨fun v w ↦ g.symm y _ _, fun v hv ↦ g.pos y _ fun h ↦ hv ?_, ?_⟩
  · simpa using congrArg (ρ.act (inv a)) h
  · -- The unit set is the image of the unit set of `g_y` under the action of `inv a`.
    have hsub : {v : V x | g.inner y (ρ.act a v) (ρ.act a v) < 1} ⊆
        ρ.act (inv a) '' {u | g.inner y u u < 1} := fun v hv ↦ ⟨ρ.act a v, hv, by simp⟩
    exact ((g.isVonNBounded y).image (ρ.act (inv a))).subset hsub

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
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset)
      fun p hp ↦ hfin.mem_toFinset.2 fun h ↦ hp (by ext; simp [show c p.1 = 0 from h]),
    finsum_eq_sum_of_support_subset _ (s := hfin.toFinset)
      fun p hp ↦ hfin.mem_toFinset.2 fun h ↦ hp (by rw [show c p.1 = 0 from h, zero_mul])]
  simp

/-! ### Regularity of the cutoff average -/

variable [FiniteDimensional ℝ E] [T2Space C] [T2Space (Quiver.Total C)]
  [ContMDiffVectorBundle n F V I]

/-- The cutoff average `ĝ_y` evaluated on two local sections `y ↦ e⁻¹ v`, `y ↦ e⁻¹ w` of the
trivialization `e` of `V` at `x₀` is `C^n` at `x₀`. -/
private theorem contMDiffAt_finsum_inner_act_symmL (hc : Quiver.IsCutoff c) (hcs : CMDiff n c)
    (hs : IsLocalDiffeomorph J I n (Quiver.Total.left : Quiver.Total C → C))
    (ht : IsLocalDiffeomorph J I n (Quiver.Total.right : Quiver.Total C → C))
    (g : ContMDiffRiemannianMetric I n F V) (x₀ : C) (v w : F) :
    ContMDiffAt I 𝓘(ℝ) n (fun y ↦ ∑ᶠ p : Σ z, (y ⟶ z), c p.1 *
      g.inner p.1 (ρ.act p.2 ((trivializationAt F V x₀).symmL ℝ y v))
        (ρ.act p.2 ((trivializationAt F V x₀).symmL ℝ y w))) x₀ := by
  have : LocallyCompactSpace C := Manifold.locallyCompact_of_finiteDimensional I
  set e := trivializationAt F V x₀
  -- The local section `y ↦ e⁻¹ u` is `C^n` at every point of the base set of `e`.
  have hsec (u : F) {y₀ : C} (hy₀ : y₀ ∈ e.baseSet) :
      ContMDiffAt I (I.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F y (e.symmL ℝ y u)) y₀ := by
    refine (e.contMDiffAt_section_iff hy₀).2 ?_
    refine (contMDiffAt_const (c := u)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hy₀] with y hy
    simp [e.symmL_apply hy, e.apply_mk_symm hy]
  -- The summand, as a function on the total arrows.
  let f : Quiver.Total C → ℝ := fun a ↦ c a.right *
    g.inner a.right (ρ.act a.hom (e.symmL ℝ a.left v)) (ρ.act a.hom (e.symmL ℝ a.left w))
  -- It is `C^n` at every arrow with source in the base set of `e`.
  have hf (a₀ : Quiver.Total C) (ha₀ : a₀.left ∈ e.baseSet) : ContMDiffAt J 𝓘(ℝ) n f a₀ := by
    have hl := (hs a₀).contMDiffAt
    have hr := (ht a₀).contMDiffAt
    have hv := ρ.contMDiffAt_act_apply ((hsec v ha₀).comp a₀ hl) hr
    have hw := ρ.contMDiffAt_act_apply ((hsec w ha₀).comp a₀ hl) hr
    have hcoeff := (g.contMDiff _).comp a₀ hr
    exact (hcs.contMDiffAt.comp a₀ hr).mul (contMDiffAt_totalSpace_iff.mp
      (hcoeff.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial C ℝ) hv hw)).2
  -- Its support meets the arrows with source in a compact set in a compact set.
  have hsupp (L : Set C) (hL : IsCompact L) :
      IsCompact (Quiver.Total.left ⁻¹' L ∩ tsupport f) :=
    (hc.isCompact_preimage_left_inter_tsupport_comp ht.isLocalHomeomorph.continuous hL
      ).of_isClosed_subset ((hL.isClosed.preimage hs.isLocalHomeomorph.continuous).inter
        (isClosed_tsupport f)) (inter_subset_inter_right _ tsupport_mul_subset_left)
  -- Near `x₀`, the sum over the arrows with source `y` is a fixed finite sum of `f` composed with
  -- local inverses of the source.
  obtain ⟨S, hS, hev⟩ := hs.isLocalHomeomorph.eventually_finsum_mem_preimage_singleton_eq_sum
    (f := f) hsupp (σ := fun a ↦ (hs a).localInverse)
    (fun a ↦ (hs a).continuousAt_localInverse)
    (fun a ↦ (hs a).localInverse_left_inv (hs a).localInverse_mem_target)
    (fun a ↦ (hs a).localInverse_eventuallyEq_right) x₀
  have hsum : ContMDiffAt I 𝓘(ℝ) n (fun y ↦ ∑ a ∈ S, f ((hs a).localInverse y)) x₀ := by
    refine ContMDiffAt.sum fun a ha ↦ ?_
    have ha₀ : a.left ∈ e.baseSet := (hS a ha).symm ▸ mem_baseSet_trivializationAt F V x₀
    rw [← hS a ha]
    exact (hf a ha₀).comp_of_eq (hs a).contMDiffAt_localInverse
      ((hs a).localInverse_left_inv (hs a).localInverse_mem_target)
  refine hsum.congr_of_eventuallyEq (hev.mono fun y hy ↦ ?_)
  dsimp only
  rw [← hy, Quiver.Total.finsum_mem_preimage_left_singleton]

variable [FiniteDimensional ℝ F]

/-- The cutoff average of a metric is a `C^n` section of the bundle of bilinear forms. -/
private theorem contMDiff_finsum_smul_precomp_comp (hc : Quiver.IsCutoff c) (hcs : CMDiff n c)
    (hs : IsLocalDiffeomorph J I n (Quiver.Total.left : Quiver.Total C → C))
    (ht : IsLocalDiffeomorph J I n (Quiver.Total.right : Quiver.Total C → C))
    (g : ContMDiffRiemannianMetric I n F V) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ) y
        (∑ᶠ p : Σ z, (y ⟶ z), c p.1 •
          (ContinuousLinearMap.precomp ℝ (ρ.act p.2)).comp ((g.inner p.1).comp (ρ.act p.2)))) := by
  intro x₀
  set e := trivializationAt F V x₀
  -- In the trivialization at `x₀`, a bilinear form `q` on `V y` reads as
  -- `(v, w) ↦ q (e⁻¹ v) (e⁻¹ w)`.
  have hcoord (y : C) (hy : y ∈ e.baseSet) (q : V y →L[ℝ] V y →L[ℝ] ℝ) :
      (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ) (fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ) x₀ ⟨y, q⟩).2 =
        (ContinuousLinearMap.precomp ℝ (e.symmL ℝ y)).comp (q.comp (e.symmL ℝ y)) := by
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, hy, e]
  refine (contMDiffAt_section_iff x₀).2 (ContMDiffAt.congr_of_eventuallyEq ?_
    (Filter.eventually_of_mem (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x₀))
      fun y hy ↦ hcoord y hy _))
  -- Each of its values is `C^n`.
  refine contMDiffAt_clm_apply.2 fun v ↦ contMDiffAt_clm_apply.2 fun w ↦ ?_
  refine (contMDiffAt_finsum_inner_act_symmL ρ hc hcs hs ht g x₀ v w).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply]
  exact finsum_smul_precomp_comp_apply_apply ρ hc hs.isLocalHomeomorph g y _ _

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
  -- At each object the average is a convex combination of metrics moved by the arrows.
  have h (x : C) := (convex_setOfPred_symm_pos_isVonNBounded (V := V x)).finsum_mem
    (fun p : Σ y, (x ⟶ y) ↦ hc.nonneg p.1) (hc.finsum_sigma_eq_one x)
    (fun p _ ↦ precomp_comp_act_mem ρ g p.2)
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
  exact finsum_comp_equiv (Equiv.sigmaCongrRight fun _ ↦ (asIso b).homFromEquiv.symm)
    (f := fun p : Σ y, (x ⟶ y) ↦ c p.1 * g.inner p.1 (ρ.act p.2 v) (ρ.act p.2 w))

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
