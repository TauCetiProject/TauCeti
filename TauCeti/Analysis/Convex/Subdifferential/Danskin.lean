/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Convex.DirectionalDerivative

import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.DualHull
import TauCeti.Analysis.Convex.Subdifferential.Bounded
import TauCeti.Analysis.Convex.Subdifferential.MaxFormula
import TauCeti.Analysis.Convex.Subgradient.Image
import TauCeti.Topology.Semicontinuity.CompactInfimum

/-!
# Danskin's theorem

Let `K` be a nonempty compact subset of a topological space `T` and let `φ : E → T → ℝ` be such
that `φ (·) t` is convex on `E` for every `t ∈ K` and `φ y (·)` is upper semicontinuous on `K` for
every `y`. The pointwise maximum `f y = ⨆ t : K, φ y t` is then a real convex function. An index
`t ∈ K` is *active* at `x` when `φ x t = f x`.

On an arbitrary real vector space `E`, the directional derivative of `f` at `x` is the largest
directional derivative of the functions `φ (·) t` over the active `t`. On a finite-dimensional
space, the subdifferential of `f` at `x` is the convex hull of the union of the subdifferentials of
the functions `φ (·) t` over the active `t`; the convex hull needs no closure. If the functions
`φ (·) t` with `t` active are differentiable at `x`, the subdifferential of `f` at `x` is the convex
hull of their derivatives: this is *Danskin's theorem*. No continuity of `φ` in both variables, or
of its derivative in `t`, is needed.

Subgradients are taken for the evaluation pairing of a normed space with its dual, and on an inner
product space also for the inner product.

## Main results

* `IsCompact.convexOn_iSup`: the maximum of a compact family of convex functions is convex.
* `IsCompact.isGreatest_dirDeriv_iSup`: the directional derivative of the maximum is the largest
  directional derivative over the active indices.
* `IsCompact.isGreatest_dirDeriv_iSup_fderiv` and `IsCompact.isGreatest_dirDeriv_iSup_gradient`:
  the same with derivatives and gradients of differentiable functions.
* `IsCompact.subdifferential_topDualPairing_flip_iSup_eq_convexHull_iUnion` and
  `IsCompact.subdifferential_innerₗ_iSup_eq_convexHull_iUnion`: the subdifferential of the maximum
  is the convex hull of the subdifferentials over the active indices.
* `IsCompact.subdifferential_topDualPairing_flip_iSup_eq_convexHull` and
  `IsCompact.subdifferential_iSup_eq_convexHull`: **Danskin's theorem**, for derivatives and for
  gradients.
* `IsCompact.hasFDerivAt_iSup` and `IsCompact.hasGradientAt_iSup`: if all active functions have the
  same derivative, or gradient, at `x`, then this is the derivative, or gradient, of the maximum
  at `x`.

Bounds for the Fréchet superdifferential of an infimum of a family that is not convex are in
`TauCeti.Analysis.Calculus.FrechetSubdifferential.Danskin`.

## References

* J.-B. Hiriart-Urruty and C. Lemaréchal, *Convex Analysis and Minimization Algorithms I*,
  Springer, 1993, Chapter VI, Theorem 4.4.2, p. 267, and Corollary 4.4.4, p. 269.
* J. M. Borwein and A. S. Lewis, *Convex Analysis and Nonlinear Optimization*, 2nd ed.,
  Springer, 2006, Proposition 2.3.2, p. 28.
* J. M. Danskin, *The Theory of Max-Min and Its Application to Weapons Allocation Problems*,
  Econometrics and Operations Research V, Springer, 1967, Chapter I.
-/

public section

open Filter Set Topology TauCeti

namespace IsCompact

variable {E T : Type*} [TopologicalSpace T] {K : Set T} {φ : E → T → ℝ}

section VectorSpace

variable [AddCommGroup E] [Module ℝ E]

/-- **A pointwise maximum of convex functions is convex.** Let `K` be a nonempty compact set, let
`φ (·) t` be convex on `s` for every `t ∈ K`, and let `φ y (·)` be upper semicontinuous on `K` for
every `y ∈ s`. Then `f y = ⨆ t : K, φ y t` is convex on `s`. -/
theorem convexOn_iSup {s : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (hconv : ∀ t ∈ K, ConvexOn ℝ s (φ · t)) (hφ : ∀ y ∈ s, UpperSemicontinuousOn (φ y) K) :
    ConvexOn ℝ s fun y ↦ ⨆ t : K, φ y t := by
  have : Nonempty K := hne.to_subtype
  refine ⟨(hconv _ hne.some_mem).1, fun y hy z hz a b ha hb hab ↦ ciSup_le fun t ↦ ?_⟩
  refine ((hconv t t.property).2 hy hz ha hb hab).trans ?_
  gcongr
  · exact (hφ y hy).le_iSup_of_mem hK t.property
  · exact (hφ z hz).le_iSup_of_mem hK t.property

/-- For every pairing, a subgradient at `x` of a member of the family that is active at `x` is a
subgradient of the supremum at `x`. -/
private theorem subdifferential_subset_subdifferential_iSup {F : Type*} [AddCommMonoid F]
    [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (hK : IsCompact K)
    (hφ : ∀ y, UpperSemicontinuousOn (φ y) K) {x : E} {t : T} (ht : t ∈ K)
    (hact : φ x t = ⨆ s : K, φ x s) :
    subdifferential B (fun y ↦ (φ y t : EReal)) x ⊆
      subdifferential B (fun y ↦ ((⨆ s : K, φ y s : ℝ) : EReal)) x :=
  subdifferential_subset_subdifferential_of_le B
    (fun y ↦ EReal.coe_le_coe_iff.2 ((hφ y).le_iSup_of_mem hK ht)) (EReal.coe_le_coe_iff.2 hact.ge)

/-- If the maximum `f` of a compact family satisfies `f x + s * c ≤ f (x + s • d)` for all `s > 0`,
then so does a single member of the family, with `f x` on the left. -/
private theorem exists_forall_iSup_add_mul_le (hK : IsCompact K) (hne : K.Nonempty)
    (hconv : ∀ t ∈ K, ConvexOn ℝ univ (φ · t)) (hφ : ∀ y, UpperSemicontinuousOn (φ y) K)
    {x d : E} {c : ℝ} (hc : ∀ s > 0, (⨆ t : K, φ x t) + s * c ≤ ⨆ t : K, φ (x + s • d) t) :
    ∃ t ∈ K, ∀ s > 0, (⨆ t : K, φ x t) + s * c ≤ φ (x + s • d) t := by
  set M := ⨆ t : K, φ x t
  -- By convexity, the inequality at `s` implies the inequality at every `s' ≥ s`.
  have hmono {t : T} (ht : t ∈ K) {s s' : ℝ} (hs : 0 < s) (hss' : s ≤ s')
      (h : M + s * c ≤ φ (x + s • d) t) : M + s' * c ≤ φ (x + s' • d) t := by
    have hs' : 0 < s' := hs.trans_le hss'
    have hle : φ x t ≤ M := (hφ x).le_iSup_of_mem hK ht
    have hcv := EReal.coe_le_coe_iff.1 <|
      (hconv t ht).convex_epigraph_coe.apply_add_smul_le_of_convex_epigraph
        (f := fun y ↦ (φ y t : EReal)) (d := d) (c := φ (x + s' • d) t)
        (EReal.coe_le_coe_iff.2 hle) le_rfl hs.le hss'
    refine le_of_mul_le_mul_left ?_ (div_pos hs hs')
    have hsc : s / s' * (s' * c) = s * c := by rw [← mul_assoc, div_mul_cancel₀ s hs'.ne']
    linarith
  -- So finitely many of the inequalities hold together, at a maximizer for the smallest `s`.
  by_contra! hcon
  have hdisj : Disjoint K (⋂ s ∈ Ioi (0 : ℝ), (fun t ↦ φ (x + s • d) t + -(s * c)) ⁻¹' Ici M) := by
    refine disjoint_left.2 fun t ht hmem ↦ ?_
    obtain ⟨s, hs, hlt⟩ := hcon t ht
    have h : M ≤ φ (x + s • d) t + -(s * c) := mem_iInter₂.1 hmem s hs
    linarith
  obtain ⟨u, hu⟩ := (UpperSemicontinuousOn.disjoint_biInter_preimage_Ici_iff_exists_finset hK
    fun s _ ↦ (hφ (x + s • d)).add upperSemicontinuousOn_const).1 hdisj
  have hune : u.Nonempty := by
    obtain ⟨t, ht⟩ := hne
    obtain ⟨s, hs, -⟩ := hu t ht
    exact ⟨s, hs⟩
  obtain ⟨s₀, -, hmin⟩ := u.exists_min_image (fun s ↦ (s : ℝ)) hune
  obtain ⟨t, ht, hmax⟩ := (hφ (x + (s₀ : ℝ) • d)).exists_mem_eq_iSup hK hne
  obtain ⟨s, hs, hlt⟩ := hu t ht
  have h := hmono ht s₀.property (hmin s hs) (hmax.symm ▸ hc s₀ s₀.property)
  linarith

/-- **The directional derivative of a pointwise maximum.** Let `K` be a nonempty compact set, let
`φ (·) t` be a real convex function on a real vector space for every `t ∈ K`, and let `φ y (·)` be
upper semicontinuous on `K` for every `y`. Then the directional derivative of
`f y = ⨆ t : K, φ y t` at `x` in the direction `d` is the greatest directional derivative of
`φ (·) t` at `x` in the direction `d` over the `t ∈ K` with `φ x t = f x`. -/
theorem isGreatest_dirDeriv_iSup (hK : IsCompact K) (hne : K.Nonempty)
    (hconv : ∀ t ∈ K, ConvexOn ℝ univ (φ · t)) (hφ : ∀ y, UpperSemicontinuousOn (φ y) K)
    (x d : E) :
    IsGreatest ((fun t ↦ dirDeriv (fun y ↦ (φ y t : EReal)) x d) ''
        {t | t ∈ K ∧ φ x t = ⨆ s : K, φ x s})
      (dirDeriv (fun y ↦ ((⨆ t : K, φ y t : ℝ) : EReal)) x d) := by
  set f : E → ℝ := fun y ↦ ⨆ t : K, φ y t
  have hquot (g : E → ℝ) (s : ℝ) : ((s⁻¹ : ℝ) : EReal) * ((g (x + s • d) : EReal) - g x) =
      ((s⁻¹ * (g (x + s • d) - g x) : ℝ) : EReal) := by
    rw [← EReal.coe_sub, ← EReal.coe_mul]
  have hupper : ∀ t ∈ {t | t ∈ K ∧ φ x t = f x},
      dirDeriv (fun y ↦ (φ y t : EReal)) x d ≤ dirDeriv (fun y ↦ (f y : EReal)) x d :=
    fun t ht ↦ dirDeriv_le_dirDeriv_of_le
      (fun y ↦ EReal.coe_le_coe_iff.2 ((hφ y).le_iSup_of_mem hK ht.1))
      (EReal.coe_le_coe_iff.2 ht.2.ge)
  suffices h : ∃ t ∈ {t | t ∈ K ∧ φ x t = f x},
      dirDeriv (fun y ↦ (f y : EReal)) x d ≤ dirDeriv (fun y ↦ (φ y t : EReal)) x d by
    obtain ⟨t, ht, hle⟩ := h
    exact ⟨⟨t, ht, (hupper t ht).antisymm hle⟩, forall_mem_image.2 hupper⟩
  rcases eq_or_ne (dirDeriv (fun y ↦ (f y : EReal)) x d) ⊥ with hbot | hbot
  · obtain ⟨t, ht⟩ := (hφ x).exists_mem_eq_iSup hK hne
    exact ⟨t, ht, hbot ▸ bot_le⟩
  have htop : dirDeriv (fun y ↦ (f y : EReal)) x d ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) ((dirDeriv_le one_pos).trans_eq (hquot f 1))
  set c := (dirDeriv (fun y ↦ (f y : EReal)) x d).toReal
  have hc : dirDeriv (fun y ↦ (f y : EReal)) x d = c := (EReal.coe_toReal htop hbot).symm
  -- Some `t ∈ K` satisfies `f x + s * c ≤ φ (x + s • d) t` for all `s > 0`.
  obtain ⟨t, ht, hle⟩ := hK.exists_forall_iSup_add_mul_le hne hconv hφ (x := x) (d := d) (c := c)
    fun s hs ↦ by
      have h := hc.symm.trans_le (dirDeriv_le hs)
      rw [hquot, EReal.coe_le_coe_iff, le_inv_mul_iff₀ hs] at h
      linarith
  -- It is active, as convexity along the segment from `x` to `x + d` shows when `s ↓ 0`.
  have hact : φ x t = f x := by
    refine ((hφ x).le_iSup_of_mem hK ht).antisymm ?_
    have hlim (a b : ℝ) : Tendsto (fun s : ℝ ↦ a + s * b) (𝓝[>] 0) (𝓝 a) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ a + s * b).tendsto' 0 a (by simp)).mono_left
        nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto (hlim (f x) c) (hlim (φ x t) (φ (x + d) t - φ x t)) ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with s hs
    have hcv := EReal.coe_le_coe_iff.1 <|
      (hconv t ht).convex_epigraph_coe.apply_add_smul_le_of_convex_epigraph
        (f := fun y ↦ (φ y t : EReal)) (x := x) (d := d) (t := 1) (c := φ (x + d) t)
        le_rfl (by simp) hs.1.le hs.2.le
    rw [div_one] at hcv
    linarith [hle s hs.1]
  refine ⟨t, ⟨ht, hact⟩, hc.trans_le (le_dirDeriv_iff.2 fun s hs ↦ ?_)⟩
  rw [hquot (φ · t), EReal.coe_le_coe_iff, le_inv_mul_iff₀ hs, hact]
  linarith [hle s hs]

end VectorSpace

section Normed

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The directional derivative of a maximum of differentiable functions.** In the situation of
`IsCompact.isGreatest_dirDeriv_iSup` on a real normed space, suppose that `φ (·) t` is
differentiable at `x` for every `t ∈ K` with `φ x t = f x`. Then the directional derivative of
`f y = ⨆ t : K, φ y t` at `x` in the direction `d` is the greatest value at `d` of the derivatives
of these functions at `x`. -/
theorem isGreatest_dirDeriv_iSup_fderiv (hK : IsCompact K) (hne : K.Nonempty)
    (hconv : ∀ t ∈ K, ConvexOn ℝ univ (φ · t)) (hφ : ∀ y, UpperSemicontinuousOn (φ y) K) {x : E}
    (hd : ∀ t ∈ K, φ x t = ⨆ s : K, φ x s → DifferentiableAt ℝ (φ · t) x) (d : E) :
    IsGreatest ((fun t ↦ (fderiv ℝ (φ · t) x d : EReal)) '' {t | t ∈ K ∧ φ x t = ⨆ s : K, φ x s})
      (dirDeriv (fun y ↦ ((⨆ t : K, φ y t : ℝ) : EReal)) x d) := by
  have heq : EqOn (fun t ↦ dirDeriv (fun y ↦ (φ y t : EReal)) x d)
      (fun t ↦ (fderiv ℝ (φ · t) x d : EReal)) {t | t ∈ K ∧ φ x t = ⨆ s : K, φ x s} :=
    fun t ht ↦ (hconv t ht.1).dirDeriv_eq_of_hasLineDerivAt
      ((hd t ht.1 ht.2).hasFDerivAt.hasLineDerivAt d)
  exact heq.image_eq ▸ hK.isGreatest_dirDeriv_iSup hne hconv hφ x d

variable [FiniteDimensional ℝ E]

/-- The subgradients at `x` of the members of a compact family that are active at `x` form a compact
set. -/
private theorem isCompact_iUnion_subdifferential (hK : IsCompact K)
    (hφ : ∀ y, UpperSemicontinuousOn (φ y) K) (x : E) :
    IsCompact (⋃ t ∈ {t | t ∈ K ∧ φ x t = ⨆ s : K, φ x s},
      subdifferential (topDualPairing ℝ E).flip (fun y ↦ (φ y t : EReal)) x) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : ProperSpace (StrongDual ℝ E) := FiniteDimensional.proper ℝ _
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  set f : E → ℝ := fun y ↦ ⨆ s : K, φ y s
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · -- The union is the projection of a closed set along the compact set `K`.
    have hcl : IsClosed {p : StrongDual ℝ E × K | ∀ y, f x + p.1 (y - x) ≤ φ y p.2} := by
      simp_rw [ofPred_forall]
      refine isClosed_iInter fun y ↦ ?_
      have husc : UpperSemicontinuous fun t : K ↦ φ y t := upperSemicontinuous_restrict_iff.2 (hφ y)
      exact husc.isClosed_hypograph.preimage
        (by fun_prop : Continuous fun p : StrongDual ℝ E × K ↦ (p.2, f x + p.1 (y - x)))
    convert isClosedMap_fst_of_compactSpace _ hcl using 1
    ext u
    simp only [mem_iUnion₂, mem_subdifferential_coe_iff, LinearMap.flip_apply,
      topDualPairing_apply]
    constructor
    · rintro ⟨t, ⟨ht, hact⟩, h⟩
      rw [show φ x t = f x from hact] at h
      exact ⟨(u, ⟨t, ht⟩), h, rfl⟩
    · rintro ⟨⟨u, t⟩, h, rfl⟩
      have hact : φ x t = f x := ((hφ x).le_iSup_of_mem hK t.property).antisymm
        (by simpa only [sub_self, map_zero, add_zero] using h x)
      exact ⟨t, ⟨t.property, hact⟩, fun y ↦ hact.symm ▸ h y⟩
  · -- Every member of the union is a subgradient of the maximum.
    refine (isBounded_subdifferential (f := fun y ↦ (f y : EReal)) (x := x)
      (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)).subset (iUnion₂_subset fun t ht ↦ ?_)
    exact subdifferential_subset_subdifferential_iSup _ hK hφ ht.1 ht.2

/-- **The subdifferential of a pointwise maximum.** Let `K` be a nonempty compact set, let
`φ (·) t` be a real convex function on a finite-dimensional real normed space for every `t ∈ K`,
and let `φ y (·)` be upper semicontinuous on `K` for every `y`. Then the subdifferential of
`f y = ⨆ t : K, φ y t` at `x` is the convex hull of the subdifferentials of `φ (·) t` at `x` over
the `t ∈ K` with `φ x t = f x`. -/
theorem subdifferential_topDualPairing_flip_iSup_eq_convexHull_iUnion (hK : IsCompact K)
    (hne : K.Nonempty) (hconv : ∀ t ∈ K, ConvexOn ℝ univ (φ · t))
    (hφ : ∀ y, UpperSemicontinuousOn (φ y) K) (x : E) :
    subdifferential (topDualPairing ℝ E).flip (fun y ↦ ((⨆ t : K, φ y t : ℝ) : EReal)) x =
      convexHull ℝ (⋃ t ∈ {t | t ∈ K ∧ φ x t = ⨆ s : K, φ x s},
        subdifferential (topDualPairing ℝ E).flip (fun y ↦ (φ y t : EReal)) x) := by
  refine Subset.antisymm (fun u hu ↦ ?_) (convexHull_min (iUnion₂_subset fun t ht ↦
    subdifferential_subset_subdifferential_iSup _ hK hφ ht.1 ht.2) (convex_subdifferential _ _ _))
  rw [← image_id (⋃ t ∈ _, _),
    (hK.isCompact_iUnion_subdifferential hφ x).mem_convexHull_image_iff_forall_exists_apply_le'
      fun d ↦ by fun_prop]
  intro d
  -- In the direction `d`, `u` is dominated by the directional derivative of an active function,
  -- which the max formula realizes as the value of one of its subgradients.
  obtain ⟨t, ht, htd⟩ := (hK.isGreatest_dirDeriv_iSup hne hconv hφ x d).1
  obtain ⟨v, hv, hvd⟩ := (isGreatest_dirDeriv_of_mem_interior (f := fun y ↦ (φ y t : EReal))
    (x := x) (hconv t ht.1).convex_epigraph_coe (EReal.coe_ne_bot _) (by simp) d).1
  refine ⟨v, mem_biUnion ht hv, EReal.coe_le_coe_iff.1 ?_⟩
  exact ((mem_subdifferential_iff_forall_le_dirDeriv _).1 hu d).trans_eq (htd.symm.trans hvd.symm)

/-- **Danskin's theorem**, for derivatives. Let `K` be a nonempty compact set, let `φ (·) t` be a
real convex function on a finite-dimensional real normed space for every `t ∈ K`, and let
`φ y (·)` be upper semicontinuous on `K` for every `y`. Suppose that `φ (·) t` is differentiable at
`x` for every `t ∈ K` with `φ x t = f x`, where `f y = ⨆ t : K, φ y t`. Then the subdifferential of
`f` at `x` is the convex hull of the derivatives of these functions at `x`. -/
theorem subdifferential_topDualPairing_flip_iSup_eq_convexHull (hK : IsCompact K)
    (hne : K.Nonempty) (hconv : ∀ t ∈ K, ConvexOn ℝ univ (φ · t))
    (hφ : ∀ y, UpperSemicontinuousOn (φ y) K) {x : E}
    (hd : ∀ t ∈ K, φ x t = ⨆ s : K, φ x s → DifferentiableAt ℝ (φ · t) x) :
    subdifferential (topDualPairing ℝ E).flip (fun y ↦ ((⨆ t : K, φ y t : ℝ) : EReal)) x =
      convexHull ℝ ((fun t ↦ fderiv ℝ (φ · t) x) '' {t | t ∈ K ∧ φ x t = ⨆ s : K, φ x s}) := by
  rw [hK.subdifferential_topDualPairing_flip_iSup_eq_convexHull_iUnion hne hconv hφ,
    ← biUnion_of_singleton ((fun t ↦ fderiv ℝ (φ · t) x) '' _), biUnion_image]
  congr 1
  refine iUnion₂_congr fun t ht ↦ ?_
  exact subdifferential_eq_singleton_of_hasFDerivAt (hconv t ht.1).convex_epigraph_coe
    (fun _ ↦ EReal.coe_ne_bot _) (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
    (by simpa only [EReal.toReal_coe] using (hd t ht.1 ht.2).hasFDerivAt)

end Normed

section InnerProduct

open InnerProductSpace RealInnerProductSpace

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The gradient form of `IsCompact.isGreatest_dirDeriv_iSup_fderiv` on a real Hilbert space: the
directional derivative of `f y = ⨆ t : K, φ y t` at `x` in the direction `d` is the greatest value
of `⟪d, ∇(φ (·) t) x⟫` over the `t ∈ K` with `φ x t = f x`. -/
theorem isGreatest_dirDeriv_iSup_gradient [CompleteSpace E] (hK : IsCompact K) (hne : K.Nonempty)
    (hconv : ∀ t ∈ K, ConvexOn ℝ univ (φ · t)) (hφ : ∀ y, UpperSemicontinuousOn (φ y) K) {x : E}
    (hd : ∀ t ∈ K, φ x t = ⨆ s : K, φ x s → DifferentiableAt ℝ (φ · t) x) (d : E) :
    IsGreatest ((fun t ↦ (⟪d, gradient (φ · t) x⟫ : EReal)) ''
        {t | t ∈ K ∧ φ x t = ⨆ s : K, φ x s})
      (dirDeriv (fun y ↦ ((⨆ t : K, φ y t : ℝ) : EReal)) x d) := by
  simpa only [← toDual_gradient, toDual_apply_apply, real_inner_comm] using
    hK.isGreatest_dirDeriv_iSup_fderiv hne hconv hφ hd d

variable [FiniteDimensional ℝ E]

/-- **The subdifferential of a pointwise maximum**, for the inner product: the statement of
`IsCompact.subdifferential_topDualPairing_flip_iSup_eq_convexHull_iUnion` on a finite-dimensional
real inner product space, with subgradients in the space itself. -/
theorem subdifferential_innerₗ_iSup_eq_convexHull_iUnion (hK : IsCompact K) (hne : K.Nonempty)
    (hconv : ∀ t ∈ K, ConvexOn ℝ univ (φ · t)) (hφ : ∀ y, UpperSemicontinuousOn (φ y) K) (x : E) :
    subdifferential (innerₗ E) (fun y ↦ ((⨆ t : K, φ y t : ℝ) : EReal)) x =
      convexHull ℝ (⋃ t ∈ {t | t ∈ K ∧ φ x t = ⨆ s : K, φ x s},
        subdifferential (innerₗ E) (fun y ↦ (φ y t : EReal)) x) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine (toDual ℝ E).injective.image_injective ?_
  have himg (s : Set E) : toDual ℝ E '' convexHull ℝ s = convexHull ℝ (toDual ℝ E '' s) :=
    (toDual ℝ E).toLinearEquiv.toLinearMap.image_convexHull s
  simp only [himg, image_iUnion₂, ← subdifferential_topDualPairing_flip_eq_image_toDual]
  exact hK.subdifferential_topDualPairing_flip_iSup_eq_convexHull_iUnion hne hconv hφ x

/-- **Danskin's theorem.** Let `K` be a nonempty compact set, let `φ (·) t` be a real convex
function on a finite-dimensional real inner product space for every `t ∈ K`, and let `φ y (·)` be
upper semicontinuous on `K` for every `y`. Suppose that `φ (·) t` is differentiable at `x` for every
`t ∈ K` with `φ x t = f x`, where `f y = ⨆ t : K, φ y t`. Then the subdifferential of `f` at `x` is
the convex hull of the gradients of these functions at `x`. -/
theorem subdifferential_iSup_eq_convexHull (hK : IsCompact K) (hne : K.Nonempty)
    (hconv : ∀ t ∈ K, ConvexOn ℝ univ (φ · t)) (hφ : ∀ y, UpperSemicontinuousOn (φ y) K) {x : E}
    (hd : ∀ t ∈ K, φ x t = ⨆ s : K, φ x s → DifferentiableAt ℝ (φ · t) x) :
    subdifferential (innerₗ E) (fun y ↦ ((⨆ t : K, φ y t : ℝ) : EReal)) x =
      convexHull ℝ ((fun t ↦ gradient (φ · t) x) '' {t | t ∈ K ∧ φ x t = ⨆ s : K, φ x s}) := by
  rw [hK.subdifferential_innerₗ_iSup_eq_convexHull_iUnion hne hconv hφ,
    ← biUnion_of_singleton ((fun t ↦ gradient (φ · t) x) '' _), biUnion_image]
  congr 1
  refine iUnion₂_congr fun t ht ↦ ?_
  exact subdifferential_eq_singleton_of_hasGradientAt (hconv t ht.1).convex_epigraph_coe
    (fun _ ↦ EReal.coe_ne_bot _) (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
    (by simpa only [EReal.toReal_coe] using (hd t ht.1 ht.2).hasGradientAt)

/-- The inner product space case of `IsCompact.hasFDerivAt_iSup`, from which the general case
follows by a linear change of variables. -/
private theorem hasGradientAt_iSup_of_forall (hK : IsCompact K) (hne : K.Nonempty)
    (hconv : ∀ t ∈ K, ConvexOn ℝ univ (φ · t)) (hφ : ∀ y, UpperSemicontinuousOn (φ y) K) {x g : E}
    (hg : ∀ t ∈ K, φ x t = ⨆ s : K, φ x s → HasGradientAt (φ · t) g x) :
    HasGradientAt (fun y ↦ ⨆ t : K, φ y t) g x := by
  have hf := hK.convexOn_iSup hne hconv fun y _ ↦ hφ y
  have hsub : subdifferential (innerₗ E) (fun y ↦ ((⨆ t : K, φ y t : ℝ) : EReal)) x = {g} := by
    have himg : (fun t ↦ gradient (φ · t) x) '' {t | t ∈ K ∧ φ x t = ⨆ s : K, φ x s} = {g} := by
      obtain ⟨t, ht⟩ := (hφ x).exists_mem_eq_iSup hK hne
      refine eq_singleton_iff_unique_mem.2 ⟨⟨t, ht, (hg t ht.1 ht.2).gradient⟩, ?_⟩
      exact forall_mem_image.2 fun t ht ↦ (hg t ht.1 ht.2).gradient
    rw [hK.subdifferential_iSup_eq_convexHull hne hconv hφ
      fun t ht hact ↦ (hg t ht hact).differentiableAt, himg, convexHull_singleton]
  have hdiff := (differentiableAt_toReal_iff_subsingleton_subdifferential hf.convex_epigraph_coe
    (fun _ ↦ EReal.coe_ne_bot _) (x := x) (by simp)).2 (hsub ▸ subsingleton_singleton)
  simpa only [EReal.toReal_coe] using hasGradientAt_toReal_of_mem_subdifferential
    (hsub ▸ mem_singleton g) (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) hdiff

end InnerProduct

section Differentiability

/-- **The derivative of a maximum whose active functions share a derivative.** In the situation of
`IsCompact.subdifferential_topDualPairing_flip_iSup_eq_convexHull`, if every `φ (·) t` with `t ∈ K`
and `φ x t = f x` has the derivative `f'` at `x`, for instance because there is only one such `t`,
then `f y = ⨆ t : K, φ y t` has the derivative `f'` at `x`. -/
theorem hasFDerivAt_iSup [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hK : IsCompact K) (hne : K.Nonempty) (hconv : ∀ t ∈ K, ConvexOn ℝ univ (φ · t))
    (hφ : ∀ y, UpperSemicontinuousOn (φ y) K) {x : E} {f' : StrongDual ℝ E}
    (hd : ∀ t ∈ K, φ x t = ⨆ s : K, φ x s → HasFDerivAt (φ · t) f' x) :
    HasFDerivAt (fun y ↦ ⨆ t : K, φ y t) f' x := by
  -- Transport the family to Euclidean space, where the subdifferential of the maximum at a point
  -- is a singleton and Rockafellar's criterion applies.
  let e := toEuclidean (E := E)
  obtain ⟨x, rfl⟩ := e.symm.surjective x
  refine e.symm.comp_right_hasFDerivAt_iff.1 ?_
  have h := hK.hasGradientAt_iSup_of_forall (φ := fun y ↦ φ (e.symm y)) (x := x)
    (g := (InnerProductSpace.toDual ℝ _).symm (f'.comp e.symm.toContinuousLinearMap)) hne
    (fun t ht ↦ (hconv t ht).comp_linearMap e.symm.toLinearMap) (fun y ↦ hφ (e.symm y))
    fun t ht hact ↦ by
      rw [hasGradientAt_iff_hasFDerivAt, LinearIsometryEquiv.apply_symm_apply]
      exact e.symm.comp_right_hasFDerivAt_iff.2 (hd t ht hact)
  rwa [hasGradientAt_iff_hasFDerivAt, LinearIsometryEquiv.apply_symm_apply] at h

/-- **The gradient of a maximum whose active functions share a gradient.** In the situation of
`IsCompact.subdifferential_iSup_eq_convexHull`, if every `φ (·) t` with `t ∈ K` and `φ x t = f x`
has the gradient `g` at `x`, for instance because there is only one such `t`, then
`f y = ⨆ t : K, φ y t` has the gradient `g` at `x`. -/
theorem hasGradientAt_iSup [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hK : IsCompact K) (hne : K.Nonempty) (hconv : ∀ t ∈ K, ConvexOn ℝ univ (φ · t))
    (hφ : ∀ y, UpperSemicontinuousOn (φ y) K) {x g : E}
    (hg : ∀ t ∈ K, φ x t = ⨆ s : K, φ x s → HasGradientAt (φ · t) g x) :
    HasGradientAt (fun y ↦ ⨆ t : K, φ y t) g x :=
  hasGradientAt_iff_hasFDerivAt.2 <| hK.hasFDerivAt_iSup hne hconv hφ fun t ht hact ↦
    (hg t ht hact).hasFDerivAt

end Differentiability

end IsCompact
