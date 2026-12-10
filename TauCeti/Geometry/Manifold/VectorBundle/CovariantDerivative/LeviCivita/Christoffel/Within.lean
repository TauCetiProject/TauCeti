/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.MetricSpace.Holder

/-!
# Christoffel symbols of a strong metric with derivatives within a set

The Christoffel formula `christoffelSecondKindOfJet` raises an index with the inverse of the
metric value, read as a map into the continuous dual. This file introduces the Christoffel symbols
`christoffelSecondKindWithin` built from the derivative of the metric within a set, as needed in
the charts of a manifold with boundary or corners, where the chart metric is only defined near the
chart image of a point within the range of the model. Their metric identities hold when the metric
value is invertible, with no finite dimensionality: on a Banach space this is the strongness of
the metric, and in finite dimensions it is nondegeneracy.

For a field `g` of bilinear forms on a set `s`, symmetric near a point `x` of `s` at which `s` has
unique derivatives and with `g x` invertible, the Christoffel symbols `Γ` within `s` are symmetric
and satisfy the coordinate form `Dg(u)(v, w) = g(Γ(u, v), w) + g(v, Γ(u, w))` of metric
compatibility. These are the coordinate facts behind the Levi-Civita connection of a strong
metric on a Banach manifold.

The Christoffel symbols depend smoothly on the first jet `(g y, Dg y)` of the metric where its
value is invertible, so they are as regular as that jet. For `C^m` metrics this gives `C^(m - 1)`
Christoffel symbols. In low regularity, on a convex set such as the range of a model with corners,
a metric of class `C^{1,α}` near `x`, with `0 < α ≤ 1`, has `α`-Hölder Christoffel symbols near `x`;
in particular a metric of class `C^{1,1}`, whose derivative is locally Lipschitz, has locally
Lipschitz Christoffel symbols, the hypothesis under which the geodesic equation
`c'' + Γ(c', c') = 0` has unique solutions.

## Main definitions and results

* `TauCeti.Manifold.christoffelSecondKindWithin`: the Christoffel symbols with the derivative of
  the metric taken within a set.
* `TauCeti.Manifold.apply_christoffelSecondKindWithin`,
  `TauCeti.Manifold.christoffelSecondKindWithin_comm` and
  `TauCeti.Manifold.fderivWithin_apply_eq_christoffelSecondKindWithin_add`: lowering their index,
  their symmetry and metric compatibility.
* `ContDiffWithinAt.christoffelSecondKindWithin`: on a Banach space they are `C^n` within the set
  where the metric is `C^(n + 1)` and invertible.
* `TauCeti.Manifold.exists_holderOnWith_christoffelSecondKindWithin`: on a convex set, the
  Christoffel symbols of a metric of class `C^{1,α}` are `α`-Hölder near a point where the metric
  is invertible.
* `TauCeti.Manifold.exists_lipschitzOnWith_christoffelSecondKindWithin` and
  `TauCeti.Manifold.locallyLipschitzOn_christoffelSecondKindWithin`: the Christoffel symbols of a
  metric of class `C^{1,1}` are locally Lipschitz.

## References

* M. Bruveris, *Riemannian geometry for shape analysis and computational anatomy*,
  arXiv:1807.11290, §2.3, formula (1): the Christoffel symbols of a strong metric on a Banach
  space, obtained with the inverse of the flat map.
-/

public section

noncomputable section

open Filter ContinuousLinearMap
open scoped NNReal Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}

/-- **The Christoffel symbols of the second kind within a set**: the Christoffel formula on the
value of `g` at `x` and its derivative within `s` at `x`. In the chart of a manifold with boundary
or corners, `s` is the range of the model. -/
def christoffelSecondKindWithin (g : E → E →L[ℝ] E →L[ℝ] ℝ) (s : Set E) (x : E) :
    E →L[ℝ] E →L[ℝ] E :=
  christoffelSecondKindOfJet (g x, fderivWithin ℝ g s x)

/-- The Christoffel symbols within a set depend only on the metric value and its derivative
within the set. -/
theorem christoffelSecondKindWithin_def (g : E → E →L[ℝ] E →L[ℝ] ℝ) (s : Set E) (x : E) :
    christoffelSecondKindWithin g s x = christoffelSecondKindOfJet (g x, fderivWithin ℝ g s x) :=
  (rfl)

/-- The Christoffel symbols within the whole space are the Christoffel symbols. -/
@[simp]
theorem christoffelSecondKindWithin_univ (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) :
    christoffelSecondKindWithin g Set.univ x = christoffelSecondKind g x := by
  rw [christoffelSecondKindWithin_def, christoffelSecondKind_def, fderivWithin_univ]

/-- Lowering the index of the Christoffel symbols within a set, at a point where the metric value
is invertible: `g(Γ(u, v), w) = (Dg(u)(v, w) + Dg(v)(u, w) - Dg(w)(u, v)) / 2`, for the derivative
`Dg` of `g` within the set. -/
@[simp]
theorem apply_christoffelSecondKindWithin {s : Set E} (hinv : (g x).IsInvertible) (u v w : E) :
    g x (christoffelSecondKindWithin g s x u v) w =
      (fderivWithin ℝ g s x u v w + fderivWithin ℝ g s x v u w -
        fderivWithin ℝ g s x w u v) / 2 :=
  apply_christoffelSecondKindOfJet (j := (g x, fderivWithin ℝ g s x)) hinv u v w

/-- The Christoffel symbols within a set of a metric are symmetric at a point where the set has
unique derivatives. -/
theorem christoffelSecondKindWithin_comm {s : Set E} (hs : UniqueDiffWithinAt ℝ s x)
    (hsymm : ∀ᶠ y in 𝓝[s] x, (g y).toBilinForm.IsSymm) (u v : E) :
    christoffelSecondKindWithin g s x u v = christoffelSecondKindWithin g s x v u :=
  christoffelSecondKindOfJet_comm
    (fun a b c ↦ fderivWithin_apply_apply_comm hs
      (hsymm.mono fun _ h ↦ isSymm_toBilinForm_iff.1 h b c) a) u v

/-- **Metric compatibility within a set.** At a point of `s` where `s` has unique derivatives and
the value of the metric is invertible as a map into the continuous dual, the derivative within `s`
of a metric symmetric near the point is `Dg(u)(v, w) = g(Γ(u, v), w) + g(v, Γ(u, w))`, for the
Christoffel symbols `Γ` within `s`. No finite dimensionality is needed. -/
theorem fderivWithin_apply_eq_christoffelSecondKindWithin_add {s : Set E}
    (hs : UniqueDiffWithinAt ℝ s x) (hx : x ∈ s)
    (hsymm : ∀ᶠ y in 𝓝[s] x, (g y).toBilinForm.IsSymm) (hinv : (g x).IsInvertible)
    (u v w : E) :
    fderivWithin ℝ g s x u v w =
      g x (christoffelSecondKindWithin g s x u v) w +
        g x v (christoffelSecondKindWithin g s x u w) :=
  snd_apply_eq_apply_christoffelSecondKindOfJet_add (j := (g x, fderivWithin ℝ g s x)) hinv
    (isSymm_toBilinForm_iff.1 (hsymm.self_of_nhdsWithin hx))
    (fun a b c ↦ fderivWithin_apply_apply_comm hs
      (hsymm.mono fun _ h ↦ isSymm_toBilinForm_iff.1 h b c) a) u v w

/-- **Regularity of the Christoffel symbols within a set.** On a Banach space, if a set `s` has
unique derivatives at each of its points and a field of bilinear forms `g` is `C^m` within `s` at a
point `x ∈ s` where `g x` is invertible, then its Christoffel symbols within `s` are `C^n` within
`s` at `x`, for `n + 1 ≤ m`. -/
theorem _root_.ContDiffWithinAt.christoffelSecondKindWithin [CompleteSpace E] {s : Set E}
    {m n : WithTop ℕ∞} (hg : ContDiffWithinAt ℝ m g s x) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hnm : n + 1 ≤ m) (hinv : (g x).IsInvertible) :
    ContDiffWithinAt ℝ n (TauCeti.Manifold.christoffelSecondKindWithin g s) s x := by
  -- Fix the canonical target-space instances before synthesizing the derivative-space layer.
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  rw [show TauCeti.Manifold.christoffelSecondKindWithin g s = fun y ↦
    christoffelSecondKindOfJet (g y, fderivWithin ℝ g s y) from
      funext (christoffelSecondKindWithin_def g s)]
  exact (hinv.contDiffAt_christoffelSecondKindOfJet
    (j := (g x, fderivWithin ℝ g s x))).comp_contDiffWithinAt
      (f := fun y ↦ (g y, fderivWithin ℝ g s y)) x
      ((hg.of_le (le_self_add.trans hnm)).prodMk (hg.fderivWithin_right hs hnm hx))

/-! ### Hölder and Lipschitz Christoffel symbols -/

section Holder

-- Use the canonical bilinear-space instances cached for jet regularity: synthesizing the metric on
-- the next operator-space layer, where the derivative of the metric lives, fails otherwise.
attribute [local instance] christoffelBilinearNormedAddCommGroup christoffelBilinearNormedSpace

/-- **Hölder continuity of the Christoffel symbols of a `C^{1,α}` metric.** On a Banach space, let
`s` be convex, and let a field of bilinear forms `g` be `C¹` within `s` at a point `x ∈ s` where
`g x` is invertible. If the derivative of `g` within `s` is `α`-Hölder on a neighbourhood of `x`
within `s`, for `0 < α ≤ 1`, then so are the Christoffel symbols of `g` within `s`. -/
theorem exists_holderOnWith_christoffelSecondKindWithin [CompleteSpace E] {s t : Set E}
    {C α : ℝ≥0} (hs : Convex ℝ s) (hx : x ∈ s) (hg : ContDiffWithinAt ℝ 1 g s x)
    (hinv : (g x).IsInvertible) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (ht : t ∈ 𝓝[s] x)
    (hDg : HolderOnWith C α (fderivWithin ℝ g s) t) :
    ∃ C' : ℝ≥0, ∃ u ∈ 𝓝[s] x, HolderOnWith C' α (christoffelSecondKindWithin g s) u := by
  -- The Christoffel formula is Lipschitz near the first jet of `g` at `x`, and `g` is Lipschitz
  -- near `x` within the convex set `s`.
  obtain ⟨K, U, hU, hΦ⟩ := (hinv.contDiffAt_christoffelSecondKindOfJet (n := 1)
    (j := (g x, fderivWithin ℝ g s x))).exists_lipschitzOnWith
  obtain ⟨L, V, hV, hgL⟩ := hg.exists_lipschitzOnWith hs
  -- The first jet `y ↦ (g y, Dg y)` is continuous within `s` at `x`, so it maps a neighbourhood
  -- of `x` within `s` into `U`.
  have hJ : ContinuousWithinAt (fun y ↦ (g y, fderivWithin ℝ g s y)) s x :=
    hg.continuousWithinAt.prodMk (((hDg.continuousOn hα₀) x
      (mem_of_mem_nhdsWithin hx ht)).mono_of_mem_nhdsWithin ht)
  set u := t ∩ V ∩ (fun y ↦ (g y, fderivWithin ℝ g s y)) ⁻¹' U ∩ Metric.ball x 1
  have hu : u ∈ 𝓝[s] x := inter_mem (inter_mem (inter_mem ht hV) (hJ.preimage_mem_nhdsWithin hU))
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x one_pos))
  -- On the bounded set `u` the Lipschitz map `g` is `α`-Hölder, and so is the first jet.
  have hbdd : ∀ y ∈ u, ∀ z ∈ u, edist y z ≤ (2 : ℝ≥0) := fun y hy z hz ↦ by
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ((dist_triangle_right y z x).trans ?_)
    have := Metric.mem_ball.1 hy.2
    have := Metric.mem_ball.1 hz.2
    push_cast
    linarith
  have hgα := (holderOnWith_one.2 (hgL.mono fun _ (hy : _ ∈ u) ↦ hy.1.1.2)).of_le hbdd hα₁
  have hJα := hgα.prodMk (hDg.mono fun _ (hy : _ ∈ u) ↦ hy.1.1.1)
  have h := (holderOnWith_one.2 hΦ).comp hJα fun _ (hy : _ ∈ u) ↦ hy.1.2
  rw [NNReal.coe_one, NNReal.rpow_one, one_mul] at h
  rw [show christoffelSecondKindWithin g s = fun y ↦
    christoffelSecondKindOfJet (g y, fderivWithin ℝ g s y) from
      funext (christoffelSecondKindWithin_def g s)]
  exact ⟨_, u, hu, h⟩

/-- **The Christoffel symbols of a `C^{1,1}` metric are Lipschitz near a point.** On a Banach
space, let `s` be convex, and let a field of bilinear forms `g` be `C¹` within `s` at a point
`x ∈ s` where `g x` is invertible. If the derivative of `g` within `s` is Lipschitz on a
neighbourhood of `x` within `s`, then so are the Christoffel symbols of `g` within `s`. -/
theorem exists_lipschitzOnWith_christoffelSecondKindWithin [CompleteSpace E] {s t : Set E}
    {C : ℝ≥0} (hs : Convex ℝ s) (hx : x ∈ s) (hg : ContDiffWithinAt ℝ 1 g s x)
    (hinv : (g x).IsInvertible) (ht : t ∈ 𝓝[s] x)
    (hDg : LipschitzOnWith C (fderivWithin ℝ g s) t) :
    ∃ K : ℝ≥0, ∃ u ∈ 𝓝[s] x, LipschitzOnWith K (christoffelSecondKindWithin g s) u := by
  obtain ⟨K, u, hu, h⟩ := exists_holderOnWith_christoffelSecondKindWithin hs hx hg hinv one_pos
    le_rfl ht (holderOnWith_one.2 hDg)
  exact ⟨K, u, hu, holderOnWith_one.1 h⟩

/-- **The Christoffel symbols of a `C^{1,1}` metric are locally Lipschitz.** On a Banach space, let
`g` be a field of bilinear forms of class `C¹` on a convex set `s`, invertible at every point of
`s`, whose derivative within `s` is locally Lipschitz on `s`. Then the Christoffel symbols of `g`
within `s` are locally Lipschitz on `s`. -/
theorem locallyLipschitzOn_christoffelSecondKindWithin [CompleteSpace E] {s : Set E}
    (hs : Convex ℝ s) (hg : ContDiffOn ℝ 1 g s) (hinv : ∀ x ∈ s, (g x).IsInvertible)
    (hDg : LocallyLipschitzOn s (fderivWithin ℝ g s)) :
    LocallyLipschitzOn s (christoffelSecondKindWithin g s) := fun x hx ↦ by
  obtain ⟨C, t, ht, h⟩ := hDg hx
  exact exists_lipschitzOnWith_christoffelSecondKindWithin hs hx (hg x hx) (hinv x hx) ht h

end Holder

end TauCeti.Manifold
