/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Topology.Algebra.Module.BilinearForm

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

## Main definitions and results

* `TauCeti.Manifold.christoffelSecondKindWithin`: the Christoffel symbols with the derivative of
  the metric taken within a set.
* `TauCeti.Manifold.apply_christoffelSecondKindWithin`,
  `TauCeti.Manifold.christoffelSecondKindWithin_comm` and
  `TauCeti.Manifold.fderivWithin_apply_eq_christoffelSecondKindWithin_add`: lowering their index,
  their symmetry and metric compatibility.
* `ContDiffWithinAt.christoffelSecondKindWithin`: on a Banach space they are `C^n` within the set
  where the metric is `C^(n + 1)` and invertible.

## References

* M. Bruveris, *Riemannian geometry for shape analysis and computational anatomy*,
  arXiv:1807.11290, §2.3, formula (1): the Christoffel symbols of a strong metric on a Banach
  space, obtained with the inverse of the flat map.
-/

public section

noncomputable section

open Filter ContinuousLinearMap
open scoped Topology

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

end TauCeti.Manifold
