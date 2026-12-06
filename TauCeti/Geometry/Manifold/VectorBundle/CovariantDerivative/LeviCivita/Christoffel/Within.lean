/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Christoffel symbols of a strong metric with derivatives within a set

The Christoffel formula `christoffelSecondKindOfJet` raises an index with the inverse of the
metric value, read as a map into the continuous dual. This file records its metric identities
under the hypothesis that this map is invertible, with no finite dimensionality: on a Banach
space this is the strongness of the metric, and in finite dimensions it is nondegeneracy. It also
introduces the Christoffel symbols `christoffelSecondKindWithin` built from the derivative of the
metric within a set, as needed in the charts of a manifold with boundary or corners, where the
chart metric is only defined near the chart image of a point within the range of the model.

For a field `g` of bilinear forms on a set `s`, symmetric near a point `x` of `s` at which `s` has
unique derivatives and with `g x` invertible, the Christoffel symbols `Γ` within `s` are symmetric
and satisfy the coordinate form `Dg(u)(v, w) = g(Γ(u, v), w) + g(v, Γ(u, w))` of metric
compatibility. These are the coordinate facts behind the Levi-Civita connection of a strong
metric on a Banach manifold.

## Main definitions and results

* `TauCeti.Manifold.christoffelSecondKindOfJet_comm`: the Christoffel formula is symmetric on a jet
  whose derivative component is symmetric.
* `TauCeti.Manifold.apply_christoffelSecondKindOfJet` and
  `TauCeti.Manifold.snd_apply_eq_apply_christoffelSecondKindOfJet_add`: lowering the index, and
  metric compatibility, at an invertible metric value.
* `TauCeti.fderivWithin_apply_apply_comm`: the derivative within a set of a field of symmetric
  bilinear maps takes symmetric values.
* `TauCeti.Manifold.christoffelSecondKindWithin`: the Christoffel symbols with the derivative of
  the metric taken within a set.
* `TauCeti.Manifold.christoffelSecondKindWithin_comm` and
  `TauCeti.Manifold.fderivWithin_apply_eq_christoffelSecondKindWithin_add`: their symmetry and
  metric compatibility.

## References

* M. Bruveris, *Riemannian geometry for shape analysis and computational anatomy*,
  arXiv:1807.11290, §2.3, formula (1): the Christoffel symbols of a strong metric on a Banach
  space, obtained with the inverse of the flat map.
-/

public section

noncomputable section

open Filter ContinuousLinearMap
open scoped Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- If a field `c` of bilinear maps takes symmetric values on a set `s` near a point `x` of `s` at
which `s` has unique derivatives, then so does each directional derivative of `c` within `s` at
`x`. -/
theorem fderivWithin_apply_apply_comm {c : E → F →L[𝕜] F →L[𝕜] G} {s : Set E} {x : E}
    (hs : UniqueDiffWithinAt 𝕜 s x) (hx : x ∈ s)
    (hc : ∀ᶠ y in 𝓝[s] x, ∀ v w, c y v w = c y w v) (u : E) (v w : F) :
    fderivWithin 𝕜 c s x u v w = fderivWithin 𝕜 c s x u w v := by
  by_cases hd : DifferentiableWithinAt 𝕜 c s x
  · -- Both sides are derivatives within `s` of functions of `y` which agree near `x` in `s`.
    have hderiv (a b : F) : fderivWithin 𝕜 (fun y ↦ c y a b) s x u =
        fderivWithin 𝕜 c s x u a b := by
      rw [((hd.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const a x s)).clm_apply
        (hasFDerivWithinAt_const b x s)).fderivWithin hs]
      simp
    have heq : (fun y ↦ c y v w) =ᶠ[𝓝[s] x] fun y ↦ c y w v := hc.mono fun y hy ↦ hy v w
    rw [← hderiv, ← hderiv, heq.fderivWithin_eq_of_mem hx]
  · simp [fderivWithin_zero_of_not_differentiableWithinAt hd]

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}

/-! ### The Christoffel formula at an invertible metric value -/

/-- The Christoffel formula is symmetric on a metric first jet whose derivative component is
symmetric in its last two arguments, as the derivative of a field of symmetric forms is. -/
theorem christoffelSecondKindOfJet_comm
    {j : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)}
    (hj : ∀ u v w, j.2 u v w = j.2 u w v) (u v : E) :
    christoffelSecondKindOfJet j u v = christoffelSecondKindOfJet j v u := by
  rw [christoffelSecondKindOfJet_apply, christoffelSecondKindOfJet_apply]
  congr 2
  ext w
  simp only [add_apply, sub_apply, flip_apply, hj w v u]
  abel

/-- Lowering the index of the Christoffel formula on a metric first jet with invertible metric
value gives the Christoffel symbols of the first kind of the jet. -/
theorem apply_christoffelSecondKindOfJet
    {j : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)} (hj : j.1.IsInvertible)
    (u v w : E) :
    j.1 (christoffelSecondKindOfJet j u v) w = (j.2 u v w + j.2 v u w - j.2 w u v) / 2 := by
  rw [christoffelSecondKindOfJet_apply, hj.self_apply_inverse]
  simp [div_eq_inv_mul]

/-- **Metric compatibility of the Christoffel formula on jets.** On a metric first jet `(G, D)`
with `G` symmetric and invertible as a map into the continuous dual, and `D` symmetric in its last
two arguments, the Christoffel formula `Γ` satisfies `D(u)(v, w) = G(Γ(u, v), w) + G(v, Γ(u, w))`.
-/
theorem snd_apply_eq_apply_christoffelSecondKindOfJet_add
    {j : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)} (hinv : j.1.IsInvertible)
    (h₁ : ∀ v w, j.1 v w = j.1 w v) (h₂ : ∀ u v w, j.2 u v w = j.2 u w v) (u v w : E) :
    j.2 u v w =
      j.1 (christoffelSecondKindOfJet j u v) w + j.1 v (christoffelSecondKindOfJet j u w) := by
  rw [h₁ v, apply_christoffelSecondKindOfJet hinv, apply_christoffelSecondKindOfJet hinv,
    h₂ u w v]
  ring

/-! ### Christoffel symbols with derivatives within a set -/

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

/-- The Christoffel symbols within a set of a metric are symmetric, at a point of the set where it
has unique derivatives. -/
theorem christoffelSecondKindWithin_comm {s : Set E} (hs : UniqueDiffWithinAt ℝ s x) (hx : x ∈ s)
    (hsymm : ∀ᶠ y in 𝓝[s] x, (g y).toBilinForm.IsSymm) (u v : E) :
    christoffelSecondKindWithin g s x u v = christoffelSecondKindWithin g s x v u :=
  christoffelSecondKindOfJet_comm
    (fderivWithin_apply_apply_comm hs hx (hsymm.mono fun _ ↦ isSymm_toBilinForm_iff.1)) u v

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
    (fderivWithin_apply_apply_comm hs hx (hsymm.mono fun _ ↦ isSymm_toBilinForm_iff.1)) u v w

end Manifold

end TauCeti
