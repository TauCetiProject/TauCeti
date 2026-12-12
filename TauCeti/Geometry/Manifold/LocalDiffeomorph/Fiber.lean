/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Logic.Function.Fiber

/-!
# Descent of local diffeomorphisms along fibres

If two surjective local diffeomorphisms have identical fibres, their codomains are
diffeomorphic. The induced diffeomorphism sends the image of each representative under
the first map to its image under the second.

## References

* [LeanEval Poincaré formalization](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Function
open scoped ContDiff Manifold

noncomputable section

namespace IsLocalDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {U V W : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {G H K : Type*} [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  {L : ModelWithCorners 𝕜 U G} {I : ModelWithCorners 𝕜 V H} {J : ModelWithCorners 𝕜 W K}
  {A : Type*} [TopologicalSpace A] [ChartedSpace G A]
  {X Y : Type*} [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace K Y]
  {p : A → X} {q : A → Y} {m : ℕ∞ω} (hp : Surjective p)

/-- Descent of a local diffeomorphism along a surjective local diffeomorphism of the same
regularity is again a local diffeomorphism, provided it is constant on the fibres. -/
theorem sameFibres_isLocalDiffeomorph (h : ∀ a b, p a = p b → q a = q b)
    (hpl : IsLocalDiffeomorph L I m p)
    (hql : IsLocalDiffeomorph L J m q) : IsLocalDiffeomorph I J m (q ∘ surjInv hp) := by
  intro y
  obtain ⟨a, ha⟩ := hp y
  rw [← ha]
  have hcomp : IsLocalDiffeomorphAt L J m ((q ∘ surjInv hp) ∘ p) a := by
    rw [sameFibres_comp hp h]
    exact hql a
  exact hcomp.of_comp_right (hpl a)

/-- Two surjective local diffeomorphisms with identical fibres induce a diffeomorphism
between their codomains. -/
def diffeomorphOfSameFibres (h : ∀ a b, q a = q b ↔ p a = p b)
    (hq : Surjective q) (hpl : IsLocalDiffeomorph L I m p)
    (hql : IsLocalDiffeomorph L J m q) : X ≃ₘ^m⟮I, J⟯ Y :=
  (sameFibres_isLocalDiffeomorph hp (fun a b ↦ (h a b).2) hpl hql).diffeomorphOfBijective
    (sameFibres_bijective hp hq h)

/-- On the image of a representative under the first map, the induced diffeomorphism
applies the second map to that representative. -/
@[simp]
theorem diffeomorphOfSameFibres_apply (h : ∀ a b, q a = q b ↔ p a = p b)
    (hq : Surjective q)
    (hpl : IsLocalDiffeomorph L I m p) (hql : IsLocalDiffeomorph L J m q) (a : A) :
    diffeomorphOfSameFibres hp h hq hpl hql (p a) = q a := by
  rw [diffeomorphOfSameFibres, IsLocalDiffeomorph.coe_diffeomorphOfBijective]
  exact congrFun (sameFibres_comp hp fun i j ↦ (h i j).2) a

/-- The inverse descent diffeomorphism takes the second image back to the first. -/
@[simp]
theorem diffeomorphOfSameFibres_symm_apply (h : ∀ a b, q a = q b ↔ p a = p b)
    (hq : Surjective q) (hpl : IsLocalDiffeomorph L I m p)
    (hql : IsLocalDiffeomorph L J m q) (a : A) :
    (diffeomorphOfSameFibres hp h hq hpl hql).symm (q a) = p a := by
  rw [← diffeomorphOfSameFibres_apply hp h hq hpl hql a, Diffeomorph.symm_apply_apply]

end IsLocalDiffeomorph

end
