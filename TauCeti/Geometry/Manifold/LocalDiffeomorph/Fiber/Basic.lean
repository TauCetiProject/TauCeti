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
# Descent of local diffeomorphisms along fibers

If two surjective local diffeomorphisms have identical fibers, their codomains are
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
  {p : A → X} {q : A → Y} {m : ℕ∞ω}

/-- Descent of a local diffeomorphism along a surjective local diffeomorphism of the same
regularity is again a local diffeomorphism, provided it is constant on the fibers. -/
theorem extend (hpl : IsLocalDiffeomorph L I m p) (hp : Surjective p)
    (h : FactorsThrough q p) (e' : X → Y)
    (hql : IsLocalDiffeomorph L J m q) : IsLocalDiffeomorph I J m (Function.extend p q e') := by
  intro y
  obtain ⟨a, ha⟩ := hp y
  rw [← ha]
  have hcomp : IsLocalDiffeomorphAt L J m (Function.extend p q e' ∘ p) a := by
    rw [h.extend_comp e']
    exact hql a
  exact hcomp.of_comp_right (hpl a)

variable (hp : Surjective p)

/-- Two surjective local diffeomorphisms with identical fibers induce a diffeomorphism
between their codomains. -/
def diffeomorphOfSameFibers (h : ∀ a b, q a = q b ↔ p a = p b)
    (hq : Surjective q) (hpl : IsLocalDiffeomorph L I m p)
    (hql : IsLocalDiffeomorph L J m q) : X ≃ₘ^m⟮I, J⟯ Y :=
  (hpl.extend hp (fun {a b} ↦ (h a b).2) (q ∘ surjInv hp)
    hql).diffeomorphOfBijective (hp.bijective_extend_of_same_fibers hq h _)

/-- On the image of a representative under the first map, the induced diffeomorphism
applies the second map to that representative. -/
@[simp]
theorem diffeomorphOfSameFibers_apply (h : ∀ a b, q a = q b ↔ p a = p b)
    (hq : Surjective q)
    (hpl : IsLocalDiffeomorph L I m p) (hql : IsLocalDiffeomorph L J m q) (a : A) :
    diffeomorphOfSameFibers hp h hq hpl hql (p a) = q a := by
  rw [diffeomorphOfSameFibers, IsLocalDiffeomorph.coe_diffeomorphOfBijective]
  have hfactor : FactorsThrough q p := fun {i j} ↦ (h i j).2
  exact hfactor.extend_apply _ a

/-- The inverse descent diffeomorphism takes the second image back to the first. -/
@[simp]
theorem diffeomorphOfSameFibers_symm_apply (h : ∀ a b, q a = q b ↔ p a = p b)
    (hq : Surjective q) (hpl : IsLocalDiffeomorph L I m p)
    (hql : IsLocalDiffeomorph L J m q) (a : A) :
    (diffeomorphOfSameFibers hp h hq hpl hql).symm (q a) = p a := by
  rw [← diffeomorphOfSameFibers_apply hp h hq hpl hql a, Diffeomorph.symm_apply_apply]

end IsLocalDiffeomorph

end
