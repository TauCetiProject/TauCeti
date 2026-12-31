/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Connecting
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.Continuation.Reflection
import TauCeti.Topology.UniformSpace.UniformConvergence.Shift

/-!
# The reflection of Floer cylinders between two orbits

Let `(V, ω)` be a finite-dimensional symplectic vector space, and let `(J, K_s, K_t)` be Floer data
on the cylinder, with `K_s` and `K_t` of period one in `t`. The point reflection `z ↦ -z` of the
cylinder exchanges the ends. It takes the Floer cylinders from `x₋` to `x₊` for these data to the
Floer cylinders from `x₊(-t)` to `x₋(-t)` for the reflected data `J(-z)`, `-K_s(-z)`, `-K_t(-z)`,
and every such cylinder arises in this way
(`TauCeti.SymplecticForm.comp_neg_mem_connectingCylinderSet_iff`).

For a homotopy from `(H₋, J₋)` to `(H₊, J₊)`, the reflected data are a homotopy from
`(-H₊(-t), J₊(-t))` to `(-H₋(-t), J₋(-t))` (`TauCeti.Floer.IsCylindricalNearEnds.comp_neg`). So
statements about continuation cylinders near one end give statements about them near the other.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation cylinders.
-/

public section

open Function

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
  {B : Set V} {xm xp : ℝ → V} {u : ℝ × ℝ → V}

/-- **The reflection of a Floer cylinder between two orbits.** For perturbations of period one in
`t`, if `u` is a Floer cylinder from `x₋` to `x₊` for the data `(J, K_s, K_t)`, then `z ↦ u (-z)` is
one from `t ↦ x₊(-t)` to `t ↦ x₋(-t)` for the reflected data `J(-z)`, `-K_s(-z)`, `-K_t(-z)`. -/
theorem comp_neg_mem_connectingCylinderSet (hKs : ∀ s t, Ks (s, t + 1) = Ks (s, t))
    (hKt : ∀ s t, Kt (s, t + 1) = Kt (s, t)) (hu : u ∈ ω.connectingCylinderSet J Ks Kt B xm xp) :
    (fun z ↦ u (-z)) ∈ ω.connectingCylinderSet (fun z ↦ J (-z)) (fun z y ↦ -Ks (-z) y)
      (fun z y ↦ -Kt (-z) y) B (fun t ↦ xp (-t)) fun t ↦ xm (-t) := by
  obtain ⟨⟨E, hE⟩, hm, hp⟩ := mem_connectingCylinderSet.1 hu
  refine mem_connectingCylinderSet.2 ⟨⟨E, comp_neg_mem_floerCylinderSet hKs hKt hE⟩,
    tendstoUniformly_atBot_iff_atTop_comp_neg.2 ?_, tendstoUniformly_atBot_iff_atTop_comp_neg.1 hm⟩
  simpa using hp

/-- **The reflection of Floer cylinders between two orbits.** For perturbations of period one in
`t`, a map `u` is a Floer cylinder from `x₋` to `x₊` for the data `(J, K_s, K_t)` if and only if
`z ↦ u (-z)` is one from `t ↦ x₊(-t)` to `t ↦ x₋(-t)` for the reflected data `J(-z)`, `-K_s(-z)`,
`-K_t(-z)`. -/
theorem comp_neg_mem_connectingCylinderSet_iff (hKs : ∀ s t, Ks (s, t + 1) = Ks (s, t))
    (hKt : ∀ s t, Kt (s, t + 1) = Kt (s, t)) :
    (fun z ↦ u (-z)) ∈ ω.connectingCylinderSet (fun z ↦ J (-z)) (fun z y ↦ -Ks (-z) y)
        (fun z y ↦ -Kt (-z) y) B (fun t ↦ xp (-t)) (fun t ↦ xm (-t)) ↔
      u ∈ ω.connectingCylinderSet J Ks Kt B xm xp := by
  refine ⟨fun h ↦ ?_, comp_neg_mem_connectingCylinderSet hKs hKt⟩
  have hper {K : ℝ × ℝ → V → ℝ} (hK : ∀ s t, K (s, t + 1) = K (s, t)) (s t : ℝ) :
      (fun y ↦ -K (-(s, t + 1)) y) = fun y ↦ -K (-(s, t)) y :=
    Periodic.comp_neg (f := fun t y ↦ -K (-s, t) y) (fun t ↦ by simp only [hK]) t
  simpa only [neg_neg] using comp_neg_mem_connectingCylinderSet (hper hKs) (hper hKt) h

end TauCeti.SymplecticForm
