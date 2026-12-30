/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.ModuliSpace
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
(`TauCeti.SymplecticForm.comp_neg_mem_connectingCylinderSet_iff`). On the moduli spaces it is a
homeomorphism (`TauCeti.SymplecticForm.reflectConnectingCylinderSpace`), restricted from the
reflection `TauCeti.SymplecticForm.reflectCylinderMaps` of all continuous maps on the cylinder.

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

section Maps

variable {X : Type*} [TopologicalSpace X]

/-- The **reflection** `u ↦ (z ↦ u (-z))` of the space of continuous maps on the cylinder, a
homeomorphism for the compact-open topology. It is its own inverse
(`TauCeti.SymplecticForm.reflectCylinderMaps_symm`). -/
noncomputable def reflectCylinderMaps : C(ℝ × ℝ, X) ≃ₜ C(ℝ × ℝ, X) :=
  (Homeomorph.neg (ℝ × ℝ)).arrowCongr (.refl X)

-- Mathlib has no lemma evaluating `Homeomorph.arrowCongr`, so its value is recorded here.
@[simp]
theorem reflectCylinderMaps_apply (u : C(ℝ × ℝ, X)) (z : ℝ × ℝ) :
    reflectCylinderMaps u z = u (-z) :=
  (rfl)

@[simp]
theorem reflectCylinderMaps_symm : (reflectCylinderMaps (X := X)).symm = reflectCylinderMaps :=
  Homeomorph.ext fun u ↦ reflectCylinderMaps.symm_apply_eq.2 <| ContinuousMap.ext fun z ↦ by simp

end Maps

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

/-- **The reflection of the moduli space of Floer cylinders.** For perturbations of period one in
`t`, the reflection `u ↦ (z ↦ u (-z))` is a homeomorphism from the space of Floer cylinders from
`t ↦ x₊(-t)` to `t ↦ x₋(-t)` for the reflected data `J(-z)`, `-K_s(-z)`, `-K_t(-z)` onto the space
of Floer cylinders from `x₋` to `x₊` for the data `(J, K_s, K_t)`. It is its own inverse, up to the
identification of the data reflected twice with the original ones
(`TauCeti.SymplecticForm.coe_reflectConnectingCylinderSpace_symm_apply`). -/
noncomputable def reflectConnectingCylinderSpace (hKs : ∀ s t, Ks (s, t + 1) = Ks (s, t))
    (hKt : ∀ s t, Kt (s, t + 1) = Kt (s, t)) :
    ω.connectingCylinderSpace (fun z ↦ J (-z)) (fun z y ↦ -Ks (-z) y) (fun z y ↦ -Kt (-z) y) B
        (fun t ↦ xp (-t)) (fun t ↦ xm (-t)) ≃ₜ
      ω.connectingCylinderSpace J Ks Kt B xm xp :=
  reflectCylinderMaps.subtype fun v ↦ by
    simp only [mem_connectingCylinderSpace]
    rw [← comp_neg_mem_connectingCylinderSet_iff hKs hKt]
    simp only [reflectCylinderMaps_apply, neg_neg]

@[simp]
theorem coe_reflectConnectingCylinderSpace_apply (hKs : ∀ s t, Ks (s, t + 1) = Ks (s, t))
    (hKt : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (v : ω.connectingCylinderSpace (fun z ↦ J (-z)) (fun z y ↦ -Ks (-z) y)
      (fun z y ↦ -Kt (-z) y) B (fun t ↦ xp (-t)) (fun t ↦ xm (-t))) (z : ℝ × ℝ) :
    (reflectConnectingCylinderSpace hKs hKt v).val z = v.val (-z) := by
  simp [reflectConnectingCylinderSpace]

@[simp]
theorem coe_reflectConnectingCylinderSpace_symm_apply (hKs : ∀ s t, Ks (s, t + 1) = Ks (s, t))
    (hKt : ∀ s t, Kt (s, t + 1) = Kt (s, t)) (v : ω.connectingCylinderSpace J Ks Kt B xm xp)
    (z : ℝ × ℝ) :
    ((reflectConnectingCylinderSpace hKs hKt).symm v).val z = v.val (-z) := by
  simp [reflectConnectingCylinderSpace]

end TauCeti.SymplecticForm
