/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import TauCeti.AlgebraicTopology.Singular.JordanBrouwer

/-!
# Jordan–Brouwer separation in finite-dimensional normed spaces

Use the one-point compactification to transfer spherical Jordan–Brouwer separation to a
finite-dimensional real normed space. The point at infinity lies in the closure of the
complement of the embedded sphere, so adjoining it preserves preconnectedness.
-/

public section

open Function Metric Module Set Topology
open scoped OnePoint

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The Jordan–Brouwer separation theorem** in a nontrivial finite-dimensional real normed
space `E`: the complement of the image of a continuous injection of the unit sphere of `E` into
`E` is not preconnected. -/
theorem not_isPreconnected_compl_range_sphere_of_injective [FiniteDimensional ℝ E] [Nontrivial E]
    {h : sphere (0 : E) 1 → E} (hc : Continuous h) (hi : Injective h) :
    ¬ IsPreconnected (range h)ᶜ := by
  let Φ : OnePoint E ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) 1 :=
    onePointEquivSphereOfFinrankEq (by simp)
  let h' : sphere (0 : E) 1 → sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) 1 :=
    fun v ↦ Φ (h v)
  have hJB := TauCeti.not_isPreconnected_compl_range_sphere (h := h') (by simp)
    (Φ.continuous.comp (OnePoint.continuous_coe.comp hc))
    (Φ.injective.comp (OnePoint.coe_injective.comp hi))
  intro hZ
  apply hJB
  have hK : IsClosed (((↑) : E → OnePoint E) '' range h) :=
    ((isCompact_range hc).image OnePoint.continuous_coe).isClosed
  have hinf : ∞ ∈ closure (((↑) : E → OnePoint E) '' (range h)ᶜ) := by
    refine mem_closure_iff.2 fun o ho hinfo ↦ ?_
    obtain ⟨_, ⟨hxo, hxK⟩, y, rfl⟩ := OnePoint.denseRange_coe.inter_open_nonempty _
      (ho.inter hK.isOpen_compl) ⟨∞, hinfo, fun ⟨y, _, hy⟩ ↦ OnePoint.coe_ne_infty y hy⟩
    exact ⟨_, hxo, y, fun hy ↦ hxK (mem_image_of_mem _ hy), rfl⟩
  have hpre : IsPreconnected (insert ∞ (((↑) : E → OnePoint E) '' (range h)ᶜ)) :=
    (hZ.image _ OnePoint.continuous_coe.continuousOn).subset_closure (subset_insert _ _)
      (insert_subset hinf subset_closure)
  have heq : Φ ⁻¹' (range h')ᶜ = insert ∞ (((↑) : E → OnePoint E) '' (range h)ᶜ) := by
    ext x
    induction x using OnePoint.rec with
    | infty => simp [h', Φ.injective.eq_iff]
    | coe y => simp [h', Φ.injective.eq_iff]
  rw [← Φ.image_preimage (range h')ᶜ, heq]
  exact hpre.image _ Φ.continuous.continuousOn

end TauCeti
