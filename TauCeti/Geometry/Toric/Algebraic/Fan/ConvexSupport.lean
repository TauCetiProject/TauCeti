/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Fan.Basic
public import TauCeti.Geometry.Toric.Algebraic.Ray.Basic
import TauCeti.Geometry.Convex.Cone.ConvexUnion
import TauCeti.Geometry.Toric.Algebraic.Cone.Barycenter

/-!
# Fans with convex support

A fan with convex support is pure: its maximal cones are exactly the cones that span the same
subspace as the support, or equivalently those of the same dimension as the support. If the support
is a salient cone, then every ray of this cone belongs to the fan.

Convexity cannot be omitted: a fan can consist of the faces of a two-dimensional cone and one
further ray, which is then a maximal cone of smaller dimension.

## Main statements

* `TauCeti.Toric.Fan.maximal_of_support_subset_span`: in an arbitrary fan, a cone whose span
  contains the support is maximal.
* `TauCeti.Toric.Fan.maximal_iff_span_eq` and `TauCeti.Toric.Fan.maximal_iff_finrank_span_eq`: in a
  fan with convex support, the maximal cones are those with the span, or the dimension, of the
  support.
* `TauCeti.Toric.Fan.toPointedCone_mem_cones_of_support_eq`: every ray of a salient cone which is
  the support of a fan is a cone of the fan.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd ed., Cambridge University Press, 2012,
  §4.5.
* C. Defant, the repository `AxiomMath/EnumerativeCombinatorics`
  (<https://github.com/AxiomMath/EnumerativeCombinatorics>), commit `21382f1`, Apache-2.0. Its file
  `EnumerativeCombinatorics/Polyhedral/TriangulationPoset.lean` proves for triangulations of a cone
  that the maximal cones have full dimension (`IsTriangulation.coneDim_eq_of_maximal`).
-/

public section

namespace TauCeti.Toric.Fan

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} (Φ : Fan i)
  {σ : PointedCone ℝ V}

/-- A cone of a fan whose span contains the support of the fan is maximal. -/
theorem maximal_of_support_subset_span (hσ : σ ∈ Φ.cones)
    (h : Φ.support ⊆ Submodule.span ℝ (σ : Set V)) : Maximal (· ∈ Φ.cones) σ :=
  ⟨hσ, fun _ hτ hστ _ hx ↦
    (Φ.isFaceOf_of_le hτ hσ hστ).mem_of_mem_span hx (h (Φ.subset_support hτ hx))⟩

/-- **Purity.** In a fan with convex support, a cone is maximal if and only if it spans the same
subspace as the support. -/
theorem maximal_iff_span_eq (hΦ : Convex ℝ Φ.support) (hσ : σ ∈ Φ.cones) :
    Maximal (· ∈ Φ.cones) σ ↔ Submodule.span ℝ (σ : Set V) = Submodule.span ℝ Φ.support := by
  refine ⟨fun hmax ↦ le_antisymm (Submodule.span_mono (Φ.subset_support hσ))
    (Submodule.span_le.2 fun y hy ↦ ?_), fun hspan ↦
      Φ.maximal_of_support_subset_span hσ (Submodule.subset_span.trans hspan.ge)⟩
  have hσt := Φ.isToricCone hσ
  have hb := barycenter_mem Φ.lattice hσt
  rw [Φ.support_def] at hΦ
  obtain ⟨τ, hτ, hbτ, t, -, ht⟩ := hΦ.exists_mem_and_smul_add_mem_of_biUnion_pointedCone
    Φ.finite_cones (fun τ hτ ↦ (Φ.isToricCone hτ).fg) ⟨σ, hσ, hb⟩ (Φ.mem_support.1 hy)
  -- The cone `τ` contains the barycenter of `σ`, so it contains `σ`, and equals `σ` by maximality.
  have hτσ : τ ≤ σ := hmax.2 hτ
    ((barycenter_mem_iff_of_inf_isFaceOf Φ.lattice hσt (Φ.inf_isFaceOf_left hσ hτ)).1 hbτ)
  exact (Submodule.add_mem_iff_right _ (Submodule.smul_mem _ t (Submodule.subset_span hb))).1
    (Submodule.subset_span (hτσ ht))

/-- In a fan with convex support, a cone is maximal if and only if it has the dimension of the
support. -/
theorem maximal_iff_finrank_span_eq (hΦ : Convex ℝ Φ.support) (hσ : σ ∈ Φ.cones) :
    Maximal (· ∈ Φ.cones) σ ↔ Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) =
      Module.finrank ℝ (Submodule.span ℝ Φ.support) := by
  have := Φ.lattice.finiteDimensional
  rw [Φ.maximal_iff_span_eq hΦ hσ]
  exact ⟨fun h ↦ by rw [h],
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (Φ.subset_support hσ))⟩

/-- If the support of a fan is a salient cone, then every ray of this cone is a cone of the fan. -/
theorem toPointedCone_mem_cones_of_support_eq {C : PointedCone ℝ V} (h : Φ.support = C)
    (hC : (C : ConvexCone ℝ V).Salient) (ρ : ToricRay C) : ρ.toPointedCone ∈ Φ.cones := by
  obtain ⟨x, hx, hx0⟩ := ρ.exists_mem_ne_zero
  obtain ⟨σ, hσ, hxσ⟩ := Φ.mem_support.1 (h.ge (ρ.val.isFaceOf.le hx))
  -- The ray is contained in `σ`, hence a face of `σ`.
  have hρσ : ρ.toPointedCone ≤ σ :=
    ρ.toPointedCone_le_of_mem (hC.anti ρ.val.isFaceOf.le) hx hx0 hxσ
  exact Φ.mem_of_isFaceOf hσ
    (inf_eq_right.2 hρσ ▸ ρ.val.isFaceOf.inf_of_le ((Φ.subset_support hσ).trans h.le))

end TauCeti.Toric.Fan
