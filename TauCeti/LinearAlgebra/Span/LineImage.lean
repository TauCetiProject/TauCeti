/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Spans with one-dimensional image

If a linear map sends every generator to a multiple of a fixed vector, it sends
their span into the line through that vector. If the generators form a finite
independent family and the image is the entire line through a nonzero vector,
intersecting the span with the kernel lowers its dimension by one.
-/

public section

namespace Submodule

/-- If every generator maps to a multiple of a fixed vector, its span maps into the
line through that vector. -/
theorem map_span_le_span_singleton {R V W ι : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] [AddCommMonoid W] [Module R W] (f : V →ₗ[R] W) (u : ι → V)
    {w : W} {d : ι → R} (h : ∀ i, f (u i) = d i • w) :
    (span R (Set.range u)).map f ≤ R ∙ w := by
  rw [map_span_le]
  rintro _ ⟨i, rfl⟩
  exact mem_span_singleton.mpr ⟨d i, (h i).symm⟩

end Submodule

namespace LinearMap

/-- An independent family whose span maps onto a line loses one dimension on
intersecting its span with the kernel. Neither ambient space need be finite-dimensional. -/
theorem finrank_span_inf_ker {K V W ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Fintype ι] (f : V →ₗ[K] W) {u : ι → V}
    (hli : LinearIndependent K u) {w : W} (hw : w ≠ 0)
    (hmap : (Submodule.span K (Set.range u)).map f = K ∙ w) :
    Module.finrank K ↥(Submodule.span K (Set.range u) ⊓ ker f) = Fintype.card ι - 1 := by
  have := Module.Finite.span_of_finite K (Set.finite_range u)
  have hr := f.finrank_map_add_finrank_inf_ker (Submodule.span K (Set.range u))
  rw [hmap, finrank_span_singleton hw, finrank_span_eq_card hli] at hr
  omega

end LinearMap
