/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Hilbert.Representability
public import TauCeti.AlgebraicGeometry.Curves.AffineCover.FiniteSet

/-!
# Representability of the Hilbert functor of a smooth proper curve

Over a field, a smooth proper curve admits affine neighborhoods of finite sets of points.
The affine Hilbert charts thus give representability in every degree.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.Hilbert

/-- The finite locally free Hilbert functor of a smooth proper curve over a field is
representable in every degree. -/
theorem isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper
    {k : Type u} [Field k]
    {C : Scheme.{u}} (g : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 g] [IsProper g]
    (d : ℕ) : (hilbertFunctor g d).IsRepresentable := by
  let : C.Over (Spec (.of k)) := ⟨g⟩
  have : IsProper (C ↘ Spec (.of k)) := ‹IsProper g›
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of k)) :=
    ‹SmoothOfRelativeDimension 1 g›
  refine isRepresentable_hilbertFunctor_of_forall_subset_affineOpens g d fun _ A hA _ _ ↦ ?_
  obtain ⟨U, hU, hAU, -⟩ :=
    Scheme.exists_isAffineOpen_superset_of_smoothOfRelativeDimension_one (k := k)
      (W := ⊤) hA (Set.subset_univ A)
  exact ⟨⟨U, hU⟩, hAU⟩

end TauCeti.AlgebraicGeometry.Hilbert
