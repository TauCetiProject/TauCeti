/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.DiagramCore.Sections
public import TauCeti.AlgebraicTopology.SimplicialSet.SimplexFamily.Extension

/-!
# Gluing diagrams parameterized by weakly contractible choices

Let `N` assign a weakly contractible space of choices to each simplex of `K`.
Suppose a choice gives a diagram on that simplex, compatibly with restriction.
These data give a single diagram on `K`. For any map `f : L ⟶ K`, a compatible
choice over `L` realizes a diagram equivalent to the restriction of the glued
diagram. This is the absolute case of Liu and Zheng's gluing principle.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Proposition 2.14.
-/

open CategoryTheory Simplicial MonoidalClosed

universe u

namespace SSet.diagramCore

variable {K Q : SSet.{u}} [Q.Quasicategory] {N : K.Elements ⥤ SSet.{u}}

/-- A diagram on each simplex varying over weakly contractible choices glues to a
single diagram. The comparison holds simultaneously for all base changes and all
sections of the pulled-back family. -/
public theorem exists_gluing (hN : ∀ x, IsWeaklyContractible (N.obj x))
    (Φ : N ⟶ Functor.Elements.π K ⋙ diagramCore Q) :
    ∃ u : K ⟶ Q, ∀ ⦃L : SSet.{u}⦄ (f : L ⟶ K)
      (s : (Functor.const L.Elements).obj Δ[0] ⟶ f.mapElements ⋙ N),
      Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv L Q).symm (f ≫ u)) ≅
        HomotopyCategory.mk ((ihomObj₀Equiv L Q).symm
          (sectionsEquiv L Q (s ≫ Functor.whiskerLeft f.mapElements Φ)))) := by
  let p : N ⟶ (Functor.const K.Elements).obj Δ[0] :=
    { app _ := stdSimplex.isTerminalObj₀.from _
      naturality _ _ _ := stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hp (x : K.Elements) : IsWeakHomotopyEquivalence (p.app x) :=
    (isWeaklyContractible_iff_isWeakHomotopyEquivalence _).mp (hN x)
  obtain ⟨t, ht⟩ := exists_descent_simplexFamily (hasMatchingLifts Q) p hp Φ
  refine ⟨sectionsEquiv K Q t, fun L f s ↦ ?_⟩
  obtain ⟨H, h₀, h₁⟩ := ht f s
  rw [← sectionsEquiv_naturality]
  suffices ∀ x, stdSimplex.δ 0 ≫ H.app x = (Functor.whiskerLeft f.mapElements t).app x from
    ⟨(nonempty_iso_sectionsEquiv H h₀ this).some.symm⟩
  intro x
  have e : s.app x ≫ p.app (f.mapElements.obj x) = 𝟙 Δ[0] :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h₁, ← Category.assoc, e]
  exact Category.id_comp (t.app (f.mapElements.obj x))

end SSet.diagramCore
