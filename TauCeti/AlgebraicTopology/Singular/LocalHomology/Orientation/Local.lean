/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroupoid.CoverGeneration
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological

/-!
# Homological orientations from local transport invariance

A homological orientation of a manifold `M` (`TauCeti.HomologicalOrientation`) is a family of
local orientations carried to itself by transport along every path class. This file shows that it
suffices to check this along paths that stay in small sets: if every point of `M` has a
neighbourhood `U` such that transport along every path inside `U` carries the local orientation at
its start to the one at its end, then the family is an orientation
(`TauCeti.HomologicalOrientation.ofLocal`).

The path classes along which transport preserves the family form a subgroupoid of the fundamental
groupoid of `M`. It contains the classes of paths inside the given neighbourhoods, and these
generate the whole fundamental groupoid, since a path can be subdivided into pieces each lying in
one of them (`TauCeti.FundamentalGroupoid.hom_induction`).

This is how orientations are built from local data, for instance from a product of charts on a
product of oriented manifolds, where transport along a path inside a compact convex set of a chart
is a comparison through the local homology along that set
(`TauCeti.localHomologyRestriction_comp_localHomologyTransport`).

## Main definitions

* `TauCeti.HomologicalOrientation.ofLocal`: the orientation given by a family of local
  orientations that is locally invariant under transport.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3, the local
  consistency condition of an orientation.
-/

public section

noncomputable section

open CategoryTheory Topology

universe w

namespace TauCeti

namespace HomologicalOrientation

variable {M E : Type w} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] {d : ℕ}

/-- **Orientations from local transport invariance.** A family `z` of local orientations of `M` in
degree `d` such that every point has a neighbourhood `U` along whose paths transport carries `z` at
the start of the path to `z` at its end is a homological orientation of `M`. -/
def ofLocal (z : ∀ x : M, LocalOrientation M x d)
    (hz : ∀ x : M, ∃ U ∈ 𝓝 x, ∀ {a b : M} (γ : Path a b), (∀ t, γ t ∈ U) →
      localOrientationTransport M E d
        (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b)
        (z a) = z b) :
    HomologicalOrientation M E d where
  toFun := z
  localOrientationTransport_toFun' f := by
    choose U hU hUz using hz
    -- Transport carrying `z` to `z` is preserved by inverses and composites, and holds along the
    -- paths in the sets `U x`, which generate everything.
    refine FundamentalGroupoid.hom_induction (U := U) (fun x ↦ ⟨x, hU x⟩)
      (motive := fun c c' g ↦ localOrientationTransport M E d g (z c.as) = z c'.as) ?_ ?_
      (fun x _ _ γ hγ ↦ hUz x γ hγ) f
    · intro c c' g hg
      rw [← hg, ← Equiv.trans_apply, ← localOrientationTransport_comp]
      simp
    · intro c c' c'' g g' hg hg'
      rw [localOrientationTransport_comp, Equiv.trans_apply, hg, hg']

/-- The local orientations of `TauCeti.HomologicalOrientation.ofLocal z hz` are those of `z`. -/
@[simp]
theorem ofLocal_apply (z : ∀ x : M, LocalOrientation M x d)
    (hz : ∀ x : M, ∃ U ∈ 𝓝 x, ∀ {a b : M} (γ : Path a b), (∀ t, γ t ∈ U) →
      localOrientationTransport M E d
        (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b)
        (z a) = z b) (x : M) :
    ofLocal z hz x = z x :=
  (rfl)

end HomologicalOrientation

end TauCeti
