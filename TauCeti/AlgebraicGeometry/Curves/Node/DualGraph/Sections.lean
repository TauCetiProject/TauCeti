/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree

/-!
# Sections of a line bundle along the components of a prestable curve

Let `X` be a prestable curve over a field with normalization `ν : X^ν ⟶ X`, and let `L` be a line
bundle on `X` of nonpositive degree on a component `w` of `X^ν`. A global section of `L` which
vanishes at one point of the image `ν(w)` vanishes on all of it. In particular, if `w` carries
points over two nodes of `X`, then a section of `L` vanishes at one of them exactly when it vanishes
at the other. Over a separably closed field, the nodes on `ν(w)` include those of the edges of the
dual graph at the vertex `w` (`AlgebraicGeometry.Scheme.dualGraphEdgeEquiv_mem_range`).

## Main results

* `AlgebraicGeometry.Scheme.mem_nonvanishingLocus_of_intersectionNumber_blowupComponent_nonpos`:
  a section that does not vanish at one point of `ν(w)` vanishes at no point of `ν(w)`.

## References

* [The Stacks Project, Section 33.44, Tag 0AYQ](https://stacks.math.columbia.edu/tag/0AYQ):
  degrees of line bundles on proper curves.
* P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*,
  Publ. Math. IHÉS 36 (1969), §1: the components of a stable curve and its nodes.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
  [PrestableFamily (X ↘ Spec (.of K))]

/-- Let `L` be a line bundle on a prestable curve `X` over a field, of nonpositive degree on the
component `v` of the normalization of `X`. A global section of `L` that does not vanish at one point
of the image of `v` in `X` vanishes at no point of this image. -/
theorem mem_nonvanishingLocus_of_intersectionNumber_blowupComponent_nonpos
    (v : irreducibleComponents (X.singularLocus K).blowup) (L : InvertibleSheaf X)
    (hv : LineBundleClass.intersectionNumber K
      ((X.blowupComponent v).ι ≫ (X.singularLocus K).blowupToBase) (LineBundleClass.mk L) ≤ 0)
    (s : Γ(L.obj, ⊤)) {a b : X}
    (ha : a ∈ Set.range ((X.blowupComponent v).ι ≫ (X.singularLocus K).blowupToBase))
    (hb : b ∈ Set.range ((X.blowupComponent v).ι ≫ (X.singularLocus K).blowupToBase))
    (has : a ∈ L.obj.nonvanishingLocus s) : b ∈ L.obj.nonvanishingLocus s := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  rw [LineBundleClass.intersectionNumber_mk] at hv
  rcases L.preimage_nonvanishingLocus_eq_bot_or_eq_top_of_eulerDegree_pullback_nonpos K _ hv s
    with h | h
  · exact (h.le has).elim
  · exact h.ge (TopologicalSpace.Opens.mem_top b)

end AlgebraicGeometry.Scheme
